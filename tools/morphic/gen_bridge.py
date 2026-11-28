# Proofs for limit statements written in the "0-based word, a = nth + 1" format:
#   def σ ...; def iter (k) := (fun u => u.flatMap σ)^[k] [s]; def w (i) := (iter (i + 1)).getD i 0
#   noncomputable def a (n) := Nat.nth (fun i => w i = l) (n - 1) + 1
import re,sys,os
from fractions import Fraction as F
from q2 import Q
import gen_lim
BR=open('/tmp/claude-0/work/lim/bridge.lean').read()
def parse(path):
    s=open(path).read()
    ns=re.search(r'namespace OMA\.S_(\w+)',s).group(1)
    ms=re.search(r'def σ : ℕ → List ℕ\n\s*\| 0 => \[([0-9, ]*)\]\n\s*\| _ => \[([0-9, ]*)\]',s)
    if not ms: return None,'no sigma'
    sig={0:[int(x) for x in ms.group(1).split(',')],1:[int(x) for x in ms.group(2).split(',')]}
    mi=re.search(r'def iter \(k : ℕ\) : List ℕ := \(fun u : List ℕ => u\.flatMap σ\)\^\[k\] \[(\d)\]',s)
    if not mi: return None,'no iter'
    start=int(mi.group(1))
    if not re.search(r'def w \(i : ℕ\) : ℕ := \(iter \(i \+ 1\)\)\.getD i 0',s): return None,'no w'
    ma=re.search(r'noncomputable def a \(n : ℕ\) : ℕ := Nat\.nth \(fun i => w i = (\d)\) \(n - 1\) \+ 1',s)
    if not ma: return None,'no a'
    ell=int(ma.group(1))
    mm=re.search(r'theorem main : Tendsto \(fun n : ℕ => \(a n : ℝ\) / n\) atTop\s*\(𝓝 \((.*)\)\) := by',s)
    if not mm: return None,'no main'
    R=mm.group(1)
    ds=set(re.findall(r'Real\.sqrt (\d+)',R))
    if len(ds)>1 or 'Real.sqrt (' in R or '√' in R: return None,'r form '+R
    d=int(ds.pop()) if ds else 2
    e=re.sub(r'Real\.sqrt \d+','SQ',R)
    if not re.fullmatch(r'[0-9+\-*/() SQ]+',e): return None,'r chars '+R
    v=eval(re.sub(r'(\d+)',r'F(\1)',e).replace('SQ','Q(0,1,DD)'),{'F':F,'Q':Q,'DD':d})
    if not isinstance(v,Q): v=Q(v,0,d)
    return dict(ns=ns,sig=sig,start=start,ell=ell,d=d,r=v,R=f"(({R}) : ℝ)"),'ok'
def pcore(ns,sig,start,m,ell,d,r,R):
    """private copy P of the 1-based format with all lemmas, ending with P.hsub_all, P.lim_true"""
    txt,info=gen_lim.build(ns,sig,start,m,ell,d,r,R)
    if txt is None: return None,info
    head=f"import OMAStatements.S_{ns}\nimport Mathlib\n\nnamespace OMA.S_{ns}\n\n"
    assert txt.startswith(head)
    body=txt[len(head):]
    cut=body.index("theorem OMA.solution")
    pre,fin=body[:cut],body[cut:]
    endm=f"end OMA.S_{ns}\n"
    assert pre.rstrip().endswith(endm.strip())
    pre=pre.rstrip()[:-len(endm.strip())]
    hs=fin[fin.index("  have hsub :="):fin.index("  exact ")]
    N=f"OMA.S_{ns}"; P=f"{N}.P"
    pre=pre.replace(N+'.',P+'.'); hs=hs.replace(N+'.',P+'.')
    itdef=("(fun w : List ℕ => w.flatMap sigma)" if m==1 else "(fun w : List ℕ => (w.flatMap sigma).flatMap sigma)")
    defs=f"""/-- The morphism of the statement, under the name used in this file. -/
def sigma : ℕ → List ℕ
  | 0 => [{', '.join(map(str,sig[0]))}]
  | _ => [{', '.join(map(str,sig[1]))}]

def iter (k : ℕ) : List ℕ := {itdef}^[k] [{start}]

/-- The positions counted from 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ (iter i).getD (i - 1) 0 = {ell}) (n - 1)

"""
    out=f"import OMAStatements.S_{ns}\nimport Mathlib\n\nnamespace {P}\n\n"+defs+pre+BR+f"\nend {P}\n\n"
    out+=f"""theorem {P}.hsub_all : ∀ ε : ℝ, 0 < ε → ∃ L0 : ℕ, ∀ K L, L0 ≤ L → L < ({P}.iter K).length →
    |{R} * ((({P}.iter K).take L).count {ell} : ℝ) - L| ≤ ε * L := by
{hs}  exact hsub

theorem {P}.lim_true : Filter.Tendsto (fun n : ℕ => ({P}.a n : ℝ) / n) Filter.atTop (nhds {R}) :=
  {P}.lim_generic {P}.iter {P}.iter_chain {ell} _ {P}.r_pos {P}.hsub_all

"""
    return out,info

def build(sp):
    ns,sig,start,ell,R=sp['ns'],sp['sig'],sp['start'],sp['ell'],sp['R']
    out,info=pcore(ns,sig,start,1,ell,sp['d'],sp['r'],R)
    if out is None: return None,info
    N=f"OMA.S_{ns}"; P=f"{N}.P"
    out+=f"""theorem {P}.sig_eq : {N}.σ = {P}.sigma := by
  funext x
  cases x <;> rfl

theorem {P}.tr_iter (k : ℕ) : {N}.iter k = {P}.iter k := by
  unfold {N}.iter {P}.iter
  rw [{P}.sig_eq]

theorem {P}.a_eq (n : ℕ) : {N}.a n = {P}.a n := by
  show Nat.nth (fun i => {N}.w i = {ell}) (n - 1) + 1 =
    Nat.nth (fun i => 1 ≤ i ∧ ({P}.iter i).getD (i - 1) 0 = {ell}) (n - 1)
  refine {P}.nth_shift _ _ (fun j => ?_)
    ({P}.inf_generic {P}.iter {P}.iter_chain {ell} _ {P}.r_pos {P}.hsub_all) (n - 1)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    show ({N}.iter (j - 1 + 1)).getD (j - 1) 0 = {ell}
    rw [Nat.sub_add_cancel h1, {P}.tr_iter]
    exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have h3 : ({N}.iter (j - 1 + 1)).getD (j - 1) 0 = {ell} := h2
    rw [Nat.sub_add_cancel h1, {P}.tr_iter] at h3
    exact h3

theorem OMA.solution : type_of% @{N}.main := by
  have h := {P}.lim_true
  have he : (fun n : ℕ => ({N}.a n : ℝ) / n) = (fun n : ℕ => ({P}.a n : ℝ) / n) := by
    funext n
    rw [{P}.a_eq]
  show Filter.Tendsto (fun n : ℕ => ({N}.a n : ℝ) / n) Filter.atTop (nhds {R})
  rw [he]
  exact h
"""
    return out,info
if __name__=='__main__':
    for p in sys.argv[2:]:
        sp,why=parse(p)
        if sp is None: print(p,'PARSE',why); continue
        txt,info=build(sp)
        if txt is None: print(p,'GEN',info); continue
        open(os.path.join(sys.argv[1],os.path.basename(p)),'w').write(txt); print(os.path.basename(p),'OK',info)
