# Disproofs/proofs for limit statements in the "Bool blocks + endOfZero/endOfOne" format.
import re,sys,os,math
from fractions import Fraction as F
from q2 import Q
import gen_bridge, auto_lim
from gen import LQ
def parse(path):
    s=open(path).read()
    ns=re.search(r'namespace OMA\.S_(\w+)',s).group(1)
    mi=re.search(r'def image : Bool → List Bool\n\s*\| false => \[([a-z, ]*)\]\n\s*\| true => \[([a-z, ]*)\]',s)
    if not mi: return None,'no image'
    tb=lambda t:[1 if x.strip()=='true' else 0 for x in t.split(',')]
    sig={0:tb(mi.group(1)),1:tb(mi.group(2))}
    if 'def twice (b : Bool) : List Bool := (image b).flatMap image' not in s: return None,'no twice'
    if not re.search(r'def block : ℕ → Bool → List Bool\n\s*\| 0, b => \[b\]\n\s*\| k \+ 1, b => \(twice b\)\.flatMap \(block k\)',s): return None,'no block'
    ma=re.search(r'def a \(n : ℕ\) : ℕ := (endOfZero|endOfOne) n \(block n (false|true)\)',s)
    if not ma: return None,'no a'
    fn=ma.group(1); ell=0 if fn=='endOfZero' else 1; start=0 if ma.group(2)=='false' else 1
    T='false' if ell==0 else 'true'; O='true' if ell==0 else 'false'
    pat=rf'def {fn} : ℕ → List Bool → ℕ\n\s*\| 0, _ => 0\n\s*\| _ \+ 1, \[\] => 0\n\s*\| n \+ 1, {T} :: xs => {fn} n xs \+ 1\n\s*\| n \+ 1, {O} :: xs => {fn} \(n \+ 1\) xs \+ 1'
    if not re.search(pat,s): return None,'no endOf'
    mm=re.search(r'theorem main : Tendsto \(fun n : ℕ => \(a n : ℝ\) / n\) atTop \(𝓝 \((.*)\)\) := by',s)
    if not mm: return None,'no main'
    R=mm.group(1)
    ds=set(re.findall(r'Real\.sqrt (\d+)',R))
    if len(ds)!=1: return None,'r form '+R
    d=int(ds.pop())
    e=re.sub(r'Real\.sqrt \d+','SQ',R)
    v=eval(re.sub(r'(\d+)',r'F(\1)',e).replace('SQ','Q(0,1,DD)'),{'F':F,'Q':Q,'DD':d})
    return dict(ns=ns,sig=sig,start=start,ell=ell,fn=fn,T=T,B=ma.group(2),d=d,r=v,R=R),'ok'
def build(sp):
    ns,sig,start,ell=sp['ns'],sp['sig'],sp['start'],sp['ell']
    w=auto_lim.iters(sig,start,2,14,200000)[-1]; num=len(w)/w.count(ell)
    cands=auto_lim.true_r(sig,ell)
    rt=min(cands,key=lambda q:abs(float(q)-num))
    assert abs(float(rt)-num)<0.05
    false_claim = abs(float(rt)-float(sp['r']))>1e-7
    Rt=f"({LQ(rt)})"
    out,info=gen_bridge.pcore(ns,sig,start,2,ell,rt.d,rt,Rt)
    if out is None: return None,info
    N=f"OMA.S_{ns}"; P=f"{N}.P"; fn=sp['fn']; T=sp['T']; B=sp['B']
    out+=f"""namespace {P}

/-- Letters as numbers. -/
def enc : Bool → ℕ
  | false => 0
  | true => 1

theorem enc_inj : Function.Injective enc := by
  intro x y h
  cases x <;> cases y <;> simp [enc] at h ⊢

def itw (k : ℕ) (w : List ℕ) : List ℕ :=
  (fun w : List ℕ => (w.flatMap sigma).flatMap sigma)^[k] w

theorem itw_succ (k : ℕ) (w : List ℕ) :
    itw (k + 1) w = itw k ((w.flatMap sigma).flatMap sigma) := rfl

theorem itw_append (k : ℕ) : ∀ u v : List ℕ, itw k (u ++ v) = itw k u ++ itw k v := by
  induction k with
  | zero =>
    intro u v
    rfl
  | succ k ih =>
    intro u v
    rw [itw_succ, itw_succ, itw_succ, List.flatMap_append, List.flatMap_append, ih]

theorem itw_nil (k : ℕ) : itw k [] = [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [itw_succ]
    exact ih

theorem itw_flat (k : ℕ) (w : List ℕ) : itw k w = w.flatMap (fun x => itw k [x]) := by
  induction w with
  | nil =>
    rw [itw_nil]
    rfl
  | cons x w ih =>
    rw [List.flatMap_cons]
    show itw k ([x] ++ w) = itw k [x] ++ w.flatMap (fun x => itw k [x])
    rw [itw_append, ← ih]

theorem genc (b : Bool) : ([enc b].flatMap sigma).flatMap sigma = ({N}.twice b).map enc := by
  cases b <;> rfl

theorem block_enc : ∀ (k : ℕ) (b : Bool), ({N}.block k b).map enc = itw k [enc b] := by
  intro k
  induction k with
  | zero =>
    intro b
    rfl
  | succ k ih =>
    intro b
    rw [itw_succ, genc, itw_flat, List.flatMap_map]
    show (({N}.twice b).flatMap ({N}.block k)).map enc = _
    rw [List.map_flatMap]
    congr 1
    funext c
    exact ih c

theorem endOf_spec : ∀ (xs : List Bool) (n : ℕ), 1 ≤ n → n ≤ xs.count {T} →
    ∃ L, L < xs.length ∧ xs[L]? = some {T} ∧ (xs.take L).count {T} + 1 = n ∧
      {N}.{fn} n xs = L + 1 := by
  intro xs
  induction xs with
  | nil =>
    intro n h1 h2
    simp at h2
    omega
  | cons x xs ih =>
    intro n h1 h2
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h1
    by_cases hx : x = {T}
    · subst hx
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        refine ⟨0, by simp, by simp, by simp, ?_⟩
        simp [{N}.{fn}]
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
        have h3 : m' + 1 ≤ xs.count {T} := by
          rw [List.count_cons_self] at h2
          omega
        obtain ⟨L, hL, hg, ht, he⟩ := ih (m' + 1) (by omega) h3
        refine ⟨L + 1, by simp; omega, by simpa using hg, ?_, ?_⟩
        · rw [List.take_succ_cons, List.count_cons_self]
          omega
        · show {N}.{fn} (m' + 1) xs + 1 = L + 1 + 1
          rw [he]
    · have h3 : m + 1 ≤ xs.count {T} := by
        rw [List.count_cons_of_ne hx] at h2
        exact h2
      obtain ⟨L, hL, hg, ht, he⟩ := ih (m + 1) (by omega) h3
      refine ⟨L + 1, by simp; omega, by simpa using hg, ?_, ?_⟩
      · rw [List.take_succ_cons, List.count_cons_of_ne hx]
        exact ht
      · have hx' : x = {'true' if T=='false' else 'false'} := by
          cases x <;> simp_all
        subst hx'
        show {N}.{fn} (m + 1) xs + 1 = L + 1 + 1
        rw [he]

theorem cnt_one (x : ℕ) : 1 ≤ (([x].flatMap sigma).flatMap sigma).count {ell} := by
  rcases x with _ | x <;> first | decide | exact Nat.le_of_ble_eq_true rfl

theorem cnt_flat (w : List ℕ) : w.length ≤ ((w.flatMap sigma).flatMap sigma).count {ell} := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have h1 := cnt_one x
    have h2 : (((x :: w).flatMap sigma).flatMap sigma) =
        (([x].flatMap sigma).flatMap sigma) ++ ((w.flatMap sigma).flatMap sigma) := by
      rw [show x :: w = [x] ++ w from rfl, List.flatMap_append, List.flatMap_append]
    rw [h2, List.count_append, List.length_cons]
    omega

theorem len_iter (k : ℕ) : k + 1 ≤ (iter k).length := by
  induction k with
  | zero => exact le_of_eq rfl
  | succ k ih =>
    obtain ⟨t, ht, h⟩ := iter_chain k
    have : 1 ≤ t.length := List.length_pos_iff.2 ht
    rw [h, List.length_append]
    omega

theorem cnt_iter (n : ℕ) : n ≤ (iter n).count {ell} := by
  rcases n with _ | k
  · exact Nat.zero_le _
  · have h1 := cnt_flat (iter k)
    have h2 := len_iter k
    rw [iter_succ]
    omega

theorem a_eq (n : ℕ) (hn : 1 ≤ n) : {N}.a n = a n := by
  have hb : iter n = ({N}.block n {B}).map enc := (block_enc n {B}).symm
  have hcnt : n ≤ ({N}.block n {B}).count {T} := by
    have h := cnt_iter n
    rw [hb] at h
    have h' : (({N}.block n {B}).map enc).count (enc {T}) = ({N}.block n {B}).count {T} :=
      List.count_map_of_injective _ enc enc_inj {T}
    exact h'.symm ▸ h
  obtain ⟨L, hL, hget, htake, hend⟩ := endOf_spec ({N}.block n {B}) n hn hcnt
  show {N}.{fn} n ({N}.block n {B}) =
    Nat.nth (fun i => 1 ≤ i ∧ (iter i).getD (i - 1) 0 = {ell}) (n - 1)
  rw [hend]
  have hlen : L + 1 ≤ (iter n).length := by
    rw [hb, List.length_map]
    omega
  have hq : (iter (L + 1)).getD (L + 1 - 1) 0 = {ell} := by
    rw [chain_agree iter iter_chain n (L + 1) (by omega) hlen, hb, Nat.add_sub_cancel]
    simp [List.getD, hget, enc]
  have hc := chain_count iter iter_chain {ell} n L (by omega)
  have hc2 : ((iter n).take L).count {ell} + 1 = n := by
    rw [hb, ← List.map_take]
    have h' : ((({N}.block n {B}).take L).map enc).count (enc {T}) =
        (({N}.block n {B}).take L).count {T} := List.count_map_of_injective _ enc enc_inj {T}
    exact h'.symm ▸ htake
  have hnth := Nat.nth_count (p := fun i => 1 ≤ i ∧ (iter i).getD (i - 1) 0 = {ell})
    (n := L + 1) ⟨by omega, hq⟩
  rw [hc] at hnth
  rw [show n - 1 = ((iter n).take L).count {ell} by omega]
  exact hnth.symm

end {P}

theorem {P}.lim_stmt : Filter.Tendsto (fun n : ℕ => ({N}.a n : ℝ) / n) Filter.atTop (nhds {Rt}) := by
  refine Filter.Tendsto.congr' ?_ {P}.lim_true
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [{P}.a_eq n hn]

"""
    if false_claim:
        out+=f"""theorem OMA.disproof : ¬ (type_of% @{N}.main) := by
  intro h
  have hu := tendsto_nhds_unique h {P}.lim_stmt
  have h3 := {P}.s_lo
  have h4 := {P}.s_hi
{auto_lim.sq_bounds(sp['d'],'hc')}  linarith
"""
    else:
        out+=f"""theorem OMA.solution : type_of% @{N}.main := by
  have h := {P}.lim_stmt
  have he : {Rt} = (({sp['R']}) : ℝ) := by
    have h3 := {P}.s_lo
    ring
  rw [he] at h
  exact h
"""
    return out,dict(true=float(rt),claimed=float(sp['r']),Rt=Rt,false=false_claim)
if __name__=='__main__':
    for p in sys.argv[2:]:
        sp,why=parse(p)
        if sp is None: print(p,'PARSE',why); continue
        txt,info=build(sp)
        if txt is None: print(p,'GEN',info); continue
        open(os.path.join(sys.argv[1],os.path.basename(p)),'w').write(txt); print(os.path.basename(p),'OK',info)
