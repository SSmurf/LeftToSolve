import sys, math
from fractions import Fraction as F
from q2 import Q
from specs import SPECS
import gen
from gen import lst, flat, meta, statement

CE={'A284946':(2,3),'A285135':(1,4),'A285138':(2,3),'A285141':(6,15),'A285144':(2,3),'A285279':(4,6)}
RL={'A284946':'2 + Real.sqrt 2','A285135':'1 + Real.sqrt 3','A285138':'1 + Real.sqrt 3','A285141':'1 + Real.sqrt 3','A285144':'1 + Real.sqrt 3','A285279':'2 + Real.sqrt 2'}

G=open('generic.lean').read()
a=G.index("/-- A chain of words"); b=G.index("/-- The letter l occurs infinitely")
c=G.index("theorem flatMap_ne"); d=G.index("theorem chain_map")
CHAIN=G[a:b]+G[c:d]

def disproof(sp):
    ID=sp['id']; n=ID.lower(); ell=sp['ell']; dd=sp['d']; N,A=sp.get('ce') or CE[ID]; m=A-1
    sig=sp['sig']; k=sp['kind']
    s=math.isqrt(F(dd).numerator*10**18//F(dd).denominator)
    SQ=gen.sqname(dd)
    NORM='norm_num' if ID in CE else 'push_cast'
    # find K with w K long enough
    if k=='fix':
        ws=[[sp['start']]]
        while len(ws[-1])<A+1: ws.append(flat(sig,ws[-1]))
        K=len(ws)-1; wK=ws[K]
        t0=sig[sp['start']][1:]
        wdef=f"""def w (k : ℕ) : List ℕ := iter k

theorem w_chain : Chain w :=
  chain_of (fun u => u.flatMap sigma) (fun _ _ => List.flatMap_append)
    (flatMap_ne sigma sig_ne) w iter_succ {lst(t0)} (by simp) (by rfl)
"""
    else:
        par=sp['par']; w0=[0] if par==0 else sig[0]
        ws=[w0]
        while len(ws[-1])<A+1: ws.append(flat(sig,flat(sig,ws[-1])))
        K=len(ws)-1; wK=ws[K]
        w1=flat(sig,flat(sig,w0)); t0=w1[len(w0):]
        idx='2 * k' if par==0 else '2 * k + 1'
        idx1='2 * (k + 1)' if par==0 else '2 * (k + 1) + 1'
        wdef=f"""def w (k : ℕ) : List ℕ := iter ({idx})

theorem w_succ (k : ℕ) : w (k + 1) = ((w k).flatMap sigma).flatMap sigma := by
  show iter ({idx1}) = ((iter ({idx})).flatMap sigma).flatMap sigma
  rw [show {idx1} = {idx} + 1 + 1 by ring, iter_succ, iter_succ]

theorem w_chain : Chain w :=
  chain_of (fun u => (u.flatMap sigma).flatMap sigma)
    (fun _ _ => by simp only [List.flatMap_append])
    (fun u hu => flatMap_ne sigma sig_ne _ (flatMap_ne sigma sig_ne u hu)) w w_succ
    {lst(t0)} (by simp) (by rfl)
"""
    assert wK[m]==ell and wK[:m].count(ell)+1==N
    return f"""import OMAStatements.S_oeis_{n}
import Mathlib

namespace OMA.S_oeis_{n}

{CHAIN}
theorem sig_ne : ∀ x, sigma x ≠ [] := by
  intro x
  rcases x with _ | x <;> simp [sigma]

theorem iter_succ (k : ℕ) : iter (k + 1) = (iter k).flatMap sigma := by
  unfold iter
  rw [Function.iterate_succ_apply']

/-- The word used for position i. -/
{wdef}
/-- a(n) = m + 1 when position m + 1 of `w K` holds the n-th {ell}. -/
theorem a_val (K m n : ℕ) (hm : m < (w K).length) (h1 : ((w K).take m).count {ell} + 1 = n)
    (h2 : (w K).getD m 0 = {ell}) : a n = m + 1 := by
  have hp : 1 ≤ m + 1 ∧ (w (m + 1)).getD (m + 1 - 1) 0 = {ell} := by
    refine ⟨by omega, ?_⟩
    rw [chain_agree w w_chain K (m + 1) (by omega) (by omega), Nat.add_sub_cancel]
    exact h2
  have hc := chain_count w w_chain {ell} K m (by omega)
  have h3 := Nat.nth_count (p := fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = {ell}) hp
  rw [hc] at h3
  show Nat.nth (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = {ell}) (n - 1) = m + 1
  rw [← h1, Nat.add_sub_cancel]
  exact h3

/-- The counterexample: a({N}) = {A}. -/
theorem a_ce : a {N} = {A} := a_val {K} {m} {N} (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem s_lo : ({s} / 1000000000 : ℝ) < {SQ} := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem s_hi : {SQ} < ({s+1} / 1000000000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

end OMA.S_oeis_{n}

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_{n}.main) := by
  intro h
  have h1 := h {N} (by norm_num)
  rw [OMA.S_oeis_{n}.a_ce] at h1
  have hlo := OMA.S_oeis_{n}.s_lo
  have hhi := OMA.S_oeis_{n}.s_hi
  obtain ⟨h2, h3⟩ := h1
  {NORM} at h2 h3
  linarith
"""

def run_auto(ids):
    import auto
    from run_an import word
    for id_ in ids:
        sp,why=auto.build('oeis-'+id_)
        if sp is None: print(id_,'SKIP',why); continue
        meta(sp)
        d=sp['d']; sq=math.sqrt(float(d))
        r=float(sp['r'][0])+float(sp['r'][1])*sq
        c1=float(sp['c1'][0])+float(sp['c1'][1])*sq; c2=float(sp['c2'][0])+float(sp['c2'][1])*sq
        w=word(sp,3000); pos=[i+1 for i,y in enumerate(w) if y==sp['ell']]
        ce=None
        for N,A in enumerate(pos,1):
            v=N*r-A
            if v<c1-1e-3 or v>c2+1e-3: ce=(N,A,v); break
        if ce is None: print(id_,'no counterexample'); continue
        N,A,v=ce; sp['ce']=(N,A)
        side = f"above the upper bound {c2:.4g}" if v>c2 else f"below the lower bound {c1:.4g}"
        sp['extra']=sp.get('extra','')+f"""
* As written, the inequality already fails at n = {N}: a({N}) = {A} and
  {N}*r - a({N}) = {v:.4f}, {side}. `main` is the entry's literal text, so it
  is expected to be refuted, not proved."""
        st,stm=statement(sp)
        st=st.replace(' stays near n * r\n',': the conjectured bounds on n * r - a(n)\n',1)
        n=sp['id'].lower()
        open(f'/tmp/claude-0/work/open-math-agents/statements/oeis-{n}.lean','w').write(st)
        open(f'/tmp/claude-0/work/open-math-agents/proofs/oeis-{n}.lean','w').write(disproof(sp))
        print(id_,'written, counterexample',ce)

if __name__=='__main__' and len(sys.argv)>1 and sys.argv[1]=='auto':
    run_auto(sys.argv[2:]); sys.exit()
if __name__=='__main__':
    gen.RL_EXTRA=RL
    for sp in SPECS:
        if sp['id'] not in CE: continue
        meta(sp)
        N,A=CE[sp['id']]
        d=sp['d']; r=float(sp['r'][0])+float(sp['r'][1])*math.sqrt(d)
        v=N*r-A
        c1=float(sp['c1'][0])+float(sp['c1'][1])*math.sqrt(d); c2=float(sp['c2'][0])+float(sp['c2'][1])*math.sqrt(d)
        side = f"above the upper bound {c2:.4g}" if v>c2 else f"below the lower bound {c1:.4g}"
        sp['extra']=sp.get('extra','')+f"""
* As written, the inequality already fails at n = {N}: a({N}) = {A} and
  {N}*r - a({N}) = {v:.4f}, {side}. `main` is the entry's literal text, so it
  is expected to be refuted, not proved."""
        st,stm=statement(sp)
        st=st.replace(' stays near n * r\n',': the conjectured bounds on n * r - a(n)\n',1)
        n=sp['id'].lower()
        open(f'/tmp/claude-0/work/open-math-agents/statements/oeis-{n}.lean','w').write(st)
        open(f'/tmp/claude-0/work/open-math-agents/proofs/oeis-{n}.lean','w').write(disproof(sp))
        print(sp['id'],'written |',sp['conj'],'|',sp['name'])
