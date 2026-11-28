# Proof generator for limit statements "a(n)/n -> r" in the format
#   def sigma ...; def iter (k) := (step)^[k] [s]; def A.. i := (iter i).getD (i-1) 0; a n := Nat.nth .. (n-1)
import sys, math, re
from fractions import Fraction as F
from q2 import Q
from gen import fr, LQ, lst, flat, sqname
from analyze import wsum

def build(ns, sig, start, m, ell, d, r, Rtheir):
    """ns: namespace suffix e.g. oeis_a284469 ; m: sigma applications per iter step (1 or 2)"""
    one=Q(1,0,d)
    wts={ell: r-1, 1-ell: Q(-1,0,d)}
    P,Qw=LQ(wts[0]),LQ(wts[1])
    mu0=wsum(wts,sig[0])/wts[0]; mu1=wsum(wts,sig[1])/wts[1]
    if not (mu0==mu1): return None,'r inconsistent with the morphism'
    mu=mu0; amu=abs(float(mu)); pos=mu.sign()>0
    MU=LQ(mu); AMU = MU if pos else f"-{MU}"
    # growth vector
    M=[[sig[x].count(y) for y in (0,1)] for x in (0,1)]
    tr=M[0][0]+M[1][1]; det=M[0][0]*M[1][1]-M[0][1]*M[1][0]
    lam=(tr+math.sqrt(tr*tr-4*det))/2
    # right eigenvector (v0=1): M v = lam v -> M00 + M01 v1 = lam
    if M[0][1]==0: return None,'reducible'
    v1f=(lam-M[0][0])/M[0][1]
    best=None
    for den in range(1,60):
        v1=F(round(v1f*den),den)
        if v1<=0: continue
        th=min(F(M[0][0])+M[0][1]*v1, (M[1][0]+M[1][1]*v1)/v1)
        if best is None or th>best[0]: best=(th,v1)
    th,v1=best
    lowb=max(1.0,amu)
    if float(th)<=lowb+1e-6: return None,f'growth {float(th)} not above {lowb}'
    rho=None
    for den in range(1,200):
        num=math.floor((lowb+float(th))/2*den)
        for nn in (num,num+1):
            c=F(nn,den)
            if lowb+ (float(th)-lowb)*0.25 < c < float(th)-(float(th)-lowb)*0.25: rho=c; break
        if rho: break
    if rho is None: return None,'no rho'
    # Cmax
    cmax=0.0
    for x in (0,1):
        acc=Q(0,0,d)
        for y in sig[x]:
            cmax=max(cmax,abs(float(acc))); acc=acc+wts[y]
    A0=int(math.ceil(cmax/(float(rho)-amu)))+1
    Mx=max(F(1),v1); ws=F(1) if start==0 else v1
    cc=ws/Mx
    SQ=sqname(d); s=math.isqrt(F(d).numerator*10**18//F(d).denominator)
    DL=str(d) if F(d).denominator==1 else f"{F(d).numerator} / {F(d).denominator}"
    RHO=fr(rho); TH=fr(th); V1=fr(v1); A0s=f"({A0} : ℝ)"
    out=[f"import OMAStatements.S_{ns}\nimport Mathlib\n\nnamespace OMA.S_{ns}\n\n", open('generic.lean').read(), open('/tmp/claude-0/work/lim/generic_lim.lean').read(), "\n"]
    out.append(f"""theorem hs_sq : {SQ} * {SQ} = ({DL} : ℝ) := Real.mul_self_sqrt (by norm_num)

theorem s_lo : ({s} / 1000000000 : ℝ) < {SQ} := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem s_hi : {SQ} < ({s+1} / 1000000000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

theorem sig_bin : ∀ x, ∀ y ∈ sigma x, y ≤ 1 := by
  intro x y hy
  rcases x with _ | x <;> simp [sigma] at hy <;> omega

theorem sig_ne : ∀ x, sigma x ≠ [] := by
  intro x
  rcases x with _ | x <;> simp [sigma]

/-- The j-th iterate of the morphism applied to the start letter. -/
def it (j : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap sigma)^[j] [{start}]

theorem it_succ (j : ℕ) : it (j + 1) = (it j).flatMap sigma := by
  unfold it
  rw [Function.iterate_succ_apply']

theorem it_bin (j : ℕ) : ∀ y ∈ it j, y ≤ 1 := by
  cases j with
  | zero => simp [it]
  | succ j => rw [it_succ]; exact bin_flatMap sigma sig_bin _

""")
    if m==2:
        w1=flat(sig,flat(sig,[start])); assert w1[0]==start and len(w1)>1
        t0=w1[1:]
        out.append(f"""theorem iter_succ (k : ℕ) : iter (k + 1) = ((iter k).flatMap sigma).flatMap sigma := by
  unfold iter
  rw [Function.iterate_succ_apply']

theorem iter_eq (k : ℕ) : iter k = it (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iter_succ, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, it_succ, it_succ]

theorem iter_chain : Chain iter :=
  chain_of (fun u => (u.flatMap sigma).flatMap sigma)
    (fun _ _ => by simp only [List.flatMap_append])
    (fun u hu => flatMap_ne sigma sig_ne _ (flatMap_ne sigma sig_ne u hu)) iter iter_succ
    {lst(t0)} (by simp) (by rfl)

""")
    else:
        w1=flat(sig,[start]); assert w1[0]==start and len(w1)>1
        t0=w1[1:]
        out.append(f"""theorem iter_succ (k : ℕ) : iter (k + 1) = (iter k).flatMap sigma := by
  unfold iter
  rw [Function.iterate_succ_apply']

theorem iter_eq (k : ℕ) : iter k = it (1 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iter_succ, ih, show 1 * (k + 1) = 1 * k + 1 by ring, it_succ]

theorem iter_chain : Chain iter :=
  chain_of (fun u => u.flatMap sigma) (fun _ _ => List.flatMap_append)
    (flatMap_ne sigma sig_ne) iter iter_succ {lst(t0)} (by simp) (by rfl)

""")
    def sumstr(word):
        t="(0 : ℝ)"
        for y in reversed(word): t=f"{LQ(wts[y])} + ({t})"
        return t
    out.append(f"theorem mu_pos : 0 < {AMU} := by\n  have h1 := s_lo\n  have h2 := s_hi\n  linarith\n\n")
    out.append(f"theorem mu_gap : 0 ≤ {RHO} - {AMU} := by\n  have h1 := s_lo\n  have h2 := s_hi\n  linarith\n\n")
    for x in (0,1):
        tgt=wts[x]; coef=-(mu.b*tgt.b)
        if x==0:
            out.append(f"theorem e_0 : W {P} {Qw} (sigma 0) = {MU} * {LQ(tgt)} := by\n  show {sumstr(sig[0])} = _\n  linear_combination {fr(coef)} * hs_sq\n\n")
        else:
            out.append(f"theorem e_1 (y : ℕ) : W {P} {Qw} (sigma (y + 1)) = {MU} * {LQ(tgt)} := by\n  show {sumstr(sig[1])} = _\n  linear_combination {fr(coef)} * hs_sq\n\n")
    out.append(f"""/-- The discrepancy bound at one level. -/
def BD (T : ℝ) (e : ℝ) (_ : ℕ) : Prop := |e| ≤ T

theorem cstep (T : ℝ) (hT : {A0s} ≤ T) :
    ∀ e x, BD T e x → Chk (BD ({RHO} * T)) {P} {Qw} ({MU} * e) (sigma x) := by
  intro e x h
  have h' : |e| ≤ T := h
  obtain ⟨h1, h2⟩ := abs_le.1 h'
  have hlo := s_lo
  have hhi := s_hi
  have hsq := hs_sq
  have hm1 := mul_nonneg (le_of_lt mu_pos) (sub_nonneg.2 h2)
  have hm2 := mul_nonneg (le_of_lt mu_pos) (show (0 : ℝ) ≤ e + T by linarith)
  have hm3 := mul_nonneg mu_gap (sub_nonneg.2 hT)
  rcases x with _ | x
""")
    for x in (0,1):
        parts=[]; refs=[]
        c=f"{MU} * e"
        for y in sig[x]:
            parts.append(f"|{c}| ≤ {RHO} * T")
            refs.append("abs_le.2 ⟨?_, ?_⟩")
            c=f"{c} + {LQ(wts[y])}"
        out.append("  · show "+" ∧\n      ".join(parts)+" ∧ True\n")
        out.append("    refine ⟨"+", ".join(refs)+", trivial⟩ <;> linarith\n")
    out.append(f"""
theorem bound_it (j : ℕ) : Bnd (BD ({A0s} * {RHO} ^ j)) {P} {Qw} (it j) := by
  induction j with
  | zero =>
    intro L hL
    have hL0 : L = 0 := by
      have : L < 1 := hL
      omega
    subst hL0
    show |(0 : ℝ)| ≤ {A0s} * {RHO} ^ 0
    norm_num
  | succ j ih =>
    rw [it_succ, show {A0s} * {RHO} ^ (j + 1) = {RHO} * ({A0s} * {RHO} ^ j) by ring]
    have h1 : (1 : ℝ) ≤ {RHO} ^ j := one_le_pow₀ (by norm_num)
    exact Bnd_step sigma _ _ _ _ _ (BD ({A0s} * {RHO} ^ j)) (BD ({RHO} * ({A0s} * {RHO} ^ j)))
      e_0 e_1 (cstep _ (by linarith)) _ ih

theorem g_0 : {TH} * (1 : ℝ) ≤ W 1 {V1} (sigma 0) := by
  show {TH} * (1 : ℝ) ≤ {' + ('.join(('(1 : ℝ)' if y==0 else V1) for y in sig[0])} + (0 : ℝ){')'*(len(sig[0])-1)}
  norm_num

theorem g_1 (y : ℕ) : {TH} * {V1} ≤ W 1 {V1} (sigma (y + 1)) := by
  show {TH} * {V1} ≤ {' + ('.join(('(1 : ℝ)' if y==0 else V1) for y in sig[1])} + (0 : ℝ){')'*(len(sig[1])-1)}
  norm_num

theorem growth (j : ℕ) : {TH} ^ j * {fr(ws)} ≤ W 1 {V1} (it j) := by
  induction j with
  | zero =>
    show {TH} ^ 0 * {fr(ws)} ≤ {fr(ws)} + (0 : ℝ)
    norm_num
  | succ j ih =>
    rw [it_succ]
    have h := W_flatMap_ge sigma 1 {V1} {TH} g_0 g_1 (it j)
    have h2 : {TH} ^ (j + 1) * {fr(ws)} = {TH} * ({TH} ^ j * {fr(ws)}) := by ring
    rw [h2]
    have h3 : {TH} * ({TH} ^ j * {fr(ws)}) ≤ {TH} * W 1 {V1} (it j) :=
      mul_le_mul_of_nonneg_left ih (by norm_num)
    linarith

theorem r_pos : (0 : ℝ) < {Rtheir} := by
  have hlo := s_lo
  have hhi := s_hi
  linarith

theorem H1 (k L : ℕ) (hL : L < (iter k).length) :
    |{Rtheir} * (((iter k).take L).count {ell} : ℝ) - L| ≤ {A0s} * ({RHO} ^ {m}) ^ k := by
  have hb := bound_it ({m} * k)
  rw [← iter_eq k] at hb
  have hb' : |W {P} {Qw} ((iter k).take L)| ≤ {A0s} * {RHO} ^ ({m} * k) := hb L hL
  {'have hW := W_count0 ' + P + ' ' + Qw + ' ((iter k).take L)' if ell==0 else 'have hW := W_count1 ' + P + ' ' + Qw + ' ((iter k).take L) (fun y hy => by have := it_bin (' + str(m) + ' * k); rw [← iter_eq k] at this; exact this y (List.mem_of_mem_take hy))'}
  rw [List.length_take, min_eq_left hL.le] at hW
  rw [hW, pow_mul] at hb'
  rw [abs_le] at hb' ⊢
  constructor <;> linarith [hb'.1, hb'.2]

theorem H2b (k : ℕ) : {fr(cc)} * ({TH} ^ {m}) ^ k ≤ ((iter k).length : ℝ) := by
  have h1 := growth ({m} * k)
  rw [← iter_eq k] at h1
  have h2 := W_le_len 1 {V1} {fr(Mx)} (by norm_num) (by norm_num) (iter k)
  rw [pow_mul] at h1
  have h3 : (0 : ℝ) ≤ ({TH} ^ {m}) ^ k := by positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ({TH} ^ {m}) ^ k := ⟨_, rfl⟩
  rw [← hX] at h1 h3 ⊢
  linarith

end OMA.S_{ns}

theorem OMA.solution : type_of% @OMA.S_{ns}.main := by
  have hsub := fun (ε : ℝ) (hε : 0 < ε) =>
    OMA.S_{ns}.sublin OMA.S_{ns}.iter OMA.S_{ns}.iter_chain {ell}
      {Rtheir} (fun k => {A0s} * ({RHO} ^ {m}) ^ k) ({A0s} * {RHO} ^ {m}) ({RHO} ^ {m})
      {fr(cc)} ({TH} ^ {m}) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      OMA.S_{ns}.H1 (fun k => le_of_eq (by ring)) OMA.S_{ns}.H2b ε hε
  exact OMA.S_{ns}.lim_generic OMA.S_{ns}.iter OMA.S_{ns}.iter_chain {ell} _
    OMA.S_{ns}.r_pos hsub
""")
    return "".join(out), dict(mu=float(mu),rho=rho,th=th,v1=v1,A0=A0)

if __name__=='__main__':
    from specs import m as mk
    txt,info=build('test_lim',mk('1','0100'),0,2,0,13,Q(F(7,6),F(1,6),13),'((7 + Real.sqrt 13) / 6)')
    print(info)
    open('/tmp/claude-0/work/lim/T2.lean','w').write(txt.replace('OMA.S_test_lim','OMA.S_oeis_a284469').replace('import OMAStatements.S_oeis_a284469','import OMAStatements.S_test_lim'))
