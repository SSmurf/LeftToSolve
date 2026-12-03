# Transfer-matrix proof generator for counting statements with adjacent-row constraints.
import itertools
def lit(x,ty='ℤ'): return f"({x} : {ty})" if x>=0 else f"(-{-x} : {ty})"
class TM:
    def __init__(s, sid, K, Mv, R, Rlean, q, variant, V=None, Vlean=None, unfold='BlockOK', unfoldV='LineOK', steps_extra=0):
        s.sid=sid; s.K=K; s.Mv=Mv; s.S=Mv**K; s.q=q; s.r=len(q)-1; s.variant=variant
        s.alpha=f"(Fin {K} → Fin {Mv})"; s.CT=f"Fin ({Mv} ^ {K})"
        s.V=V or (lambda d: True); s.hasV=V is not None; s.Vlean=Vlean; s.R=R; s.Rlean=Rlean
        s.unfold=unfold; s.unfoldV=unfoldV
        s.shift=1 if variant=='good' else 0
        S=s.S
        def M(d,c): return s.V(d) and R(d,c)
        T=[[1 if s.V(d) else 0 for d in range(S)]]
        s.nt=s.r+steps_extra
        for k in range(s.nt):
            T.append([sum(T[k][c] for c in range(S) if M(d,c)) for d in range(S)])
        s.T=T
        for d in range(S):
            assert sum(q[k]*T[s.r-k][d] for k in range(s.r+1))==0, ('base fails',d)
        s.A=[sum(t) for t in T]      # A[k] = a(k+shift)
    def L(s,k): return '(['+', '.join(str(x) for x in s.T[k])+'] : List ℤ)'
    def cond(s):
        if s.hasV: return f"{s.Vlean} ∧ {s.Rlean}"
        return s.Rlean
    def condabs(s):
        if s.hasV: return "LineOK b ∧ BlockOK b a'"
        return "BlockOK b a'"
    def recexpr(s,fn,ty='ℤ'): return ' + '.join(f"{lit(s.q[k],ty)} * {fn(s.r-k)}" for k in range(s.r+1))
    def header(s, opens):
        ns='S_'+s.sid.replace('-','_')
        return [f"import OMAStatements.{ns}\nimport Mathlib\n", f"open {opens} OMA.{ns} in\nset_option maxHeartbeats 4000000 in\nset_option maxRecDepth 100000 in", f"theorem OMA.solution : type_of% @OMA.{ns}.main := by"]
    def core(s):
        o=[]; w=o.append; CT=s.CT; al=s.alpha; r=s.r
        sym=f"(finFunctionFinEquiv.symm d : {al[1:-1]})"
        if s.hasV:
            w(f"  have hV : ∀ d : {CT}, LineOK {sym} ↔ {s.Vlean} := by\n    unfold {s.unfoldV}\n    decide +kernel")
        w(f"  have hR : ∀ d c' : {CT}, BlockOK {sym} (finFunctionFinEquiv.symm c') ↔ {s.Rlean} := by\n    unfold {s.unfold}\n    decide +kernel")
        if s.hasV:
            w(f"  have h0 : ∀ d : {CT}, (if {s.Vlean} then (1 : ℤ) else 0) = {s.L(0)}.getD d.val 0 := by\n    decide +kernel")
        else:
            w(f"  have h0 : ∀ d : {CT}, (1 : ℤ) = {s.L(0)}.getD d.val 0 := by\n    decide +kernel")
        for k in range(s.nt):
            w(f"  have hs{k} : ∀ d : {CT}, (∑ c' : {CT}, (if {s.cond()} then (1 : ℤ) else 0) * {s.L(k)}.getD c'.val 0) = {s.L(k+1)}.getD d.val 0 := by\n    decide +kernel")
        w(f"  have hbase : ∀ d : {CT}, "+' + '.join(f"{lit(s.q[k])} * {s.L(r-k)}.getD d.val 0" for k in range(r+1))+" = 0 := by\n    decide +kernel")
        for k in range(s.nt+1):
            w(f"  have hsum{k} : (∑ d : {CT}, {s.L(k)}.getD d.val 0) = {s.A[k]} := by\n    decide +kernel")
        pa=open('/home/user/work/tm/partA1.lean' if s.variant=='good' else '/home/user/work/tm/partA2.lean').read().rstrip('\n')
        w(pa.replace('ALPHA',al).replace('Fin 6 → Fin 2',al[1:-1]))
        if s.hasV:
            w(f"  have hT0 : ∀ d : {CT}, c 0 (finFunctionFinEquiv.symm d) = {s.L(0)}.getD d.val 0 := by\n    intro d\n    rw [L2]\n    simp only [hV]\n    exact h0 d")
        else:
            w(f"  have hT0 : ∀ d : {CT}, c 0 (finFunctionFinEquiv.symm d) = {s.L(0)}.getD d.val 0 := by\n    intro d\n    rw [L2]\n    exact h0 d")
        hvr="hV, hR" if s.hasV else "hR"
        for k in range(s.nt):
            w(f"  have hT{k+1} : ∀ d : {CT}, c {k+1} (finFunctionFinEquiv.symm d) = {s.L(k+1)}.getD d.val 0 := by\n    intro d\n    rw [show c {k+1} = c ({k} + 1) from rfl, L3, ← Equiv.sum_comp finFunctionFinEquiv.symm]\n    simp only [{hvr}, hT{k}]\n    exact hs{k} d")
        w(f"  have hrec : ∀ (n : ℕ) (b : {al[1:-1]}), "+s.recexpr(lambda j: f"c (n + {j}) b")+" = 0 := by")
        w("    intro n\n    induction n with")
        w("    | zero =>\n      intro b\n      rw [← finFunctionFinEquiv.symm_apply_apply b]")
        w("      simp only [Nat.zero_add, "+', '.join(f"hT{k}" for k in range(r+1))+"]")
        w("      exact hbase (finFunctionFinEquiv b)")
        w("    | succ n ih =>\n      intro b")
        w("      show "+s.recexpr(lambda j: f"c (n + {j} + 1) b")+" = 0")
        w("      rw ["+', '.join(f"L3 (n + {j}) b" for j in range(r,-1,-1))+"]")
        w("      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]")
        w("      refine Finset.sum_eq_zero (fun a' _ => ?_)")
        w("      have := ih a'")
        w(f"      generalize (if {s.condabs()} then (1 : ℤ) else 0) = m")
        w("      linear_combination m * this")
        sh=" + 1" if s.shift else ""
        w("  have hA : ∀ n : ℕ, "+s.recexpr(lambda j: f"(a (n + {j}{sh}) : ℤ)")+" = 0 := by")
        w("    intro n")
        w("    rw ["+', '.join(f"L1 (n + {j})" for j in range(r,-1,-1))+"]")
        w("    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]")
        w("    exact Finset.sum_eq_zero (fun b _ => hrec n b)")
        for k in range(s.nt+1):
            if s.shift:
                w(f"  have ha{k+1} : (a {k+1} : ℤ) = {s.A[k]} := by\n    rw [show a {k+1} = a ({k} + 1) from rfl, L1, ← Equiv.sum_comp finFunctionFinEquiv.symm]\n    simp only [hT{k}]\n    exact hsum{k}")
            else:
                w(f"  have ha{k} : (a {k} : ℤ) = {s.A[k]} := by\n    rw [L1, ← Equiv.sum_comp finFunctionFinEquiv.symm]\n    simp only [hT{k}]\n    exact hsum{k}")
        w("  clear "+' '.join([f"hs{k}" for k in range(s.nt)]+[f"hsum{k}" for k in range(s.nt+1)]+[f"hT{k}" for k in range(s.nt+1)]+["hbase","h0","hR","hrec","L1","L2","L3","Lcons","hc"]+(["hV"] if s.hasV else [])))
        return o
    def aval(s,n): return s.A[n-s.shift]     # a(n)
    def gf(s, p, name='key', fdef=True):
        """emit: f, hf, values, hfr, and key : sum C q_i * (X^i * mk f) = sum C p_j * X^j.  p: dict/list of numerator coeffs by degree."""
        o=[]; w=o.append; r=s.r
        pl=list(p); n0=max(r+1, len(pl))
        w("  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℚ, f = fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) := ⟨_, rfl⟩")
        w("  have hf0 : f 0 = 0 := by rw [hf]; simp")
        for k in range(1,n0):
            w(f"  have hf{k} : f {k} = {s.aval(k)} := by\n    rw [hf]\n    simp only [show ¬ (({k} : ℕ) = 0) by norm_num, if_false]\n    exact_mod_cast ha{k}")
        w("  have hfr : ∀ m : ℕ, "+' + '.join(f"{lit(s.q[i],'ℚ')} * f (m + {n0-i})" for i in range(r+1))+" = 0 := by")
        w("    intro m\n    rw [hf]")
        w("    simp only [show ∀ k : ℕ, ¬ (m + (k + 1) = 0) from fun k => by omega, if_false]")
        w(f"    have := hA (m + {n0-r-s.shift})")
        w("    simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at this")
        w("    exact_mod_cast this")
        lhs=' + '.join(f"C {lit(s.q[i],'ℚ')} * (X ^ {i} * PowerSeries.mk f)" for i in range(r+1))
        rhs=' + '.join(f"C {lit(pl[j],'ℚ')} * X ^ {j}" for j in range(len(pl)) if pl[j]!=0)
        w(f"  have {name} : {lhs} = {rhs} := by")
        w("    ext n")
        w("    simp only [map_add, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_mk]")
        w(f"    rcases Nat.lt_or_ge n {n0} with h | h")
        w("    · interval_cases n <;> norm_num ["+', '.join(f"hf{k}" for k in range(n0))+"]")
        w(f"    · obtain ⟨m, rfl⟩ : ∃ m, n = m + {n0} := ⟨n - {n0}, by omega⟩")
        facts=[]
        for i in range(r+1):
            w(f"      have c{i} : {i} ≤ m + {n0} := by omega")
            w(f"      have e{i} : m + {n0} - {i} = m + {n0-i} := by omega")
            facts+=[f"if_pos c{i}", f"e{i}"]
        for j in range(len(pl)):
            if pl[j]!=0:
                w(f"      have d{j} : ¬ (m + {n0} = {j}) := by omega"); facts.append(f"if_neg d{j}")
        w("      simp only ["+', '.join(facts)+"]")
        w("      linear_combination hfr m")
        w(f"  simp only [map_neg, map_ofNat, map_one] at {name}")
        return o
