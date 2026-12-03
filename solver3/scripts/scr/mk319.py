s=open('gen319.out').read()
ld=s.split('LD:\n')[1].split('\nHI=')[0]
hi=s.split('HI=')[1].split('\n')[0]; lo=s.split('LO=')[1].split('\n')[0]
stmt=s.split('STMT:\n')[1].split('\nSUBS:')[0]
subs=s.split('SUBS:\n')[1].split('\nARGS:')[0]
args=s.split('ARGS:\n')[1].strip()
dot=lambda x,y: " + ".join(f"{x}{i} * {y}{i}" for i in range(4))
cl=[]
rows='abcd'
for k,r in enumerate(rows):
    cl.append(f"    ∀ {r}0 {r}1 {r}2 {r}3 : ZMod 2, {dot(r,r)} = 1 →")
    for q in rows[:k]:
        cl.append(f"    {dot(q,r)} = 0 →")
clst="\n".join(cl)
mat="; ".join(", ".join(f"{r}{i}" for i in range(4)) for r in rows)
hs=[];hargs=[]
for k in range(4):
    hargs += [f"(A {k} {j})" for j in range(4)]
    hargs.append(f"h{k}{k}")
    hs.append(f"  have h{k}{k} : "+" + ".join(f"A {k} {j} * A {k} {j}" for j in range(4))+f" = 1 := by\n    simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun h {k}) {k}")
    for q in range(k):
        hargs.append(f"h{q}{k}")
        hs.append(f"  have h{q}{k} : "+" + ".join(f"A {q} {j} * A {k} {j}" for j in range(4))+f" = 0 := by\n    simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun h {q}) {k}")
# reorder hs so that diag for k precedes offdiag (already). but args order must match statement: row k vars, hkk, then hqk for q<k
out=f'''import OMAStatements.S_mo_319337
import Mathlib

namespace OMA.S_mo_319337.Proof

open Matrix

abbrev M : Type := Matrix (Fin 4) (Fin 4) (ZMod 2)

/-- The matrix whose entry `(i, j)` is bit `4 * i + j` of `n`. -/
def dec (n : ℕ) : M := Matrix.of fun i j => if n.testBit (4 * i.val + j.val) then 1 else 0

/-- Codes of all `d` with `1 + d` orthogonal. -/
def Ld : List ℕ := [
  {ld}]

/-- The upper left 3 by 3 block of a code. -/
def cmp (x : ℕ) : ℕ := (x &&& 7) ||| (((x >>> 4) &&& 7) <<< 3) ||| (((x >>> 8) &&& 7) <<< 6)

def maskHi : ℕ := {hi}

def maskLo : ℕ := {lo}

def test (x : ℕ) : Bool := (maskHi <<< 256 ||| maskLo).testBit (cmp x)

lemma dec_xor (a b : ℕ) : dec (a ^^^ b) = dec a + dec b := by
  ext i j
  simp only [dec, Matrix.of_apply, Matrix.add_apply, Nat.testBit_xor]
  generalize a.testBit (4 * i.val + j.val) = p
  generalize b.testBit (4 * i.val + j.val) = q
  cases p <;> cases q <;> decide

lemma dec_zero : dec 0 = 0 := by
  ext i j
  simp [dec]

lemma dec_inj {{a b : ℕ}} (ha : a < 65536) (hb : b < 65536) (h : dec a = dec b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 16
  · have h1 := congrFun (congrFun h ⟨k / 4, by omega⟩) ⟨k % 4, by omega⟩
    simp only [dec, Matrix.of_apply] at h1
    have hk' : 4 * (k / 4) + k % 4 = k := by omega
    rw [hk'] at h1
    cases ha' : a.testBit k <;> cases hb' : b.testBit k <;> simp_all
  · have h16 : (65536 : ℕ) ≤ 2 ^ k :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 16 ≤ k))
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

lemma xlt {{a b : ℕ}} (ha : a < 65536) (hb : b < 65536) : a ^^^ b < 65536 :=
  Nat.xor_lt_two_pow (n := 16) ha hb

lemma Ld_lt : ∀ m ∈ Ld, m < 65536 := by decide +kernel

lemma Ld_test : ∀ m ∈ Ld, test m = true := by decide +kernel

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 0 in
lemma cls0 :
{clst}
    ∃ m ∈ Ld, (!![{mat}] : M) = 1 + dec m := by
  decide +kernel

lemma cls (A : M) (h : A * Aᵀ = 1) : ∃ m ∈ Ld, A = 1 + dec m := by
  have e : A = !![A 0 0, A 0 1, A 0 2, A 0 3; A 1 0, A 1 1, A 1 2, A 1 3;
      A 2 0, A 2 1, A 2 2, A 2 3; A 3 0, A 3 1, A 3 2, A 3 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
{chr(10).join(hs)}
  rw [e]
  exact cls0 {" ".join(hargs)}

lemma sub' (D : M) (hD : (1 + D) * (1 + D)ᵀ = 1) (hD0 : D ≠ 0) (x : ℕ) (hx : x < 65536)
    (h : dec x = D) : test x = true ∧ x ≠ 0 := by
  obtain ⟨m, hm, e⟩ := cls _ hD
  have h1 : dec m = dec x := by rw [h]; exact (add_left_cancel e).symm
  have h2 : m = x := dec_inj (Ld_lt m hm) hx h1
  subst h2
  refine ⟨Ld_test m hm, fun h0 => hD0 ?_⟩
  rw [← h, h0, dec_zero]

lemma single (D : M) (hD : (1 + D) * (1 + D)ᵀ = 1) : ∃ m ∈ Ld, dec m = D := by
  obtain ⟨m, hm, e⟩ := cls _ hD
  exact ⟨m, hm, (add_left_cancel e).symm⟩

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 0 in
lemma quad :
{stmt} := by
  decide +kernel

lemma no4 (d : Fin 4 → M)
    (ho : ∀ c : Fin 4 → ZMod 2, (1 + ∑ i, c i • d i) * (1 + ∑ i, c i • d i)ᵀ = 1)
    (hn : ∀ c : Fin 4 → ZMod 2, c ≠ 0 → ∑ i, c i • d i ≠ 0) : False := by
  obtain ⟨m0, hm0, e0⟩ := single (d 0) (by simpa [Fin.sum_univ_four] using ho ![1,0,0,0])
  obtain ⟨m1, hm1, e1⟩ := single (d 1) (by simpa [Fin.sum_univ_four] using ho ![0,1,0,0])
  obtain ⟨m2, hm2, e2⟩ := single (d 2) (by simpa [Fin.sum_univ_four] using ho ![0,0,1,0])
  obtain ⟨m3, hm3, e3⟩ := single (d 3) (by simpa [Fin.sum_univ_four] using ho ![0,0,0,1])
  have hl0 := Ld_lt m0 hm0
  have hl1 := Ld_lt m1 hm1
  have hl2 := Ld_lt m2 hm2
  have hl3 := Ld_lt m3 hm3
  have n0 : m0 ≠ 0 := fun h0 => hn ![1,0,0,0] (by decide) (by
    simp [Fin.sum_univ_four, ← e0, h0, dec_zero])
  have n1 : m1 ≠ 0 := fun h0 => hn ![0,1,0,0] (by decide) (by
    simp [Fin.sum_univ_four, ← e1, h0, dec_zero])
  have n2 : m2 ≠ 0 := fun h0 => hn ![0,0,1,0] (by decide) (by
    simp [Fin.sum_univ_four, ← e2, h0, dec_zero])
  have n3 : m3 ≠ 0 := fun h0 => hn ![0,0,0,1] (by decide) (by
    simp [Fin.sum_univ_four, ← e3, h0, dec_zero])
{subs}
  exact quad {args}

theorem upper (W : AffineSubspace (ZMod 2) M) (hne : (W : Set M).Nonempty)
    (horth : ∀ A ∈ W, A * Aᵀ = 1) : Module.finrank (ZMod 2) W.direction ≤ 3 := by
  by_contra hlt
  have h4 : 4 ≤ Module.finrank (ZMod 2) W.direction := by omega
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank h4
  obtain ⟨A0, hA0⟩ := hne
  have hA0o := horth A0 hA0
  have hA0o' : A0ᵀ * A0 = 1 := mul_eq_one_comm.1 hA0o
  rw [Fintype.linearIndependent_iff] at hf
  have hsum : ∀ c : Fin 4 → ZMod 2, ∑ i, c i • (A0ᵀ * (f i : M)) =
      A0ᵀ * ((∑ i, c i • f i : W.direction) : M) := by
    intro c
    simp [Matrix.mul_sum]
  refine no4 (fun i => A0ᵀ * (f i : M)) ?_ ?_
  · intro c
    rw [hsum]
    have hu : ((∑ i, c i • f i : W.direction) : M) + A0 ∈ W :=
      AffineSubspace.vadd_mem_of_mem_direction (∑ i, c i • f i : W.direction).2 hA0
    have h1 := horth _ hu
    have e : 1 + A0ᵀ * ((∑ i, c i • f i : W.direction) : M) =
        A0ᵀ * (((∑ i, c i • f i : W.direction) : M) + A0) := by
      rw [Matrix.mul_add, hA0o', add_comm]
    rw [e, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ A0, h1, Matrix.one_mul, hA0o']
  · intro c hc h0
    rw [hsum] at h0
    have h1 : ((∑ i, c i • f i : W.direction) : M) = 0 := by
      have h2 := congrArg (fun X => A0 * X) h0
      simpa [← Matrix.mul_assoc, hA0o] using h2
    exact hc (funext (hf c (Subtype.ext h1)))

def e0 : M := !![1, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, 1; 0, 0, 1, 1]

def e1 : M := !![1, 0, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0; 0, 1, 0, 1]

def e2 : M := !![1, 1, 1, 1; 1, 1, 1, 1; 1, 1, 1, 1; 1, 1, 1, 1]

lemma e_li : ∀ a b c : ZMod 2, a • e0 + b • e1 + c • e2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  decide +kernel

lemma e_orth : ∀ a b c : ZMod 2,
    (1 + (a • e0 + b • e1 + c • e2)) * (1 + (a • e0 + b • e1 + c • e2))ᵀ = 1 := by
  decide +kernel

end OMA.S_mo_319337.Proof

open OMA.S_mo_319337.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_319337.main := by
  have hli : LinearIndependent (ZMod 2) ![e0, e1, e2] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    obtain ⟨h0, h1, h2⟩ := e_li (g 0) (g 1) (g 2) hg
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  constructor
  · refine ⟨AffineSubspace.mk' 1 (Submodule.span (ZMod 2) (Set.range ![e0, e1, e2])),
      AffineSubspace.mk'_nonempty _ _, ?_, ?_⟩
    · intro A hA
      rw [AffineSubspace.mem_mk'] at hA
      obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hA
      rw [Fin.sum_univ_three] at hg
      have hA' : A = 1 + (g 0 • e0 + g 1 • e1 + g 2 • e2) := by
        rw [show g 0 • e0 + g 1 • e1 + g 2 • e2 = A -ᵥ 1 from hg, vsub_eq_sub]
        abel
      rw [hA']
      exact e_orth _ _ _
    · rw [AffineSubspace.direction_mk', finrank_span_eq_card hli]
      rfl
  · rintro k ⟨W, hne, ho, rfl⟩
    exact upper W hne ho
'''
open('/tmp/claude-0/s3/fp/mo-319337.lean','w').write(out)
