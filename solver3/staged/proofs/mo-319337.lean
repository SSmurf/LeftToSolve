import OMAStatements.S_mo_319337
import Mathlib

namespace OMA.S_mo_319337.Proof

open Matrix

abbrev M : Type := Matrix (Fin 4) (Fin 4) (ZMod 2)

/-- The matrix whose entry `(i, j)` is bit `4 * i + j` of `n`. -/
def dec (n : ℕ) : M := Matrix.of fun i j => if n.testBit (4 * i.val + j.val) then 1 else 0

/-- Codes of all `d` with `1 + d` orthogonal. -/
def Ld : List ℕ := [
    0, 51, 1285, 1379, 1589, 1632, 13260, 13311, 14687, 14790, 14940, 15094,
  21407, 21450, 23130, 23190, 24415, 24518, 25500, 25594, 26970, 27030, 28508, 28662,
  36873, 37027, 38505, 38565, 39941, 40035, 41017, 41120, 42345, 42405, 44085, 44128,
  50441, 50595, 50745, 50848, 52224, 52275, 63903, 63946, 64156, 64250, 65484, 65535]

/-- The upper left 3 by 3 block of a code. -/
def cmp (x : ℕ) : ℕ := (x &&& 7) ||| (((x >>> 4) &&& 7) <<< 3) ||| (((x >>> 8) &&& 7) <<< 6)

def maskHi : ℕ := 86845062936256817780915100277830059708148651517317791327959248867686921273377

def maskLo : ℕ := 59705296552190328009037320964395159450875946435269762749630915732614253445123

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

lemma dec_inj {a b : ℕ} (ha : a < 65536) (hb : b < 65536) (h : dec a = dec b) : a = b := by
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

lemma xlt {a b : ℕ} (ha : a < 65536) (hb : b < 65536) : a ^^^ b < 65536 :=
  Nat.xor_lt_two_pow (n := 16) ha hb

lemma Ld_lt : ∀ m ∈ Ld, m < 65536 := by decide +kernel

lemma Ld_test : ∀ m ∈ Ld, test m = true := by decide +kernel

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 0 in
lemma cls0 :
    ∀ a0 a1 a2 a3 : ZMod 2, a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 = 1 →
    ∀ b0 b1 b2 b3 : ZMod 2, b0 * b0 + b1 * b1 + b2 * b2 + b3 * b3 = 1 →
    a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 = 0 →
    ∀ c0 c1 c2 c3 : ZMod 2, c0 * c0 + c1 * c1 + c2 * c2 + c3 * c3 = 1 →
    a0 * c0 + a1 * c1 + a2 * c2 + a3 * c3 = 0 →
    b0 * c0 + b1 * c1 + b2 * c2 + b3 * c3 = 0 →
    ∀ d0 d1 d2 d3 : ZMod 2, d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3 = 1 →
    a0 * d0 + a1 * d1 + a2 * d2 + a3 * d3 = 0 →
    b0 * d0 + b1 * d1 + b2 * d2 + b3 * d3 = 0 →
    c0 * d0 + c1 * d1 + c2 * d2 + c3 * d3 = 0 →
    ∃ m ∈ Ld, (!![a0, a1, a2, a3; b0, b1, b2, b3; c0, c1, c2, c3; d0, d1, d2, d3] : M) = 1 + dec m := by
  decide +kernel

lemma cls (A : M) (h : A * Aᵀ = 1) : ∃ m ∈ Ld, A = 1 + dec m := by
  have e : A = !![A 0 0, A 0 1, A 0 2, A 0 3; A 1 0, A 1 1, A 1 2, A 1 3;
      A 2 0, A 2 1, A 2 2, A 2 3; A 3 0, A 3 1, A 3 2, A 3 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h00 : A 0 0 * A 0 0 + A 0 1 * A 0 1 + A 0 2 * A 0 2 + A 0 3 * A 0 3 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun h 0) 0
  have h11 : A 1 0 * A 1 0 + A 1 1 * A 1 1 + A 1 2 * A 1 2 + A 1 3 * A 1 3 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun h 1) 1
  have h01 : A 0 0 * A 1 0 + A 0 1 * A 1 1 + A 0 2 * A 1 2 + A 0 3 * A 1 3 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun h 0) 1
  have h22 : A 2 0 * A 2 0 + A 2 1 * A 2 1 + A 2 2 * A 2 2 + A 2 3 * A 2 3 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun h 2) 2
  have h02 : A 0 0 * A 2 0 + A 0 1 * A 2 1 + A 0 2 * A 2 2 + A 0 3 * A 2 3 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun h 0) 2
  have h12 : A 1 0 * A 2 0 + A 1 1 * A 2 1 + A 1 2 * A 2 2 + A 1 3 * A 2 3 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun h 1) 2
  have h33 : A 3 0 * A 3 0 + A 3 1 * A 3 1 + A 3 2 * A 3 2 + A 3 3 * A 3 3 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun h 3) 3
  have h03 : A 0 0 * A 3 0 + A 0 1 * A 3 1 + A 0 2 * A 3 2 + A 0 3 * A 3 3 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun h 0) 3
  have h13 : A 1 0 * A 3 0 + A 1 1 * A 3 1 + A 1 2 * A 3 2 + A 1 3 * A 3 3 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun h 1) 3
  have h23 : A 2 0 * A 3 0 + A 2 1 * A 3 1 + A 2 2 * A 3 2 + A 2 3 * A 3 3 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun h 2) 3
  rw [e]
  exact cls0 (A 0 0) (A 0 1) (A 0 2) (A 0 3) h00 (A 1 0) (A 1 1) (A 1 2) (A 1 3) h11 h01 (A 2 0) (A 2 1) (A 2 2) (A 2 3) h22 h02 h12 (A 3 0) (A 3 1) (A 3 2) (A 3 3) h33 h03 h13 h23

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
    ∀ m0 ∈ Ld, m0 ≠ 0 →
    ∀ m1 ∈ Ld, m1 ≠ 0 →
    m0 ^^^ m1 ≠ 0 → test (m0 ^^^ m1) = true →
    ∀ m2 ∈ Ld, m2 ≠ 0 →
    m0 ^^^ m2 ≠ 0 → test (m0 ^^^ m2) = true →
    m1 ^^^ m2 ≠ 0 → test (m1 ^^^ m2) = true →
    m0 ^^^ m1 ^^^ m2 ≠ 0 → test (m0 ^^^ m1 ^^^ m2) = true →
    ∀ m3 ∈ Ld, m3 ≠ 0 →
    m0 ^^^ m3 ≠ 0 → test (m0 ^^^ m3) = true →
    m1 ^^^ m3 ≠ 0 → test (m1 ^^^ m3) = true →
    m2 ^^^ m3 ≠ 0 → test (m2 ^^^ m3) = true →
    m0 ^^^ m1 ^^^ m3 ≠ 0 → test (m0 ^^^ m1 ^^^ m3) = true →
    m0 ^^^ m2 ^^^ m3 ≠ 0 → test (m0 ^^^ m2 ^^^ m3) = true →
    m1 ^^^ m2 ^^^ m3 ≠ 0 → test (m1 ^^^ m2 ^^^ m3) = true →
    m0 ^^^ m1 ^^^ m2 ^^^ m3 ≠ 0 → test (m0 ^^^ m1 ^^^ m2 ^^^ m3) = true →
    False := by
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
  have t01 := sub' (d 0 + d 1) (by simpa [Fin.sum_univ_four] using ho ![1,1,0,0])
    (by simpa [Fin.sum_univ_four] using hn ![1,1,0,0] (by decide)) (m0 ^^^ m1) (xlt hl0 hl1) (by rw [dec_xor, e0, e1])
  have t02 := sub' (d 0 + d 2) (by simpa [Fin.sum_univ_four] using ho ![1,0,1,0])
    (by simpa [Fin.sum_univ_four] using hn ![1,0,1,0] (by decide)) (m0 ^^^ m2) (xlt hl0 hl2) (by rw [dec_xor, e0, e2])
  have t03 := sub' (d 0 + d 3) (by simpa [Fin.sum_univ_four] using ho ![1,0,0,1])
    (by simpa [Fin.sum_univ_four] using hn ![1,0,0,1] (by decide)) (m0 ^^^ m3) (xlt hl0 hl3) (by rw [dec_xor, e0, e3])
  have t12 := sub' (d 1 + d 2) (by simpa [Fin.sum_univ_four] using ho ![0,1,1,0])
    (by simpa [Fin.sum_univ_four] using hn ![0,1,1,0] (by decide)) (m1 ^^^ m2) (xlt hl1 hl2) (by rw [dec_xor, e1, e2])
  have t13 := sub' (d 1 + d 3) (by simpa [Fin.sum_univ_four] using ho ![0,1,0,1])
    (by simpa [Fin.sum_univ_four] using hn ![0,1,0,1] (by decide)) (m1 ^^^ m3) (xlt hl1 hl3) (by rw [dec_xor, e1, e3])
  have t23 := sub' (d 2 + d 3) (by simpa [Fin.sum_univ_four] using ho ![0,0,1,1])
    (by simpa [Fin.sum_univ_four] using hn ![0,0,1,1] (by decide)) (m2 ^^^ m3) (xlt hl2 hl3) (by rw [dec_xor, e2, e3])
  have t012 := sub' (d 0 + d 1 + d 2) (by simpa [Fin.sum_univ_four] using ho ![1,1,1,0])
    (by simpa [Fin.sum_univ_four] using hn ![1,1,1,0] (by decide)) (m0 ^^^ m1 ^^^ m2) (xlt (xlt hl0 hl1) hl2) (by rw [dec_xor, dec_xor, e0, e1, e2])
  have t013 := sub' (d 0 + d 1 + d 3) (by simpa [Fin.sum_univ_four] using ho ![1,1,0,1])
    (by simpa [Fin.sum_univ_four] using hn ![1,1,0,1] (by decide)) (m0 ^^^ m1 ^^^ m3) (xlt (xlt hl0 hl1) hl3) (by rw [dec_xor, dec_xor, e0, e1, e3])
  have t023 := sub' (d 0 + d 2 + d 3) (by simpa [Fin.sum_univ_four] using ho ![1,0,1,1])
    (by simpa [Fin.sum_univ_four] using hn ![1,0,1,1] (by decide)) (m0 ^^^ m2 ^^^ m3) (xlt (xlt hl0 hl2) hl3) (by rw [dec_xor, dec_xor, e0, e2, e3])
  have t123 := sub' (d 1 + d 2 + d 3) (by simpa [Fin.sum_univ_four] using ho ![0,1,1,1])
    (by simpa [Fin.sum_univ_four] using hn ![0,1,1,1] (by decide)) (m1 ^^^ m2 ^^^ m3) (xlt (xlt hl1 hl2) hl3) (by rw [dec_xor, dec_xor, e1, e2, e3])
  have t0123 := sub' (d 0 + d 1 + d 2 + d 3) (by simpa [Fin.sum_univ_four] using ho ![1,1,1,1])
    (by simpa [Fin.sum_univ_four] using hn ![1,1,1,1] (by decide)) (m0 ^^^ m1 ^^^ m2 ^^^ m3) (xlt (xlt (xlt hl0 hl1) hl2) hl3) (by rw [dec_xor, dec_xor, dec_xor, e0, e1, e2, e3])
  exact quad m0 hm0 n0 m1 hm1 n1 (t01).2 (t01).1 m2 hm2 n2 (t02).2 (t02).1 (t12).2 (t12).1 (t012).2 (t012).1 m3 hm3 n3 (t03).2 (t03).1 (t13).2 (t13).1 (t23).2 (t23).1 (t013).2 (t013).1 (t023).2 (t023).1 (t123).2 (t123).1 (t0123).2 (t0123).1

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
