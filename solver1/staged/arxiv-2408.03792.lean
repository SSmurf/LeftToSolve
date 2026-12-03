import OMAStatements.S_arxiv_2408_03792

namespace P240803792

open MvPolynomial

theorem row (N b : ℕ) : N.choose b * N.choose (b + 2) ≤ N.choose (b + 1) ^ 2 := by
  rcases Nat.lt_or_ge N (b + 2) with h | h
  · rw [Nat.choose_eq_zero_of_lt h]
    simp
  · obtain ⟨s, hs⟩ : ∃ s, N - b = s + 1 := ⟨N - b - 1, by omega⟩
    have hs2 : N - (b + 1) = s := by omega
    have e1 := Nat.choose_succ_right_eq N b
    have e2 := Nat.choose_succ_right_eq N (b + 1)
    rw [hs] at e1
    rw [hs2] at e2
    have hpos : 0 < (s + 1) * (b + 2) := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc N.choose b * N.choose (b + 2) * ((s + 1) * (b + 2))
        = (N.choose b * (s + 1)) * (N.choose (b + 1 + 1) * (b + 1 + 1)) := by ring
      _ = (N.choose (b + 1) * (b + 1)) * (N.choose (b + 1) * s) := by rw [← e1, e2]
      _ = N.choose (b + 1) ^ 2 * ((b + 1) * s) := by ring
      _ ≤ N.choose (b + 1) ^ 2 * ((s + 1) * (b + 2)) :=
          Nat.mul_le_mul_left _ (by nlinarith)

theorem col (p k : ℕ) : p.choose k * (p + 2).choose k ≤ (p + 1).choose k ^ 2 := by
  rcases Nat.lt_or_ge p k with h | h
  · rw [Nat.choose_eq_zero_of_lt h]
    simp
  · obtain ⟨q, hq⟩ : ∃ q, p + 1 - k = q := ⟨_, rfl⟩
    have hq2 : p + 1 + 1 - k = q + 1 := by omega
    have e1 := Nat.choose_mul_succ_eq p k
    have e2 := Nat.choose_mul_succ_eq (p + 1) k
    rw [hq] at e1
    rw [hq2] at e2
    have hqle : q ≤ p + 1 := by omega
    have hpos : 0 < (p + 1) * (q + 1) := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc p.choose k * (p + 2).choose k * ((p + 1) * (q + 1))
        = (p.choose k * (p + 1)) * ((p + 1 + 1).choose k * (q + 1)) := by ring
      _ = ((p + 1).choose k * q) * ((p + 1).choose k * (p + 1 + 1)) := by rw [e1, e2]
      _ = (p + 1).choose k ^ 2 * (q * (p + 2)) := by ring
      _ ≤ (p + 1).choose k ^ 2 * ((p + 1) * (q + 1)) :=
          Nat.mul_le_mul_left _ (by nlinarith)

theorem expand (m₁ m₂ : ℕ) :
    ((X 1 + 1) ^ m₁ * (X 0 + X 1 + 1) ^ m₂ : MvPolynomial (Fin 2) ℝ) =
      ∑ a ∈ Finset.range (m₂ + 1), ∑ b ∈ Finset.range (m₁ + m₂ - a + 1),
        monomial (Finsupp.single 0 a + Finsupp.single 1 b)
          ((m₂.choose a * (m₁ + m₂ - a).choose b : ℕ) : ℝ) := by
  rw [add_assoc (X 0 : MvPolynomial (Fin 2) ℝ) (X 1) 1, add_pow (X 0) (X 1 + 1) m₂,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a ≤ m₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [show (X 1 + 1 : MvPolynomial (Fin 2) ℝ) ^ m₁ * (X 0 ^ a * (X 1 + 1) ^ (m₂ - a) *
      ((m₂.choose a : ℕ) : MvPolynomial (Fin 2) ℝ)) =
      X 0 ^ a * (X 1 + 1) ^ (m₁ + m₂ - a) * ((m₂.choose a : ℕ) : MvPolynomial (Fin 2) ℝ) by
    rw [show m₁ + m₂ - a = m₁ + (m₂ - a) by omega, pow_add]; ring]
  rw [add_pow (X 1) 1 (m₁ + m₂ - a), Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [one_pow, mul_one, X_pow_eq_monomial, X_pow_eq_monomial,
    ← map_natCast (C : ℝ →+* MvPolynomial (Fin 2) ℝ) ((m₁ + m₂ - a).choose b),
    ← map_natCast (C : ℝ →+* MvPolynomial (Fin 2) ℝ) (m₂.choose a),
    C_apply, C_apply, monomial_mul, monomial_mul, monomial_mul]
  congr 1
  · simp
  · push_cast
    ring

theorem coeffT (m₁ m₂ : ℕ) (d : Fin 2 →₀ ℕ) :
    ((X 1 + 1) ^ m₁ * (X 0 + X 1 + 1) ^ m₂ : MvPolynomial (Fin 2) ℝ).coeff d =
      ((m₂.choose (d 0) * (m₁ + m₂ - d 0).choose (d 1) : ℕ) : ℝ) := by
  have key : ∀ a b : ℕ, Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b = d ↔
      a = d 0 ∧ b = d 1 := by
    intro a b
    constructor
    · rintro rfl
      simp
    · rintro ⟨rfl, rfl⟩
      ext i
      fin_cases i <;> simp
  rw [expand, coeff_sum]
  simp only [coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single (d 0)]
  · rw [Finset.sum_eq_single (d 1)]
    · rw [if_pos ((key _ _).2 ⟨rfl, rfl⟩)]
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb ((key _ _).1 h).2
    · intro hb
      have hb' : m₁ + m₂ - d 0 < d 1 := by
        simp only [Finset.mem_range, not_lt] at hb
        omega
      rw [Nat.choose_eq_zero_of_lt hb']
      simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]
    intro h
    exact ha ((key _ _).1 h).1
  · intro ha
    have ha' : m₂ < d 0 := by
      simp only [Finset.mem_range, not_lt] at ha
      omega
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Nat.choose_eq_zero_of_lt ha']
    simp

theorem ineq0 (m₁ m₂ a b : ℕ) :
    (m₂.choose a * (m₁ + m₂ - a).choose b) * (m₂.choose (a + 2) * (m₁ + m₂ - (a + 2)).choose b) ≤
      (m₂.choose (a + 1) * (m₁ + m₂ - (a + 1)).choose b) ^ 2 := by
  rcases Nat.lt_or_ge m₂ (a + 2) with h | h
  · rw [Nat.choose_eq_zero_of_lt h]
    simp
  · obtain ⟨t, ht⟩ : ∃ t, m₁ + m₂ - (a + 2) = t := ⟨_, rfl⟩
    have ht1 : m₁ + m₂ - (a + 1) = t + 1 := by omega
    have ht0 : m₁ + m₂ - a = t + 2 := by omega
    rw [ht, ht1, ht0]
    calc m₂.choose a * (t + 2).choose b * (m₂.choose (a + 2) * t.choose b)
        = (m₂.choose a * m₂.choose (a + 2)) * (t.choose b * (t + 2).choose b) := by ring
      _ ≤ m₂.choose (a + 1) ^ 2 * (t + 1).choose b ^ 2 := Nat.mul_le_mul (row m₂ a) (col t b)
      _ = (m₂.choose (a + 1) * (t + 1).choose b) ^ 2 := by ring

theorem ineq1 (m₁ m₂ a b : ℕ) :
    (m₂.choose a * (m₁ + m₂ - a).choose b) * (m₂.choose a * (m₁ + m₂ - a).choose (b + 2)) ≤
      (m₂.choose a * (m₁ + m₂ - a).choose (b + 1)) ^ 2 := by
  calc (m₂.choose a * (m₁ + m₂ - a).choose b) * (m₂.choose a * (m₁ + m₂ - a).choose (b + 2))
      = m₂.choose a ^ 2 * ((m₁ + m₂ - a).choose b * (m₁ + m₂ - a).choose (b + 2)) := by ring
    _ ≤ m₂.choose a ^ 2 * (m₁ + m₂ - a).choose (b + 1) ^ 2 :=
        Nat.mul_le_mul_left _ (row _ b)
    _ = (m₂.choose a * (m₁ + m₂ - a).choose (b + 1)) ^ 2 := by ring

end P240803792

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_03792.main := by
  refine ⟨fun n k hk => ?_, fun m₁ m₂ => ?_⟩
  · obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
    simpa using P240803792.col p k
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      have h0 := congrArg (MvPolynomial.coeff 0) h
      rw [P240803792.coeffT, coeff_zero] at h0
      simp at h0
    · intro d
      rw [P240803792.coeffT]
      exact Nat.cast_nonneg _
    · refine Fin.forall_fin_two.mpr ⟨fun d => ?_, fun d => ?_⟩
      · rw [P240803792.coeffT, P240803792.coeffT, P240803792.coeffT]
        have h0 : ((d + Finsupp.single 0 2 : Fin 2 →₀ ℕ) 0) = d 0 + 2 := by simp
        have h1 : ((d + Finsupp.single 0 2 : Fin 2 →₀ ℕ) 1) = d 1 := by simp
        have h2 : ((d + Finsupp.single 0 1 : Fin 2 →₀ ℕ) 0) = d 0 + 1 := by simp
        have h3 : ((d + Finsupp.single 0 1 : Fin 2 →₀ ℕ) 1) = d 1 := by simp
        rw [h0, h1, h2, h3]
        exact_mod_cast P240803792.ineq0 m₁ m₂ (d 0) (d 1)
      · rw [P240803792.coeffT, P240803792.coeffT, P240803792.coeffT]
        have h0 : ((d + Finsupp.single 1 2 : Fin 2 →₀ ℕ) 0) = d 0 := by simp
        have h1 : ((d + Finsupp.single 1 2 : Fin 2 →₀ ℕ) 1) = d 1 + 2 := by simp
        have h2 : ((d + Finsupp.single 1 1 : Fin 2 →₀ ℕ) 0) = d 0 := by simp
        have h3 : ((d + Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1) = d 1 + 1 := by simp
        rw [h0, h1, h2, h3]
        exact_mod_cast P240803792.ineq1 m₁ m₂ (d 0) (d 1)
