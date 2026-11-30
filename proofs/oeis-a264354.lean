import OMAStatements.S_oeis_a264354

open OMA.S_oeis_a264354

lemma key8 : ∀ D a y a' y' : ZMod 8, a ^ 2 - D * y ^ 2 = 2 → a' ^ 2 - D * y' ^ 2 = 2 →
    4 * y = 4 → 4 * y' = 4 → 2 * a * y = 2 * a' * y' →
    4 * (a * a' - D * y * y') = 0 ∧ 2 * (a * y' - a' * y) = 0 := by
  decide +kernel

lemma lab8 : ∀ D a y : ZMod 8, a ^ 2 - D * y ^ 2 = 2 → 4 * y = 4 →
    2 * a * y = 2 * D ∨ 2 * a * y = 2 * D + 4 := by
  decide +kernel

lemma reduce (D : ℤ) (hD : Even D) (x y : ℤ) (h : x ^ 2 - D * y ^ 2 = 8) (hg : Int.gcd x y = 1) :
    ∃ a D₁ : ℤ, x = 2 * a ∧ D = 4 * D₁ ∧ Odd y ∧ a ^ 2 - D₁ * y ^ 2 = 2 := by
  obtain ⟨e, he⟩ := hD
  have hx2 : Even (x ^ 2) := ⟨4 + e * y ^ 2, by rw [he] at h; linear_combination h⟩
  have hx : Even x := (Int.even_pow.1 hx2).1
  obtain ⟨a, ha⟩ := hx
  have hy : Odd y := by
    rcases Int.even_or_odd y with ⟨b, hb⟩ | hy
    · exfalso
      have h2 : (2 : ℤ) ∣ ((Int.gcd x y : ℕ) : ℤ) :=
        Int.dvd_coe_gcd ⟨a, by rw [ha]; ring⟩ ⟨b, by rw [hb]; ring⟩
      rw [hg] at h2
      norm_num at h2
    · exact hy
  have hey : Even (e * y ^ 2) := ⟨a ^ 2 - 2, by rw [he, ha] at h; linarith⟩
  have hee : Even e := by
    rcases Int.even_mul.1 hey with h1 | h1
    · exact h1
    · exact absurd (Int.even_pow.1 h1).1 (Int.not_even_iff_odd.2 hy)
  obtain ⟨D₁, hD₁⟩ := hee
  refine ⟨a, D₁, by rw [ha]; ring, by rw [he, hD₁]; ring, hy, ?_⟩
  rw [he, hD₁, ha] at h
  linarith

lemma castsol (a D₁ y : ℤ) (h : a ^ 2 - D₁ * y ^ 2 = 2) :
    (a : ZMod 8) ^ 2 - (D₁ : ZMod 8) * (y : ZMod 8) ^ 2 = 2 := by
  have := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at this
  exact this

lemma castodd (y : ℤ) (hy : Odd y) : (4 : ZMod 8) * (y : ZMod 8) = 4 := by
  obtain ⟨c, rfl⟩ := hy
  have h8 : (8 : ZMod 8) = 0 := rfl
  push_cast
  linear_combination (c : ZMod 8) * h8

theorem OMA.solution : type_of% @OMA.S_oeis_a264354.main := by
  intro D hD0 hDe hDsq s hs
  have red : ∀ i, ∃ a D₁ : ℤ, (s i).1 = 2 * a ∧ D = 4 * D₁ ∧ Odd (s i).2 ∧
      a ^ 2 - D₁ * (s i).2 ^ 2 = 2 :=
    fun i => reduce D hDe (s i).1 (s i).2 (hs i).1 (hs i).2
  choose a D₁ hxa hDD hodd hsol using red
  have hD1 : ∀ i, D₁ i = D₁ 0 := fun i => by
    have h1 := hDD i
    have h2 := hDD 0
    omega
  have hlab : ∀ i, 2 * (a i : ZMod 8) * ((s i).2 : ZMod 8) = 2 * (D₁ 0 : ZMod 8) ∨
      2 * (a i : ZMod 8) * ((s i).2 : ZMod 8) = 2 * (D₁ 0 : ZMod 8) + 4 := by
    intro i
    have h1 := castsol (a i) (D₁ i) (s i).2 (hsol i)
    rw [hD1 i] at h1
    exact lab8 _ _ _ h1 (castodd _ (hodd i))
  have pair : ∀ i j, 2 * (a i : ZMod 8) * ((s i).2 : ZMod 8) =
      2 * (a j : ZMod 8) * ((s j).2 : ZMod 8) → SameClass D (s i) (s j) := by
    intro i j hij
    have hi := castsol (a i) (D₁ i) (s i).2 (hsol i)
    rw [hD1 i] at hi
    have hj := castsol (a j) (D₁ j) (s j).2 (hsol j)
    rw [hD1 j] at hj
    obtain ⟨k1, k2⟩ := key8 _ _ _ _ _ hi hj (castodd _ (hodd i)) (castodd _ (hodd j)) hij
    have e1 : (8 : ℤ) ∣ 4 * (a i * a j - D₁ 0 * (s i).2 * (s j).2) := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd
        (4 * (a i * a j - D₁ 0 * (s i).2 * (s j).2)) 8).1 (by push_cast; exact k1)
      exact_mod_cast h
    have e2 : (8 : ℤ) ∣ 2 * (a i * (s j).2 - a j * (s i).2) := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd
        (2 * (a i * (s j).2 - a j * (s i).2)) 8).1 (by push_cast; exact k2)
      exact_mod_cast h
    constructor
    · have : (s i).1 * (s j).1 - D * (s i).2 * (s j).2 =
          4 * (a i * a j - D₁ 0 * (s i).2 * (s j).2) := by
        rw [hxa i, hxa j, hDD 0]
        ring
      rw [this]
      exact e1
    · have : (s i).1 * (s j).2 - (s i).2 * (s j).1 = 2 * (a i * (s j).2 - a j * (s i).2) := by
        rw [hxa i, hxa j]
        ring
      rw [this]
      exact e2
  rcases hlab 0 with h0 | h0 <;> rcases hlab 1 with h1 | h1 <;> rcases hlab 2 with h2 | h2 <;>
    first
    | exact ⟨0, 1, by decide, pair 0 1 (h0.trans h1.symm)⟩
    | exact ⟨0, 2, by decide, pair 0 2 (h0.trans h2.symm)⟩
    | exact ⟨1, 2, by decide, pair 1 2 (h1.trans h2.symm)⟩
