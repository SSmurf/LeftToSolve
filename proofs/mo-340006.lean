import OMAStatements.S_mo_340006
import Mathlib

namespace OMA.Aux340006

open OMA.S_mo_340006

variable {p : ℕ} [Fact p.Prime]

theorem vsq (v : ZMod p) (h3 : v ^ 3 = 1) (h1 : v ≠ 1) : v ^ 2 + v + 1 = 0 := by
  have h : (v - 1) * (v ^ 2 + v + 1) = v ^ 3 - 1 := by ring
  rw [h3, sub_self] at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (sub_eq_zero.1 h) h1
  · exact h

theorem normdvd (v : ZMod p) (hv : v ^ 2 + v + 1 = 0) (x y : ℤ)
    (h : v * (x : ZMod p) + (y : ZMod p) = 0) : (p : ℤ) ∣ x ^ 2 - x * y + y ^ 2 := by
  rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
  push_cast
  have hy : (y : ZMod p) = -(v * x) := by linear_combination h
  rw [hy]
  linear_combination (x : ZMod p) ^ 2 * hv

theorem detdvd (v : ZMod p) (x1 y1 x2 y2 : ℤ)
    (h1 : v * (x1 : ZMod p) + (y1 : ZMod p) = 0) (h2 : v * (x2 : ZMod p) + (y2 : ZMod p) = 0) :
    (p : ℤ) ∣ x1 * y2 - x2 * y1 := by
  rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
  push_cast
  linear_combination (x1 : ZMod p) * h2 - (x2 : ZMod p) * h1

theorem npos (x y : ℤ) (h : x ≠ 0 ∨ y ≠ 0) : 0 < x ^ 2 - x * y + y ^ 2 := by
  rcases h with h | h
  · have : 0 < x ^ 2 := by positivity
    nlinarith [sq_nonneg (x - 2 * y)]
  · have : 0 < y ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * x - y)]

theorem nle (x y M : ℤ) (hx : |x| ≤ M) (hy : |y| ≤ M) : x ^ 2 - x * y + y ^ 2 ≤ 3 * M ^ 2 := by
  have hx' := abs_le.1 hx
  have hy' := abs_le.1 hy
  nlinarith [mul_nonneg (sub_nonneg.2 hx'.2) (by linarith : (0 : ℤ) ≤ M + x),
    mul_nonneg (sub_nonneg.2 hy'.2) (by linarith : (0 : ℤ) ≤ M + y),
    mul_nonneg (by linarith : (0 : ℤ) ≤ M + x) (sub_nonneg.2 hy'.2),
    mul_nonneg (sub_nonneg.2 hx'.2) (by linarith : (0 : ℤ) ≤ M + y)]

theorem box_sorted (a1 a2 a3 b1 b2 b3 M : ℤ) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3)
    (ha1 : 0 ≤ a1) (ha3 : a3 ≤ M) (hb1 : 0 ≤ b1 ∧ b1 ≤ M) (hb2 : 0 ≤ b2 ∧ b2 ≤ M)
    (hb3 : 0 ≤ b3 ∧ b3 ≤ M) :
    |(a2 - a1) * (b3 - b1) - (a3 - a1) * (b2 - b1)| ≤ M ^ 2 := by
  have hM : 0 ≤ M := by linarith
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 h12) (by linarith : (0 : ℤ) ≤ M + (b3 - b2)),
      mul_nonneg (sub_nonneg.2 h23) (by linarith : (0 : ℤ) ≤ M + (b1 - b2)),
      mul_nonneg (by linarith : (0 : ℤ) ≤ M - (a3 - a1)) hM]
  · nlinarith [mul_nonneg (sub_nonneg.2 h12) (by linarith : (0 : ℤ) ≤ M - (b3 - b2)),
      mul_nonneg (sub_nonneg.2 h23) (by linarith : (0 : ℤ) ≤ M - (b1 - b2)),
      mul_nonneg (by linarith : (0 : ℤ) ≤ M - (a3 - a1)) hM]

theorem box (a1 a2 a3 b1 b2 b3 M : ℤ) (ha1 : 0 ≤ a1 ∧ a1 ≤ M) (ha2 : 0 ≤ a2 ∧ a2 ≤ M)
    (ha3 : 0 ≤ a3 ∧ a3 ≤ M) (hb1 : 0 ≤ b1 ∧ b1 ≤ M) (hb2 : 0 ≤ b2 ∧ b2 ≤ M)
    (hb3 : 0 ≤ b3 ∧ b3 ≤ M) :
    |(a2 - a1) * (b3 - b1) - (a3 - a1) * (b2 - b1)| ≤ M ^ 2 := by
  rcases le_total a1 a2 with h12 | h12
  · rcases le_total a2 a3 with h23 | h23
    · exact box_sorted a1 a2 a3 b1 b2 b3 M h12 h23 ha1.1 ha3.2 hb1 hb2 hb3
    · rcases le_total a1 a3 with h13 | h13
      · have h := box_sorted a1 a3 a2 b1 b3 b2 M h13 h23 ha1.1 ha2.2 hb1 hb3 hb2
        rw [abs_le] at h ⊢
        constructor <;> nlinarith [h.1, h.2]
      · have h := box_sorted a3 a1 a2 b3 b1 b2 M h13 h12 ha3.1 ha2.2 hb3 hb1 hb2
        rw [abs_le] at h ⊢
        constructor <;> nlinarith [h.1, h.2]
  · rcases le_total a2 a3 with h23 | h23
    · rcases le_total a1 a3 with h13 | h13
      · have h := box_sorted a2 a1 a3 b2 b1 b3 M h12 h13 ha2.1 ha3.2 hb2 hb1 hb3
        rw [abs_le] at h ⊢
        constructor <;> nlinarith [h.1, h.2]
      · have h := box_sorted a2 a3 a1 b2 b3 b1 M h23 h13 ha2.1 ha1.2 hb2 hb3 hb1
        rw [abs_le] at h ⊢
        constructor <;> nlinarith [h.1, h.2]
    · have h := box_sorted a3 a2 a1 b3 b2 b1 M h23 h12 ha3.1 ha1.2 hb3 hb2 hb1
      rw [abs_le] at h ⊢
      constructor <;> nlinarith [h.1, h.2]

theorem ineq3 (q N1 N2 N3 : ℤ) (hq : 0 < q) (h1 : q ≤ N1) (h2 : q ≤ N2) (h3 : N3 < 3 * q)
    (h13 : N1 ≤ N3) (h23 : N2 ≤ N3) (heq : (N3 - N1 - N2) ^ 2 = 4 * N1 * N2) : False := by
  have hN1 : 0 < N1 := by linarith
  have hN2 : 0 < N2 := by linarith
  have hpos := mul_pos hN1 hN2
  by_cases ht : 0 ≤ N3 - N1 - N2
  · have ht2 : N3 - N1 - N2 < q := by linarith
    have hqq : q * q ≤ N1 * N2 := mul_le_mul h1 h2 hq.le hN1.le
    nlinarith [mul_pos (by linarith : (0 : ℤ) < q - (N3 - N1 - N2))
      (by linarith : (0 : ℤ) < q + (N3 - N1 - N2))]
  · have hs0 : 0 ≤ N1 + N2 - N3 := by linarith
    have hss : (N1 + N2 - N3) * (N1 + N2 - N3) ≤ N1 * N2 :=
      mul_le_mul (by linarith) (by linarith) hs0 hN1.le
    nlinarith

theorem symid (x1 y1 x2 y2 : ℤ) :
    (x1 ^ 2 - x1 * y1 + y1 ^ 2) ^ 2 + (x2 ^ 2 - x2 * y2 + y2 ^ 2) ^ 2
      + ((x1 - x2) ^ 2 - (x1 - x2) * (y1 - y2) + (y1 - y2) ^ 2) ^ 2
      - 2 * (x1 ^ 2 - x1 * y1 + y1 ^ 2) * (x2 ^ 2 - x2 * y2 + y2 ^ 2)
      - 2 * (x1 ^ 2 - x1 * y1 + y1 ^ 2) * ((x1 - x2) ^ 2 - (x1 - x2) * (y1 - y2) + (y1 - y2) ^ 2)
      - 2 * (x2 ^ 2 - x2 * y2 + y2 ^ 2) * ((x1 - x2) ^ 2 - (x1 - x2) * (y1 - y2) + (y1 - y2) ^ 2)
      = -3 * (x1 * y2 - x2 * y1) ^ 2 := by
  ring

theorem no_three_vec (v : ZMod p) (hv : v ^ 2 + v + 1 = 0) (M : ℤ) (_hM : 0 ≤ M)
    (hMp : M ^ 2 < p) (x1 y1 x2 y2 : ℤ)
    (bx1 : |x1| ≤ M) (by1 : |y1| ≤ M) (bx2 : |x2| ≤ M) (by2 : |y2| ≤ M)
    (bx3 : |x1 - x2| ≤ M) (by3 : |y1 - y2| ≤ M)
    (hD : |x1 * y2 - x2 * y1| ≤ M ^ 2)
    (d1 : x1 ≠ 0 ∨ y1 ≠ 0) (d2 : x2 ≠ 0 ∨ y2 ≠ 0) (d3 : x1 - x2 ≠ 0 ∨ y1 - y2 ≠ 0)
    (e1 : v * (x1 : ZMod p) + (y1 : ZMod p) = 0)
    (e2 : v * (x2 : ZMod p) + (y2 : ZMod p) = 0) : False := by
  have e3 : v * ((x1 - x2 : ℤ) : ZMod p) + ((y1 - y2 : ℤ) : ZMod p) = 0 := by
    push_cast
    linear_combination e1 - e2
  have hD0 : x1 * y2 - x2 * y1 = 0 :=
    Int.eq_zero_of_abs_lt_dvd (detdvd v x1 y1 x2 y2 e1 e2) (by linarith)
  have hp0 : (0 : ℤ) < p := by
    have := sq_nonneg M
    linarith
  obtain ⟨N1, hN1⟩ : ∃ N1 : ℤ, N1 = x1 ^ 2 - x1 * y1 + y1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨N2, hN2⟩ : ∃ N2 : ℤ, N2 = x2 ^ 2 - x2 * y2 + y2 ^ 2 := ⟨_, rfl⟩
  obtain ⟨N3, hN3⟩ : ∃ N3 : ℤ,
    N3 = (x1 - x2) ^ 2 - (x1 - x2) * (y1 - y2) + (y1 - y2) ^ 2 := ⟨_, rfl⟩
  have l1 : (p : ℤ) ≤ N1 := hN1 ▸ Int.le_of_dvd (npos x1 y1 d1) (normdvd v hv x1 y1 e1)
  have l2 : (p : ℤ) ≤ N2 := hN2 ▸ Int.le_of_dvd (npos x2 y2 d2) (normdvd v hv x2 y2 e2)
  have l3 : (p : ℤ) ≤ N3 := hN3 ▸ Int.le_of_dvd (npos _ _ d3) (normdvd v hv _ _ e3)
  have u1 : N1 < 3 * p := by
    have := nle x1 y1 M bx1 by1
    rw [hN1]; linarith
  have u2 : N2 < 3 * p := by
    have := nle x2 y2 M bx2 by2
    rw [hN2]; linarith
  have u3 : N3 < 3 * p := by
    have := nle _ _ M bx3 by3
    rw [hN3]; linarith
  have sym : N1 ^ 2 + N2 ^ 2 + N3 ^ 2 - 2 * N1 * N2 - 2 * N1 * N3 - 2 * N2 * N3 = 0 := by
    have := symid x1 y1 x2 y2
    rw [hD0] at this
    rw [hN1, hN2, hN3]
    linarith
  rcases le_total N1 N2 with h | h
  · rcases le_total N2 N3 with h' | h'
    · exact ineq3 p N1 N2 N3 hp0 l1 l2 u3 (le_trans h h') h' (by linear_combination sym)
    · exact ineq3 p N1 N3 N2 hp0 l1 l3 u2 h h' (by linear_combination sym)
  · rcases le_total N1 N3 with h' | h'
    · exact ineq3 p N1 N2 N3 hp0 l1 l2 u3 h' (le_trans h h') (by linear_combination sym)
    · exact ineq3 p N2 N3 N1 hp0 l2 l3 u1 h h' (by linear_combination sym)

theorem lam (v : ZMod p) (m : ℕ) (P Q : Fin m × Fin m) (e : value v P = value v Q) :
    v * (((Q.1.val : ℤ) - (P.1.val : ℤ) : ℤ) : ZMod p)
      + (((Q.2.val : ℤ) - (P.2.val : ℤ) : ℤ) : ZMod p) = 0 := by
  unfold value at e
  push_cast
  linear_combination -e

theorem ne_vec (m : ℕ) (P Q : Fin m × Fin m) (h : P ≠ Q) :
    (Q.1.val : ℤ) - (P.1.val : ℤ) ≠ 0 ∨ (Q.2.val : ℤ) - (P.2.val : ℤ) ≠ 0 := by
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  apply h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem no_three (v : ZMod p) (hv : v ^ 2 + v + 1 = 0) (m : ℕ) (hm0 : 0 < m) (hm : m ^ 2 < p)
    (P1 P2 P3 : Fin m × Fin m) (h12 : P1 ≠ P2) (h13 : P1 ≠ P3) (h23 : P2 ≠ P3)
    (e12 : value v P1 = value v P2) (e13 : value v P1 = value v P3) : False := by
  have hmz : ((m : ℤ)) ^ 2 < p := by exact_mod_cast hm
  have hm0z : (0 : ℤ) < m := by exact_mod_cast hm0
  have q1 := P1.1.isLt
  have q2 := P1.2.isLt
  have q3 := P2.1.isLt
  have q4 := P2.2.isLt
  have q5 := P3.1.isLt
  have q6 := P3.2.isLt
  have d3 := ne_vec m P3 P2 (Ne.symm h23)
  refine no_three_vec v hv ((m : ℤ) - 1) (by omega) (by nlinarith)
    ((P2.1.val : ℤ) - P1.1.val) ((P2.2.val : ℤ) - P1.2.val)
    ((P3.1.val : ℤ) - P1.1.val) ((P3.2.val : ℤ) - P1.2.val)
    (by rw [abs_le]; omega) (by rw [abs_le]; omega) (by rw [abs_le]; omega)
    (by rw [abs_le]; omega) (by rw [abs_le]; omega) (by rw [abs_le]; omega)
    ?_ (ne_vec m P1 P2 h12) (ne_vec m P1 P3 h13) ?_ (lam v m P1 P2 e12) (lam v m P1 P3 e13)
  · exact box _ _ _ _ _ _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  · rcases d3 with d | d
    · left; omega
    · right; omega

end OMA.Aux340006

open OMA.S_mo_340006 OMA.Aux340006 in
theorem OMA.solution : type_of% @OMA.S_mo_340006.main := by
  intro p _ v _
  refine ⟨?_, ?_⟩
  · intro A
    have hc : A.card ^ 2 = (A ×ˢ A).card := by rw [Finset.card_product, sq]
    unfold pairSums
    rw [hc, Finset.card_image_iff]
    constructor
    · intro hinj a ha b hb c hc' d hd hac heq
      have h1 : (a, b) ∈ ((A ×ˢ A : Finset _) : Set _) := by
        simp [ha, hb]
      have h2 : (c, d) ∈ ((A ×ˢ A : Finset _) : Set _) := by
        simp [hc', hd]
      have := hinj h1 h2 (by show v * a + b = v * c + d; linear_combination heq)
      exact hac (congrArg Prod.fst this)
    · intro hall
      rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
      have hab' : a ∈ A ∧ b ∈ A := by simpa using hab
      have hcd' : c ∈ A ∧ d ∈ A := by simpa using hcd
      have h' : v * a + b = v * c + d := h
      by_cases hac : a = c
      · subst hac
        have : b = d := add_left_cancel h'
        rw [this]
      · exact absurd (by linear_combination h' : v * (a - c) = d - b)
          (hall a hab'.1 b hab'.2 c hcd'.1 d hcd'.2 hac)
  · intro h3 h1 m hm0 hm
    have hv := vsq v h3 h1
    refine ⟨?_, ?_, ?_⟩
    · have key := Finset.card_le_mul_card_image (f := value (m := m) v) Finset.univ 2 (by
        intro a _
        by_contra hgt
        rw [not_le, Finset.two_lt_card_iff] at hgt
        obtain ⟨P1, P2, P3, m1, m2, m3, n12, n13, n23⟩ := hgt
        rw [Finset.mem_filter] at m1 m2 m3
        exact no_three v hv m hm0 hm P1 P2 P3 n12 n13 n23 (m1.2.trans m2.2.symm)
          (m1.2.trans m3.2.symm))
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at key
      unfold intervalSums
      rw [sq]
      exact key
    · intro h3m
      unfold intervalSums
      rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
      intro P Q hPQ
      by_contra hne
      have q1 := P.1.isLt
      have q2 := P.2.isLt
      have q3 := Q.1.isLt
      have q4 := Q.2.isLt
      have hd := Int.le_of_dvd (npos _ _ (ne_vec m P Q hne)) (normdvd v hv _ _ (lam v m P Q hPQ))
      have hle := nle ((Q.1.val : ℤ) - P.1.val) ((Q.2.val : ℤ) - P.2.val) ((m : ℤ) - 1)
        (by rw [abs_le]; omega) (by rw [abs_le]; omega)
      have h3z : ((3 * (m - 1) ^ 2 : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast h3m
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hm0] at h3z
      push_cast at h3z
      linarith
    · unfold tripleSums
      have hsub : (Finset.univ.image fun a : Fin m × Fin m × Fin m =>
          v ^ 2 * (a.1.val : ZMod p) + v * (a.2.1.val : ZMod p) + (a.2.2.val : ZMod p))
          ⊆ ((Finset.Ioo (-(m : ℤ)) m) ×ˢ (Finset.Ioo (-(m : ℤ)) m)).image
            (fun q : ℤ × ℤ => v * (q.1 : ZMod p) + (q.2 : ZMod p)) := by
        intro z hz
        rw [Finset.mem_image] at hz ⊢
        obtain ⟨a, _, rfl⟩ := hz
        have q1 := a.1.isLt
        have q2 := a.2.1.isLt
        have q3 := a.2.2.isLt
        refine ⟨((a.2.1.val : ℤ) - a.1.val, (a.2.2.val : ℤ) - a.1.val), ?_, ?_⟩
        · rw [Finset.mem_product, Finset.mem_Ioo, Finset.mem_Ioo]
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only <;> omega
        · push_cast
          linear_combination (-(a.1.val : ZMod p)) * hv
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ ((Finset.Ioo (-(m : ℤ)) m) ×ˢ (Finset.Ioo (-(m : ℤ)) m)).card := Finset.card_image_le
        _ = (2 * m - 1) ^ 2 := by
          rw [Finset.card_product, Int.card_Ioo, sq]
          congr 1 <;> omega
