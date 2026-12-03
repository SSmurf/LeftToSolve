import OMAStatements.S_mo_116789
import Mathlib

namespace OMA.S_mo_116789.Proof

theorem sum_const (u : Multiset ℤ) (i : Fin 1) :
    (u.map (fun (z : ℤ) (_ : Fin 1) => z)).sum i = u.sum := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons a u ih => simp [ih]

theorem sum_eval (t : Multiset (Fin 1 → ℤ)) :
    t.sum 0 = (t.map (fun f => f 0)).sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a u ih => simp [ih]

theorem zero_one (u : Multiset ℤ) (h : ∀ x ∈ u, x = 0 ∨ x = 1) :
    Multiset.card u = Multiset.count 0 u + Multiset.count 1 u ∧
      u.sum = (Multiset.count 1 u : ℤ) := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons a u ih =>
    obtain ⟨h1, h2⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    rcases h a (Multiset.mem_cons_self a u) with rfl | rfl
    · rw [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons_self,
        Multiset.count_cons_of_ne (by norm_num), h1, h2]
      constructor
      · omega
      · ring
    · rw [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons_self,
        Multiset.count_cons_of_ne (by norm_num), h1, h2]
      constructor
      · omega
      · push_cast
        ring

end OMA.S_mo_116789.Proof

open OMA.S_mo_116789 OMA.S_mo_116789.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_116789.main := by
  intro n hn
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · intro s hs
    obtain ⟨t', ht's, ht'c, ht'd⟩ := Int.erdos_ginzburg_ziv_multiset (n := n)
      (s.map fun f => f 0) (by rw [Multiset.card_map, hs])
    refine ⟨t'.map (fun (z : ℤ) (_ : Fin 1) => z), ?_, by rw [Multiset.card_map, ht'c], ?_⟩
    · have h1 := Multiset.map_le_map (f := fun (z : ℤ) (_ : Fin 1) => z) ht's
      rw [Multiset.map_map] at h1
      have h2 : ((fun (z : ℤ) (_ : Fin 1) => z) ∘ fun f : Fin 1 → ℤ => f 0) = id := by
        funext f i
        show f 0 = f i
        rw [Fin.fin_one_eq_zero i]
      rw [h2, Multiset.map_id] at h1
      exact h1
    · intro i
      rw [sum_const]
      exact ht'd
  · rintro m ⟨hm, hF⟩
    by_contra hlt
    rw [not_le] at hlt
    set a := min m (n - 1) with ha
    set b := m - a with hb
    have ha1 : a ≤ n - 1 := min_le_right _ _
    have ha2 : a ≤ m := min_le_left _ _
    have hb1 : b ≤ n - 1 := by
      rcases min_choice m (n - 1) with h | h
      · omega
      · omega
    obtain ⟨t, hts, htc, htd⟩ := hF
      (Multiset.replicate a (fun _ => (0 : ℤ)) + Multiset.replicate b (fun _ => (1 : ℤ)))
      (by rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate]; omega)
    have hle := Multiset.map_le_map (f := fun f : Fin 1 → ℤ => f 0) hts
    rw [Multiset.map_add, Multiset.map_replicate, Multiset.map_replicate] at hle
    have hmem : ∀ x ∈ t.map (fun f : Fin 1 → ℤ => f 0), x = 0 ∨ x = 1 := by
      intro x hx
      have := Multiset.mem_of_le hle hx
      rw [Multiset.mem_add] at this
      rcases this with h | h
      · exact Or.inl (Multiset.eq_of_mem_replicate h)
      · exact Or.inr (Multiset.eq_of_mem_replicate h)
    obtain ⟨h1, h2⟩ := zero_one _ hmem
    have c0 := Multiset.count_le_of_le (0 : ℤ) hle
    have c1 := Multiset.count_le_of_le (1 : ℤ) hle
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate] at c0 c1
    norm_num at c0 c1
    rw [Multiset.card_map, htc] at h1
    have hd := htd 0
    rw [sum_eval, h2] at hd
    have hd' : n ∣ Multiset.count 1 (t.map fun f : Fin 1 → ℤ => f 0) := Int.natCast_dvd_natCast.1 hd
    have := Nat.le_of_dvd (by omega) hd'
    omega
