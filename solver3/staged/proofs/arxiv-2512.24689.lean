import OMAStatements.S_arxiv_2512_24689
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24689.main := by
  intro F K _ _ _ _ _ f hf k
  classical
  have hsurj : Function.Surjective f := LinearMap.surjective_of_ne_zero hf
  obtain ⟨x0, hx0⟩ := hsurj k
  have e : {x : K | f x = k} ≃ LinearMap.ker f :=
    { toFun := fun x => ⟨x.1 - x0, by
        have : f x.1 = k := x.2
        simp [LinearMap.mem_ker, this, hx0]⟩
      invFun := fun y => ⟨y.1 + x0, by
        have := y.2
        rw [LinearMap.mem_ker] at this
        simp [this, hx0]⟩
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F)]
  congr 1
  have := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self] at this
  omega
