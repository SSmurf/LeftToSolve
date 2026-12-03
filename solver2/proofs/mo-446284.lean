import OMAStatements.S_mo_446284
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_446284.main := by
  intro E
  have hf : ∀ i, E.IsSolution (OMA.S_mo_446284.fundamental E i) := fun i => E.is_sol_mkSol _
  have hinit : ∀ (i j : Fin E.order),
      OMA.S_mo_446284.fundamental E i j = if j = i then 1 else 0 := by
    intro i j
    unfold OMA.S_mo_446284.fundamental
    rw [E.mkSol_eq_init]; simp [Pi.single_apply]
  have key : ∀ w : ℕ → ℤ, E.IsSolution w →
      ∀ n, w n = ∑ i : Fin E.order, w i * OMA.S_mo_446284.fundamental E i n := by
    intro w hw
    have hv : E.IsSolution (fun n => ∑ i : Fin E.order, w i * OMA.S_mo_446284.fundamental E i n) := by
      intro n
      show ∑ i : Fin E.order, w i * OMA.S_mo_446284.fundamental E i (n + E.order) =
        ∑ j : Fin E.order, E.coeffs j * ∑ i : Fin E.order, w i * OMA.S_mo_446284.fundamental E i (n + j)
      simp_rw [hf _ n, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have h1 := E.eq_mk_of_is_sol_of_eq_init (init := fun j => w j) hw (fun _ => rfl)
    have h2 := E.eq_mk_of_is_sol_of_eq_init (init := fun j => w j) hv (fun j => by simp [hinit])
    intro n; rw [h1 n, ← h2 n]
  refine ⟨hf, fun u hu => ⟨⟨fun i => u i, key u hu, ?_⟩, ?_⟩⟩
  · intro c hc
    funext j
    have := hc j
    simp [hinit] at this
    exact this.symm
  · intro m n
    have hw : E.IsSolution (fun n => u (m + n)) := by
      intro n
      have := hu (m + n)
      simp only [add_assoc] at this ⊢
      exact this
    exact key _ hw n
