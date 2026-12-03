import OMAStatements.S_mo_412664
import Mathlib

namespace OMA.S_mo_412664.Proof
open OMA.S_mo_412664

theorem sm_bound {a b : ℕ} (f : Fin a → Fin b) (hf : StrictMono f) (k : ℕ) (hk : k < a) :
    (f ⟨a - 1 - k, by omega⟩ : ℕ) + k ≤ b - 1 := by
  induction k with
  | zero =>
    have := (f ⟨a - 1 - 0, by omega⟩).isLt
    omega
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 : f ⟨a - 1 - (k + 1), by omega⟩ < f ⟨a - 1 - k, by omega⟩ :=
      hf (by rw [Fin.lt_def]; show a - 1 - (k + 1) < a - 1 - k; omega)
    rw [Fin.lt_def] at h2
    omega

theorem sub_prec {n : ℕ} (x y : Finset (Fin n)) (h : x ⊆ y) : prec x y := by
  refine ⟨Finset.card_le_card h, fun k hx hy => ?_⟩
  let f : Fin x.card → Fin y.card := fun i =>
    (y.orderIsoOfFin rfl).symm ⟨x.orderEmbOfFin rfl i, h (x.orderEmbOfFin_mem rfl i)⟩
  have hf : StrictMono f := by
    intro i j hij
    apply (y.orderIsoOfFin rfl).symm.strictMono
    exact (x.orderEmbOfFin rfl).strictMono hij
  have hb := sm_bound f hf k hx
  have e : y.orderEmbOfFin rfl (f ⟨x.card - 1 - k, by omega⟩) =
      x.orderEmbOfFin rfl ⟨x.card - 1 - k, by omega⟩ := by
    rw [← Finset.coe_orderIsoOfFin_apply]
    simp [f]
  rw [← e]
  apply (y.orderEmbOfFin rfl).monotone
  rw [Fin.le_def]
  show (f ⟨x.card - 1 - k, by omega⟩ : ℕ) ≤ y.card - 1 - k
  omega

end OMA.S_mo_412664.Proof

open OMA.S_mo_412664 OMA.S_mo_412664.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_412664.main := by
  intro n A hA
  have h := (hA.mono (r₂ := (· ⊆ ·)) (fun x y hxy => sub_prec x y hxy)).sperner
  simpa using h
