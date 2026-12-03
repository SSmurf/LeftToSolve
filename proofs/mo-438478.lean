import OMAStatements.S_mo_438478
import Mathlib

namespace OMA.Aux438478
open OMA.S_mo_438478

def parts : ℕ → ℕ → ℕ → List (List ℕ)
  | _, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | f + 1, n + 1, m =>
    (List.range' 1 (min m (n + 1))).flatMap
      (fun a => (parts f (n + 1 - a) a).map (fun t => a :: t))

theorem complete : ∀ (f n m : ℕ) (l : List ℕ), n ≤ f → l.Pairwise (· ≥ ·) →
    (∀ x ∈ l, 0 < x ∧ x ≤ m) → l.sum = n → l ∈ parts f n m := by
  intro f
  induction f with
  | zero =>
    intro n m l hn hp hx hs
    obtain rfl : n = 0 := by omega
    cases l with
    | nil => simp [parts]
    | cons a t =>
      have := (hx a (by simp)).1
      rw [List.sum_cons] at hs; omega
  | succ f ih =>
    intro n m l hn hp hx hs
    cases l with
    | nil =>
      simp at hs; subst hs; simp [parts]
    | cons a t =>
      have ha := hx a (by simp)
      rw [List.sum_cons] at hs
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [List.pairwise_cons] at hp
      have ht : t ∈ parts f (n' + 1 - a) a := ih (n' + 1 - a) a t (by omega) hp.2
        (fun x hxt => ⟨(hx x (List.mem_cons_of_mem _ hxt)).1, hp.1 x hxt⟩) (by omega)
      simp only [parts, List.mem_flatMap, List.mem_range'_1, List.mem_map]
      exact ⟨a, ⟨by omega, by omega⟩, t, ht, rfl⟩

theorem all_parts (n : ℕ) (l : List ℕ) (h : IsPartition n l) : l ∈ parts n n n := by
  obtain ⟨hp, hpos, hs⟩ := h
  refine complete n n n l le_rfl hp (fun x hx => ⟨hpos x hx, ?_⟩) hs
  rw [← hs]; exact List.le_sum_of_mem hx

theorem c12 : ∀ l ∈ parts 12 12 12,
    ((hookDim l = 3696 ↔ l = [6, 3, 1, 1, 1] ∨ l = [5, 2, 2, 1, 1, 1]) ∧ hookDim l ≠ 7392) := by
  decide +kernel

theorem c13 : ∀ l ∈ parts 13 13 13,
    ((hookDim l = 6864 ↔ l = [7, 4, 1, 1] ∨ l = [4, 2, 2, 2, 1, 1, 1]) ∧ hookDim l ≠ 13728) := by
  decide +kernel

theorem c15 : ∀ l ∈ parts 15 15 15,
    ((hookDim l = 32032 ↔ l = [8, 5, 2] ∨ l = [3, 3, 2, 2, 2, 1, 1, 1]) ∧
      hookDim l ≠ 64064) := by
  decide +kernel

end OMA.Aux438478

open OMA.Aux438478 in
theorem OMA.solution : type_of% @OMA.S_mo_438478.main :=
  ⟨fun l h => c12 l (all_parts 12 l h), fun l h => c13 l (all_parts 13 l h),
    fun l h => c15 l (all_parts 15 l h)⟩
