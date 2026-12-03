import OMAStatements.S_mo_391547
import Mathlib

namespace OMA.S_mo_391547.Proof

def L1 (n : ℕ) : List ℕ := (List.range' 1 n).permutations'.map (fun p => (peaks p).length)

def L2 (n : ℕ) : List ℕ :=
  (List.range' 1 n).permutations'.map (fun p => (peaks (runsort p)).length)

lemma key6 (n : ℕ) (hn : n ≤ 6) :
    (∀ k < 4, (L1 n).count k = (L2 n).count k) ∧ (∀ x ∈ L1 n, x < 4) ∧ (∀ x ∈ L2 n, x < 4) := by
  interval_cases n <;> decide +kernel

lemma key7 :
    (∀ k < 4, (L1 7).count k = (L2 7).count k) ∧ (∀ x ∈ L1 7, x < 4) ∧ (∀ x ∈ L2 7, x < 4) := by
  have e1 : L1 7 = (List.range' 2 6).permutations'.flatMap
      (fun q => (List.permutations'Aux 1 q).map (fun p => (peaks p).length)) := by
    change List.map _ ((List.range' 2 6).permutations'.flatMap (List.permutations'Aux 1)) = _
    rw [List.map_flatMap]
  have e2 : L2 7 = (List.range' 2 6).permutations'.flatMap
      (fun q => (List.permutations'Aux 1 q).map (fun p => (peaks (runsort p)).length)) := by
    change List.map _ ((List.range' 2 6).permutations'.flatMap (List.permutations'Aux 1)) = _
    rw [List.map_flatMap]
  have d : (∀ k < 4,
      ((List.range' 2 6).permutations'.map (fun q =>
        ((List.permutations'Aux 1 q).map (fun p => (peaks p).length)).count k)).sum =
      ((List.range' 2 6).permutations'.map (fun q =>
        ((List.permutations'Aux 1 q).map (fun p => (peaks (runsort p)).length)).count k)).sum) ∧
      (∀ q ∈ (List.range' 2 6).permutations',
        ∀ x ∈ (List.permutations'Aux 1 q).map (fun p => (peaks p).length), x < 4) ∧
      (∀ q ∈ (List.range' 2 6).permutations',
        ∀ x ∈ (List.permutations'Aux 1 q).map (fun p => (peaks (runsort p)).length), x < 4) := by
    decide +kernel
  refine ⟨fun k hk => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [e1, e2, List.count_flatMap, List.count_flatMap]
    exact d.1 k hk
  · rw [e1, List.mem_flatMap] at hx
    obtain ⟨q, hq, hx⟩ := hx
    exact d.2.1 q hq x hx
  · rw [e2, List.mem_flatMap] at hx
    obtain ⟨q, hq, hx⟩ := hx
    exact d.2.2 q hq x hx

lemma key (n : ℕ) (hn : n ≤ 7) :
    (∀ k < 4, (L1 n).count k = (L2 n).count k) ∧ (∀ x ∈ L1 n, x < 4) ∧ (∀ x ∈ L2 n, x < 4) := by
  rcases Nat.lt_or_ge n 7 with h | h
  · exact key6 n (by omega)
  · obtain rfl : n = 7 := by omega
    exact key7

lemma cnt (l : List (List ℕ)) (f : List ℕ → ℕ) (k : ℕ) :
    (l.filter (fun p => f p = k)).length = (l.map f).count k := by
  induction l with
  | nil => simp
  | cons a t ih => by_cases h : f a = k <;> simp [h, ih]

end OMA.S_mo_391547.Proof

open OMA.S_mo_391547 OMA.S_mo_391547.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_391547.main := by
  intro n hn k
  obtain ⟨h1, h2, h3⟩ := key n hn
  have c1 := cnt (List.range' 1 n).permutations' (fun p => (peaks p).length) k
  have c2 := cnt (List.range' 1 n).permutations' (fun p => (peaks (runsort p)).length) k
  by_cases hk : k < 4
  · exact c1.trans ((h1 k hk).trans c2.symm)
  · have z1 : (L1 n).count k = 0 := List.count_eq_zero.2 fun hmem => hk (h2 k hmem)
    have z2 : (L2 n).count k = 0 := List.count_eq_zero.2 fun hmem => hk (h3 k hmem)
    exact c1.trans (z1.trans (z2.symm.trans c2.symm))
