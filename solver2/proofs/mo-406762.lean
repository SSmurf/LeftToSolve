import OMAStatements.S_mo_406762
import Mathlib

namespace OMA.Aux406762
open OMA.S_mo_406762

lemma key0 : (partitions 0).map (fun t => (dim t, contents t)) =
    ([(1, [])] : List (ℕ × List ℤ)) := by decide +kernel

lemma main0 (N : ℤ) :
    ((partitions 0).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum
      = ((0 : ℕ).factorial : ℤ) * N ^ 0 := by
  have e : ((partitions 0).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod))
      = ((partitions 0).map (fun t => (dim t, contents t))).map
        (fun p : ℕ × List ℤ => (p.1 : ℤ) ^ 2 * (p.2.map (fun c => N + c)).prod) := by
    rw [List.map_map]
    rfl
  rw [e, key0]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
    List.prod_nil, Nat.factorial]
  push_cast
  ring

lemma key1 : (partitions 1).map (fun t => (dim t, contents t)) =
    ([(1, [0])] : List (ℕ × List ℤ)) := by decide +kernel

lemma main1 (N : ℤ) :
    ((partitions 1).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum
      = ((1 : ℕ).factorial : ℤ) * N ^ 1 := by
  have e : ((partitions 1).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod))
      = ((partitions 1).map (fun t => (dim t, contents t))).map
        (fun p : ℕ × List ℤ => (p.1 : ℤ) ^ 2 * (p.2.map (fun c => N + c)).prod) := by
    rw [List.map_map]
    rfl
  rw [e, key1]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
    List.prod_nil, Nat.factorial]
  push_cast
  ring

lemma key2 : (partitions 2).map (fun t => (dim t, contents t)) =
    ([(1, [0, -1]), (1, [0, 1])] : List (ℕ × List ℤ)) := by decide +kernel

lemma main2 (N : ℤ) :
    ((partitions 2).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum
      = ((2 : ℕ).factorial : ℤ) * N ^ 2 := by
  have e : ((partitions 2).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod))
      = ((partitions 2).map (fun t => (dim t, contents t))).map
        (fun p : ℕ × List ℤ => (p.1 : ℤ) ^ 2 * (p.2.map (fun c => N + c)).prod) := by
    rw [List.map_map]
    rfl
  rw [e, key2]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
    List.prod_nil, Nat.factorial]
  push_cast
  ring

lemma key3 : (partitions 3).map (fun t => (dim t, contents t)) =
    ([(1, [0, -1, -2]), (2, [0, 1, -1]), (1, [0, 1, 2])] : List (ℕ × List ℤ)) := by decide +kernel

lemma main3 (N : ℤ) :
    ((partitions 3).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum
      = ((3 : ℕ).factorial : ℤ) * N ^ 3 := by
  have e : ((partitions 3).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod))
      = ((partitions 3).map (fun t => (dim t, contents t))).map
        (fun p : ℕ × List ℤ => (p.1 : ℤ) ^ 2 * (p.2.map (fun c => N + c)).prod) := by
    rw [List.map_map]
    rfl
  rw [e, key3]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
    List.prod_nil, Nat.factorial]
  push_cast
  ring

lemma key4 : (partitions 4).map (fun t => (dim t, contents t)) =
    ([(1, [0, -1, -2, -3]), (3, [0, 1, -1, -2]), (2, [0, 1, -1, 0]), (3, [0, 1, 2, -1]), (1, [0, 1, 2, 3])] : List (ℕ × List ℤ)) := by decide +kernel

lemma main4 (N : ℤ) :
    ((partitions 4).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum
      = ((4 : ℕ).factorial : ℤ) * N ^ 4 := by
  have e : ((partitions 4).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod))
      = ((partitions 4).map (fun t => (dim t, contents t))).map
        (fun p : ℕ × List ℤ => (p.1 : ℤ) ^ 2 * (p.2.map (fun c => N + c)).prod) := by
    rw [List.map_map]
    rfl
  rw [e, key4]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
    List.prod_nil, Nat.factorial]
  push_cast
  ring

lemma key5 : (partitions 5).map (fun t => (dim t, contents t)) =
    ([(1, [0, -1, -2, -3, -4]), (4, [0, 1, -1, -2, -3]), (5, [0, 1, -1, 0, -2]), (6, [0, 1, 2, -1, -2]), (5, [0, 1, 2, -1, 0]), (4, [0, 1, 2, 3, -1]), (1, [0, 1, 2, 3, 4])] : List (ℕ × List ℤ)) := by decide +kernel

lemma main5 (N : ℤ) :
    ((partitions 5).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum
      = ((5 : ℕ).factorial : ℤ) * N ^ 5 := by
  have e : ((partitions 5).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod))
      = ((partitions 5).map (fun t => (dim t, contents t))).map
        (fun p : ℕ × List ℤ => (p.1 : ℤ) ^ 2 * (p.2.map (fun c => N + c)).prod) := by
    rw [List.map_map]
    rfl
  rw [e, key5]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
    List.prod_nil, Nat.factorial]
  push_cast
  ring

lemma key6 : (partitions 6).map (fun t => (dim t, contents t)) =
    ([(1, [0, -1, -2, -3, -4, -5]), (5, [0, 1, -1, -2, -3, -4]), (9, [0, 1, -1, 0, -2, -3]), (5, [0, 1, -1, 0, -2, -1]), (10, [0, 1, 2, -1, -2, -3]), (16, [0, 1, 2, -1, 0, -2]), (5, [0, 1, 2, -1, 0, 1]), (10, [0, 1, 2, 3, -1, -2]), (9, [0, 1, 2, 3, -1, 0]), (5, [0, 1, 2, 3, 4, -1]), (1, [0, 1, 2, 3, 4, 5])] : List (ℕ × List ℤ)) := by decide +kernel

lemma main6 (N : ℤ) :
    ((partitions 6).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum
      = ((6 : ℕ).factorial : ℤ) * N ^ 6 := by
  have e : ((partitions 6).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod))
      = ((partitions 6).map (fun t => (dim t, contents t))).map
        (fun p : ℕ × List ℤ => (p.1 : ℤ) ^ 2 * (p.2.map (fun c => N + c)).prod) := by
    rw [List.map_map]
    rfl
  rw [e, key6]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
    List.prod_nil, Nat.factorial]
  push_cast
  ring

lemma key7 : (partitions 7).map (fun t => (dim t, contents t)) =
    ([(1, [0, -1, -2, -3, -4, -5, -6]), (6, [0, 1, -1, -2, -3, -4, -5]), (14, [0, 1, -1, 0, -2, -3, -4]), (14, [0, 1, -1, 0, -2, -1, -3]), (15, [0, 1, 2, -1, -2, -3, -4]), (35, [0, 1, 2, -1, 0, -2, -3]), (21, [0, 1, 2, -1, 0, -2, -1]), (21, [0, 1, 2, -1, 0, 1, -2]), (20, [0, 1, 2, 3, -1, -2, -3]), (35, [0, 1, 2, 3, -1, 0, -2]), (14, [0, 1, 2, 3, -1, 0, 1]), (15, [0, 1, 2, 3, 4, -1, -2]), (14, [0, 1, 2, 3, 4, -1, 0]), (6, [0, 1, 2, 3, 4, 5, -1]), (1, [0, 1, 2, 3, 4, 5, 6])] : List (ℕ × List ℤ)) := by decide +kernel

lemma main7 (N : ℤ) :
    ((partitions 7).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum
      = ((7 : ℕ).factorial : ℤ) * N ^ 7 := by
  have e : ((partitions 7).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod))
      = ((partitions 7).map (fun t => (dim t, contents t))).map
        (fun p : ℕ × List ℤ => (p.1 : ℤ) ^ 2 * (p.2.map (fun c => N + c)).prod) := by
    rw [List.map_map]
    rfl
  rw [e, key7]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
    List.prod_nil, Nat.factorial]
  push_cast
  ring

lemma key8 : (partitions 8).map (fun t => (dim t, contents t)) =
    ([(1, [0, -1, -2, -3, -4, -5, -6, -7]), (7, [0, 1, -1, -2, -3, -4, -5, -6]), (20, [0, 1, -1, 0, -2, -3, -4, -5]), (28, [0, 1, -1, 0, -2, -1, -3, -4]), (14, [0, 1, -1, 0, -2, -1, -3, -2]), (21, [0, 1, 2, -1, -2, -3, -4, -5]), (64, [0, 1, 2, -1, 0, -2, -3, -4]), (70, [0, 1, 2, -1, 0, -2, -1, -3]), (56, [0, 1, 2, -1, 0, 1, -2, -3]), (42, [0, 1, 2, -1, 0, 1, -2, -1]), (35, [0, 1, 2, 3, -1, -2, -3, -4]), (90, [0, 1, 2, 3, -1, 0, -2, -3]), (56, [0, 1, 2, 3, -1, 0, -2, -1]), (70, [0, 1, 2, 3, -1, 0, 1, -2]), (14, [0, 1, 2, 3, -1, 0, 1, 2]), (35, [0, 1, 2, 3, 4, -1, -2, -3]), (64, [0, 1, 2, 3, 4, -1, 0, -2]), (28, [0, 1, 2, 3, 4, -1, 0, 1]), (21, [0, 1, 2, 3, 4, 5, -1, -2]), (20, [0, 1, 2, 3, 4, 5, -1, 0]), (7, [0, 1, 2, 3, 4, 5, 6, -1]), (1, [0, 1, 2, 3, 4, 5, 6, 7])] : List (ℕ × List ℤ)) := by decide +kernel

lemma main8 (N : ℤ) :
    ((partitions 8).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum
      = ((8 : ℕ).factorial : ℤ) * N ^ 8 := by
  have e : ((partitions 8).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod))
      = ((partitions 8).map (fun t => (dim t, contents t))).map
        (fun p : ℕ × List ℤ => (p.1 : ℤ) ^ 2 * (p.2.map (fun c => N + c)).prod) := by
    rw [List.map_map]
    rfl
  rw [e, key8]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
    List.prod_nil, Nat.factorial]
  push_cast
  ring

lemma key9 : (partitions 9).map (fun t => (dim t, contents t)) =
    ([(1, [0, -1, -2, -3, -4, -5, -6, -7, -8]), (8, [0, 1, -1, -2, -3, -4, -5, -6, -7]), (27, [0, 1, -1, 0, -2, -3, -4, -5, -6]), (48, [0, 1, -1, 0, -2, -1, -3, -4, -5]), (42, [0, 1, -1, 0, -2, -1, -3, -2, -4]), (28, [0, 1, 2, -1, -2, -3, -4, -5, -6]), (105, [0, 1, 2, -1, 0, -2, -3, -4, -5]), (162, [0, 1, 2, -1, 0, -2, -1, -3, -4]), (84, [0, 1, 2, -1, 0, -2, -1, -3, -2]), (120, [0, 1, 2, -1, 0, 1, -2, -3, -4]), (168, [0, 1, 2, -1, 0, 1, -2, -1, -3]), (42, [0, 1, 2, -1, 0, 1, -2, -1, 0]), (56, [0, 1, 2, 3, -1, -2, -3, -4, -5]), (189, [0, 1, 2, 3, -1, 0, -2, -3, -4]), (216, [0, 1, 2, 3, -1, 0, -2, -1, -3]), (216, [0, 1, 2, 3, -1, 0, 1, -2, -3]), (168, [0, 1, 2, 3, -1, 0, 1, -2, -1]), (84, [0, 1, 2, 3, -1, 0, 1, 2, -2]), (70, [0, 1, 2, 3, 4, -1, -2, -3, -4]), (189, [0, 1, 2, 3, 4, -1, 0, -2, -3]), (120, [0, 1, 2, 3, 4, -1, 0, -2, -1]), (162, [0, 1, 2, 3, 4, -1, 0, 1, -2]), (42, [0, 1, 2, 3, 4, -1, 0, 1, 2]), (56, [0, 1, 2, 3, 4, 5, -1, -2, -3]), (105, [0, 1, 2, 3, 4, 5, -1, 0, -2]), (48, [0, 1, 2, 3, 4, 5, -1, 0, 1]), (28, [0, 1, 2, 3, 4, 5, 6, -1, -2]), (27, [0, 1, 2, 3, 4, 5, 6, -1, 0]), (8, [0, 1, 2, 3, 4, 5, 6, 7, -1]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8])] : List (ℕ × List ℤ)) := by decide +kernel

lemma main9 (N : ℤ) :
    ((partitions 9).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum
      = ((9 : ℕ).factorial : ℤ) * N ^ 9 := by
  have e : ((partitions 9).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod))
      = ((partitions 9).map (fun t => (dim t, contents t))).map
        (fun p : ℕ × List ℤ => (p.1 : ℤ) ^ 2 * (p.2.map (fun c => N + c)).prod) := by
    rw [List.map_map]
    rfl
  rw [e, key9]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
    List.prod_nil, Nat.factorial]
  push_cast
  ring

lemma key10 : (partitions 10).map (fun t => (dim t, contents t)) =
    ([(1, [0, -1, -2, -3, -4, -5, -6, -7, -8, -9]), (9, [0, 1, -1, -2, -3, -4, -5, -6, -7, -8]), (35, [0, 1, -1, 0, -2, -3, -4, -5, -6, -7]), (75, [0, 1, -1, 0, -2, -1, -3, -4, -5, -6]), (90, [0, 1, -1, 0, -2, -1, -3, -2, -4, -5]), (42, [0, 1, -1, 0, -2, -1, -3, -2, -4, -3]), (36, [0, 1, 2, -1, -2, -3, -4, -5, -6, -7]), (160, [0, 1, 2, -1, 0, -2, -3, -4, -5, -6]), (315, [0, 1, 2, -1, 0, -2, -1, -3, -4, -5]), (288, [0, 1, 2, -1, 0, -2, -1, -3, -2, -4]), (225, [0, 1, 2, -1, 0, 1, -2, -3, -4, -5]), (450, [0, 1, 2, -1, 0, 1, -2, -1, -3, -4]), (252, [0, 1, 2, -1, 0, 1, -2, -1, -3, -2]), (210, [0, 1, 2, -1, 0, 1, -2, -1, 0, -3]), (84, [0, 1, 2, 3, -1, -2, -3, -4, -5, -6]), (350, [0, 1, 2, 3, -1, 0, -2, -3, -4, -5]), (567, [0, 1, 2, 3, -1, 0, -2, -1, -3, -4]), (300, [0, 1, 2, 3, -1, 0, -2, -1, -3, -2]), (525, [0, 1, 2, 3, -1, 0, 1, -2, -3, -4]), (768, [0, 1, 2, 3, -1, 0, 1, -2, -1, -3]), (210, [0, 1, 2, 3, -1, 0, 1, -2, -1, 0]), (300, [0, 1, 2, 3, -1, 0, 1, 2, -2, -3]), (252, [0, 1, 2, 3, -1, 0, 1, 2, -2, -1]), (126, [0, 1, 2, 3, 4, -1, -2, -3, -4, -5]), (448, [0, 1, 2, 3, 4, -1, 0, -2, -3, -4]), (525, [0, 1, 2, 3, 4, -1, 0, -2, -1, -3]), (567, [0, 1, 2, 3, 4, -1, 0, 1, -2, -3]), (450, [0, 1, 2, 3, 4, -1, 0, 1, -2, -1]), (288, [0, 1, 2, 3, 4, -1, 0, 1, 2, -2]), (42, [0, 1, 2, 3, 4, -1, 0, 1, 2, 3]), (126, [0, 1, 2, 3, 4, 5, -1, -2, -3, -4]), (350, [0, 1, 2, 3, 4, 5, -1, 0, -2, -3]), (225, [0, 1, 2, 3, 4, 5, -1, 0, -2, -1]), (315, [0, 1, 2, 3, 4, 5, -1, 0, 1, -2]), (90, [0, 1, 2, 3, 4, 5, -1, 0, 1, 2]), (84, [0, 1, 2, 3, 4, 5, 6, -1, -2, -3]), (160, [0, 1, 2, 3, 4, 5, 6, -1, 0, -2]), (75, [0, 1, 2, 3, 4, 5, 6, -1, 0, 1]), (36, [0, 1, 2, 3, 4, 5, 6, 7, -1, -2]), (35, [0, 1, 2, 3, 4, 5, 6, 7, -1, 0]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, -1]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])] : List (ℕ × List ℤ)) := by decide +kernel

lemma main10 (N : ℤ) :
    ((partitions 10).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum
      = ((10 : ℕ).factorial : ℤ) * N ^ 10 := by
  have e : ((partitions 10).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod))
      = ((partitions 10).map (fun t => (dim t, contents t))).map
        (fun p : ℕ × List ℤ => (p.1 : ℤ) ^ 2 * (p.2.map (fun c => N + c)).prod) := by
    rw [List.map_map]
    rfl
  rw [e, key10]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
    List.prod_nil, Nat.factorial]
  push_cast
  ring

end OMA.Aux406762

open OMA.Aux406762 in
theorem OMA.solution : type_of% @OMA.S_mo_406762.main := by
  intro r hr N
  interval_cases r
  · exact main0 N
  · exact main1 N
  · exact main2 N
  · exact main3 N
  · exact main4 N
  · exact main5 N
  · exact main6 N
  · exact main7 N
  · exact main8 N
  · exact main9 N
  · exact main10 N
