import Mathlib
import FormalConjectures.Paper.LatinSquare
import FormalConjectures.Paper.LatinTableau
import FormalConjectures.Paper.LennonPittelStableMatchings
import FormalConjectures.Wikipedia.LeinsterGroup
import FormalConjectures.Wikipedia.Lemoine
import FormalConjectures.Wikipedia.LinearArboricityConjecture
import FormalConjectures.Wikipedia.LittlewoodConjecture
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.ENNReal.Lemmas
set_option maxHeartbeats 40000

-- ANC R LatinSquare.oddOrderLeq9LatinSquareTransversal.R1
section

-- Credit: @marcusbuffett
namespace OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1
open LatinSquare

/-- The enumeration in orders seven and nine, after fixing the first row and column. -/
def H1 : Prop := ∀ (n : ℕ) [NeZero n], n ∈ ({7,9} : Finset ℕ) → ∀ L : LatinSquare n,
  (∀ i, L.mat 0 i = i) → (∀ i, L.mat i 0 = i) → ∃ σ, IsTransversal L σ

/-- Exhaustive base cases up to order five in the same normalization. -/
def H2 : Prop := ∀ (n : ℕ) [NeZero n], n ∈ ({1,3,5} : Finset ℕ) → ∀ L : LatinSquare n,
  (∀ i, L.mat 0 i = i) → (∀ i, L.mat i 0 = i) → ∃ σ, IsTransversal L σ

/-- Reindexing rows and columns normalizes any Latin square and transports transversals back. -/
def H3 : Prop := ∀ (n : ℕ) [NeZero n] (L : LatinSquare n), ∃ M : LatinSquare n,
  (∀ i, M.mat 0 i = i) ∧ (∀ i, M.mat i 0 = i) ∧
  ((∃ σ, IsTransversal M σ) → ∃ σ, IsTransversal L σ)
end OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1
end

-- ANC R LatinSquare.oddOrderLeq9LatinSquareTransversal.R1.H1.R1
section

/-! McKay, McLeod and Wanless, *The number of transversals in a Latin
square* (2006), Table 2. At order nine an arbitrary pair of rows
determines a derangement on nine columns. Relabelling columns and symbols
puts this derangement into one of eight cycle forms. Normalizing the first
column again preserves the marked row and transports transversals back.
The order-seven case has its own finite enumeration. -/
namespace OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1
open LatinSquare

/-- The order-seven transversal theorem. -/
def H1 : Prop := ∀ L : LatinSquare 7, ∃ σ, IsTransversal L σ

/-- At order nine, check reduced squares with one specified canonical row. -/
def H2 : Prop := ∀ (L : LatinSquare 9), (∀ j, L.mat 0 j=j) → (∀ i, L.mat i 0=i) →
  ∀ a : Fin 9, a≠0 → (∃ i : Fin 8, ∀ j, L.mat a j =
    (![![1, 2, 3, 4, 5, 6, 7, 8, 0],
    ![1, 2, 3, 4, 5, 6, 0, 8, 7],
    ![1, 2, 3, 4, 5, 0, 7, 8, 6],
    ![1, 2, 3, 4, 0, 6, 7, 8, 5],
    ![1, 2, 3, 4, 0, 6, 5, 8, 7],
    ![1, 2, 3, 0, 5, 6, 4, 8, 7],
    ![1, 2, 0, 4, 5, 3, 7, 8, 6],
    ![1, 2, 0, 4, 3, 6, 5, 8, 7]] : Fin 8 → Fin 9 → Fin 9) i j) → ∃ σ, IsTransversal L σ

theorem fourSlots (m : Multiset ℕ) (total : m.sum = 9) (large : ∀ x∈m, 2≤x)
    (kinds : Fin 8 → Multiset ℕ)
    (check : ∀ a b c d : Fin 10, a.val≠1 → b.val≠1 → c.val≠1 → d.val≠1 →
      a.val+b.val+c.val+d.val=9 →
      ∃ i, (([a.val,b.val,c.val,d.val].filter (· != 0) : List ℕ) : Multiset ℕ) = kinds i) :
    ∃ i, m = kinds i := by
  have weight (q : Multiset ℕ) (h : ∀ x∈q, 2≤x) : 2*q.card≤q.sum := by
    induction q using Multiset.induction_on with
    | empty => simp
    | cons x xs ih =>
      have a := h x (by simp)
      have b := ih (fun y hy => h y (by simp [hy]))
      simp only [Multiset.card_cons,Multiset.sum_cons]
      omega
  have len : m.card≤4 := by have := weight m large; omega
  let q := m.toList ++ List.replicate (4-m.card) 0
  have len4 : q.length=4 := by simp [q]; omega
  have sum4 : q.sum=9 := by simpa [q] using total
  have non (x) (hx : x∈q) : x≠1 := by
    rcases List.mem_append.mp hx with h | h
    · have e := large x (by simpa using h)
      omega
    · have := (List.mem_replicate.mp h).2
      omega
  have keep : q.filter (· != 0) = m.toList := by
    have h : m.toList.filter (· != 0) = m.toList := by
      apply List.filter_eq_self.mpr
      intro x hx
      have e := large x (by simpa using hx)
      simpa using (by omega : x ≠ 0)
    simp [q,List.filter_append,h]
  have fields (xs : List ℕ) (hlen : xs.length=4) : ∃ a b c d, xs=[a,b,c,d] := by
    match xs with
    | [a,b,c,d] => exact ⟨a,b,c,d,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp_all
  obtain ⟨a,b,c,d,shape⟩ := fields q len4
  rw [shape] at sum4 non keep
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at sum4
  have h := check ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩
    (non a (by simp)) (non b (by simp)) (non c (by simp)) (non d (by simp))
    (by change a+b+c+d=9; omega)
  obtain ⟨i,h⟩ := h
  exact ⟨i,by simpa only [keep,Multiset.coe_toList] using h⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem orderNine (nine : H2) (L : LatinSquare 9) (first : ∀ j, L.mat 0 j=j) :
    ∃ σ, IsTransversal L σ := by
  let rows : Fin 8 → Fin 9 → Fin 9 := ![![1, 2, 3, 4, 5, 6, 7, 8, 0],
    ![1, 2, 3, 4, 5, 6, 0, 8, 7],
    ![1, 2, 3, 4, 5, 0, 7, 8, 6],
    ![1, 2, 3, 4, 0, 6, 7, 8, 5],
    ![1, 2, 3, 4, 0, 6, 5, 8, 7],
    ![1, 2, 3, 0, 5, 6, 4, 8, 7],
    ![1, 2, 0, 4, 5, 3, 7, 8, 6],
    ![1, 2, 0, 4, 3, 6, 5, 8, 7]]
  let inv : Fin 8 → Fin 9 → Fin 9 := ![![8, 0, 1, 2, 3, 4, 5, 6, 7],
    ![6, 0, 1, 2, 3, 4, 5, 8, 7],
    ![5, 0, 1, 2, 3, 4, 8, 6, 7],
    ![4, 0, 1, 2, 3, 8, 5, 6, 7],
    ![4, 0, 1, 2, 3, 6, 5, 8, 7],
    ![3, 0, 1, 2, 6, 4, 5, 8, 7],
    ![2, 0, 1, 5, 3, 4, 8, 6, 7],
    ![2, 0, 1, 4, 3, 6, 5, 8, 7]]
  let kinds : Fin 8 → Multiset ℕ := ![({9} : Multiset ℕ), ({7, 2} : Multiset ℕ), ({6, 3} : Multiset ℕ), ({5, 4} : Multiset ℕ), ({5, 2, 2} : Multiset ℕ), ({4, 3, 2} : Multiset ℕ), ({3, 3, 3} : Multiset ℕ), ({3, 2, 2, 2} : Multiset ℕ)]
  let left : ∀ i j, inv i (rows i j)=j := by decide
  let right : ∀ i j, rows i (inv i j)=j := by decide
  let perms (i : Fin 8) : Equiv.Perm (Fin 9) := ⟨rows i, inv i, left i, right i⟩
  have ct : ∀ i, (perms i).cycleType = kinds i := by decide +kernel
  have partCheck : ∀ a b c d : Fin 10, a.val≠1 → b.val≠1 → c.val≠1 → d.val≠1 →
      a.val+b.val+c.val+d.val=9 →
      ∃ i, (([a.val,b.val,c.val,d.val].filter (· != 0) : List ℕ) : Multiset ℕ) = kinds i := by decide +kernel
  let f : Equiv.Perm (Fin 9) := Equiv.ofBijective (L.mat 1)
    ⟨L.row_injective 1,Finite.surjective_of_injective (L.row_injective 1)⟩
  have fixed (j : Fin 9) : f j ≠ j := by
    intro h
    have eq : L.mat 1 j = L.mat 0 j := h.trans (first j).symm
    exact (by decide : (1 : Fin 9) ≠ 0) (L.col_injective j eq)
  have supp : f.support = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    exact Equiv.Perm.mem_support.mpr (fixed j)
  have total : f.cycleType.sum = 9 := by rw [f.sum_cycleType,supp]; simp
  obtain ⟨k,typeEq⟩ := fourSlots f.cycleType total (fun _ h =>
    Equiv.Perm.two_le_of_mem_cycleType h) kinds partCheck
  have conj : IsConj f (perms k) := Equiv.Perm.isConj_iff_cycleType_eq.mpr (typeEq.trans (ct k).symm)
  obtain ⟨e,he⟩ := isConj_iff.mp conj
  let old0 := e.symm 0
  let row : Fin 9 ≃ Fin 9 := Equiv.ofBijective (fun i => e (L.mat i old0))
    ⟨e.injective.comp (L.col_injective old0),
      Finite.surjective_of_injective (e.injective.comp (L.col_injective old0))⟩
  let M : LatinSquare 9 := {
    mat := fun i j => e (L.mat (row.symm i) (e.symm j))
    row_injective := fun i => e.injective.comp ((L.row_injective (row.symm i)).comp e.symm.injective)
    col_injective := fun j => e.injective.comp ((L.col_injective (e.symm j)).comp row.symm.injective) }
  have r0 : row 0=0 := by
    change e (L.mat 0 (e.symm 0))=0
    rw [first,e.apply_symm_apply]
  have top (j : Fin 9) : M.mat 0 j=j := by
    change e (L.mat (row.symm 0) (e.symm j))=j
    rw [show row.symm 0=0 from row.symm_apply_eq.mpr r0.symm,first,e.apply_symm_apply]
  have side (i : Fin 9) : M.mat i 0=i := row.apply_symm_apply i
  have nonzero : row 1 ≠ 0 := fun h => (by decide : (1 : Fin 9) ≠ 0)
    (row.injective (h.trans r0.symm))
  have marked (j : Fin 9) : M.mat (row 1) j = rows k j := by
    change e (L.mat (row.symm (row 1)) (e.symm j)) = rows k j
    rw [row.symm_apply_apply]
    exact DFunLike.congr_fun he j
  obtain ⟨g,cols,syms⟩ := nine M top side (row 1) nonzero ⟨k,marked⟩
  refine ⟨fun i => e.symm (g (row i)),e.symm.injective.comp (cols.comp row.injective),?_⟩
  intro i j eq
  have h : M.mat (row i) (g (row i)) = M.mat (row j) (g (row j)) := by
    change e (L.mat (row.symm (row i)) _) = e (L.mat (row.symm (row j)) _)
    rw [row.symm_apply_apply,row.symm_apply_apply]
    exact congrArg e eq
  exact row.injective (syms h)
end OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1
end

-- BEGIN LatinSquare.oddOrderLeq9LatinSquareTransversal.R1.H1.R1.H1.R1
section

/-! Order-seven Latin squares normalized by the cycles of their second row. -/

namespace OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1_H1_R1

open LatinSquare

private theorem cycleCases (d : Equiv.Perm (Fin 7)) (hd : ∀ j, d j ≠ j) :
    ∃ k : Fin 4, d.cycleType = (![({7} : Multiset ℕ), {5, 2}, {4, 3}, {3, 2, 2}]) k := by
  have su : d.support = Finset.univ :=
    Finset.eq_univ_of_forall (fun j => Equiv.Perm.mem_support.mpr (hd j))
  have w : d.cycleType.sum = 7 := by rw [d.sum_cycleType, su]; simp
  let m := 2 ::ₘ d.cycleType
  have wm : m.sum = 9 := by simp [m, w]
  have hm (z : ℕ) (hz : z ∈ m) : 2 ≤ z := by
    rcases Multiset.mem_cons.mp hz with rfl | hz
    · exact le_rfl
    · exact Equiv.Perm.two_le_of_mem_cycleType hz
  let kinds : Fin 8 → Multiset ℕ :=
    ![{9}, {7, 2}, {6, 3}, {5, 4}, {5, 2, 2}, {4, 3, 2}, {3, 3, 3}, {3, 2, 2, 2}]
  have testKinds : ∀ a b c d : Fin 10, a.val ≠ 1 → b.val ≠ 1 → c.val ≠ 1 → d.val ≠ 1 →
      a.val + b.val + c.val + d.val = 9 →
      ∃ i, (([a.val, b.val, c.val, d.val].filter (· != 0) : List ℕ) : Multiset ℕ) =
        kinds i := by decide +kernel
  obtain ⟨k, h⟩ := OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1.fourSlots m wm hm kinds testKinds
  have inKind : 2 ∈ kinds k := h ▸ Multiset.mem_cons_self _ _
  have he : d.cycleType = (kinds k).erase 2 := by
    simpa [m] using congrArg (fun ys : Multiset ℕ => ys.erase 2) h
  fin_cases k
  · simp [kinds] at inKind
  · exact ⟨0, he⟩
  · simp [kinds] at inKind
  · simp [kinds] at inKind
  · exact ⟨1, he⟩
  · exact ⟨2, he⟩
  · simp [kinds] at inKind
  · exact ⟨3, he⟩

private theorem canonical
    (use : ∀ (k : Fin 4) (L : LatinSquare 7), (∀ j, L.mat 0 j = j) →
      (∀ i, L.mat i 0 = i) →
      (∀ j, L.mat 1 j = (![
        ![1, 2, 3, 4, 5, 6, 0],
    ![1, 2, 3, 4, 0, 6, 5],
    ![1, 2, 3, 0, 5, 6, 4],
    ![1, 2, 0, 4, 3, 6, 5]] : Fin 4 → Fin 7 → Fin 7) k j) →
      ∃ σ, IsTransversal L σ)
    (L : LatinSquare 7) : ∃ σ, IsTransversal L σ := by
  let rs : Fin 4 → Fin 7 → Fin 7 := ![
    ![1, 2, 3, 4, 5, 6, 0],
    ![1, 2, 3, 4, 0, 6, 5],
    ![1, 2, 3, 0, 5, 6, 4],
    ![1, 2, 0, 4, 3, 6, 5]]
  let vs : Fin 4 → Fin 7 → Fin 7 := ![
    ![6, 0, 1, 2, 3, 4, 5],
    ![4, 0, 1, 2, 3, 6, 5],
    ![3, 0, 1, 2, 6, 4, 5],
    ![2, 0, 1, 4, 3, 6, 5]]
  let il : ∀ k j, vs k (rs k j) = j := by decide +kernel
  let ir : ∀ k j, rs k (vs k j) = j := by decide +kernel
  let p (k : Fin 4) : Equiv.Perm (Fin 7) := ⟨rs k, vs k, il k, ir k⟩
  have types : ∀ k, (p k).cycleType =
      (![({7} : Multiset ℕ), {5, 2}, {4, 3}, {3, 2, 2}]) k := by decide +kernel
  have starts : ∀ k, rs k 0 = 1 := by decide +kernel
  let A : Fin 7 ≃ Fin 7 := Equiv.ofBijective (L.mat 0)
    ⟨L.row_injective 0, Finite.surjective_of_injective (L.row_injective 0)⟩
  let f : Fin 7 → Fin 7 := fun j => A.symm (L.mat 1 j)
  have hf : Function.Injective f := A.symm.injective.comp (L.row_injective 1)
  let d : Equiv.Perm (Fin 7) := Equiv.ofBijective f
    ⟨hf, Finite.surjective_of_injective hf⟩
  have hd (j : Fin 7) : d j ≠ j := by
    intro hj
    have hj' : A.symm (L.mat 1 j) = j := hj
    have hh : L.mat 1 j = L.mat 0 j := A.symm_apply_eq.mp hj'
    exact (by decide : (1 : Fin 7) ≠ 0) (L.col_injective j hh)
  obtain ⟨k, typ⟩ := cycleCases d hd
  obtain ⟨e, he⟩ := isConj_iff.mp
    (Equiv.Perm.isConj_iff_cycleType_eq.mpr (typ.trans (types k).symm))
  let s : Fin 7 ≃ Fin 7 := A.symm.trans e
  let r : Fin 7 ≃ Fin 7 := Equiv.ofBijective (fun i => s (L.mat i (e.symm 0)))
    ⟨s.injective.comp (L.col_injective (e.symm 0)),
      Finite.surjective_of_injective (s.injective.comp (L.col_injective (e.symm 0)))⟩
  let M : LatinSquare 7 := {
    mat := fun i j => s (L.mat (r.symm i) (e.symm j))
    row_injective := fun i => s.injective.comp ((L.row_injective (r.symm i)).comp e.symm.injective)
    col_injective := fun j => s.injective.comp ((L.col_injective (e.symm j)).comp r.symm.injective) }
  have rb (j : Fin 7) : s (L.mat 0 (e.symm j)) = j := by
    change e (A.symm (A (e.symm j))) = j
    rw [A.symm_apply_apply, e.apply_symm_apply]
  have mk (j : Fin 7) : s (L.mat 1 (e.symm j)) = rs k j :=
    DFunLike.congr_fun he j
  have r0 : r 0 = 0 := rb 0
  have r1 : r 1 = 1 := (mk 0).trans (starts k)
  have row0 (j : Fin 7) : M.mat 0 j = j := by
    change s (L.mat (r.symm 0) (e.symm j)) = j
    rw [r.symm_apply_eq.mpr r0.symm]
    exact rb j
  have col0 (i : Fin 7) : M.mat i 0 = i := r.apply_symm_apply i
  have row1 (j : Fin 7) : M.mat 1 j = rs k j := by
    change s (L.mat (r.symm 1) (e.symm j)) = rs k j
    rw [r.symm_apply_eq.mpr r1.symm]
    exact mk j
  obtain ⟨g, cg, sg⟩ := use k M row0 col0 row1
  refine ⟨fun i => e.symm (g (r i)), e.symm.injective.comp (cg.comp r.injective), ?_⟩
  intro i j h
  apply r.injective
  apply sg
  change s (L.mat (r.symm (r i)) (e.symm (g (r i)))) =
    s (L.mat (r.symm (r j)) (e.symm (g (r j))))
  simpa only [r.symm_apply_apply] using congrArg s h

def H1 : Prop :=
  ∀ L : LatinSquare 7, (∀ j, L.mat 0 j = j) → (∀ i, L.mat i 0 = i) →
    (∀ j, L.mat 1 j = (![1, 2, 3, 4, 5, 6, 0] : Fin 7 → Fin 7) j) →
    ∃ σ, IsTransversal L σ

def H2 : Prop :=
  ∀ L : LatinSquare 7, (∀ j, L.mat 0 j = j) → (∀ i, L.mat i 0 = i) →
    (∀ j, L.mat 1 j = (![1, 2, 3, 4, 0, 6, 5] : Fin 7 → Fin 7) j) →
    ∃ σ, IsTransversal L σ

def H3 : Prop :=
  ∀ L : LatinSquare 7, (∀ j, L.mat 0 j = j) → (∀ i, L.mat i 0 = i) →
    (∀ j, L.mat 1 j = (![1, 2, 3, 0, 5, 6, 4] : Fin 7 → Fin 7) j) →
    ∃ σ, IsTransversal L σ

def H4 : Prop :=
  ∀ L : LatinSquare 7, (∀ j, L.mat 0 j = j) → (∀ i, L.mat i 0 = i) →
    (∀ j, L.mat 1 j = (![1, 2, 0, 4, 3, 6, 5] : Fin 7 → Fin 7) j) →
    ∃ σ, IsTransversal L σ
end OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1_H1_R1
end
-- STEP LatinSquare.oddOrderLeq9LatinSquareTransversal.R1.H1.R1.H1.R1.H1
example : OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LatinSquare.oddOrderLeq9LatinSquareTransversal.R1.H1.R1.H1.R1.H1
-- STEP LatinSquare.oddOrderLeq9LatinSquareTransversal.R1.H1.R1.H1.R1.H2
example : OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LatinSquare.oddOrderLeq9LatinSquareTransversal.R1.H1.R1.H1.R1.H2
-- STEP LatinSquare.oddOrderLeq9LatinSquareTransversal.R1.H1.R1.H1.R1.H3
example : OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1_H1_R1.H3 := by
  unfold OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1_H1_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LatinSquare.oddOrderLeq9LatinSquareTransversal.R1.H1.R1.H1.R1.H3
-- STEP LatinSquare.oddOrderLeq9LatinSquareTransversal.R1.H1.R1.H1.R1.H4
example : OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1_H1_R1.H4 := by
  unfold OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1_H1_R1.H4
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LatinSquare.oddOrderLeq9LatinSquareTransversal.R1.H1.R1.H1.R1.H4
-- END LatinSquare.oddOrderLeq9LatinSquareTransversal.R1.H1.R1.H1.R1

-- BEGIN LatinTableau.SimpleGraph.LatinTableauConjecture.R1
section

/-!
Reduction LatinTableau.SimpleGraph.LatinTableauConjecture.R1: split by the shape of the diagram.

H1 is the rectangular case: the graph of an `a × b` rectangle (the rook's graph) is CDS-colourable.
With `s = min a b` and `t = max a b`, colour the cell `(i, j)` by `(i + j) mod t`. Each colour class
meets every line in the short direction once, so it has exactly `s` cells, and the colours below
`k` cover `s * min k t` cells. Conversely an independent set has at most one cell in each line of
the short direction, so `k` independent sets cover at most `min (k s, s t)` cells. This is the
classical Latin rectangle case of the conjecture, not progress on it.

H2 is the open remainder: Young diagrams that are not rectangles.
-/

namespace OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1

/-- The Latin Tableau Conjecture for rectangular diagrams. -/
def H1 : Prop :=
  ∀ (μ : YoungDiagram) (a b : ℕ), (∀ c : ℕ × ℕ, c ∈ μ ↔ c.1 < a ∧ c.2 < b) →
    μ.toSimpleGraph.CDSColorable

/-- The open remainder: diagrams that are not rectangles. -/
def H2 : Prop :=
  ∀ (μ : YoungDiagram), (¬ ∃ a b : ℕ, ∀ c : ℕ × ℕ, c ∈ μ ↔ c.1 < a ∧ c.2 < b) →
    μ.toSimpleGraph.CDSColorable
end OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1
end
-- STEP LatinTableau.SimpleGraph.LatinTableauConjecture.R1.H1
example : OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1.H1 := by
  unfold OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LatinTableau.SimpleGraph.LatinTableauConjecture.R1.H1
-- END LatinTableau.SimpleGraph.LatinTableauConjecture.R1

-- BEGIN LeinsterGroup.infinitely_many_leinster_groups.R1
section

/-!
# Infinitely many Mersenne primes implies infinitely many Leinster groups

`H1` (known, Euclid): `2^p - 1` prime implies `2^(p-1) (2^p - 1)` perfect.
`H2` (open core): the Mersenne prime conjecture, `{p | 2 ^ p - 1 prime}` is infinite.
Sketch: Euclid gives the perfect number `2 ^ (p - 1) * (2 ^ p - 1)`; the cyclic group of
perfect order is Leinster (Leinster 2001), and these orders are unbounded.
-/

namespace OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R1

open ArithmeticFunction

/-- Euclid: a Mersenne prime `2^p - 1` gives the even perfect number `2^(p-1) (2^p - 1)`. -/
def H1 : Prop :=
  ∀ p : ℕ, (2 ^ p - 1).Prime → Nat.Perfect (2 ^ (p - 1) * (2 ^ p - 1))

/-- The Mersenne prime conjecture: infinitely many exponents `p` make `2^p - 1` prime. -/
def H2 : Prop :=
  {p : ℕ | (2 ^ p - 1).Prime}.Infinite

theorem subset_pow_eq_one {G : Type*} [Group G] (H : Subgroup G) [Finite H] :
    ((H : Set G)) ⊆ {a : G | a ^ Nat.card H = 1} := by
  intro x hx
  show x ^ Nat.card H = 1
  have h1 : (⟨x, hx⟩ : H) ^ Nat.card H = 1 := pow_card_eq_one'
  exact congrArg Subtype.val h1

theorem card_pow_set_le {G : Type*} [Group G] [Fintype G] [IsCyclic G] {n : ℕ} (hn : 0 < n) :
    Set.ncard {a : G | a ^ n = 1} ≤ n := by
  classical
  have e : {a : G | a ^ n = 1} = ↑(Finset.univ.filter (fun a : G => a ^ n = 1)) := by
    ext a
    simp
  rw [e, Set.ncard_coe_finset]
  exact IsCyclic.card_pow_eq_one_le hn

theorem eq_of_card_eq {G : Type*} [Group G] [Fintype G] [IsCyclic G] (H K : Subgroup G)
    (h : Nat.card H = Nat.card K) : H = K := by
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hS : ∀ L : Subgroup G, Nat.card L = Nat.card H →
      (L : Set G) = {a : G | a ^ Nat.card H = 1} := by
    intro L hL
    have hsub : (L : Set G) ⊆ {a : G | a ^ Nat.card H = 1} := by
      rw [← hL]
      exact subset_pow_eq_one L
    apply Set.eq_of_subset_of_ncard_le hsub
    have e : (L : Set G).ncard = Nat.card L := (Nat.card_coe_set_eq (L : Set G)).symm
    rw [e, hL]
    exact card_pow_set_le hpos
  apply SetLike.coe_injective
  rw [hS H rfl, hS K h.symm]

/-- Cyclic groups of perfect order are Leinster. -/
theorem cyclic_leinster (G : Type*) [Group G] [Fintype G] [IsCyclic G]
    (hp : Nat.Perfect (Fintype.card G)) : LeinsterGroup.IsLeinster G := by
  classical
  obtain ⟨hsum, hpos⟩ : (∑ i ∈ Nat.properDivisors (Fintype.card G), i = Fintype.card G) ∧
      0 < Fintype.card G := hp
  have hdiv : ∑ i ∈ Nat.divisors (Fintype.card G), i = 2 * Fintype.card G := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, hsum]
    omega
  unfold LeinsterGroup.IsLeinster
  rw [← hdiv]
  refine Finset.sum_bij (fun H _ => Nat.card H.1) ?_ ?_ ?_ ?_
  · intro H _
    refine Nat.mem_divisors.2 ⟨?_, hpos.ne'⟩
    rw [← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card H.1
  · intro H₁ _ H₂ _ h
    exact Subtype.ext (eq_of_card_eq H₁.1 H₂.1 h)
  · intro d hd
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.1 hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hpos
    have htot : 0 < Nat.totient d := Nat.totient_pos.2 hdpos
    have hcard := IsCyclic.card_orderOf_eq_totient hdvd
    have hne : 0 < (Finset.univ.filter (fun a : G => orderOf a = d)).card := by
      rw [hcard]
      exact htot
    obtain ⟨a, ha⟩ := Finset.card_pos.1 hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hnorm : (Subgroup.zpowers a).Normal := inferInstance
    refine ⟨⟨Subgroup.zpowers a, hnorm⟩, Finset.mem_univ _, ?_⟩
    show Nat.card (Subgroup.zpowers a) = d
    rw [Nat.card_zpowers, ha]
  · intro H _
    rfl

/-- Euclid: `2 ^ k * (2 ^ (k + 1) - 1)` is perfect when `2 ^ (k + 1) - 1` is prime. -/
theorem euclid_perfect (k : ℕ) (hq : (2 ^ (k + 1) - 1).Prime) :
    Nat.Perfect (2 ^ k * (2 ^ (k + 1) - 1)) := by
  have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  have hodd : Odd (2 ^ (k + 1) - 1) := by
    rw [Nat.odd_iff]
    have : 2 ^ (k + 1) % 2 = 0 := by simp [Nat.pow_mod]
    omega
  have hcop : Nat.Coprime (2 ^ k) (2 ^ (k + 1) - 1) :=
    (Nat.Coprime.pow_left k ((Nat.coprime_two_left).2 hodd))
  have hpos : 0 < 2 ^ k * (2 ^ (k + 1) - 1) := Nat.mul_pos (by positivity) hq.pos
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, ← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_apply_prime_pow Nat.prime_two,
    sigma_one_apply, hq.sum_divisors, Nat.geomSum_eq (le_refl 2)]
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [Nat.sub_add_cancel h1]
  simp only [Nat.add_one_sub_one, Nat.div_one]
  rw [h2]
  ring

/-- `H1` holds (so its step closes at once). -/
theorem H1_holds : H1 := by
  intro p hp
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h; exact absurd hp (by norm_num)
    · omega⟩
  simpa using euclid_perfect k hp
end OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R1
end
-- STEP LeinsterGroup.infinitely_many_leinster_groups.R1.H1
example : OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R1.H1 := by
  unfold OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LeinsterGroup.infinitely_many_leinster_groups.R1.H1
-- END LeinsterGroup.infinitely_many_leinster_groups.R1

-- BEGIN Lemoine.lemoine_conjecture_extension.R1
section

-- Reduction Lemoine.lemoine_conjecture_extension.R1 of Lemoine's conjecture — Kiltinen–Young extension
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Lemoine.lemoine_conjecture_extension: a kernel-checkable initial range, and the open rest

* `H1`: every odd `n > 8` is `p + 2q` with odd primes `p, q, r, s` and `2 + pq = 2^a + r`, `2p + q = 2^b + s`, for `n ≤ 1008`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1008`. This is the open conjecture.
-/

namespace OMA.R_Lemoine_lemoine_conjecture_extension_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 < n → Odd n → n ≤ 1008 →
    ∃ (p q r s a b : ℕ), Lemoine.OddPrime p ∧ Lemoine.OddPrime q ∧ Lemoine.OddPrime r ∧ Lemoine.OddPrime s ∧
    p + 2 * q = n ∧ 2 + p * q = 2 ^ a + r ∧ 2 * p + q = 2 ^ b + s

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 < n → Odd n → 1008 < n →
    ∃ (p q r s a b : ℕ), Lemoine.OddPrime p ∧ Lemoine.OddPrime q ∧ Lemoine.OddPrime r ∧ Lemoine.OddPrime s ∧
    p + 2 * q = n ∧ 2 + p * q = 2 ^ a + r ∧ 2 * p + q = 2 ^ b + s
end OMA.R_Lemoine_lemoine_conjecture_extension_R1
end
-- STEP Lemoine.lemoine_conjecture_extension.R1.H1
example : OMA.R_Lemoine_lemoine_conjecture_extension_R1.H1 := by
  unfold OMA.R_Lemoine_lemoine_conjecture_extension_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Lemoine.lemoine_conjecture_extension.R1.H1
-- END Lemoine.lemoine_conjecture_extension.R1

-- BEGIN LennonPittel.lennon_pittel_conjecture.R1
section

open MeasureTheory Filter
open scoped Topology ENNReal
-- Conditional reduction by @harshshah1618.
-- H2 is unproved and stronger than the original conjecture.
-- The implication is Markov's inequality applied to the reciprocal count.
namespace OMA.R_LennonPittel_lennon_pittel_conjecture_R1

lemma lower_tail_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) (M ε : ℝ) (hε : 0 < ε) (hf : ∀ x, 0 < f x)
    (hm : AEMeasurable (fun x => ENNReal.ofReal (M / f x)) μ) :
    μ {x | f x < ε * M} ≤ ENNReal.ofReal ε * ∫⁻ x, ENNReal.ofReal (M / f x) ∂μ := by
  have he0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  calc
    μ {x | f x < ε * M} ≤ μ {x | (ENNReal.ofReal ε)⁻¹ ≤ ENNReal.ofReal (M / f x)} := by
      apply measure_mono
      intro x hx
      change f x < ε * M at hx
      rw [← ENNReal.ofReal_inv_of_pos hε]
      apply ENNReal.ofReal_le_ofReal
      apply (le_div_iff₀ (hf x)).mpr
      have hh : f x / ε < M := (div_lt_iff₀ hε).mpr (by simpa only [mul_comm] using hx)
      simpa only [div_eq_mul_inv, mul_comm] using hh.le
    _ ≤ (∫⁻ x, ENNReal.ofReal (M / f x) ∂μ) / (ENNReal.ofReal ε)⁻¹ :=
      meas_ge_le_lintegral_div hm (by simp) (by simpa using he0)
    _ = ENNReal.ofReal ε * ∫⁻ x, ENNReal.ofReal (M / f x) ∂μ := by
      rw [div_eq_mul_inv, inv_inv, mul_comm]

/-- Every complete strict preference profile has a stable complete matching. -/
def H1 : Prop := ∀ n (p : StableMarriage.Profile n), 0 < StableMarriage.numStableMatchings p

/-- A uniform normalized reciprocal-moment bound: the unresolved quantitative step. -/
def H2 : Prop := ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n,
  (∫⁻ p : StableMarriage.Profile n,
    ENNReal.ofReal (StableMarriage.expectedNumStableMatchings n /
      (StableMarriage.numStableMatchings p : ℝ)) ∂(StableMarriage.uniformProfile n).toMeasure) ≤ C
end OMA.R_LennonPittel_lennon_pittel_conjecture_R1
end
-- STEP LennonPittel.lennon_pittel_conjecture.R1.H1
example : OMA.R_LennonPittel_lennon_pittel_conjecture_R1.H1 := by
  unfold OMA.R_LennonPittel_lennon_pittel_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LennonPittel.lennon_pittel_conjecture.R1.H1
-- END LennonPittel.lennon_pittel_conjecture.R1

-- ANC R LennonPittel.lennon_pittel_conjecture.R2
section


-- Reduction LennonPittel.lennon_pittel_conjecture.R2 of Lennon–Pittel conjecture on random stable matchings
-- Credit: @tatashbar
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1: Gale–Shapley existence (same statement as R1.H1; true, not yet formalized).
-- H2: bounded second-moment ratio, a published theorem of Lennon–Pittel (2009), not open.
-- H3: uniformly bounded variance of log S_n, the open concentration core. Stronger than strictly
--     needed, supported by numerics (sd(log S_n) ≈ 0.46–0.61 for n ≤ 400, decreasing in n).
-- main: Paley–Zygmund (from H2) locates E[log S_n] within O(1) of log E[S_n];
--     Chebyshev (from H3) then bounds the lower tail by V / (log(1/ε_n) - O(1))^2 → 0.

open MeasureTheory Filter
open scoped Topology ENNReal

namespace OMA.R_LennonPittel_lennon_pittel_conjecture_R2

/-- Paley–Zygmund at level `M/2`, proved with a pointwise AM-GM bound (no Cauchy–Schwarz). -/
lemma pz_half {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Finite α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ) (hf : ∀ x, 1 ≤ f x) (C : ℝ)
    (hC : ∫ x, f x ^ 2 ∂μ ≤ C * (∫ x, f x ∂μ) ^ 2) :
    0 < C ∧ 1 / (4 * C) ≤ μ.real {x | (∫ y, f y ∂μ) / 2 ≤ f x} := by
  set M := ∫ y, f y ∂μ with hMdef
  have hM1 : 1 ≤ M := by
    have : ∫ _y : α, (1 : ℝ) ∂μ ≤ M :=
      integral_mono (Integrable.of_finite) (Integrable.of_finite) hf
    simpa using this
  have hM : 0 < M := by linarith
  have hsq1 : 1 ≤ ∫ x, f x ^ 2 ∂μ := by
    have : ∫ _y : α, (1 : ℝ) ∂μ ≤ ∫ x, f x ^ 2 ∂μ :=
      integral_mono (Integrable.of_finite) (Integrable.of_finite)
        (fun x => by have := hf x; nlinarith)
    simpa using this
  have hCpos : 0 < C := by
    by_contra! h
    have : C * M ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)
    linarith
  refine ⟨hCpos, ?_⟩
  set A := {x | M / 2 ≤ f x} with hA
  set lam := 2 * C * M with hlam
  have hlam_pos : 0 < lam := by positivity
  -- pointwise: f ≤ M/2 + f^2/(2 lam) + (lam/2) 1_A
  have hpt : ∀ x, f x ≤ M / 2 + f x ^ 2 / (2 * lam) + A.indicator (fun _ => lam / 2) x := by
    intro x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      have h1 : f x ≤ f x ^ 2 / (2 * lam) + lam / 2 := by
        rw [div_add' _ _ _ (by positivity : (2 * lam) ≠ 0)]
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (f x - lam)]
      linarith
    · rw [Set.indicator_of_notMem hx]
      have : f x < M / 2 := by simpa [hA] using hx
      have : 0 ≤ f x ^ 2 / (2 * lam) := by positivity
      linarith
  have hint : M ≤ M / 2 + (∫ x, f x ^ 2 ∂μ) / (2 * lam) + lam / 2 * μ.real A := by
    have h := integral_mono (μ := μ) (Integrable.of_finite) (Integrable.of_finite) hpt
    rw [integral_add (Integrable.of_finite) (Integrable.of_finite),
      integral_add (Integrable.of_finite) (Integrable.of_finite), integral_const,
      integral_div, integral_indicator_const _ ((Set.toFinite _).measurableSet)] at h
    simpa [smul_eq_mul, mul_comm] using h
  have h2 : (∫ x, f x ^ 2 ∂μ) / (2 * lam) ≤ M / 4 := by
    rw [div_le_iff₀ (by positivity)]
    calc ∫ x, f x ^ 2 ∂μ ≤ C * M ^ 2 := hC
      _ = M / 4 * (2 * lam) := by rw [hlam]; ring
  have h3 : M / 4 ≤ C * M * μ.real A := by
    have : lam / 2 * μ.real A = C * M * μ.real A := by rw [hlam]; ring
    linarith
  rw [div_le_iff₀ (by positivity)]
  have : M / 4 ≤ M * (μ.real A * (4 * C)) / 4 := by
    calc M / 4 ≤ C * M * μ.real A := h3
      _ = M * (μ.real A * (4 * C)) / 4 := by ring
  have h4 : M * 1 ≤ M * (μ.real A * (4 * C)) := by linarith
  exact le_of_mul_le_mul_left h4 hM

/-- Chebyshev, in the form we need. -/
lemma cheb {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Finite α]
    (μ : Measure α) [IsProbabilityMeasure μ] (g : α → ℝ) (L t : ℝ) (ht : 0 < t) :
    μ.real {x | t ≤ |g x - L|} ≤ (∫ x, (g x - L) ^ 2 ∂μ) / t ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have hpt : ∀ x, {x | t ≤ |g x - L|}.indicator (fun _ => t ^ 2) x ≤ (g x - L) ^ 2 := by
    intro x
    by_cases hx : x ∈ {x | t ≤ |g x - L|}
    · rw [Set.indicator_of_mem hx]
      have : t ≤ |g x - L| := hx
      have := pow_le_pow_left₀ ht.le this 2
      simpa [sq_abs] using this
    · rw [Set.indicator_of_notMem hx]; positivity
  have h := integral_mono (μ := μ) (Integrable.of_finite) (Integrable.of_finite) hpt
  rw [integral_indicator_const _ ((Set.toFinite _).measurableSet)] at h
  simpa [smul_eq_mul, mul_comm] using h

/-- The abstract tail bound: a uniform second-moment ratio and a uniform log-variance bound
give a lower-tail bound depending only on `C`, `V`, `ε`. -/
lemma tail_bound {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Finite α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ) (hf : ∀ x, 1 ≤ f x) (C V : ℝ)
    (hC : ∫ x, f x ^ 2 ∂μ ≤ C * (∫ x, f x ∂μ) ^ 2)
    (hV : ∫ x, (Real.log (f x) - ∫ y, Real.log (f y) ∂μ) ^ 2 ∂μ ≤ V)
    (ε : ℝ) (hε : 0 < ε) (hs : 0 < -Real.log (2 * ε) - (Real.sqrt (8 * C * V) + 1)) :
    μ.real {x | f x < ε * ∫ y, f y ∂μ} ≤
      V / (-Real.log (2 * ε) - (Real.sqrt (8 * C * V) + 1)) ^ 2 := by
  set M := ∫ y, f y ∂μ with hMdef
  set L := ∫ y, Real.log (f y) ∂μ with hLdef
  set t0 := Real.sqrt (8 * C * V) + 1 with ht0
  set s := -Real.log (2 * ε) - t0 with hsdef
  obtain ⟨hCpos, hPZ⟩ := pz_half μ f hf C hC
  have hM1 : 1 ≤ M := by
    have : ∫ _y : α, (1 : ℝ) ∂μ ≤ M :=
      integral_mono (Integrable.of_finite) (Integrable.of_finite) hf
    simpa using this
  have hV0 : 0 ≤ V := le_trans (integral_nonneg (fun _ => sq_nonneg _)) hV
  have ht0pos : 0 < t0 := by positivity
  have ht0sq : 8 * C * V < t0 ^ 2 := by
    have h := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 8 * C * V)
    have h0 := Real.sqrt_nonneg (8 * C * V)
    rw [ht0]; nlinarith
  -- Chebyshev at t0: small mass
  have hcheb0 := cheb μ (fun x => Real.log (f x)) L t0 ht0pos
  have hsmall : μ.real {x | t0 ≤ |Real.log (f x) - L|} < μ.real {x | M / 2 ≤ f x} := by
    calc μ.real {x | t0 ≤ |Real.log (f x) - L|} ≤ V / t0 ^ 2 := hcheb0.trans
            (div_le_div_of_nonneg_right hV (by positivity))
      _ < 1 / (4 * C) := by
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
      _ ≤ _ := hPZ
  -- so some x with M/2 ≤ f x has |log f x - L| < t0
  have hloc : Real.log (M / 2) < L + t0 := by
    by_contra! hcon
    have hsub : {x | M / 2 ≤ f x} ⊆ {x | t0 ≤ |Real.log (f x) - L|} := by
      intro x hx
      have hx' : M / 2 ≤ f x := hx
      have : Real.log (M / 2) ≤ Real.log (f x) :=
        Real.log_le_log (by positivity) hx'
      show t0 ≤ |Real.log (f x) - L|
      rw [abs_of_nonneg (by linarith)]; linarith
    exact absurd (measureReal_mono hsub) (not_le.mpr hsmall)
  -- the bad event sits inside a Chebyshev event at level s
  have hsub : {x | f x < ε * M} ⊆ {x | s ≤ |Real.log (f x) - L|} := by
    intro x hx
    have hx' : f x < ε * M := hx
    have hfx : 0 < f x := by linarith [hf x]
    have hlog : Real.log (f x) < Real.log (ε * M) := Real.log_lt_log hfx hx'
    have hsplit : Real.log (ε * M) = Real.log (2 * ε) + Real.log (M / 2) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; ring
    show s ≤ |Real.log (f x) - L|
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [hsdef]; linarith
  calc μ.real {x | f x < ε * M} ≤ μ.real {x | s ≤ |Real.log (f x) - L|} := measureReal_mono hsub
    _ ≤ (∫ x, (Real.log (f x) - L) ^ 2 ∂μ) / s ^ 2 := cheb μ _ L s hs
    _ ≤ V / s ^ 2 := div_le_div_of_nonneg_right hV (by positivity)

open StableMarriage

/-- Every complete strict preference profile has a stable complete matching (Gale–Shapley).
Same statement as `LennonPittel.lennon_pittel_conjecture.R1.H1`. -/
def H1 : Prop := ∀ n (p : StableMarriage.Profile n), 0 < StableMarriage.numStableMatchings p

/-- Bounded second-moment ratio, `E[S_n^2] ≤ C E[S_n]^2` for all `n`.
This is a theorem of Lennon and Pittel (CPC 18 (2009), 371–421): `E[S_n^2]/E[S_n]^2 → 1 + e^{-1}/2`. -/
def H2 : Prop := ∃ C : ℝ, ∀ n,
  ∫ p, (StableMarriage.numStableMatchings p : ℝ) ^ 2 ∂(StableMarriage.uniformProfile n).toMeasure ≤
    C * StableMarriage.expectedNumStableMatchings n ^ 2

/-- The open core: `log S_n` has uniformly bounded variance (concentration of `log S_n`). -/
def H3 : Prop := ∃ V : ℝ, ∀ n,
  ∫ p, (Real.log (StableMarriage.numStableMatchings p) -
      ∫ q, Real.log (StableMarriage.numStableMatchings q) ∂(StableMarriage.uniformProfile n).toMeasure) ^ 2
    ∂(StableMarriage.uniformProfile n).toMeasure ≤ V
end OMA.R_LennonPittel_lennon_pittel_conjecture_R2
end

-- BEGIN LennonPittel.lennon_pittel_conjecture.R2.H2.R1
section

/-! Split of R2.H2 into the first-moment lower bound and the second-moment upper bound. -/

-- Reduction LennonPittel.lennon_pittel_conjecture.R2.H2.R1 of step LennonPittel.lennon_pittel_conjecture.R2.H2
-- Credit: @tatashbar
-- Both hypotheses are published theorems, from two different papers with independent proofs:
-- H1 is the first-moment lower bound (Pittel 1989), H2 the second-moment upper bound
-- (Lennon–Pittel 2009). The normalization (n+2) log(n+2) avoids small-n cases.

namespace OMA.R_LennonPittel_lennon_pittel_conjecture_R2_H2_R1

/-- First-moment lower bound of order `n log n` (Pittel 1989: `E[S_n] ~ e⁻¹ n ln n`; together with
`E[S_n] ≥ 1` for every `n` this gives a uniform constant). -/
def H1 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
  c * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ≤ StableMarriage.expectedNumStableMatchings n

/-- Second-moment upper bound of order `(n log n)^2` (Lennon–Pittel 2009:
`E[S_n^2] ~ (e⁻² + e⁻³/2) (n ln n)^2`). -/
def H2 : Prop := ∃ K : ℝ, ∀ n : ℕ,
  ∫ p, (StableMarriage.numStableMatchings p : ℝ) ^ 2 ∂(StableMarriage.uniformProfile n).toMeasure ≤
    K * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2
end OMA.R_LennonPittel_lennon_pittel_conjecture_R2_H2_R1
end
-- STEP LennonPittel.lennon_pittel_conjecture.R2.H2.R1.H1
example : OMA.R_LennonPittel_lennon_pittel_conjecture_R2_H2_R1.H1 := by
  unfold OMA.R_LennonPittel_lennon_pittel_conjecture_R2_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LennonPittel.lennon_pittel_conjecture.R2.H2.R1.H1
-- END LennonPittel.lennon_pittel_conjecture.R2.H2.R1

-- BEGIN LennonPittel.lennon_pittel_conjecture.R3
section

-- Port of Bo Cowgill's lower-tail criterion, used under Apache-2.0.
-- https://github.com/bocowgill/lennon-pittel/tree/cf950d059659
-- His proof gives both the upper bound on the mean and a lower scale for
-- the random count, with constants allowed to depend on the probability loss.

open Filter MeasureTheory StableMarriage
open scoped Topology ENNReal

namespace OMA.R_LennonPittel_lennon_pittel_conjecture_R3

def H1 : Prop := ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
  expectedNumStableMatchings n ≤ C * ((n : ℝ) * Real.log n)

def H2 : Prop := ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
  ENNReal.ofReal (1 - δ) ≤ (uniformProfile n).toMeasure
    {p | c * ((n : ℝ) * Real.log n) ≤ (numStableMatchings p : ℝ)}
end OMA.R_LennonPittel_lennon_pittel_conjecture_R3
end
-- STEP LennonPittel.lennon_pittel_conjecture.R3.H1
example : OMA.R_LennonPittel_lennon_pittel_conjecture_R3.H1 := by
  unfold OMA.R_LennonPittel_lennon_pittel_conjecture_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LennonPittel.lennon_pittel_conjecture.R3.H1
-- END LennonPittel.lennon_pittel_conjecture.R3

-- BEGIN LennonPittel.lennon_pittel_conjecture.R3.H2.R1
section

/-! Port of Bo Cowgill’s lower-tail criterion in bocowgill/lennon-pittel
at cf950d059659, Apache-2.0. Rank-order sampling identifies the discrete law
with independently uniform scores. A centered incidence count in score space
then suffices by the second-moment inequality. -/
-- Credit: @marcusbuffett

open Filter MeasureTheory Set StableMarriage
open scoped ENNReal Topology

namespace OMA.R_LennonPittel_lennon_pittel_conjecture_R3_H2_R1
theorem measure_tail_ge_of_centeredMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S T M : Ω → ℝ}
    (hTS : ∀ x, T x ≤ S x) (hT : Measurable T) (hM : Measurable M)
    {a d δ : ℝ} (ha : 0 < a) (hd : 0 < d) (hδ : 0 < δ) (hδ' : δ < 1)
    (hcenter : ENNReal.ofReal (1 - δ / 2) ≤ μ {x | d * a ≤ M x})
    (hmoment : (∫⁻ x, ENNReal.ofReal (((T x - M x) / a) ^ 2) ∂μ) ≤ ENNReal.ofReal ((δ / 2) * (d / 2) ^ 2)) :
    ENNReal.ofReal (1 - δ) ≤ μ {x | (d / 2) * a ≤ S x} := by
  let f (x : Ω) := ENNReal.ofReal (((T x - M x) / a) ^ 2)
  let G := {x | (d / 2) * a ≤ S x}
  let E := {x | ENNReal.ofReal ((d / 2) ^ 2) ≤ f x}
  have hf : Measurable f := by unfold f; fun_prop
  have hpos : 0 < (d / 2) ^ 2 := by positivity
  have hE : μ E ≤ ENNReal.ofReal (δ / 2) := by
    calc
      _ ≤ (∫⁻ x, ENNReal.ofReal (((T x - M x) / a) ^ 2) ∂μ) / ENNReal.ofReal ((d / 2) ^ 2) :=
        meas_ge_le_lintegral_div hf.aemeasurable (ENNReal.ofReal_pos.mpr hpos).ne'
          ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((δ / 2) * (d / 2) ^ 2) / ENNReal.ofReal ((d / 2) ^ 2) :=
        ENNReal.div_le_div_right hmoment _
      _ = _ := by
        rw [← ENNReal.ofReal_div_of_pos hpos, mul_div_cancel_right₀ _ hpos.ne']
  have hcover : {x | d * a ≤ M x} ⊆ G ∪ E := by
    intro x hx
    by_cases hg : x ∈ G
    · exact Or.inl hg
    · right
      have hs : S x < (d / 2) * a := lt_of_not_ge hg
      have hdif : (T x - M x) / a ≤ -(d / 2) := by
        apply (div_le_iff₀ ha).2
        linarith [hTS x, (show d * a ≤ M x from hx)]
      apply ENNReal.ofReal_le_ofReal
      calc
        (d / 2) ^ 2 ≤ (-((T x - M x) / a)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = _ := by ring
  have hbound : ENNReal.ofReal (1 - δ / 2) ≤ μ G + ENNReal.ofReal (δ / 2) :=
    hcenter.trans ((measure_mono hcover).trans
      ((measure_union_le G E).trans (add_le_add le_rfl hE)))
  have hfin := measure_ne_top μ G
  have hR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) hbound
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - δ / 2),
    ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ δ / 2)] at hR
  change ENNReal.ofReal (1 - δ) ≤ μ G
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (by linarith)


/-- The finite rank model and independent continuous scores give the same count tails. -/
def H1 : Prop :=
  let Ω (n : ℕ) := (Fin n ⊕ Fin n) → Fin n → ℝ
  let μ (n : ℕ) : Measure (Ω n) := Measure.pi fun _ : Fin n ⊕ Fin n ↦
    Measure.pi fun _ : Fin n ↦ volume.restrict (Icc (0 : ℝ) 1)
  let S (n : ℕ) (x : Ω n) := Nat.card {m : Matching n // ∀ i j, ¬
    (m i ≠ j ∧ x (.inl i) j < x (.inl i) (m i) ∧ x (.inr j) i < x (.inr j) (m.symm j))}
  ∀ n : ℕ, ∀ t : ℝ, μ n {x | t ≤ (S n x : ℝ)} =
    (uniformProfile n).toMeasure {p | t ≤ (numStableMatchings p : ℝ)}

/-- A score-space subcount with a large center and small normalized squared deviation. -/
def H2 : Prop :=
  let Ω (n : ℕ) := (Fin n ⊕ Fin n) → Fin n → ℝ
  let μ (n : ℕ) : Measure (Ω n) := Measure.pi fun _ : Fin n ⊕ Fin n ↦
    Measure.pi fun _ : Fin n ↦ volume.restrict (Icc (0 : ℝ) 1)
  let S (n : ℕ) (x : Ω n) := Nat.card {m : Matching n // ∀ i j, ¬
    (m i ≠ j ∧ x (.inl i) j < x (.inl i) (m i) ∧ x (.inr j) i < x (.inr j) (m.symm j))}
  ∀ η : ℝ, 0 < η → ∃ d : ℝ, 0 < d ∧ ∀ e : ℝ, 0 < e →
    ∃ T M : ∀ n : ℕ, Ω n → ℝ, (∀ n, Measurable (T n)) ∧ (∀ n, Measurable (M n)) ∧
      (∀ n x, T n x ≤ (S n x : ℝ)) ∧ ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (1 - η) ≤ μ n {x | d * ((n : ℝ) * Real.log n) ≤ M n x} ∧
      (∫⁻ x, ENNReal.ofReal (((T n x - M n x) / ((n : ℝ) * Real.log n)) ^ 2) ∂(μ n))
        ≤ ENNReal.ofReal e
end OMA.R_LennonPittel_lennon_pittel_conjecture_R3_H2_R1
end
-- STEP LennonPittel.lennon_pittel_conjecture.R3.H2.R1.H1
example : OMA.R_LennonPittel_lennon_pittel_conjecture_R3_H2_R1.H1 := by
  unfold OMA.R_LennonPittel_lennon_pittel_conjecture_R3_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LennonPittel.lennon_pittel_conjecture.R3.H2.R1.H1
-- END LennonPittel.lennon_pittel_conjecture.R3.H2.R1

-- BEGIN LinearArboricityConjecture.linear_arboricity_conjecture.R1
section

-- Reduction LinearArboricityConjecture.linear_arboricity_conjecture.R1 of The linear arboricity conjecture
-- Credit: @sntntHb
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Sketch: split the conjecture la(G) <= (D + 2) / 2 by the maximum degree D of G.
--   H1: D <= 2. Elementary: G is a disjoint union of paths and cycles; for D <= 1 it is itself a
--       linear forest, for D = 2 remove one edge from each cycle to get two linear forests.
--   H2: 3 <= D <= 6. Known: Akiyama-Exoo-Harary (1980/81) for D = 3, 4 and Enomoto-Peroche (1984)
--       for D = 5, 6; these are not in Mathlib (the upstream file only has the cubic case).
--   H3: D >= 7. Open in general (Guldan settled D = 8, 10; Alon proved an asymptotic version).
-- Different degree ranges are independent statements, so the split separates the known cases from
-- the open core. main is a case split on G.maxDegree.

open LinearArboricityConjecture

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1

/-- Maximum degree at most 2. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ 2 → linearArboricity G ≤ (G.maxDegree + 2) / 2

/-- Maximum degree between 3 and 6 (Akiyama–Exoo–Harary, Enomoto–Péroche). -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ G.maxDegree → G.maxDegree ≤ 6 → linearArboricity G ≤ (G.maxDegree + 2) / 2

/-- Maximum degree at least 7. -/
def H3 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    7 ≤ G.maxDegree → linearArboricity G ≤ (G.maxDegree + 2) / 2
end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1
end
-- STEP LinearArboricityConjecture.linear_arboricity_conjecture.R1.H1
example : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1.H1 := by
  unfold OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LinearArboricityConjecture.linear_arboricity_conjecture.R1.H1
-- END LinearArboricityConjecture.linear_arboricity_conjecture.R1

-- BEGIN LinearArboricityConjecture.linear_arboricity_conjecture.R1.H2.R1
section

-- Reduction LinearArboricityConjecture.linear_arboricity_conjecture.R1.H2.R1 of the linear arboricity conjecture
-- Step R1.H2: maximum degree between 3 and 6.
--   H1: maximum degree at most 3 -> two linear forests (Akiyama-Exoo-Harary 1981; the cubic case is
--       merged as variants.cubic).
--   H2: maximum degree at most 5 -> three linear forests (Akiyama-Exoo-Harary for 4, Enomoto-Peroche
--       1984 for 5).
--   H3: a graph of maximum degree at most 2k (k >= 1) contains a linear forest whose removal leaves
--       maximum degree at most 2k - 1 (Petersen's 2-factor theorem on a 2k-regular supergraph, one edge
--       dropped per cycle).
-- main: degree 3 from H1; 4 and 5 from H2; 6 from H3 (k = 3) then H2, plus one forest.
-- Degrees are counted as `(G.neighborSet v).ncard`, so the hypotheses need no decidability instance.

open LinearArboricityConjecture

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R1

/-- Maximum degree at most 3: two linear forests. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).ncard ≤ 3) → HasLinearForestDecomposition G 2

/-- Maximum degree at most 5: three linear forests. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).ncard ≤ 5) → HasLinearForestDecomposition G 3

/-- Maximum degree at most `2k`: a linear forest whose removal lowers the maximum degree. -/
def H3 : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).ncard ≤ 2 * k) →
    ∃ F : SimpleGraph V, F ≤ G ∧ IsLinearForest F ∧ ∀ v, ((G \ F).neighborSet v).ncard ≤ 2 * k - 1

/-- The number of neighbours of a vertex is at most the maximum degree. -/
lemma ncard_neighborSet_le_maxDegree {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : (G.neighborSet v).ncard ≤ G.maxDegree := by
  rw [Set.ncard_eq_toFinset_card', ← G.neighborFinset_def, G.card_neighborFinset_eq_degree]
  exact G.degree_le_maxDegree v

/-- A linear forest `F ≤ G` together with a decomposition of `G \ F` into `k` linear forests
gives a decomposition of `G` into `k + 1` linear forests (`F` is put first). -/
lemma hasLinearForestDecomposition_add_forest {V : Type} (G F : SimpleGraph V) (hFG : F ≤ G)
    (hF : IsLinearForest F) (k : ℕ) (h : HasLinearForestDecomposition (G \ F) k) :
    HasLinearForestDecomposition G (k + 1) := by
  obtain ⟨D, hD, hDadj⟩ := h
  refine ⟨Fin.cons F D, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨hF, hFG⟩
    | succ j => exact ⟨(hD j).1, (hD j).2.trans sdiff_le⟩
  · intro u v
    constructor
    · intro huv
      by_cases hf : F.Adj u v
      · -- the edge lies in `F`, hence in no forest of `G \ F`
        refine ⟨0, by simpa using hf, ?_⟩
        intro i hi
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
          simp only [Fin.cons_succ] at hi
          exact absurd hf ((hD j).2 hi).2
      · -- the edge lies in `G \ F`, hence in exactly one of its forests
        obtain ⟨j, hj, hjuniq⟩ := (hDadj u v).mp ⟨huv, hf⟩
        refine ⟨j.succ, by simpa using hj, ?_⟩
        intro i hi
        cases i using Fin.cases with
        | zero => exact absurd (by simpa using hi) hf
        | succ j' =>
          simp only [Fin.cons_succ] at hi
          rw [hjuniq j' hi]
    · rintro ⟨i, hi, -⟩
      cases i using Fin.cases with
      | zero => exact hFG (by simpa using hi)
      | succ j =>
        simp only [Fin.cons_succ] at hi
        exact ((hD j).2 hi).1

-- Degree 3: H1 gives two forests. Degree 4 or 5: H2 gives three. Degree 6: H3 (k = 3) removes a
-- linear forest `F` leaving maximum degree 5, H2 splits the rest into three, and `F` is the fourth.
end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R1
end
-- STEP LinearArboricityConjecture.linear_arboricity_conjecture.R1.H2.R1.H3
example : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R1.H3 := by
  unfold OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LinearArboricityConjecture.linear_arboricity_conjecture.R1.H2.R1.H3
-- END LinearArboricityConjecture.linear_arboricity_conjecture.R1.H2.R1

-- BEGIN LittlewoodConjecture.littlewood_conjecture.R1
section

-- Reduction LittlewoodConjecture.littlewood_conjecture.R1 of the Littlewood conjecture
-- Credit: @marcusbuffett

/-!
# The Littlewood conjecture: the rational case, and the open rest

The conjecture says `liminf n ‖nα‖ ‖nβ‖ = 0` for all real `α, β`, where `‖x‖` is the distance to
the nearest integer.

* `H1` (elementary): the statement when `α` is rational. Along the multiples `n` of the
  denominator of `α` the factor `‖nα‖` vanishes, and all terms are nonnegative. `main` uses it
  for a rational `β` as well, by symmetry.
* `H2`: the statement when `α` and `β` are both irrational. This is the open conjecture.
  (It is known when `α` or `β` has unbounded partial quotients after a suitable normalisation,
  and the set of exceptions has Hausdorff dimension zero by Einsiedler, Katok and Lindenstrauss;
  none of that is used here.)
-/

namespace OMA.R_LittlewoodConjecture_littlewood_conjecture_R1

open Filter

/-- The case of a rational `α`. -/
def H1 : Prop :=
  ∀ α β : ℝ, (∃ q : ℚ, α = q) →
    atTop.liminf (fun (n : ℕ) ↦ n * distToNearestInt (n * α) * distToNearestInt (n * β)) = 0

/-- The open part: both numbers irrational. -/
def H2 : Prop :=
  ∀ α β : ℝ, Irrational α → Irrational β →
    atTop.liminf (fun (n : ℕ) ↦ n * distToNearestInt (n * α) * distToNearestInt (n * β)) = 0
end OMA.R_LittlewoodConjecture_littlewood_conjecture_R1
end
-- STEP LittlewoodConjecture.littlewood_conjecture.R1.H1
example : OMA.R_LittlewoodConjecture_littlewood_conjecture_R1.H1 := by
  unfold OMA.R_LittlewoodConjecture_littlewood_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LittlewoodConjecture.littlewood_conjecture.R1.H1
-- END LittlewoodConjecture.littlewood_conjecture.R1

-- BEGIN LittlewoodConjecture.littlewood_conjecture.R1.H2.R1
section

-- Reduction LittlewoodConjecture.littlewood_conjecture.R1.H2.R1
-- of step LittlewoodConjecture.littlewood_conjecture.R1.H2
-- Credit: @marcusbuffett

/-!
# The Littlewood conjecture is only open for pairs of badly approximable numbers

The parent step is the conjecture for irrational `α` and `β`. Write `‖x‖` for the distance to the
nearest integer.

* `H1` (classical remark): if `n ‖nα‖` takes arbitrarily small values along infinitely many `n`
  (that is, `α` is not badly approximable), then `liminf n ‖nα‖ ‖nβ‖ = 0` for every `β`, because
  `‖nβ‖ ≤ 1/2`. `main` uses it for `β` as well, by symmetry.
* `H2`: the conjecture when both `α` and `β` are badly approximable, that is `n ‖nα‖ ≥ ε` and
  `n ‖nβ‖ ≥ ε'` for all large `n`. This is the open part (by Einsiedler, Katok and Lindenstrauss
  the exceptions form a set of Hausdorff dimension zero).
-/

namespace OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1

open Filter

/-- If `α` is not badly approximable the conjecture holds for `(α, β)`. -/
def H1 : Prop :=
  ∀ α β : ℝ, (∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, n * distToNearestInt (n * α) < ε) →
    atTop.liminf (fun (n : ℕ) ↦ n * distToNearestInt (n * α) * distToNearestInt (n * β)) = 0

/-- The open part: both numbers badly approximable. -/
def H2 : Prop :=
  ∀ α β : ℝ, Irrational α → Irrational β →
    (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ε ≤ n * distToNearestInt (n * α)) →
    (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ε ≤ n * distToNearestInt (n * β)) →
    atTop.liminf (fun (n : ℕ) ↦ n * distToNearestInt (n * α) * distToNearestInt (n * β)) = 0

lemma bad_of_not {γ : ℝ}
    (h : ¬ ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, n * distToNearestInt (n * γ) < ε) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ε ≤ n * distToNearestInt (n * γ) := by
  push Not at h
  obtain ⟨ε, hε, hn⟩ := h
  exact ⟨ε, hε, hn⟩
end OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1
end
-- STEP LittlewoodConjecture.littlewood_conjecture.R1.H2.R1.H1
example : OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1.H1 := by
  unfold OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LittlewoodConjecture.littlewood_conjecture.R1.H2.R1.H1
-- END LittlewoodConjecture.littlewood_conjecture.R1.H2.R1
