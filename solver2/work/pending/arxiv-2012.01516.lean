import OMAStatements.S_arxiv_2012_01516
import Mathlib

namespace OMA.Aux201201516

open OMA.S_arxiv_2012_01516

lemma tt_le {b : Bool} (h : true ≤ b) : b = true := by revert h; cases b <;> decide

lemma le_of_imp {a b : Bool} (h : a = true → b = true) : a ≤ b := by
  revert h; cases a <;> cases b <;> decide

def sn {n : ℕ} (v : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool :=
  Fin.snoc (α := fun _ => Bool) v b

lemma sn_last {n : ℕ} (v : Fin n → Bool) (b : Bool) : sn v b (Fin.last n) = b := by
  simp [sn]

lemma init_sn {n : ℕ} (v : Fin n → Bool) (b : Bool) : Fin.init (sn v b) = v := by
  funext k
  simp [sn, Fin.init]

lemma sn_init {n : ℕ} (y : Fin (n + 1) → Bool) : sn (Fin.init y) (y (Fin.last n)) = y := by
  unfold sn
  exact Fin.snoc_init_self y

lemma sn_mono {n : ℕ} {v w : Fin n → Bool} {b c : Bool} (h : v ≤ w) (hb : b ≤ c) :
    sn v b ≤ sn w c := by
  intro j
  induction j using Fin.lastCases with
  | last => rw [sn_last, sn_last]; exact hb
  | cast k =>
    have e1 : sn v b k.castSucc = v k := by simp [sn]
    have e2 : sn w c k.castSucc = w k := by simp [sn]
    rw [e1, e2]; exact h k

lemma init_mono {n : ℕ} {y z : Fin (n + 1) → Bool} (h : y ≤ z) : Fin.init y ≤ Fin.init z :=
  fun k => h k.castSucc

lemma part1 (n : ℕ) (i : Fin (n + 1)) (f : (Fin (n + 1) → Bool) → Bool) (hf : Monotone f) :
    col i (truthSet f ∩ floor i) ⊆ col i (truthSet f ∩ ceiling i) := by
  rintro z ⟨y, ⟨hy, hyi⟩, rfl⟩
  refine ⟨Fin.insertNth i true (Fin.removeNth i y), ⟨?_, ?_⟩, ?_⟩
  · have hle : y ≤ Fin.insertNth i true (Fin.removeNth i y) := by
      intro j
      rcases Fin.eq_self_or_eq_succAbove i j with h | ⟨k, h⟩
      · subst h
        rw [Fin.insertNth_apply_same]
        exact Bool.le_true _
      · subst h
        rw [Fin.insertNth_apply_succAbove]
        exact le_rfl
    have h1 := hf hle
    have hy' : f y = true := hy
    rw [hy'] at h1
    exact tt_le h1
  · show Fin.insertNth i true (Fin.removeNth i y) i = true
    rw [Fin.insertNth_apply_same]
  · show Fin.removeNth i (Fin.insertNth i true (Fin.removeNth i y)) = Fin.removeNth i y
    rw [Fin.removeNth_insertNth]

lemma col_mono {n : ℕ} (i : Fin (n + 1)) {U V : Set (Fin (n + 1) → Bool)} (h : U ⊆ V) :
    col i U ⊆ col i V := Set.image_mono h

end OMA.Aux201201516

open OMA.Aux201201516 OMA.S_arxiv_2012_01516 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_01516.main := by
  refine ⟨part1, ?_, ?_, ?_, ?_⟩
  · intro n i f g _ _ hfg
    exact ⟨col_mono i (Set.inter_subset_inter_left _ hfg),
      col_mono i (Set.inter_subset_inter_left _ hfg)⟩
  · intro n i f g hf _ hfg
    exact (part1 n i f hf).trans (col_mono i (Set.inter_subset_inter_left _ hfg))
  · intro n f g hf hg hfg y z hyz
    have hi := init_mono hyz
    have hl := hyz (Fin.last n)
    have hfg' : ∀ v, f v ≤ g v := fun v => le_of_imp (fun h => hfg h)
    show (if y (Fin.last n) = true then g (Fin.init y) else f (Fin.init y)) ≤
      (if z (Fin.last n) = true then g (Fin.init z) else f (Fin.init z))
    by_cases h1 : y (Fin.last n) = true
    · have h2 : z (Fin.last n) = true := by rw [h1] at hl; exact tt_le hl
      rw [if_pos h1, if_pos h2]
      exact hg hi
    · rw [if_neg h1]
      by_cases h2 : z (Fin.last n) = true
      · rw [if_pos h2]
        exact (hfg' _).trans (hg hi)
      · rw [if_neg h2]
        exact hf hi
  · intro n h hh
    refine ⟨(fun v => h (sn v false), fun v => h (sn v true)), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro v w hvw
      exact hh (sn_mono hvw le_rfl)
    · intro v w hvw
      exact hh (sn_mono hvw le_rfl)
    · intro v hv
      have h1 := hh (sn_mono (le_refl v) (Bool.false_le true))
      have hv' : h (sn v false) = true := hv
      rw [hv'] at h1
      exact tt_le h1
    · funext y
      show (if y (Fin.last n) = true then h (sn (Fin.init y) true) else h (sn (Fin.init y) false))
        = h y
      by_cases h1 : y (Fin.last n) = true
      · rw [if_pos h1]
        conv_rhs => rw [← sn_init y, h1]
      · rw [if_neg h1]
        have h1' : y (Fin.last n) = false := by simpa using h1
        conv_rhs => rw [← sn_init y, h1']
    · rintro ⟨p1, p2⟩ ⟨_, _, _, he⟩
      have he' : ∀ y, (if y (Fin.last n) = true then p2 (Fin.init y) else p1 (Fin.init y)) = h y :=
        fun y => congrFun he y
      refine Prod.ext ?_ ?_
      · funext v
        have := he' (sn v false)
        rw [sn_last, init_sn] at this
        simpa using this
      · funext v
        have := he' (sn v true)
        rw [sn_last, init_sn] at this
        simpa using this
