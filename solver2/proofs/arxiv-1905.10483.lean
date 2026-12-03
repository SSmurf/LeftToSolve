import OMAStatements.S_arxiv_1905_10483
import Mathlib

namespace OMA.Aux190510483

open OMA.S_arxiv_1905_10483

lemma diff_surj {s q : ℕ} {F : Finset (Fin q → ZMod s)} (hF : IsCovering F)
    {u v : Fin q → ZMod s} (hu : u ∈ F) (hv : v ∈ F) (huv : u ≠ v) :
    Function.Surjective (fun i => u i - v i) := fun a => hF u hu v hv huv a

lemma card_le_one {s q : ℕ} [NeZero s] (hq : q < s) {F : Finset (Fin q → ZMod s)}
    (hF : IsCovering F) : F.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro u hu v hv
  by_contra huv
  have := Fintype.card_le_of_surjective _ (diff_surj hF hu hv huv)
  rw [ZMod.card, Fintype.card_fin] at this
  omega

lemma diff_inj {s : ℕ} [NeZero s] {F : Finset (Fin s → ZMod s)} (hF : IsCovering F)
    {u v : Fin s → ZMod s} (hu : u ∈ F) (hv : v ∈ F) (huv : u ≠ v) :
    Function.Injective (fun i => u i - v i) := by
  have hs := diff_surj hF hu hv huv
  exact ((Fintype.bijective_iff_surjective_and_card _).2
    ⟨hs, by rw [ZMod.card, Fintype.card_fin]⟩).1

lemma card_le_s {s : ℕ} (hs : 2 ≤ s) {F : Finset (Fin s → ZMod s)} (hF : IsCovering F) :
    F.card ≤ s := by
  have : NeZero s := ⟨by omega⟩
  have hinjOn : Set.InjOn (fun u : Fin s → ZMod s => u ⟨0, by omega⟩ - u ⟨1, by omega⟩) F := by
    intro u hu v hv huv
    by_contra hne
    have hinj := diff_inj hF (Finset.mem_coe.1 hu) (Finset.mem_coe.1 hv) hne
    have h01 : (⟨0, by omega⟩ : Fin s) = ⟨1, by omega⟩ := by
      apply hinj
      have h' : u ⟨0, by omega⟩ - u ⟨1, by omega⟩ = v ⟨0, by omega⟩ - v ⟨1, by omega⟩ := huv
      change u ⟨0, _⟩ - v ⟨0, _⟩ = u ⟨1, _⟩ - v ⟨1, _⟩
      linear_combination h'
    simp [Fin.ext_iff] at h01
  have h := Finset.card_le_card_of_injOn (s := F) (t := Finset.univ) _
    (fun u _ => Finset.mem_univ _) hinjOn
  rwa [Finset.card_univ, ZMod.card] at h

/-- The family of the vectors `i ↦ k * i` for `k` below the least prime factor. -/
noncomputable def fam (s : ℕ) : Finset (Fin s → ZMod s) :=
  (Finset.range s.minFac).image fun k : ℕ => fun i : Fin s => (k : ZMod s) * ((i : ℕ) : ZMod s)

lemma unit_diff {s : ℕ} {k l : ℕ} (hk : k < s.minFac) (hl : l < s.minFac)
    (hkl : k ≠ l) : IsUnit ((k : ZMod s) - (l : ZMod s)) := by
  have hd : (Int.natAbs ((k : ℤ) - l)) ≠ 0 := by omega
  have hlt : Int.natAbs ((k : ℤ) - l) < s.minFac := by omega
  have hcop : Nat.Coprime (Int.natAbs ((k : ℤ) - l)) s := (Nat.coprime_of_lt_minFac hd hlt).symm
  have hu : IsUnit ((Int.natAbs ((k : ℤ) - l) : ℕ) : ZMod s) :=
    (ZMod.isUnit_iff_coprime _ _).2 hcop
  have hcast : (k : ZMod s) - (l : ZMod s) = (((k : ℤ) - l : ℤ) : ZMod s) := by
    push_cast
    ring
  rw [hcast]
  rcases Int.natAbs_eq ((k : ℤ) - l) with h | h
  · rw [h]
    simpa using hu
  · rw [h]
    simpa using hu.neg

lemma fam_cov {s : ℕ} (hs : 2 ≤ s) : IsCovering (fam s) := by
  have : NeZero s := ⟨by omega⟩
  intro u hu v hv huv a
  simp only [fam, Finset.mem_image, Finset.mem_range] at hu hv
  obtain ⟨k, hk, rfl⟩ := hu
  obtain ⟨l, hl, rfl⟩ := hv
  have hkl : k ≠ l := by
    rintro rfl
    exact huv rfl
  obtain ⟨w, hw⟩ := unit_diff hk hl hkl
  refine ⟨⟨((↑w⁻¹ : ZMod s) * a).val, ZMod.val_lt _⟩, ?_⟩
  change (k : ZMod s) * ((((↑w⁻¹ : ZMod s) * a).val : ℕ) : ZMod s)
    - (l : ZMod s) * ((((↑w⁻¹ : ZMod s) * a).val : ℕ) : ZMod s) = a
  rw [ZMod.natCast_zmod_val, ← sub_mul, ← hw, ← mul_assoc, Units.mul_inv, one_mul]

lemma fam_card {s : ℕ} (hs : 2 ≤ s) : (fam s).card = s.minFac := by
  have : Fact (1 < s) := ⟨by omega⟩
  unfold fam
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro k hk l hl hkl
  by_contra hne
  rw [Finset.coe_range, Set.mem_Iio] at hk hl
  have hu := unit_diff (s := s) hk hl hne
  have h1 := congrFun hkl ⟨1, by omega⟩
  simp only [Nat.cast_one, mul_one] at h1
  rw [h1, sub_self] at hu
  exact not_isUnit_zero hu

lemma sum_all {s : ℕ} [NeZero s] :
    ∑ a : ZMod s, a = ((∑ k ∈ Finset.range s, k : ℕ) : ZMod s) := by
  have hb : Function.Bijective (fun i : Fin s => ((i : ℕ) : ZMod s)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by rw [ZMod.card, Fintype.card_fin]⟩
    intro i j hij
    have := congrArg ZMod.val hij
    simp only [ZMod.val_natCast_of_lt i.2, ZMod.val_natCast_of_lt j.2] at this
    exact Fin.ext this
  rw [← hb.sum_comp (fun a => a), Fin.sum_univ_eq_sum_range (fun k => (k : ZMod s)) s,
    Nat.cast_sum]

lemma sum_ne {s : ℕ} [NeZero s] (hs : 2 ≤ s) (he : Even s) : ∑ a : ZMod s, a ≠ 0 := by
  rw [sum_all, Ne, ZMod.natCast_eq_zero_iff]
  rintro ⟨c, hc⟩
  have h := Finset.sum_range_id_mul_two s
  rw [hc] at h
  have h2 : c * 2 = s - 1 := by
    have hpos : 0 < s := by omega
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [← mul_assoc]
    exact h
  obtain ⟨m, hm⟩ := he
  omega

lemma card_le_two {s : ℕ} (hs : 2 ≤ s) (he : Even s) {F : Finset (Fin s → ZMod s)}
    (hF : IsCovering F) : F.card ≤ 2 := by
  have : NeZero s := ⟨by omega⟩
  by_contra hlt
  rw [not_le, Finset.two_lt_card] at hlt
  obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := hlt
  have key : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∑ i, x i - ∑ i, y i = ∑ a : ZMod s, a := by
    intro x hx y hy hxy
    have hb : Function.Bijective (fun i => x i - y i) :=
      ⟨diff_inj hF hx hy hxy, diff_surj hF hx hy hxy⟩
    rw [← Finset.sum_sub_distrib]
    exact hb.sum_comp (fun a => a)
  have h1 := key u hu v hv huv
  have h2 := key v hv w hw hvw
  have h3 := key u hu w hw huw
  apply sum_ne hs he
  linear_combination h3 - h1 - h2

end OMA.Aux190510483

open OMA.Aux190510483 OMA.S_arxiv_1905_10483 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_10483.main := by
  intro s hs
  have : NeZero s := ⟨by omega⟩
  refine ⟨fun q hq => ⟨⟨{0}, ?_, Finset.card_singleton _⟩, ?_⟩, fun F hF => card_le_s hs hF,
    ⟨fam s, fam_cov hs, fam_card hs⟩, fun he => ⟨⟨fam s, fam_cov hs, ?_⟩, ?_⟩⟩
  · intro u hu v hv huv
    rw [Finset.mem_singleton] at hu hv
    exact absurd (hu.trans hv.symm) huv
  · rintro n ⟨F, hF, rfl⟩
    exact card_le_one hq hF
  · rw [fam_card hs, Nat.minFac_eq_two_iff]
    exact he.two_dvd
  · rintro n ⟨F, hF, rfl⟩
    exact card_le_two hs he hF
