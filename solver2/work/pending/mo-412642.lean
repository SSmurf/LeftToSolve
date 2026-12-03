import OMAStatements.S_mo_412642
import Mathlib

namespace OMA.Aux412642

open OMA.S_mo_412642

variable {G : Type} [Group G]

/-- The base point `(eH, x b y⁻¹ K)`. -/
def pt (H K : Subgroup G) (x y b : G) : (G ⧸ H) × (G ⧸ K) :=
  (((1 : G) : G ⧸ H), ((x * b * y⁻¹ : G) : G ⧸ K))

lemma smul_pt (H K : Subgroup G) (x y b g : G) :
    g • pt H K x y b = (((g : G) : G ⧸ H), ((g * (x * b * y⁻¹) : G) : G ⧸ K)) := by
  change (((g * 1 : G) : G ⧸ H), ((g * (x * b * y⁻¹) : G) : G ⧸ K)) = _
  rw [mul_one]

lemma pt_mem (H K B : Subgroup G) (x y b : G) (hb : b ∈ B) : pt H K x y b ∈ fib H K B x y := by
  refine ⟨1, x * b * y⁻¹, rfl, ?_⟩
  have : (1 * x)⁻¹ * (x * b * y⁻¹ * y) = b := by group
  rw [this]
  exact hb

lemma mem_dc_iff (H K : Subgroup G) (x y b b' : G) :
    b' ∈ dc H K x y b ↔
      MulAction.orbit G (pt H K x y b') = MulAction.orbit G (pt H K x y b) := by
  rw [MulAction.orbit_eq_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨h, hh, k, hk, rfl⟩
    refine ⟨h, ?_⟩
    rw [smul_pt]
    unfold pt
    refine Prod.ext ?_ ?_
    · change ((h : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
      rw [QuotientGroup.eq, mul_one]
      exact H.inv_mem hh
    · change ((h * (x * b * y⁻¹) : G) : G ⧸ K)
        = ((x * (x⁻¹ * h * x * b * (y⁻¹ * k * y)) * y⁻¹ : G) : G ⧸ K)
      rw [QuotientGroup.eq]
      have : (h * (x * b * y⁻¹))⁻¹ * (x * (x⁻¹ * h * x * b * (y⁻¹ * k * y)) * y⁻¹) = k := by
        group
      rw [this]
      exact hk
  · rintro ⟨g, hg⟩
    rw [smul_pt] at hg
    unfold pt at hg
    have h1 : ((g : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := (Prod.ext_iff.1 hg).1
    have h2 : ((g * (x * b * y⁻¹) : G) : G ⧸ K) = ((x * b' * y⁻¹ : G) : G ⧸ K) :=
      (Prod.ext_iff.1 hg).2
    rw [QuotientGroup.eq] at h1 h2
    rw [mul_one] at h1
    refine ⟨g, ?_, _, h2, ?_⟩
    · have := H.inv_mem h1
      rwa [inv_inv] at this
    · group

lemma dc_eq_iff (H K : Subgroup G) (x y b b' : G) :
    dc H K x y b = dc H K x y b' ↔
      MulAction.orbit G (pt H K x y b) = MulAction.orbit G (pt H K x y b') := by
  constructor
  · intro h
    have hb : b ∈ dc H K x y b := (mem_dc_iff H K x y b b).2 rfl
    rw [h] at hb
    exact (mem_dc_iff H K x y b' b).1 hb
  · intro h
    ext g
    rw [mem_dc_iff, mem_dc_iff, h]

end OMA.Aux412642

open OMA.Aux412642 OMA.S_mo_412642 in
theorem OMA.solution : type_of% @OMA.S_mo_412642.main := by
  intro G _ H K B x y _ _
  let f : {D : Set G // ∃ b ∈ B, D = dc H K x y b} →
      {O : Set ((G ⧸ H) × (G ⧸ K)) // ∃ p ∈ fib H K B x y, O = MulAction.orbit G p} :=
    fun D => ⟨MulAction.orbit G (pt H K x y (Classical.choose D.2)),
      pt H K x y (Classical.choose D.2),
      pt_mem H K B x y _ (Classical.choose_spec D.2).1, rfl⟩
  have hf : ∀ (b : G) (hb : b ∈ B),
      (f ⟨dc H K x y b, b, hb, rfl⟩ : Set ((G ⧸ H) × (G ⧸ K)))
        = MulAction.orbit G (pt H K x y b) := by
    intro b hb
    have hspec := (Classical.choose_spec
      (⟨b, hb, rfl⟩ : ∃ b' ∈ B, dc H K x y b = dc H K x y b')).2
    exact ((dc_eq_iff H K x y _ _).1 hspec).symm
  refine ⟨f, ⟨?_, ?_⟩, hf⟩
  · rintro ⟨D, b, hb, rfl⟩ ⟨D', b', hb', rfl⟩ h
    have h' := congrArg Subtype.val h
    have h'' := (hf b hb).symm.trans (h'.trans (hf b' hb'))
    exact Subtype.ext ((dc_eq_iff H K x y b b').2 h'')
  · rintro ⟨O, p, ⟨a, c, rfl, hb⟩, rfl⟩
    refine ⟨⟨dc H K x y ((a * x)⁻¹ * (c * y)), _, hb, rfl⟩, Subtype.ext ?_⟩
    rw [hf _ hb, MulAction.orbit_eq_iff, MulAction.mem_orbit_iff]
    refine ⟨a⁻¹, ?_⟩
    change (((a⁻¹ * a : G) : G ⧸ H), ((a⁻¹ * c : G) : G ⧸ K))
      = (((1 : G) : G ⧸ H), ((x * ((a * x)⁻¹ * (c * y)) * y⁻¹ : G) : G ⧸ K))
    have e1 : a⁻¹ * a = 1 := by group
    have e2 : x * ((a * x)⁻¹ * (c * y)) * y⁻¹ = a⁻¹ * c := by group
    rw [e1, e2]
