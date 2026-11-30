import OMAStatements.S_mo_168244
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_168244.main := by
  intro W R
  constructor
  · rintro ⟨hT, hSB, hM⟩
    have hrefl : ∀ w, R w w := fun w => hT {v | R w v} w (fun v hv => hv)
    intro w v
    constructor
    · intro hwv
      by_contra hne
      classical
      let D : ℕ → Set W := fun n =>
        Nat.rec (motive := fun _ => Set W) {w} (fun _ S => {x | R w x ∧ ∃ u ∈ S, R x u}) n
      have hD0 : ∀ x, x ∈ D 0 ↔ x = w := fun x => Iff.rfl
      have hDs : ∀ n x, x ∈ D (n + 1) ↔ (R w x ∧ ∃ u ∈ D n, R x u) := fun n x => Iff.rfl
      have hDS : ∀ n x, x ∈ D n → R w x := by
        intro n x hx
        cases n with
        | zero => rw [(hD0 x).mp hx]; exact hrefl w
        | succ n => exact ((hDs n x).mp hx).1
      have hU : ∀ x, R w x → ∃ n, x ∈ D n := by
        intro x hx
        exact hSB {x | ∃ n, x ∈ D n} w
          (fun v hv ⟨u, hvu, n, hn⟩ => ⟨n + 1, (hDs n v).mpr ⟨hv, u, hn, hvu⟩⟩)
          ⟨0, (hD0 w).mpr rfl⟩ x hx
      let dist : W → ℕ := fun x => if h : ∃ n, x ∈ D n then Nat.find h else 0
      have hdm : ∀ x, R w x → x ∈ D (dist x) := by
        intro x hx
        have h := hU x hx
        simp only [dist, dif_pos h]
        exact Nat.find_spec h
      have hdle : ∀ x m, x ∈ D m → dist x ≤ m := by
        intro x m hm
        have h : ∃ n, x ∈ D n := ⟨m, hm⟩
        simp only [dist, dif_pos h]
        exact Nat.find_min' h hm
      have hstep : ∀ x n, R w x → dist x = n + 1 → ∃ u, R x u ∧ R w u ∧ dist u = n := by
        intro x n hx hd
        have hxm := hdm x hx
        rw [hd, hDs] at hxm
        obtain ⟨-, u, hu, hxu⟩ := hxm
        refine ⟨u, hxu, hDS n u hu, ?_⟩
        have h1 := hdle u n hu
        by_contra hne'
        have hlt : dist u < n := lt_of_le_of_ne h1 hne'
        have hwu := hDS n u hu
        have h2 : x ∈ D (dist u + 1) := (hDs _ x).mpr ⟨hx, u, hdm u hwu, hxu⟩
        have h3 := hdle x (dist u + 1) h2
        omega
      have hone : ∀ k x, R w x → dist x = k + 1 → ∃ y, R w y ∧ dist y = 1 := by
        intro k
        induction k with
        | zero => intro x hx hd; exact ⟨x, hx, hd⟩
        | succ k ih =>
          intro x hx hd
          obtain ⟨u, -, hwu, hdu⟩ := hstep x (k + 1) hx hd
          exact ih u hwu hdu
      have hv0 : dist v ≠ 0 := by
        intro h0
        have h1 := hdm v hwv
        rw [h0] at h1
        exact hne ((hD0 v).mp h1)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hv0
      obtain ⟨y, hwy, hdy⟩ := hone k v hwv hk
      have hA : ∀ x, R w x → ∃ u, R x u ∧ u ∈ {x | R w x ∧ Even (dist x)} := by
        intro x hx
        rcases Nat.even_or_odd (dist x) with he | ho
        · exact ⟨x, hrefl x, hx, he⟩
        · obtain ⟨n, hn⟩ : ∃ n, dist x = n + 1 := by
            obtain ⟨m, hm⟩ := ho
            exact ⟨2 * m, by omega⟩
          obtain ⟨u, hxu, hwu, hdu⟩ := hstep x n hx hn
          refine ⟨u, hxu, hwu, ?_⟩
          rw [hdu]
          rw [hn] at ho
          obtain ⟨m, hm⟩ := ho
          exact ⟨m, by omega⟩
      obtain ⟨x, hwx, hall⟩ := hM {x | R w x ∧ Even (dist x)} w hA
      rcases Nat.even_or_odd (dist x) with he | ho
      · rcases Nat.eq_zero_or_pos (dist x) with h0 | hpos
        · have hxw : x = w := by
            have h1 := hdm x hwx
            rw [h0] at h1
            exact (hD0 x).mp h1
          obtain ⟨-, hev⟩ := hall y (by rw [hxw]; exact hwy)
          rw [hdy] at hev
          exact absurd hev (by decide)
        · obtain ⟨n, hn⟩ : ∃ n, dist x = n + 1 := ⟨dist x - 1, by omega⟩
          obtain ⟨u, hxu, hwu, hdu⟩ := hstep x n hwx hn
          obtain ⟨-, hev⟩ := hall u hxu
          rw [hdu] at hev
          rw [hn] at he
          obtain ⟨a, ha⟩ := hev
          obtain ⟨b, hb⟩ := he
          omega
      · obtain ⟨-, hev⟩ := hall x (hrefl x)
        obtain ⟨a, ha⟩ := hev
        obtain ⟨b, hb⟩ := ho
        omega
    · rintro rfl
      exact hrefl v
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro P w hw
      exact hw w ((h w w).mpr rfl)
    · intro P w _ hw v hv
      rw [(h w v).mp hv]
      exact hw
    · intro P w hw
      obtain ⟨u, hu, huP⟩ := hw w ((h w w).mpr rfl)
      rw [(h w u).mp hu] at huP
      exact ⟨w, (h w w).mpr rfl, fun u hu => by rw [(h w u).mp hu]; exact huP⟩
