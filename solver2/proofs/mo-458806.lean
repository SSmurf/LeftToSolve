import OMAStatements.S_mo_458806
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_458806.main := by
  intro z
  constructor
  · intro h
    by_cases h1 : z.natAbs = 1
    · exact Int.natAbs_eq_natAbs_iff.mp (by simpa using h1)
    · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
      exact absurd (Int.natCast_dvd.mpr hd) (h p hp)
  · rintro (rfl | rfl) p hp hd
    · exact hp.one_lt.ne' (by simpa using Int.natAbs_dvd_natAbs.mpr hd)
    · exact hp.one_lt.ne' (by simpa using Int.natAbs_dvd_natAbs.mpr hd)
