import Mathlib
example : NeZero ((8 : ℕ) : ℚ) := inferInstance
example : IsCyclotomicExtension {8} ℚ (CyclotomicField 8 ℚ) := inferInstance
example : IsCyclotomicExtension {8} ℚ (CyclotomicField 8 ℚ) := CyclotomicField.isCyclotomicExtension 8 ℚ
#check @CyclotomicField.isCyclotomicExtension
