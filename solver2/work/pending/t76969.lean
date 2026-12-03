import Mathlib
open scoped InnerProductSpace ComplexOrder
abbrev C0 := C(unitInterval, ℂ)
noncomputable example : CStarAlgebra C0 := inferInstance
noncomputable example : PartialOrder C0 := inferInstance
example : StarOrderedRing C0 := inferInstance
noncomputable example : CStarModule C0 C0 := inferInstance
example (x y : C0) : ⟪x, y⟫_C0 = star x * y := rfl
