import OMAStatements.S_mo_119255
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_119255.main := by
  intro G H _ _ hE hf hg hi hj
  obtain ⟨f, hf⟩ := hf
  obtain ⟨g, hg⟩ := hg
  obtain ⟨i, hi⟩ := hi
  obtain ⟨j, hj⟩ := hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hH
    have h1 : Function.Injective (g.comp f) := hH (g.comp f) (hg.comp hf)
    have h2 : Function.Injective f := Function.Injective.of_comp (f := g) h1
    exact hE.false (MulEquiv.ofBijective f ⟨h2, hf⟩)
  · intro hC
    have h1 : Function.Surjective (j.comp i) := hC (j.comp i) (hj.comp hi)
    have h2 : Function.Surjective j := Function.Surjective.of_comp (g := i) h1
    exact hE.false (MulEquiv.ofBijective j ⟨hj, h2⟩).symm
  · intro hH
    have h1 : Function.Injective (f.comp g) := hH (f.comp g) (hf.comp hg)
    have h2 : Function.Injective g := Function.Injective.of_comp (f := f) h1
    exact hE.false (MulEquiv.ofBijective g ⟨h2, hg⟩).symm
  · intro hC
    have h1 : Function.Surjective (i.comp j) := hC (i.comp j) (hi.comp hj)
    have h2 : Function.Surjective i := Function.Surjective.of_comp (g := j) h1
    exact hE.false (MulEquiv.ofBijective i ⟨hi, h2⟩)
