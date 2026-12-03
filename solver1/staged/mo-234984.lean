import OMAStatements.S_mo_234984

/-- If `f` were positive, then `f' = f ∘ f > 0` makes `f` increasing, so `f' > f 0`
everywhere; then `x ↦ f x - f 0 * x` increases, which forces `f (-1) < 0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_234984.main := by
  intro f hf hd hpos
  have hmono : StrictMono f := strictMono_of_deriv_pos fun x => by rw [hd]; exact hpos _
  have hg : StrictMono (fun x => f x - f 0 * x) := by
    apply strictMono_of_deriv_pos
    intro x
    have h1 : deriv (fun x => f x - f 0 * x) x = deriv f x - f 0 := by
      have := ((hf x).hasDerivAt.sub ((hasDerivAt_id' x).const_mul (f 0))).deriv
      simp only [mul_one] at this
      exact this
    rw [h1, hd]
    have : f 0 < f (f x) := hmono (hpos x)
    linarith
  have h2 : f (-1) - f 0 * (-1) < f 0 - f 0 * 0 := hg (by norm_num)
  linarith [hpos (-1)]
