import OMAStatements.S_oeis_a325690
def S (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun t : ℕ × ℕ × ℕ =>
    t.1 + t.2.1 + t.2.2 = n ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1
lemma mem_S {n x y z : ℕ} : (x, y, z) ∈ S n ↔ 1 ≤ z ∧ x + y + z = n ∧ z ≤ y ∧ y ≤ x := by
  simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨_, _⟩, ⟨_, _⟩, ⟨h5, _⟩⟩, h7, h8, h9⟩
    exact ⟨h5, h7, h8, h9⟩
  · rintro ⟨h5, h7, h8, h9⟩
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, h7, h8, h9⟩ <;> omega
example (m c : ℕ) (hc : 1 ≤ c) :
    ((S m).filter fun t : ℕ × ℕ × ℕ => t.2.2 = c).card = (m - c) / 2 + 1 - c := by
  have hc' : (Finset.Icc c ((m - c) / 2)).card = (m - c) / 2 + 1 - c := by simp
  rw [← hc']
  symm
  apply Finset.card_nbij' (fun y => (m - c - y, y, c)) (fun t => t.2.1)
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_Icc] at hy
    simp only [Finset.mem_coe, Finset.mem_filter, mem_S]
    trace_state
    omega
  · rintro ⟨x, y, z⟩ ht
    simp only [Finset.mem_coe, Finset.mem_filter, mem_S] at ht
    trace_state
    sorry
  · intro y _
    rfl
  · rintro ⟨x, y, z⟩ ht
    simp only [Finset.mem_coe, Finset.mem_filter, mem_S] at ht
    simp only [Prod.mk.injEq]
    trace_state
    omega
