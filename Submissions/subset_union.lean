import sets
theorem subset_union_left {T : Type} (A B : Set T) :
    A ⊆ union A B := by
  intro x
  intro hx
  exact Or.inl hx
