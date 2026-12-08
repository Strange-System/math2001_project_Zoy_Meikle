import functions
theorem composition_injective
    {A B C : Type}
    (f : A → B)
    (g : B → C)
    (hf : injective f)
    (hg : injective g) :
    injective (g ∘ f) := by
  intro x y hxy
  apply hf
  apply hg
  exact hxy
