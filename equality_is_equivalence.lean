def Reflexive {T : Type} (R : T → T → Prop) :=
    ∀ x, R x x

def Symmetric {T : Type} (R : T → T → Prop) :=
    ∀ x y, R x y → R y x

def Transitive {T : Type} (R : T → T → Prop) :=
    ∀ x y z, R x y → R y z → R x z

theorem equality_is_equivalence {T : Type} :
    Reflexive (@Eq T) ∧
    Symmetric (@Eq T) ∧
    Transitive (@Eq T) := by
  apply And.intro

  · intro x
    rfl

  · apply And.intro

    · intro x y h
      exact h.symm

    · intro x y z hxy hyz
      exact Eq.trans hxy hyz
