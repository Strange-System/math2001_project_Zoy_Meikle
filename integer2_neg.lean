import integers2
import plus

open _root_ renaming nat_pairs_represent_same_integer2 → R

private def swap ( x : ℕ × ℕ ) : ℕ × ℕ := ⟨ x.2, x.1 ⟩

private theorem well_defined { x y : ℕ × ℕ }
: R x y → R ( swap x ) ( swap y ) := by
  unfold R
  intro rxy
  change x.2+y.1=x.1+y.2
  exact rxy.symm


private def f ( x : ℕ × ℕ ) : ℤ := by
  apply Quotient.mk
  exact swap x

private theorem c ( x y : ℕ × ℕ ) : R x y → f x = f y := by
  intro rxy
  have h1 := well_defined rxy
  apply Quotient.sound
  exact h1

def ℤ.neg : ℤ → ℤ := by
  apply Quotient.lift
  case f=>
    exact f
  case a =>
    exact c
