import natural_numbers
theorem one_to_any_power (n : ℕ) :
    1 ^ n = 1 := by
  induction n

  case zero =>
    rfl

  case succ n ih =>
      change times 1 (power 1 n) = 1
      change power 1 n = 1 at ih
      rewrite [ih]
      rfl
