import natural_numbers
import parity
import zero_not_succ
theorem even_not_odd (n : ℕ) :
    is_even n → ¬ is_odd n := by
  intro he
  intro ho

  unfold is_even at he
  unfold is_odd at ho

  rewrite [he] at ho

  exact zero_not_succ 0 ho

theorem odd_not_even (n : ℕ) :
    is_odd n → ¬ is_even n := by
  intro ho
  intro he

  unfold is_odd at ho
  unfold is_even at he

  rewrite [ho] at he

  exact zero_not_succ 0 he.symm
theorem not_both_even_and_odd (n : ℕ) :
    ¬ (is_even n ∧ is_odd n) := by
  intro h
  exact even_not_odd n h.1 h.2
