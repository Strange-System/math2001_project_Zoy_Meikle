import nat_pairs_represent_same_integer
import plus_zero
import plus_comm

open _root_ renaming nat_pairs_represent_same_integer → R

theorem nat_pairs_represent_same_integer_is_reflexive ( x : ℕ × ℕ ) : R x x := by
  unfold R
  apply Exists.intro 0
  have h1 := plus_comm x.snd x.fst
  rw [h1]
