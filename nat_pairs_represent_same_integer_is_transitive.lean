import natural_numbers
import nat_pairs_represent_same_integer
import plus

open _root_ renaming nat_pairs_represent_same_integer → R

theorem nat_pairs_represent_same_integer_is_transitive { x y z : ℕ × ℕ } : R x y → R y z → R x z := by
  unfold R
  intro rxy
  intro ryz
  cases rxy with
  | intro n hxy =>
    cases ryz with
    | intro m hyz =>
      apply Exists.intro (y.fst+y.snd+n+m)
      have shuffle (a b c d : ℕ) :
          (a + b) + (c + d) = (a + c) + (b + d) := by
        rw [← plus_assoc a b (c + d)]
        rw [plus_assoc b c d]
        rw [plus_comm b c]
        rw [← plus_assoc c b d]
        rw [plus_assoc a c (b + d)]

      have rearrange (a b c d n m : ℕ) :
          (a + b) + (((c + d) + n) + m) =
          ((a + d) + n) + ((c + b) + m) := by
        rw [← plus_assoc (c + d) n m]
        rw [plus_comm c d]
        rw [shuffle d c n m]
        rw [shuffle a b (d + n) (c + m)]
        rw [plus_assoc a d n]
        rw [plus_assoc b c m]
        rw [plus_comm b c]

      rw [rearrange x.fst z.snd y.fst y.snd n m]
      rw [hxy]
      rw [hyz]
      rw [plus_comm y.fst y.snd]
      rw [rearrange x.snd z.fst y.snd y.fst n m]
