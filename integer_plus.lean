import integers
import plus

open _root_ renaming nat_pairs_represent_same_integer → R
@[local app_unexpander nat_pairs_represent_same_integer]
private def unexpandRelation : Lean.PrettyPrinter.Unexpander
  | `($_ $args*) => `($(Lean.mkIdent `R) $args*)
  | _ => throw ()

def pair_plus ( x y : ℕ × ℕ ) : ℕ × ℕ := ⟨ x.1 + y.1, x.2 + y.2 ⟩

private theorem inter_change_middle (a b c d : ℕ) : (a+b)+(c+d)=(a+c)+(b+d):= by
  rw [← plus_assoc a b (c + d)]
  rw [plus_assoc b c d]
  rw [plus_comm b c]
  rw [← plus_assoc c b d]
  rw [plus_assoc a c (b + d)]

private theorem well_defined { x1 y1 : ℕ × ℕ } { x2 y2 : ℕ × ℕ }
: R x1 x2 → R y1 y2 → R ( pair_plus x1 y1 ) ( pair_plus x2 y2 ) := by
  intro hx hy
  unfold R at hx
  unfold R at hy
  unfold R
  unfold pair_plus
  obtain ⟨ n, hn ⟩ := hx
  obtain ⟨ m, hm ⟩ := hy
  exists ( n + m )
  change (x1.1 + y1.1) + (x2.2 + y2.2) + (n + m) =
    (x1.2 + y1.2) + (x2.1 + y2.1) + (n + m)
  calc
    _ = (x1.1 + x2.2 + n) + (y1.1 + y2.2 + m) := by
      ac_rfl
    _ = (x1.2 + x2.1 + n) + (y1.2 + y2.1 + m) := by
      rw [hn, hm]
    _ = _ := by
      ac_rfl

private theorem well_defined2 { x1 y1 : ℕ × ℕ } { x2 y2 : ℕ × ℕ }
: R x1 x2 → R y1 y2 → R ( pair_plus x1 y1 ) ( pair_plus x2 y2 ) := by
  unfold R
  intro rx1x2
  intro ry1y2
  obtain ⟨n, hx⟩ := rx1x2
  obtain ⟨m, hy⟩ := ry1y2
  apply Exists.intro (n+m)
  unfold pair_plus
  change ((x1.fst+y1.fst)+(x2.snd+y2.snd))+(n+m)=((x1.snd+y1.snd)+(x2.fst+y2.fst))+(n+m)
  rw [inter_change_middle x1.fst y1.fst x2.snd y2.snd]
  rw [inter_change_middle x1.snd y1.snd x2.fst y2.fst]

  rw [inter_change_middle (x1.fst + x2.snd) (y1.fst + y2.snd) n m]
  rw [inter_change_middle (x1.snd + x2.fst) (y1.snd + y2.fst) n m]

  rw [hx, hy]



private def f ( x y : ℕ × ℕ ) : ℤ := Quotient.mk integer_setoid ( pair_plus x y )
private theorem c ( x1 y1 x2 y2 : ℕ × ℕ ) : R x1 x2 → R y1 y2 → f x1 y1 = f x2 y2 := by
  intro hx hy
  unfold f
  apply Quotient.sound
  exact well_defined hx hy

def ℤ.plus : ℤ → ℤ → ℤ :=
  Quotient.lift₂ f c
