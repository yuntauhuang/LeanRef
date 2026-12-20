module
public import Mathlib.Data.Finset.Card

namespace Counts

/-- Count elements covered by one or both sets. -/
@[expose] public def covered (s t : Finset ℕ) : ℕ := (s ∪ t).card

public theorem count_union (s t : Finset ℕ) :
    covered s t + (s ∩ t).card = s.card + t.card := by
  exact Finset.card_union_add_card_inter s t

public theorem upper (s t : Finset ℕ) : covered s t ≤ s.card + t.card :=
  Finset.card_union_le s t

end Counts
