namespace Paper

def double (n : Nat) : Nat := n + n

theorem double_zero : double 0 = 0 := rfl

theorem double_add (m n : Nat) : double (m + n) = double m + double n := by
  unfold double
  exact Nat.add_add_add_comm m n m n

end Paper
