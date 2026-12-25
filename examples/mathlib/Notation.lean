module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Star
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

public section

noncomputable section
namespace Samples

theorem conjugate (z : ℂ) : star (star z) = z := star_star z

theorem close (S : Set ℂ) : closure (closure S) = closure S := closure_closure

theorem closeAny {X : Type*} [TopologicalSpace X] (Y : Set X) :
    closure (closure Y) = closure Y := closure_closure

theorem conjugateMap {X : Type*} [TopologicalSpace X] (F : ContinuousMap X ℂ) :
    star (star F) = F := star_star F

section
variable {A V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem scalar (x y z : V) :
    inner ℝ x (y + z) = inner ℝ x y + inner ℝ x z := inner_add_right x y z

theorem atPoint (f : A → V) (t : A) (y z : V) :
    inner ℝ (f t) (y + z) = inner ℝ (f t) y + inner ℝ (f t) z :=
  inner_add_right (f t) y z

theorem sectionLeft (y z : V) :
    (fun x => inner ℝ x (y + z)) = (fun x => inner ℝ x y) + (fun x => inner ℝ x z) := by
  funext x
  exact inner_add_right x y z

theorem sectionRight (x y : V) :
    (fun z => inner ℝ (x + y) z) = (fun z => inner ℝ x z) + (fun z => inner ℝ y z) := by
  funext z
  exact inner_add_left x y z

theorem composed (f : A → V) (y z : V) :
    (fun t => inner ℝ (f t) (y + z)) =
      (fun t => inner ℝ (f t) y) + (fun t => inner ℝ (f t) z) := by
  funext t
  exact inner_add_right (f t) y z
end

theorem complexScalar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (x y z : V) : inner ℂ x (y + z) = inner ℂ x y + inner ℂ x z := inner_add_right x y z

def clique (n : ℕ) : SimpleGraph (Fin n) := ⊤

theorem triangle : SimpleGraph.cycleGraph 3 = clique 3 := SimpleGraph.cycleGraph_three_eq_top

def sameGraph {V : Type*} (G H : SimpleGraph V) : Prop := G = H

theorem triangleGraphs : sameGraph (SimpleGraph.cycleGraph 3) (clique 3) := triangle

-- An index-only interface to the same test, not a Ramsey number.
def sameSizeAndShape (m n : ℕ) : Prop := m = n ∧ SimpleGraph.cycleGraph m = clique m

theorem triangleIndices : sameSizeAndShape 3 3 := ⟨rfl, triangle⟩

end Samples
