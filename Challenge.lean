module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# Stanley's Chromatic Symmetric Function Conjecture for All Trees of Diameter at Most 3 (`IsDoubleStar`)

Standalone formal verification surface establishing `stanley_tree_conjecture_for_double_stars`
using the exact `chromaticSymmetricCoeff` representation of Google DeepMind's
`FormalConjectures/Arxiv/2609.13464/StanleyTreeConjecture.lean`: if `T₁` and `T₂` are finite trees
with identical chromatic symmetric function coefficients and `T₁` has diameter at most `3`
(`IsDoubleStar T₁`), then `T₁` and `T₂` are isomorphic (`Nonempty (T₁ ≃g T₂)`).
-/

noncomputable def chromaticSymmetricCoeff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m : ℕ →₀ ℕ) : ℕ :=
  Nat.card {κ : V → ℕ //
    (∀ u v, G.Adj u v → κ u ≠ κ v) ∧
    ∀ c, (Finset.univ.filter fun v => κ v = c).card = m c}

/-- A tree of diameter at most 3 (a double-star / bicentered star `S_{a,b}`): two adjacent centers `u, v`
such that every other vertex is adjacent to `u` or `v`. -/
def IsDoubleStar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ u v : V, G.Adj u v ∧ ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ∨ G.Adj v w)

theorem stanley_tree_conjecture_for_double_stars {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (T₁ : SimpleGraph V) (T₂ : SimpleGraph W)
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (hDS : IsDoubleStar T₁)
    (h_eq : ∀ m : ℕ →₀ ℕ, chromaticSymmetricCoeff T₁ m = chromaticSymmetricCoeff T₂ m) :
    Nonempty (T₁ ≃g T₂) := by
  sorry
