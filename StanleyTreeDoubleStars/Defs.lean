module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

noncomputable def chromaticSymmetricCoeff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m : ℕ →₀ ℕ) : ℕ :=
  Nat.card {κ : V → ℕ //
    (∀ u v, G.Adj u v → κ u ≠ κ v) ∧
    ∀ c, (Finset.univ.filter fun v => κ v = c).card = m c}

/-- A tree of diameter at most 3 (a double-star / bicentered star `S_{a,b}`): two adjacent centers `u, v`
such that every other vertex is adjacent to `u` or `v`. -/
def IsDoubleStar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ u v : V, G.Adj u v ∧ ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ∨ G.Adj v w)
