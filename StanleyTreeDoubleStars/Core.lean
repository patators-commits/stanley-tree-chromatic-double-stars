module

public import StanleyTreeDoubleStars.Defs
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace ExponentialDegreeMoment

open Finset
open scoped Classical

variable {V W : Type} [Fintype V] [Fintype W]

noncomputable def J (C : (ℕ →₀ ℕ) → ℕ) : ℕ :=
  Nat.card (Σ m : {p : ℕ →₀ ℕ // ∀ i : ℕ, 3 ≤ i → p i = 0},
    Fin ((1 + (if m.val 0 = 1 then 1 else 0)) * C m.val))

noncomputable def deg (T : SimpleGraph V) (v : V) : ℕ :=
  Nat.card {w : V // T.Adj v w}

def Admissible (d : V → ℕ) : Prop :=
  Finset.univ.sum d = 2 * (Fintype.card V - 1) ∧
  (1 < Fintype.card V → ∀ v : V, 0 < d v)

noncomputable def moment (d : V → ℕ) : ℕ :=
  3 * 2 ^ (Fintype.card V - 1) +
    Finset.univ.sum (fun v : V => (2 : ℕ) ^ d v)

def A (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ Admissible (deg T) ∧
    J (chromaticSymmetricCoeff T) = moment (deg T)

def code (a b : ℕ) : ℕ :=
  3 * 2 ^ (a + b + 1) + 2 * (a + b) +
    2 ^ (a + 1) + 2 ^ (b + 1)

def Shape (d : V → ℕ) (a b : ℕ) : Prop :=
  ∃ u v : V, u ≠ v ∧ d u = a + 1 ∧ d v = b + 1 ∧
    ∀ w : V, w ≠ u → w ≠ v → d w = 1

private theorem spread (T : SimpleGraph V) (hT : T.IsTree)
    (r : V) (P : V → Prop) (hr : P r)
    (hs : ∀ x y, T.Adj x y → P x → P y) (v : V) : P v := by
  have go : ∀ {x y : V}, T.Walk x y → P x → P y := by
    intro x y p
    induction p with
    | nil => exact fun h => h
    | cons a p ih => exact fun h => ih (hs _ _ a h)
  obtain ⟨p⟩ := hT.1 r v
  exact go p hr

private theorem edges (T : SimpleGraph V) (hT : T.IsTree) :
    T.edgeFinset.card + 1 = Fintype.card V := by
  first
  | exact hT.card_edgeFinset
  | simpa [SimpleGraph.edgeFinset] using hT.card_edgeSet
  | simpa [SimpleGraph.edgeFinset] using
      (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
  | have h := hT.card_edgeFinset
    have hn := Fintype.card_pos_iff.mpr hT.1.nonempty
    omega

private theorem degreeCard (T : SimpleGraph V) (x : V) :
    deg T x = (univ.filter fun y => T.Adj x y).card := by
  rw [deg, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem admissibleTree (T : SimpleGraph V) (hT : T.IsTree) :
    Admissible (deg T) := by
  constructor
  · have hd (v : V) : deg T v = T.degree v := by
      change Nat.card (T.neighborSet v) = _
      rw [Nat.card_eq_fintype_card]
      first
      | exact T.card_neighborSet_eq_degree v
      | simp [SimpleGraph.degree, SimpleGraph.neighborFinset]
    simp_rw [hd]
    rw [T.sum_degrees_eq_twice_card_edges]
    have := edges T hT
    omega
  · intro hn v
    rw [degreeCard, card_pos]
    by_contra h
    have hh : ∀ x, ¬ T.Adj v x := fun x a =>
      h ⟨x, mem_filter.mpr ⟨mem_univ _, a⟩⟩
    have he : ∀ x, x = v :=
      spread T hT v (fun x => x = v) rfl
        (by
          intro x y a hx
          subst x
          exact (hh y a).elim)
    obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp hn
    exact hxy ((he x).trans (he y).symm)

private theorem pairExists (e : Sym2 V) :
    ∃ p : V × V, s(p.1, p.2) = e := by
  induction e using Sym2.inductionOn with
  | _ x y => exact ⟨(x, y), rfl⟩

private noncomputable def ends (e : Sym2 V) : V × V :=
  Classical.choose (pairExists e)

private theorem ends_spec (e : Sym2 V) :
    s((ends e).1, (ends e).2) = e :=
  Classical.choose_spec (pairExists e)

private theorem allEdges (T : SimpleGraph V) (P : V → V → Prop)
    (hs : ∀ x y, P x y → P y x) :
    (∀ e : ↥T.edgeSet, P (ends e.val).1 (ends e.val).2) ↔
      ∀ x y, T.Adj x y → P x y := by
  constructor
  · intro h x y a
    let e : ↥T.edgeSet := ⟨s(x,y), a⟩
    have hp := h e
    have he : s((ends e.val).1, (ends e.val).2) = s(x,y) :=
      ends_spec e.val
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · grind
    · have := hs _ _ hp
      grind
  · intro h e
    apply h
    change s((ends e.val).1, (ends e.val).2) ∈ T.edgeSet
    rw [ends_spec]
    exact e.property

private theorem count (T : SimpleGraph V) (hT : T.IsTree) (r : V)
    {K : Type} [AddCommGroup K] [Fintype K]
    (P : K → Prop) (B : V → V → Prop)
    (hs : ∀ x y, B x y → B y x) :
    Nat.card {f : V → K // P (f r) ∧
      ∀ x y, T.Adj x y → B x y → f x ≠ f y} =
    Nat.card {z : K // P z} *
      ∏ e : ↥T.edgeSet, if B (ends e.val).1 (ends e.val).2
        then Fintype.card K - 1 else Fintype.card K := by
  let D (f : V → K) : K × (↥T.edgeSet → K) :=
    (f r, fun e => f (ends e.val).1 - f (ends e.val).2)
  have hi : Function.Injective D := by
    intro f g h
    have hr : f r = g r := congrArg Prod.fst h
    have ha := (allEdges T (fun x y => f x - f y = g x - g y)
      (by
        intro x y a
        simpa only [neg_sub] using congrArg Neg.neg a)).mp
      (fun e => congrFun (congrArg Prod.snd h) e)
    funext v
    apply spread T hT r (fun x => f x = g x) hr _ v
    intro x y a hx
    have hh := ha x y a
    rw [hx] at hh
    simpa using hh
  have he : Fintype.card ↥T.edgeSet + 1 = Fintype.card V := by
    simpa [SimpleGraph.edgeFinset] using edges T hT
  have hb : Function.Bijective D := by
    apply (Fintype.bijective_iff_injective_and_card D).mpr
    refine ⟨hi, ?_⟩
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fun, ← he,
      pow_succ, Nat.mul_comm]
  let E := Equiv.ofBijective D hb
  let Q (e : ↥T.edgeSet) (z : K) :=
    B (ends e.val).1 (ends e.val).2 → z ≠ 0
  let L : {f : V → K // P (f r) ∧
      ∀ x y, T.Adj x y → B x y → f x ≠ f y} ≃
      {p : K × (↥T.edgeSet → K) // P p.1 ∧ ∀ e, Q e (p.2 e)} :=
    E.subtypeEquiv (by
      intro f
      change (_ ∧ _) ↔ P (f r) ∧ ∀ e,
        Q e (f (ends e.val).1 - f (ends e.val).2)
      simp only [Q, sub_ne_zero]
      exact and_congr Iff.rfl (allEdges T
        (fun x y => B x y → f x ≠ f y)
        (fun x y h b => (h (hs _ _ b)).symm)).symm)
  let R : {p : K × (↥T.edgeSet → K) // P p.1 ∧ ∀ e, Q e (p.2 e)} ≃
      {z : K // P z} × (∀ e, {z : K // Q e z}) :=
    { toFun := fun p => (⟨p.val.1, p.property.1⟩,
        fun e => ⟨p.val.2 e, p.property.2 e⟩)
      invFun := fun p => ⟨(p.1.val, fun e => (p.2 e).val),
        p.1.property, fun e => (p.2 e).property⟩
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl }
  have cq (e : ↥T.edgeSet) :
      Fintype.card {z : K // Q e z} =
      if B (ends e.val).1 (ends e.val).2 then Fintype.card K - 1
      else Fintype.card K := by
    rw [Fintype.card_subtype]
    by_cases h : B (ends e.val).1 (ends e.val).2
    · rw [if_pos h]
      have hf : (univ.filter fun z => Q e z) = univ.erase (0 : K) := by
        ext z
        simp [Q, h]
      rw [hf, card_erase_of_mem (mem_univ _), card_univ]
    · simp [Q, h]
  rw [Nat.card_congr (L.trans R)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_pi, cq]

private theorem incident (T : SimpleGraph V) (r : V) :
    (univ.filter fun e : ↥T.edgeSet => r ∈ e.val).card = deg T r := by
  let i : {w : V // T.Adj r w} → {e : ↥T.edgeSet // r ∈ e.val} :=
    fun w => ⟨⟨s(r,w.val), w.property⟩, by simp⟩
  have hi : Function.Injective i := by
    intro x y h
    have he : s(r,x.val) = s(r,y.val) :=
      congrArg (fun e : {e : ↥T.edgeSet // r ∈ e.val} => e.val.val) h
    apply Subtype.ext
    rcases Sym2.eq_iff.mp he with h' | h' <;> grind
  have hs : Function.Surjective i := by
    have aux : ∀ z : Sym2 V, z ∈ T.edgeSet → r ∈ z →
        ∃ w, T.Adj r w ∧ s(r,w) = z := by
      intro z
      induction z using Sym2.inductionOn with
      | _ x y =>
        intro a b
        change T.Adj x y at a
        rcases Sym2.mem_iff.mp b with h | h
        · subst x
          exact ⟨y, a, rfl⟩
        · subst y
          exact ⟨x, a.symm, Sym2.eq_iff.mpr (.inr ⟨rfl,rfl⟩)⟩
    intro e
    obtain ⟨w, a, h⟩ := aux e.val.val e.val.property e.property
    exact ⟨⟨w,a⟩, Subtype.ext (Subtype.ext h)⟩
  rw [← Fintype.card_subtype, deg, Nat.card_eq_fintype_card]
  exact (Fintype.card_congr (Equiv.ofBijective i ⟨hi,hs⟩)).symm

private abbrev Three (T : SimpleGraph V) :=
  {f : V → ℕ // (∀ x y, T.Adj x y → f x ≠ f y) ∧ ∀ x, f x < 3}

private abbrev OneAt (T : SimpleGraph V) (r : V) :=
  {f : Three T // ∀ x, f.val x = 0 ↔ x = r}

private def small (T : SimpleGraph V) (f : Three T) (x : V) : Fin 3 :=
  ⟨f.val x, f.property.2 x⟩

private theorem small_inj (T : SimpleGraph V) : Function.Injective (small T) := by
  intro f g h
  exact Subtype.ext (funext fun x => congrArg Fin.val (congrFun h x))

private theorem threeCount (T : SimpleGraph V) (hT : T.IsTree) :
    Nat.card (Three T) = 3 * 2 ^ (Fintype.card V - 1) := by
  letI : AddCommGroup (Fin 3) := inferInstanceAs (AddCommGroup (ZMod 3))
  obtain ⟨r⟩ := hT.1.nonempty
  let E : Three T ≃ {f : V → Fin 3 // True ∧
      ∀ x y, T.Adj x y → True → f x ≠ f y} :=
    { toFun := fun f => ⟨small T f, trivial, fun x y a _ h =>
        f.property.1 x y a (congrArg Fin.val h)⟩
      invFun := fun f => ⟨fun x => (f.val x).val,
        fun x y a h => f.property.2 x y a trivial (Fin.ext h),
        fun x => (f.val x).isLt⟩
      left_inv := by intro f; rfl
      right_inv := by intro f; rfl }
  have he : Fintype.card ↥T.edgeSet + 1 = Fintype.card V := by
    simpa [SimpleGraph.edgeFinset] using edges T hT
  have hc : Fintype.card ↥T.edgeSet = Fintype.card V - 1 := by omega
  rw [Nat.card_congr E, count T hT r (fun _ : Fin 3 => True)
    (fun _ _ => True) (by simp)]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype, hc]

private theorem oneCount (T : SimpleGraph V) (hT : T.IsTree) (r : V) :
    Nat.card (OneAt T r) = 2 ^ deg T r := by
  letI : AddCommGroup (Fin 2) := inferInstanceAs (AddCommGroup (ZMod 2))
  let D := {f : V → Fin 2 // f r = 0 ∧
    ∀ x y, T.Adj x y → r ∉ s(x,y) → f x ≠ f y}
  let down (c : OneAt T r) (x : V) : Fin 2 :=
    ⟨c.val.val x - 1, by have := c.val.property.2 x; omega⟩
  let up (f : D) (x : V) := if x = r then 0 else (f.val x).val + 1
  let E : OneAt T r ≃ D :=
    { toFun := fun c => ⟨down c, by
        apply Fin.ext
        change c.val.val r - 1 = 0
        rw [(c.property r).mpr rfl], by
        intro x y a b h
        have hx : c.val.val x ≠ 0 := fun e =>
          b (by simp [(c.property x).mp e])
        have hy : c.val.val y ≠ 0 := fun e =>
          b (by simp [(c.property y).mp e])
        have hh : c.val.val x - 1 = c.val.val y - 1 := congrArg Fin.val h
        exact c.val.property.1 x y a (by omega)⟩
      invFun := fun f => ⟨⟨up f, by
        intro x y a
        by_cases hx : x = r
        · have hy : y ≠ r := fun h => a.ne (hx.trans h.symm)
          simp [up, hx, hy]
        by_cases hy : y = r
        · simp [up, hx, hy]
        have hn : r ∉ s(x,y) := by
          simp [Sym2.mem_iff, Ne.symm hx, Ne.symm hy]
        intro h
        apply f.property.2 x y a hn
        apply Fin.ext
        simpa [up, hx, hy] using h,
        by
          intro x
          have := (f.val x).isLt
          unfold up
          split <;> omega⟩,
        by intro x; by_cases h : x = r <;> simp [up, h]⟩
      left_inv := by
        intro c
        apply Subtype.ext
        apply Subtype.ext
        funext x
        change (if x = r then 0 else c.val.val x - 1 + 1) = c.val.val x
        by_cases h : x = r
        · rw [if_pos h, (c.property x).mpr h]
        · have hn : c.val.val x ≠ 0 := fun e => h ((c.property x).mp e)
          rw [if_neg h]
          omega
      right_inv := by
        intro f
        apply Subtype.ext
        funext x
        apply Fin.ext
        change up f x - 1 = (f.val x).val
        by_cases h : x = r
        · subst x
          simp [up, f.property.1]
        · simp [up, h] }
  have hs : ∀ x y : V, r ∉ s(x,y) → r ∉ s(y,x) := by
    simp [Sym2.mem_iff, or_comm]
  rw [Nat.card_congr E]
  change Nat.card {f : V → Fin 2 // f r = 0 ∧
    ∀ x y, T.Adj x y → r ∉ s(x,y) → f x ≠ f y} = _
  rw [count T hT r (fun z : Fin 2 => z = 0) (fun x y => r ∉ s(x,y)) hs]
  have hp : Nat.card {z : Fin 2 // z = 0} = 1 := by
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hp, one_mul]
  simp only [Fintype.card_fin, ends_spec, ite_not, show 2 - 1 = 1 by decide]
  rw [← prod_filter, prod_const, incident]

private abbrev Profiles := {p : ℕ →₀ ℕ // ∀ i : ℕ, 3 ≤ i → p i = 0}

private def freq (f : V → ℕ) (i : ℕ) :=
  (univ.filter fun v => f v = i).card

private abbrev Paint (T : SimpleGraph V) (m : Profiles) :=
  {f : V → ℕ // (∀ x y, T.Adj x y → f x ≠ f y) ∧
    ∀ i, freq f i = m.val i}

private theorem collect (T : SimpleGraph V) (hT : T.IsTree) :
    J (chromaticSymmetricCoeff T) = moment (deg T) := by
  letI : Fintype (Three T) := Fintype.ofInjective (small T) (small_inj T)
  let X := Σ m : Profiles, Paint T m
  let pack (x : X) : Three T := ⟨x.2.val, x.2.property.1, by
    intro v
    by_contra! h
    have hz := (x.2.property.2 (x.2.val v)).trans (x.1.property _ h)
    have hp : 0 < freq x.2.val (x.2.val v) :=
      card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    omega⟩
  have hpack : Function.Bijective pack := by
    constructor
    · rintro ⟨m,f⟩ ⟨n,g⟩ h
      have hf : f.val = g.val := congrArg Subtype.val h
      have hm : m = n := by
        apply Subtype.ext
        apply Finsupp.ext
        intro i
        rw [← f.property.2, ← g.property.2, hf]
      subst n
      have : f = g := Subtype.ext hf
      subst g
      rfl
    · intro f
      have hz (i : ℕ) (h : 3 ≤ i) : freq f.val i = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        have := (mem_filter.mp hv).2
        have := f.property.2 v
        omega
      let m : Profiles := ⟨Finsupp.onFinset (range 3) (freq f.val)
        (fun i h => mem_range.mpr (by
          by_contra! hi
          exact h (hz i hi))), hz⟩
      exact ⟨⟨m, ⟨f.val, f.property.1, fun _ => rfl⟩⟩, rfl⟩
  let H := Equiv.ofBijective pack hpack
  letI : Fintype X := Fintype.ofEquiv (Three T) H.symm
  letI : ∀ m : Profiles, Fintype (Paint T m) := fun m =>
    Fintype.ofInjective (fun f : Paint T m => pack ⟨m,f⟩) (by
      intro f g h
      have hf : f.val = g.val :=
        congrArg (fun c : Three T => c.val) h
      exact Subtype.ext hf)
  let wt (m : Profiles) := 1 + (if m.val 0 = 1 then 1 else 0)
  have cm (m : Profiles) :
      chromaticSymmetricCoeff T m.val = Fintype.card (Paint T m) := by
    change Nat.card (Paint T m) = Fintype.card (Paint T m)
    exact Nat.card_eq_fintype_card
  let E (m : Profiles) :
      Fin (wt m * chromaticSymmetricCoeff T m.val) ≃
      (Σ _ : Paint T m, Fin (wt m)) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, cm, Fintype.card_sigma]
      simp [Nat.mul_comm])
  let R : (Σ m : Profiles, Σ _ : Paint T m, Fin (wt m)) ≃
      (Σ x : X, Fin (wt x.1)) :=
    { toFun := fun z => ⟨⟨z.1,z.2.1⟩,z.2.2⟩
      invFun := fun z => ⟨z.1.1,z.1.2,z.2⟩
      left_inv := by intro z; rfl
      right_inv := by intro z; rfl }
  have hj : J (chromaticSymmetricCoeff T) =
      ∑ f : Three T, (1 + if freq f.val 0 = 1 then 1 else 0) := by
    change Nat.card (Σ m : Profiles,
      Fin (wt m * chromaticSymmetricCoeff T m.val)) = _
    rw [Nat.card_congr ((Equiv.sigmaCongrRight E).trans R),
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    apply Fintype.sum_equiv H
    intro x
    change wt x.1 = 1 + if freq x.2.val 0 = 1 then 1 else 0
    rw [x.2.property.2]
  have split (f : Three T) :
      (if freq f.val 0 = 1 then 1 else 0 : ℕ) =
      ∑ r : V, if (∀ v, f.val v = 0 ↔ v = r) then 1 else 0 := by
    let s := univ.filter fun v => f.val v = 0
    have test (r : V) : (∀ v, f.val v = 0 ↔ v = r) ↔ s = {r} := by
      simp [s, Finset.ext_iff]
    change (if s.card = 1 then 1 else 0) = _
    simp_rw [test]
    by_cases h : s.card = 1
    · obtain ⟨r,hr⟩ := card_eq_one.mp h
      simp [hr]
    · have hn (r : V) : s ≠ {r} := fun e => h (card_eq_one.mpr ⟨r,e⟩)
      simp [h, hn]
  rw [hj, sum_add_distrib]
  simp_rw [split]
  rw [sum_comm]
  unfold moment
  congr 1
  · simpa [Nat.card_eq_fintype_card] using threeCount T hT
  · apply sum_congr rfl
    intro r _
    rw [← oneCount T hT r]
    simp [OneAt, Nat.card_eq_fintype_card, Fintype.card_subtype,
      ← Finset.sum_filter]

theorem treeSingleton (T : SimpleGraph V) (hT : T.IsTree) :
    A T := by
  exact ⟨hT, admissibleTree T hT, collect T hT⟩

private def g (n : ℕ) := 2 ^ n - 1

private theorem gp (n : ℕ) : g n + 1 = 2 ^ n := by
  unfold g
  have : 0 < (2 : ℕ) ^ n := Nat.pow_pos (by decide)
  omega

private theorem joinG (a b : ℕ) :
    g (a+b) = g a + g b + g a * g b := by
  have h : g (a+b) + 1 = (g a + 1) * (g b + 1) := by
    rw [gp, gp, gp, pow_add]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at h
  omega

private theorem sumG (s : Finset V) (e : V → ℕ) :
    ∑ i ∈ s, g (e i) ≤ g (∑ i ∈ s, e i) := by
  induction s using Finset.induction_on with
  | empty => simp [g]
  | @insert x s hx ih =>
    rw [sum_insert hx, sum_insert hx, joinG]
    omega

private theorem strictCap (s : Finset V) (e : V → ℕ) (a b m : ℕ)
    (hm : m < a) (hl : ∀ i ∈ s, e i ≤ m)
    (ht : m + ∑ i ∈ s, e i = a + b) :
    g m + ∑ i ∈ s, g (e i) < g a + g b := by
  induction s using Finset.induction_on generalizing m with
  | empty =>
    simp only [sum_empty] at ht
    omega
  | @insert x s hx ih =>
    rw [sum_insert hx] at ht ⊢
    have hx' := hl x (mem_insert_self _ _)
    have hl' (i) (hi : i ∈ s) := hl i (mem_insert_of_mem hi)
    by_cases h : m + e x < a
    · have hh := ih (m + e x) h
        (fun i hi => (hl' i hi).trans (Nat.le_add_right _ _)) (by omega)
      have := joinG m (e x)
      omega
    · let t := a - m
      let k := m + e x - a
      have hk : k < m := by omega
      have ht' : 0 < t := by omega
      have h₁ : m + t = a := by omega
      have h₂ : k + t = e x := by omega
      have h₃ : k + ∑ i ∈ s, e i = b := by omega
      have hg : g k < g m := by
        have hp : (2 : ℕ)^k < 2^m := Nat.pow_lt_pow_right (by decide) hk
        have := gp k
        have := gp m
        omega
      have hp : 0 < g t := by
        have hw : (2 : ℕ)^0 < 2^t := Nat.pow_lt_pow_right (by decide) ht'
        rw [pow_zero] at hw
        have := gp t
        omega
      have hp' := Nat.mul_lt_mul_of_pos_right hg hp
      have j₁ := joinG m t
      have j₂ := joinG k t
      have j₃ := joinG k (∑ i ∈ s, e i)
      rw [h₁] at j₁
      rw [h₂] at j₂
      rw [h₃] at j₃
      have := sumG s e
      omega

private theorem peak (s : Finset V) (e : V → ℕ) (a b : ℕ)
    (hs : s.Nonempty) (hab : b ≤ a)
    (ht : ∑ i ∈ s, e i = a+b)
    (hg : ∑ i ∈ s, g (e i) = g a + g b) :
    ∃ x ∈ s, e x = a := by
  obtain ⟨x,hx,hm⟩ := exists_max_image s e hs
  refine ⟨x,hx,?_⟩
  have hp : g (e x) ≤ g a + g b := by
    rw [← hg]
    exact single_le_sum (f := fun i => g (e i))
      (fun i _ => Nat.zero_le (g (e i))) hx
  rw [← add_sum_erase s e hx] at ht
  rw [← add_sum_erase s (fun i => g (e i)) hx] at hg
  by_cases h : e x < a
  · have := strictCap (s.erase x) e a b (e x) h
      (fun i hi => hm i (mem_of_mem_erase hi)) ht
    omega
  by_contra hn
  have h₁ : (2 : ℕ)^(a+1) ≤ 2^(e x) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : (2 : ℕ)^b ≤ 2^a := Nat.pow_le_pow_right (by decide) hab
  rw [pow_succ] at h₁
  have := gp a
  have := gp b
  have := gp (e x)
  omega

private def block (n k : ℕ) := 3 * 2^(n+1) + 2*(n+2) + 2*k

private theorem window (n k : ℕ) (hk : k ≤ g n) :
    3 * 2^(n+1) ≤ block n k ∧ block n k < 3 * 2^(n+2) := by
  have hn : n < (2 : ℕ)^n := by
    clear hk
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ]
      omega
  have := gp n
  unfold block
  simp only [pow_succ]
  omega

private theorem blockInj (n m k l : ℕ) (hk : k ≤ g n) (hl : l ≤ g m)
    (h : block n k = block m l) : n = m ∧ k = l := by
  obtain ⟨a,b⟩ := window n k hk
  obtain ⟨c,d⟩ := window m l hl
  have he : n = m := by
    rcases lt_trichotomy n m with hn | hn | hn
    · have hp : (2 : ℕ)^(n+2) ≤ 2^(m+1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · exact hn
    · have hp : (2 : ℕ)^(m+2) ≤ 2^(n+1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
  subst m
  unfold block at h
  exact ⟨rfl, by omega⟩

private theorem twoErase (u v : V) (huv : u ≠ v) (f : V → ℕ) :
    ∑ x, f x = f u + (f v + ∑ x ∈ (univ.erase u).erase v, f x) := by
  rw [← add_sum_erase univ f (mem_univ u),
    ← add_sum_erase (univ.erase u) f (mem_erase.mpr ⟨huv.symm,mem_univ v⟩)]

private theorem recover {d e : V → ℕ} (a b : ℕ) (hab : b ≤ a)
    (hn : 1 < Fintype.card V) (he : ∀ i, e i + 1 = d i)
    (ht : ∑ i, e i = a+b)
    (hg : ∑ i, g (e i) = g a + g b) : Shape d a b := by
  obtain ⟨u,hu,h₁⟩ := peak univ e a b
    (card_pos.mp (by rw [card_univ]; omega)) hab ht hg
  rw [← add_sum_erase univ e hu, h₁] at ht
  rw [← add_sum_erase univ (fun i => g (e i)) hu, h₁] at hg
  have hs : (univ.erase u).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem hu, card_univ]
    omega
  obtain ⟨v,hv,h₂⟩ := peak (univ.erase u) e b 0 hs (Nat.zero_le _)
    (by omega) (by rw [show g 0 = 0 by rfl]; omega)
  refine ⟨u,v,(mem_erase.mp hv).1.symm, by rw [← he, h₁],
    by rw [← he, h₂], ?_⟩
  rw [← add_sum_erase (univ.erase u) e hv, h₂] at ht
  intro w hwu hwv
  have hw : w ∈ (univ.erase u).erase v := by simp [hwu, hwv]
  have hh : e w ≤ ∑ i ∈ (univ.erase u).erase v, e i :=
    single_le_sum (fun _ _ => Nat.zero_le _) hw
  have := he w
  omega

theorem dyadicCap {d : V → ℕ} (hd : Admissible d) (a b : ℕ) :
    moment d = code a b ↔ Shape d a b := by
  have hc : code a b = block (a+b) (g a + g b) := by
    unfold code block
    rw [pow_succ (2 : ℕ) a, pow_succ (2 : ℕ) b]
    have := gp a
    have := gp b
    omega
  by_cases hn : 1 < Fintype.card V
  · let n := Fintype.card V - 2
    let e (i : V) := d i - 1
    have cn : Fintype.card V = n + 2 := by omega
    have he (i : V) : e i + 1 = d i := by
      have := hd.2 hn i
      unfold e
      omega
    have ht : ∑ i, e i = n := by
      have hs : ∑ i, (e i + 1) = 2 * (Fintype.card V - 1) := by
        calc
          _ = ∑ i, d i := sum_congr rfl (fun i _ => he i)
          _ = _ := hd.1
      rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul,
        Nat.mul_one, cn] at hs
      have hsub : n + 2 - 1 = n + 1 := by omega
      rw [hsub] at hs
      omega
    have hm : moment d = block n (∑ i, g (e i)) := by
      have hp (i : V) : 2 ^ d i = 2 * g (e i) + 2 := by
        rw [← he i, pow_succ]
        have := gp (e i)
        omega
      unfold moment block
      rw [show Fintype.card V - 1 = n + 1 by omega]
      simp_rw [hp]
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul]
      omega
    rw [hm,hc]
    constructor
    · intro h
      have h₁ := sumG univ e
      rw [ht] at h₁
      have h₂ : g a + g b ≤ g (a+b) := by
        rw [joinG]
        omega
      obtain ⟨h₃,h₄⟩ := blockInj _ _ _ _ h₁ h₂ h
      rw [h₃] at ht
      rcases le_total b a with hab | hab
      · exact recover a b hab hn he ht h₄
      · obtain ⟨u,v,huv,hu,hv,hw⟩ :=
          recover b a hab hn he (by rw [Nat.add_comm]; exact ht)
            (by rw [Nat.add_comm (g b)]; exact h₄)
        exact ⟨v,u,huv.symm,hv,hu,fun w h₁ h₂ => hw w h₂ h₁⟩
    · rintro ⟨u,v,huv,hu,hv,hw⟩
      have eu : e u = a := by have := he u; omega
      have ev : e v = b := by have := he v; omega
      have ew (w) (h : w ∈ (univ.erase u).erase v) : e w = 0 := by
        obtain ⟨hv',h'⟩ := mem_erase.mp h
        have := hw w (mem_erase.mp h').1 hv'
        have := he w
        omega
      have ez : ∑ w ∈ (univ.erase u).erase v, e w = 0 :=
        sum_eq_zero ew
      have gz : ∑ w ∈ (univ.erase u).erase v, g (e w) = 0 :=
        sum_eq_zero (fun w h => by rw [ew w h]; rfl)
      rw [twoErase u v huv e, eu, ev, ez, Nat.add_zero] at ht
      rw [twoErase u v huv (fun i => g (e i)), eu, ev, gz, Nat.add_zero, ht]
  · have hz (i : V) : d i = 0 := by
      have hsum : ∑ j, d j = 0 := by
        calc
          _ = 2 * (Fintype.card V - 1) := hd.1
          _ = 0 := by
            rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hn), Nat.mul_zero]
      have h' : d i ≤ ∑ j, d j :=
        single_le_sum (f := d) (fun j _ => Nat.zero_le (d j)) (mem_univ i)
      rw [hsum] at h'
      exact Nat.eq_zero_of_le_zero h'
    have hm : moment d = 3 + Fintype.card V := by
      simp [moment, hz, show Fintype.card V - 1 = 0 by omega]
    constructor
    · intro h
      rw [hm,hc] at h
      unfold block at h
      have hp : 0 < (2 : ℕ)^(a+b) := Nat.pow_pos (by decide)
      rw [pow_succ] at h
      omega
    · rintro ⟨u,v,huv,_⟩
      exact (hn (Fintype.one_lt_card_iff.mpr ⟨u,v,huv⟩)).elim

private theorem budget (T : SimpleGraph V) (hT : T.IsTree)
    (u v : V) (huv : u ≠ v) :
    deg T u + deg T v + (∑ x ∈ (univ.erase u).erase v, deg T x) =
      2 * (Fintype.card V - 1) ∧
    ((univ.erase u).erase v).card + 2 = Fintype.card V := by
  have h := (admissibleTree T hT).1
  rw [twoErase u v huv] at h
  have hn := Fintype.one_lt_card_iff.mpr ⟨u,v,huv⟩
  constructor
  · omega
  · rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm,mem_univ v⟩),
      card_erase_of_mem (mem_univ u), card_univ]
    omega

theorem doubleStarShape (T : SimpleGraph V)
    (hT : T.IsTree) (hDS : IsDoubleStar T) :
    ∃ a b : ℕ, Shape (deg T) a b := by
  obtain ⟨u,v,ha,hh⟩ := hDS
  let s := univ.filter fun x => T.Adj u x
  let t := univ.filter fun x => T.Adj v x
  have hst : s ∪ t = univ := by
    ext x
    simp only [s,t,mem_union,mem_filter,mem_univ,true_and,iff_true]
    by_cases hx : x = u
    · subst x
      exact Or.inr ha.symm
    by_cases hy : x = v
    · subst x
      exact Or.inl ha
    exact hh x hx hy
  have hl : Fintype.card V ≤ deg T u + deg T v := by
    rw [degreeCard, degreeCard]
    change Fintype.card V ≤ s.card + t.card
    have := card_union_le s t
    rw [hst, card_univ] at this
    exact this
  have hn := Fintype.one_lt_card_iff.mpr ⟨u,v,ha.ne⟩
  have hp := (admissibleTree T hT).2 hn
  obtain ⟨h₁,h₂⟩ := budget T hT u v ha.ne
  refine ⟨deg T u - 1,deg T v - 1,u,v,ha.ne,
    by have := hp u; omega, by have := hp v; omega, ?_⟩
  intro w hwu hwv
  let S := (univ.erase u).erase v
  have hw : w ∈ S := by simp [S,hwu,hwv]
  have hw' := hp w
  by_contra h
  have hlt : (∑ _x ∈ S, (1 : ℕ)) < ∑ x ∈ S, deg T x := by
    apply sum_lt_sum (fun x _ => hp x)
    exact ⟨w,hw,by omega⟩
  simp only [sum_const, smul_eq_mul, Nat.mul_one] at hlt
  unfold S at hlt
  omega

private theorem leafUnique (T : SimpleGraph V) {x y z : V}
    (h : deg T x = 1) (hy : T.Adj x y) (hz : T.Adj x z) :
    y = z := by
  rw [degreeCard] at h
  obtain ⟨w,hw⟩ := card_eq_one.mp h
  have h₁ : y ∈ univ.filter fun i => T.Adj x i :=
    mem_filter.mpr ⟨mem_univ _,hy⟩
  have h₂ : z ∈ univ.filter fun i => T.Adj x i :=
    mem_filter.mpr ⟨mem_univ _,hz⟩
  rw [hw, mem_singleton] at h₁ h₂
  exact h₁.trans h₂.symm

private theorem layout (T : SimpleGraph V) (hT : T.IsTree)
    {a b : ℕ} (hp : Shape (deg T) a b) :
    ∃ u v : V, deg T u = a+1 ∧ deg T v = b+1 ∧
      (∀ x, T.Adj u x ∨ T.Adj v x) ∧
      (∀ x, T.Adj u x → T.Adj v x → False) ∧
      (∀ x y, T.Adj x y ↔
        (x = u ∧ T.Adj u y) ∨ (x = v ∧ T.Adj v y) ∨
        (y = u ∧ T.Adj u x) ∨ (y = v ∧ T.Adj v x)) := by
  obtain ⟨u,v,huv,hu,hv,hw⟩ := hp
  have dis (x : V) (h₁ : T.Adj u x) (h₂ : T.Adj v x) : False :=
    huv (leafUnique T (hw x h₁.ne.symm h₂.ne.symm) h₁.symm h₂.symm)
  let s := univ.filter fun x => T.Adj u x
  let t := univ.filter fun x => T.Adj v x
  have hst : Disjoint s t := disjoint_left.mpr
    (fun {x} hx hy => dis x (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  obtain ⟨h₁,h₂⟩ := budget T hT u v huv
  have he : ∑ x ∈ (univ.erase u).erase v, deg T x =
      ((univ.erase u).erase v).card := by
    calc
      _ = ∑ _x ∈ (univ.erase u).erase v, (1 : ℕ) := by
        apply sum_congr rfl
        intro x hx
        exact hw x (mem_erase.mp (mem_erase.mp hx).2).1 (mem_erase.mp hx).1
      _ = _ := by simp
  have hc : s ∪ t = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, card_union_of_disjoint hst]
    change Fintype.card V ≤
      (univ.filter fun x => T.Adj u x).card +
      (univ.filter fun x => T.Adj v x).card
    rw [← degreeCard, ← degreeCard]
    omega
  have cov (x : V) : T.Adj u x ∨ T.Adj v x := by
    have hx : x ∈ s ∪ t := hc.symm ▸ mem_univ x
    simpa [s,t] using hx
  refine ⟨u,v,hu,hv,cov,dis,?_⟩
  intro x y
  constructor
  · intro h
    by_cases hx : x = u
    · exact Or.inl ⟨hx,hx ▸ h⟩
    by_cases hx' : x = v
    · exact Or.inr (Or.inl ⟨hx',hx' ▸ h⟩)
    have hd := hw x hx hx'
    rcases cov x with a | a
    · exact Or.inr (Or.inr (Or.inl ⟨leafUnique T hd h a.symm,a⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨leafUnique T hd h a.symm,a⟩))
  · rintro (⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩)
    · exact h
    · exact h
    · exact h.symm
    · exact h.symm

private noncomputable def glue (P Q : V → Prop)
    (hc : ∀ x, P x ∨ Q x) (hd : ∀ x, P x → Q x → False) :
    ({x // P x} ⊕ {x // Q x}) ≃ V :=
  Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) (by
    constructor
    · rintro (x | x) (y | y) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · change x.val = y.val at h
        exact (hd _ x.property (h.symm ▸ y.property)).elim
      · change x.val = y.val at h
        exact (hd _ (h.symm ▸ y.property) x.property).elim
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro x
      rcases hc x with h | h
      · exact ⟨Sum.inl ⟨x,h⟩,rfl⟩
      · exact ⟨Sum.inr ⟨x,h⟩,rfl⟩)

private theorem pointed {X Y : Type} [Fintype X] [Fintype Y]
    (h : Nat.card X = Nat.card Y) (x : X) (y : Y) :
    ∃ e : X ≃ Y, e x = y := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  let e := Fintype.equivOfCardEq h
  exact ⟨e.trans (Equiv.swap (e x) y), by simp⟩

theorem shapeIso (T : SimpleGraph V) (U : SimpleGraph W)
    (hT : T.IsTree) (hU : U.IsTree) {a b : ℕ}
    (hp : Shape (deg T) a b) (hq : Shape (deg U) a b) :
    Nonempty (T ≃g U) := by
  obtain ⟨u,v,hu,hv,ct,dt,rt⟩ := layout T hT hp
  obtain ⟨p,q,hp',hq',cu,du,ru⟩ := layout U hU hq
  have huv : T.Adj u v := (ct v).resolve_right (fun h => h.ne rfl)
  have hpq : U.Adj p q := (cu q).resolve_right (fun h => h.ne rfl)
  obtain ⟨l,hl⟩ := pointed
    (X := {x : V // T.Adj u x}) (Y := {x : W // U.Adj p x})
    (hu.trans hp'.symm) ⟨v,huv⟩ ⟨q,hpq⟩
  obtain ⟨r,hr⟩ := pointed
    (X := {x : V // T.Adj v x}) (Y := {x : W // U.Adj q x})
    (hv.trans hq'.symm) ⟨u,huv.symm⟩ ⟨p,hpq.symm⟩
  let s := glue (T.Adj u) (T.Adj v) ct dt
  let t := glue (U.Adj p) (U.Adj q) cu du
  let e := (s.symm.trans (Equiv.sumCongr l r)).trans t
  have ml (x : {x : V // T.Adj u x}) : e x.val = (l x).val := by
    change e (s (Sum.inl x)) = _
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have mr (x : {x : V // T.Adj v x}) : e x.val = (r x).val := by
    change e (s (Sum.inr x)) = _
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have eu : e u = p := (mr ⟨u,huv.symm⟩).trans (congrArg Subtype.val hr)
  have ev : e v = q := (ml ⟨v,huv⟩).trans (congrArg Subtype.val hl)
  have maps (x : V) :
      (U.Adj p (e x) ↔ T.Adj u x) ∧ (U.Adj q (e x) ↔ T.Adj v x) := by
    rcases ct x with h | h
    · have h' : U.Adj p (e x) := by
        rw [ml ⟨x,h⟩]
        exact (l ⟨x,h⟩).property
      exact ⟨iff_of_true h' h, iff_of_false (du _ h') (dt _ h)⟩
    · have h' : U.Adj q (e x) := by
        rw [mr ⟨x,h⟩]
        exact (r ⟨x,h⟩).property
      exact ⟨iff_of_false (fun a => du _ a h') (fun a => dt _ a h),
        iff_of_true h' h⟩
  have ep (x : V) : e x = p ↔ x = u := by
    rw [← eu, e.injective.eq_iff]
  have eq (x : V) : e x = q ↔ x = v := by
    rw [← ev, e.injective.eq_iff]
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro x y
  change U.Adj (e x) (e y) ↔ T.Adj x y
  rw [ru, rt, ep, eq, ep, eq, (maps x).1, (maps x).2,
    (maps y).1, (maps y).2]

end ExponentialDegreeMoment

theorem stanley_tree_conjecture_for_double_stars {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (T₁ : SimpleGraph V) (T₂ : SimpleGraph W)
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (hDS : IsDoubleStar T₁)
    (h_eq : ∀ m : ℕ →₀ ℕ, chromaticSymmetricCoeff T₁ m = chromaticSymmetricCoeff T₂ m) :
    Nonempty (T₁ ≃g T₂) := by
  obtain ⟨ht₁, hd₁, hj₁⟩ := ExponentialDegreeMoment.treeSingleton T₁ hT₁
  obtain ⟨ht₂, hd₂, hj₂⟩ := ExponentialDegreeMoment.treeSingleton T₂ hT₂
  obtain ⟨a, b, hp⟩ := ExponentialDegreeMoment.doubleStarShape T₁ ht₁ hDS
  have he := congrArg ExponentialDegreeMoment.J (funext h_eq)
  have hc := (ExponentialDegreeMoment.dyadicCap hd₁ a b).mpr hp
  have hq := (ExponentialDegreeMoment.dyadicCap hd₂ a b).mp
    (hj₂.symm.trans (he.symm.trans (hj₁.trans hc)))
  exact ExponentialDegreeMoment.shapeIso T₁ T₂ ht₁ ht₂ hp hq
