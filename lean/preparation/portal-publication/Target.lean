import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic

open scoped ENNReal

abbrev SnellmanKozlov.FVector (n : ℕ) := Fin (n + 1) → ℕ

open SnellmanKozlov

/-- Count faces in each degree, including the empty face in degree zero. -/
def SnellmanKozlov.faceCounts {n : ℕ} (faces : Finset (Finset (Fin n))) : FVector n :=
  fun k => (faces.filter fun face => face.card = k.val).card

/-- Proper complexes are downsets containing the empty face and every singleton. -/
noncomputable def SnellmanKozlov.properVectors (n : ℕ) : Finset (FVector n) := by
  classical
  exact ((Finset.univ : Finset (Finset (Finset (Fin n)))).filter fun faces =>
    (∀ ⦃face subface : Finset (Fin n)⦄, face ∈ faces → subface ⊆ face → subface ∈ faces) ∧
    ∅ ∈ faces ∧ (∀ v : Fin n, {v} ∈ faces)).image faceCounts

/-- The binomial interval and normalized chain describe the integer points of the
real convex hull of the proper vectors by Proposition 2. -/
noncomputable def SnellmanKozlov.latticeVectors {n : ℕ} (hn : 1 ≤ n) : Finset (FVector n) := by
  classical
  let one : Fin (n + 1) := ⟨1, by omega⟩
  exact (Fintype.piFinset fun k : Fin (n + 1) => Finset.range (n.choose k.val + 1)).filter
    fun f => (f 0 : ℝ) = 1 ∧ (f one : ℝ) = n ∧
      Antitone (fun k : Fin (n + 1) => (f k : ℝ) / (n.choose k.val : ℝ))

/-- The greatest occupied degree, with sentinel −1 for the zero vector. -/
def SnellmanKozlov.top {n : ℕ} (f : FVector n) : ℤ :=
  let occupied := Finset.univ.filter fun k : Fin (n + 1) => 0 < f k
  if h : occupied.Nonempty then ((occupied.max' h).val : ℤ) else -1

/-- The first degree below the binomial capacity, with sentinel n+1 when all are full. -/
def SnellmanKozlov.indeg {n : ℕ} (f : FVector n) : ℕ :=
  let deficient := Finset.univ.filter fun k : Fin (n + 1) => f k < n.choose k.val
  if h : deficient.Nonempty then (deficient.min' h).val else n + 1

/-- Index the proper transfer by degrees −1, 0, 1, …, n. -/
noncomputable def SnellmanKozlov.properTransfer (n δ : ℕ) :
    Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℕ :=
  let degree : Fin 2 ⊕ Fin n → ℤ := Sum.elim (fun i => (i.val : ℤ) - 1)
    (fun i => (i.val : ℤ) + 1)
  Matrix.of fun i j => ((properVectors n).filter fun f =>
    top f = degree j ∧ degree i < (indeg f : ℤ) + (δ : ℤ)).card

/-- Index the lattice transfer by positive degrees 1, …, n as in equation (42). -/
noncomputable def SnellmanKozlov.latticeTransfer (n δ : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j =>
    let hn : 1 ≤ n := by have := i.isLt; omega
    ((latticeVectors hn).filter fun f =>
      top f = (j.val : ℤ) + 1 ∧ (i.val : ℤ) + 1 < (indeg f : ℤ) + (δ : ℤ)).card

def wishpool_target_prop : Prop :=
  ∀ n δ : ℕ, 4 ≤ n → 1 ≤ δ →
    let ρP := spectralRadius ℂ ((SnellmanKozlov.properTransfer n δ).map (fun k : ℕ => (k : ℂ)))
    let ρL := spectralRadius ℂ ((SnellmanKozlov.latticeTransfer n δ).map (fun k : ℕ => (k : ℂ)))
    0 < ρL.toReal ∧ ρP.toReal / ρL.toReal < 1
