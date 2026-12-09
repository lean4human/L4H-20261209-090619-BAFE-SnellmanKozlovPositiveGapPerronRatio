-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Combinatorics.Kozlov.PositiveGapPerronRatio

open D5.S3.Combinatorics.Kozlov

private theorem properVectors_eq (n : ℕ) : SnellmanKozlov.properVectors n = properVectors n := by
  classical
  apply Finset.ext
  intro f
  simp only [SnellmanKozlov.properVectors, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_properVectors, SnF, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨faces, ⟨hdown, hempty, hsingle⟩, hf⟩
    exact ⟨faces, ⟨hdown, hempty, hsingle⟩, hf⟩
  · rintro ⟨faces, hfaces, hf⟩
    exact ⟨faces, ⟨hfaces.down, hfaces.empty_mem, hfaces.singleton_mem⟩, hf⟩

private theorem latticeVectors_eq {n : ℕ} (hn : 1 ≤ n) :
    SnellmanKozlov.latticeVectors hn = latticeVectors hn := by
  classical
  unfold SnellmanKozlov.latticeVectors latticeVectors
  apply Finset.filter_congr
  intro f _
  constructor
  · rintro ⟨hzero, hone, hanti⟩
    exact ⟨by simpa only [realVector, Nat.cast_one] using hzero,
      by simpa only [realVector, firstDegree, Nat.cast_one, one_mul] using hone,
      hanti, fun k => Nat.cast_nonneg (f k)⟩
  · intro h
    exact ⟨by simpa only [realVector, Nat.cast_one] using h.zero,
      by simpa only [realVector, firstDegree, Nat.cast_one, one_mul] using h.one, h.anti⟩

private theorem properTransfer_eq (n δ : ℕ) :
    SnellmanKozlov.properTransfer n δ = properPositiveGapTransfer n δ := by
  unfold SnellmanKozlov.properTransfer properPositiveGapTransfer
  rw [properVectors_eq] <;> rfl

private theorem latticeTransfer_eq (n δ : ℕ) :
    SnellmanKozlov.latticeTransfer n δ = latticePositiveGapTransfer n δ := by
  ext i j
  let hn : 1 ≤ n := by have := i.isLt; omega
  change ((SnellmanKozlov.latticeVectors hn).filter (fun f =>
    top f = (j.val : ℤ) + 1 ∧ (i.val : ℤ) + 1 < (indeg f : ℤ) + (δ : ℤ))).card =
    ((latticeVectors hn).filter (fun f => topState hn f = j ∧ positiveGapCondition δ i f)).card
  rw [latticeVectors_eq hn]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro f hf
  have hdegree := topState_val hn (normalized_one_fixed hn ((mem_latticeVectors hn).mp hf))
  have htop : top f = (j.val : ℤ) + 1 ↔ topState hn f = j := by
    rw [← hdegree]
    constructor
    · intro h
      apply Fin.ext
      omega
    · intro h
      rw [h]
  have hgap : (i.val : ℤ) + 1 < (indeg f : ℤ) + (δ : ℤ) ↔
      positiveGapCondition δ i f := by
    unfold positiveGapCondition
    omega
  exact and_congr htop hgap

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, properTransfer_eq, latticeTransfer_eq] using
    (fun (n δ : ℕ) (hn : 4 ≤ n) (hδ : 1 ≤ δ) =>
      (positive_gap_perron_root_ratio n δ hn hδ).2.2.2)
