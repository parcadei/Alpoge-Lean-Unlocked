module

public import P.ExistsResidueSpecialization_M80458

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : BlowupSequenceOpenCover L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def combine_reindexed_coordinate_families (eval_sum_elim_eq_algebra_map_mul : κ → ι) {q q' : ℕ} (X : κ → characteristic_locus → mem_of_coordinate_extension E.w.D q) (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q') :
    κ → characteristic_locus → mem_of_coordinate_extension E.w.D q :=
  fun k => E.w.galois_translate 1 (X k) fun o => -E.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses (eval_sum_elim_eq_algebra_map_mul k)) o

def paired_coordinate_value_2 (eval_sum_elim_eq_algebra_map_mul : κ → ι) {q q' : ℕ} (X : κ → characteristic_locus → mem_of_coordinate_extension E.w.D q) (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q') :
    E.w.W.M.F :=
  witt_lift_matrix_condition E.w.W fun o => fun k => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k o

def coordinate_family_value (eval_sum_elim_eq_algebra_map_mul : κ → ι) (N : ℕ) {q q' : ℕ} (X : κ → characteristic_locus → mem_of_coordinate_extension E.w.D q) (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q') :
    E.w.W.M.F :=
  witt_lift_matrix_condition E.w.W fun o => ((fun b => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) N (E.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses b) o)), fun k => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k o)

def galois_weight_bound_3 (κ : Type) [Fintype κ] (q : ℕ) : ℝ := Fintype.card κ * Fintype.card E.w.D * Real.log q

def coordinate_correlation (eval_sum_elim_eq_algebra_map_mul : κ → ι) (Θ : ι → galois_weight_type L) (s : ℝ) {q q' : ℕ} [NeZero q'] (X : κ → characteristic_locus → mem_of_coordinate_extension E.w.D q)
    (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q') : E.w.W.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ (fun b => E.A • E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) ⊞₂ s.toNNReal • E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses

def galois_coordinate_compatibility_1 (infinite_place_bounds_1 : ℕ) (eval_sum_elim_eq_algebra_map_mul : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → characteristic_locus → mem_of_coordinate_extension E.w.D q)
    (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q') : Prop :=
  1 ≤ m ∧ (m : ℝ) ≤ E.Z ∧ siegel_uniformization_1 (fun o => ((fun k => X k o), fun b => SiegelGeometryCoreHypotheses b o)) ∧
    (Fintype.card ι : ℝ) ≤ E.Z ^ infinite_place_bounds_1 ∧ (Fintype.card κ : ℝ) ≤ E.Z ^ infinite_place_bounds_1 ∧
    E.galois_weight_bound_3 κ q ≤ E.Z ^ infinite_place_bounds_1 ∧ E.galois_weight_bound_3 ι q' ≤ E.Z ^ infinite_place_bounds_1 ∧ SmallRangeSequence E.w E.sc m q ∧ SmallRangeSequence E.w E.sc m q' ∧
    (Fintype.card E.w.D : ℝ) * q' ≤ E.sc.τ * q / 32 ∧ q * E.Υ ≤ E.top ∧ q' * E.Υ ≤ E.top

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
