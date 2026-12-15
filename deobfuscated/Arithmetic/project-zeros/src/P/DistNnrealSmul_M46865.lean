module

public import P.SquareCornerBounds_M67794
public import P.HomogeneousSpanEqCoreRelation_M00286
public import P.UniformFamilyIntegralBound_M08896
public import P.MatrixFactorZero_M50049

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticMatrixMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.DiscreteScaleBounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem lift_neg_lift {R : Type} [CommRing R] {r : ℕ} (a : R) (v : Fin (r + 1) → R) :
    PrimeMeasureTheory.exists_unique_power_series_lift (-a) (PrimeMeasureTheory.exists_unique_power_series_lift a v) = v := by
  simp only [PrimeMeasureTheory.exists_unique_power_series_lift, Matrix.mulVec_mulVec, PrimeMeasureTheory.matrix_family_mul, neg_add_cancel, PrimeMeasureTheory.matrix_factor_zero, Matrix.one_mulVec]

theorem lift_neg_cancel {R : Type} [CommRing R] {r : ℕ} (a : R) (v : Fin (r + 1) → R) :
    PrimeMeasureTheory.exists_unique_power_series_lift a (PrimeMeasureTheory.exists_unique_power_series_lift (-a) v) = v := by
  simp only [PrimeMeasureTheory.exists_unique_power_series_lift, Matrix.mulVec_mulVec, PrimeMeasureTheory.matrix_family_mul, add_neg_cancel, PrimeMeasureTheory.matrix_factor_zero, Matrix.one_mulVec]

def group_coordinate_equiv {R : Type} [CommRing R] {ι G : Type} {r : ℕ} (s : G → R) :
    ((ι × Fin (r + 1)) × G → R) ≃ ((ι × Fin (r + 1)) × G → R) where
  toFun V ν := PrimeMeasureTheory.exists_unique_power_series_lift (s ν.2) (fun i => V ((ν.1.1, i), ν.2)) ν.1.2
  invFun V ν := PrimeMeasureTheory.exists_unique_power_series_lift (-s ν.2) (fun i => V ((ν.1.1, i), ν.2)) ν.1.2
  left_inv V := by
    funext ν
    exact congrFun (lift_neg_lift (s ν.2) fun i => V ((ν.1.1, i), ν.2)) ν.1.2
  right_inv V := by
    funext ν
    exact congrFun (lift_neg_cancel (s ν.2) fun i => V ((ν.1.1, i), ν.2)) ν.1.2

open Classical in
theorem uniformization_reindex_residues {P : Nat.Primes} {n : ℕ} {κ : Type} [Fintype κ] {r : ℕ}
    (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n))
    (hE : siegel_uniformization_1 (fun o i => E i o)) :
    siegel_uniformization_1 (fun o (ν : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      PrimeMeasureTheory.exists_unique_power_series_lift (s ν.2) (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2) :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv hE (group_coordinate_equiv s)

set_option maxHeartbeats 800000 in
open Classical in
theorem residue_family_weight_bound (w : FlatUltrafilterModel L) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {κ : Type} [Fintype κ] {r : ℕ}
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ β i, nonnegative_function_family_bound n (A β i)) (t : ℝ≥0)
    (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n))
    (hE : siegel_uniformization_1 (fun o i => E i o)) :
    galois_residue_profile w P n (fun β i => t • A β i) s E = t • galois_residue_profile w P n A s E := by
  have h := w.exists_derivation_over_algebraic_extension.weighted_span_nnreal_smul P h7 (a := fun ν : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A ν.1.1 ν.1.2)
    (fun ν => hA ν.1.1 ν.1.2) t (uniformization_reindex_residues s E hE)
  unfold galois_residue_profile
  exact h

set_option maxHeartbeats 800000 in
open Classical in
theorem galois_coordinate_transform (w : FlatUltrafilterModel L) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {κ : Type} [Fintype κ] {r : ℕ}
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ β i, nonnegative_function_family_bound n (A β i))
    (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n))
    (hE : siegel_uniformization_1 (fun o i => E i o)) :
    (galois_residue_profile w P n A s E).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have h := w.exists_derivation_over_algebraic_extension.projection_coloring_eq_zero_1 P h7 (fun ν => hA ν.1.1 ν.1.2) (uniformization_reindex_residues s E hE)
  unfold galois_residue_profile
  exact h

theorem dist_nnreal_smul {K : Type} [Field K] {M : Fin_101.{0} K} (x y : M.F) (t : ℝ≥0) :
    dist (t • x) (t • y) = t * dist x y :=
  Ari_102.MetricCone.dist_smul_smul t x y

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticMatrixMeasure
