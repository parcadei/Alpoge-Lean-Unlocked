module

public import P.DegreeBoundOfCoordinatesMem_M44989
import P.AverageBoundsSup_M06565
import P.Tower_M97999

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace SubspaceDegree
open DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
    [Fintype κ']
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem compare_compatible_matrix_images (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι
    ι' ℚ} {N : ℝ}
    (hN : 0 < N) (hg : rational_matrix_height_bound g N) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ int_102.Sub.exi_108 (t' -
      t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.rational_matrix_weight_1 S' t' ≤ d.rational_matrix_weight_1 S t + Fin_101.eta_100 (M := A.M) (S.map t) * Real.log N +
      3 * scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card ι') :=
  PrimeMatrixFamilies.compare_compatible_matrix_images d hS hS' hN hg h₁ h₂ h₃
theorem exi_200 (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ} (t₃ :
    Matrix κ ι' ℚ)
    (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.rational_matrix_weight_1 S t₁ + d.rational_matrix_weight_1 S' t₂ - scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card ι') ≤
      d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (Matrix.fromBlocks t₁ t₃ 0 t₂) :=
  PrimeMatrixFamilies.exi_200 d hS hS' t₃ h₁ h₂
theorem generated_sublattice_inf_matrix [DecidableEq ι] (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') (t : Matrix κ ι ℚ) (t'
    : Matrix κ ι' ℚ)
    {x : ℚ} (hx : x ≠ 0) :
    d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (Matrix.fromCols t (x • t')) +
        d.rational_matrix_weight_1 (is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (Matrix.fromCols t (x • t')) ⊥)
          (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) =
      d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (Matrix.fromCols t t') +
        d.rational_matrix_weight_1 (is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (Matrix.fromCols t t') ⊥)
          (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) +
        Fin_101.eta_100 (M := A.M) (S'.map t') * Real.log |(x : ℝ)| :=
  PrimeMatrixFamilies.generated_sublattice_inf_matrix d hS hS' t t' hx
theorem matrix_size_le_reciprocal_bound [DecidableEq ι] {X : A.M.Sub (ι ⊕ ι')} (hX : A.GeneratedSublattice X) :
    d.rational_matrix_weight_1 X (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ≤ scaled_observable_preserves_invariant_tensors (Fintype.card ι +
      Fintype.card ι') :=
  PrimeMatrixFamilies.matrix_size_le_reciprocal_bound d hX
variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}
theorem log_norm_bot_eq_zero (h₀ : A.GeneratedSublattice S₀) : d.finite_support_mul_log_norm S₀ t ⊥ = 0 :=
  d.matrix_log_eq_zero_of_map_bot (PrimeMatrixFamilies.generated_inf_matrix_image h₀ generated_sublattice_bot_1) (eq_bot_iff.2 (int_102.Sub.map_le_iff_le_comap_2.2
    inf_le_right))
theorem finite_degree_top : d.finite_support_mul_log_norm S₀ t ⊤ = d.rational_matrix_weight_1 S₀ t := by
  simp [finite_support_mul_log_norm]
theorem abs_log_norm_sub_le (h₀ : A.GeneratedSublattice S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.GeneratedSublattice U) {q :
    ℚ} (hq : 0 < q)
    (hn : rational_matrix_height_bound t q) : |d.finite_support_mul_log_norm S₀ t U - (d.rational_matrix_weight_1 S₀ t - d.rational_matrix_weight_1 (is_big_o_finset_sum S₀ U) (Matrix.fromCols t (q •
      1)) +
      Fin_101.eta_100 U * Real.log q)| ≤ 3 * scaled_observable_preserves_invariant_tensors (2 * Fintype.card ι + 1) :=
  PrimeMatrixFamilies.abs_log_norm_sub_le d h₀ ht hU hq hn
theorem generated_sublattice_congruence_bound (h₀ : A.GeneratedSublattice S₀) (hS' : A.GeneratedSublattice S') {t' : Matrix Unit ι' ℚ} {g : Matrix ι
    ι' ℚ} {q : ℚ} (hq : q ≠ 0)
    (hg : rational_matrix_height_bound g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S₀) (h₂ : S' ≤ int_102.Sub.exi_108 (t' - q • (t * g))
      ⊥) :
    d.rational_matrix_weight_1 S' t' ≤ d.finite_support_mul_log_norm S₀ t (S'.map t') + Fin_101.eta_100 (M := A.M) (S'.map t') * Real.log |(q : ℝ)| +
      3 * scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card ι') :=
  PrimeMatrixFamilies.generated_sublattice_congruence_bound d h₀ hS' hq hg h₁ h₂
theorem sublattice_prime_discrepancy_bound (h₀ : A.GeneratedSublattice S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.GeneratedSublattice U)
    (hU' : A.GeneratedSublattice U') :
    (d.finite_support_mul_log_norm S₀ t U + d.deg U) + (d.finite_support_mul_log_norm S₀ t U' + d.deg U') + ∑' ℓ : Nat.Primes, Real.log ℓ *
      A.prime_local_discrepancy ℓ U U' -
      4 * Fintype.card ι ≤ (d.finite_support_mul_log_norm S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.finite_support_mul_log_norm S₀ t (U ⊓ U') + d.deg
        (U ⊓ U')) :=
  PrimeMatrixFamilies.sublattice_prime_discrepancy_bound d h₀ ht hU hU'
theorem _root_.Ari_102.DenseRationalPlaceSystem.generated_odd_block {z : A.M.F} (hz : A.type_a_weight_parity_condition z) (R : ℕ) : A.GeneratedSublattice (odd_block_subobject z R)
    :=
  generated_sublattice_product fun _ => hz.2 _
theorem _root_.Ari_102.DenseRationalPlaceSystem.map_odd_block_eq_top {z : A.M.F} {R : ℕ} (hz : weighted_atlas_transform.is_bounded_integral_filtration z R) {x : ℚ} (hx : x ≠ 0)
    :
    ((odd_block_subobject z R).map (rational_row_matrix x R) : A.M.Sub Unit) = ⊤ :=
  PrimeMatrixFamilies.map_odd_block_eq_top hz hx
theorem exists_logarithmic_error_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.type_a_weight_parity_condition z → weighted_atlas_transform.is_bounded_integral_filtration z R
    → 1 ≤ |x| →
    d.rational_matrix_weight_1 (odd_block_subobject z R) (rational_row_matrix x R) ≤ z.mul_volume_ball_le_lintegral_of_circle_average * Real.log |(x : ℝ)| + C * R ^ 2 * Real.log (2 *
      R) :=
  ⟨160, by norm_num, fun _ _ _ hfin hz hx => PrimeMatrixFamilies.exists_logarithmic_error_bound d hfin hz hx⟩
end SubspaceDegree
end Ari_102
