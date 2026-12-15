module
public import P.DerivationExpansionComparison_M85044
public import P.BasisCardPos_M08997
public import P.SublatticeWeightTop_M83406
public import P.ExistsBoundAfterMatrixMap_M80787
public import P.OnePointFactorNeZero_M86677
public import P.ExistsFiniteFiberOffExceptionalSet_M49581
public import P.IsUnitOfSpecializedBlockMatrix_M20613
public import P.ArithmeticCompatibilityOfThreeComparis_M54693
public import P.CompactChartDensityGluing_M69642

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field.AdelicMeasure_6.GaloisMeasure_2
open Ari_102 MetricCone Had_100

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

namespace NumberFieldHaarMeasure

theorem generated_sublattice_of_weight_parity {k : ℕ} (E : h.IntegralUnimodularLifts k) (e : ℕ) : h.W.GeneratedSublattice (E.map_111 e) := by
  unfold weighted_atlas_transform.Data_1.map_111
  exact weighted_atlas_transform.PolynomialMatrices_2.generated_sublattice_finset_inf fun v =>
    int_102.GeneratedSublattice.map _ (weighted_atlas_transform.PolynomialMatrixFamilies.generated_sublattice_product fun _ => (E.fin v).2 _)

theorem local_component_lifting_nonneg_1 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : h.A.M.Sub κ) :
    0 ≤ h.A.local_component_lifting t S := by
  unfold DenseRationalPlaceSystem.local_component_lifting DenseRationalPlaceSystem.prime_subspace_weight
  exact tsum_nonneg fun ℓ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

omit [NumberField L] [IsGalois ℚ L] in
theorem coefficient_matrix_monomial (i e e' : ℕ) :
    (toF (weighted_atlas_transform.rectangular_polynomial_matrix ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') : Matrix (Fin e') (Fin e) L) =
      weighted_atlas_transform.rectangular_polynomial_matrix ((Polynomial.X : Polynomial L) ^ i) e e' := by
  rw [toF, weighted_atlas_transform.map_polynomial_coefficient_matrix]
  simp

theorem monomial_coefficient_matrix_bound (i e e' : ℕ) :
    rational_matrix_height_bound (derivation_frame_base_change h.b (toF (weighted_atlas_transform.rectangular_polynomial_matrix ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') : Matrix (Fin e') (Fin e) L)) 1 := by
  rw [coefficient_matrix_monomial]
  intro p q
  simp only [derivation_frame_base_change, weighted_atlas_transform.rectangular_polynomial_matrix, ← pow_add, Polynomial.coeff_X_pow]
  split_ifs
  · rw [one_mul, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  · simp

theorem weighted_exp_sum_bound {k : ℕ} (E : h.IntegralUnimodularLifts k) (e e' i : ℕ) :
    h.W.GeneratedSublattice ((E.map_111 e).map (weighted_atlas_transform.rectangular_polynomial_matrix ((Polynomial.X : Polynomial L) ^ i) e e')) ∧
      -h.finite_model_statistic ((E.map_111 e).map (weighted_atlas_transform.rectangular_polynomial_matrix ((Polynomial.X : Polynomial L) ^ i) e e')) ≤
        -h.finite_model_statistic (E.map_111 e) + (2 * scaled_observable_preserves_invariant_tensors (e + e') + 2 * ((e : ℝ) + e') * Real.log (Fintype.card h.D)) := by
  have hG := generated_sublattice_of_weight_parity h E e
  refine ⟨int_102.GeneratedSublattice.map _ hG, ?_⟩
  have wed_100 := h.toExt.finite_model_map_estimate (E.map_111 e) hG (weighted_atlas_transform.rectangular_polynomial_matrix ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') one_pos
    (monomial_coefficient_matrix_bound h i e e')
  rw [coefficient_matrix_monomial] at wed_100
  have hk := h.toExt.sublattice_weight_nonpos
    (E.map_111 e ⊓ (⊥ : h.W.M.Sub (Fin e')).exi_108 (weighted_atlas_transform.rectangular_polynomial_matrix ((Polynomial.X : Polynomial L) ^ i) e e'))
    (int_102.GeneratedSublattice.inf hG (int_102.GeneratedSublattice.comap _ (int_102.GeneratedSublattice.bot _)))
  have ht : 0 ≤ h.A.local_component_lifting (derivation_frame_base_change h.ω (weighted_atlas_transform.rectangular_polynomial_matrix ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e'))
      (h.e (Fin e) (E.map_111 e)) / Fintype.card h.D :=
    div_nonneg (local_component_lifting_nonneg_1 h _ _) (Nat.cast_nonneg _)
  simp only [Real.log_one, mul_zero, zero_add, Fintype.card_fin] at wed_100
  linarith

theorem generated_sup_and_bound {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] (T : ι → h.W.M.Sub κ)
    (hT : ∀ i, h.W.GeneratedSublattice (T i)) {B : ℝ} (hB : ∀ i, -h.finite_model_statistic (T i) ≤ B) (s : Finset ι) :
    h.W.GeneratedSublattice (s.sup T) ∧ -h.finite_model_statistic (s.sup T) ≤ s.card * (B + 4 * Fintype.card κ) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ⟨int_102.GeneratedSublattice.bot _, by rw [h.toExt.submodule_measure_bot]; simp⟩
  | insert a s ha ih =>
    obtain ⟨hw, hd⟩ := ih
    rw [Finset.sup_insert, Finset.card_insert_of_notMem ha]
    refine ⟨int_102.GeneratedSublattice.sup (hT a) hw, ?_⟩
    have h1 := h.discrepancy_sub_card_le_statistic (T a) (s.sup T) (hT a) hw ∅
    have h2 := h.toExt.sublattice_weight_nonpos _ (int_102.GeneratedSublattice.inf (hT a) hw)
    have h3 := hB a
    simp only [Finset.sum_empty, add_zero] at h1
    push_cast
    linarith

theorem log_bound_of_le_sq (m : ℕ) : scaled_observable_preserves_invariant_tensors m ≤ 2 * (m : ℝ) ^ 2 := by
  unfold scaled_observable_preserves_invariant_tensors
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hl : Real.log (2 * m) ≤ 2 * m := Real.log_le_self (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hl hm]

theorem sum_log_bounds_le {x e ld S RationalMatrixFamilyBounds G J h_arg_8019 : ℝ} (hx : 1 ≤ x) (he1 : 1 ≤ e) (intertwine_transformed_operator : e ≤ 2 * x) (h_diff_61 : 0 ≤ ld)
    (hS : 0 ≤ S) (h_loc_21703 : 1 / 2 ≤ RationalMatrixFamilyBounds) (exists_homogeneous_specialization : h_arg_8019 ≤ 2 * (e + (e + 2 * x)) ^ 2)
    (key : J ≤ (2 * x + 1) * (G + (2 * h_arg_8019 + 2 * (e + (e + 2 * x)) * ld) + 4 * (e + 2 * x))) :
    J ≤ (2 * x + 1) * G + (640 + 48 * ld) * (x + 1) * (S + (x + 1) ^ 2 * RationalMatrixFamilyBounds) := by
  set n := x + 1 with hn
  set m := e + (e + 2 * x) with hm
  have hn1 : 1 ≤ n := by linarith
  have hm0 : 0 ≤ m := by linarith
  have h_loc_20933 : m ≤ 6 * n := by linarith
  have h_loc_24478 : m ^ 2 ≤ 36 * n ^ 2 := by nlinarith
  have h_le_54 : m * ld ≤ 6 * n * ld := mul_le_mul_of_nonneg_right h_loc_20933 h_diff_61
  have hA : 2 * h_arg_8019 + 2 * m * ld + 4 * (e + 2 * x) ≤ 144 * n ^ 2 + 12 * n * ld + 16 * n := by nlinarith
  have h_loc_2730 : 0 ≤ 144 * n ^ 2 + 12 * n * ld + 16 * n := by positivity
  have h_le_8449 : 0 ≤ 2 * x + 1 := by linarith
  have hB1 : (2 * x + 1) * (2 * h_arg_8019 + 2 * m * ld + 4 * (e + 2 * x)) ≤
      (2 * x + 1) * (144 * n ^ 2 + 12 * n * ld + 16 * n) := mul_le_mul_of_nonneg_left hA h_le_8449
  have submodule_independence : (2 * x + 1) * (144 * n ^ 2 + 12 * n * ld + 16 * n) ≤
      (2 * n) * (144 * n ^ 2 + 12 * n * ld + 16 * n) := mul_le_mul_of_nonneg_right (by linarith) h_loc_2730
  have h_loc_7165 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have h_le_7835 : n ^ 2 * ld ≤ n ^ 3 * ld := mul_le_mul_of_nonneg_right h_loc_7165 h_diff_61
  have finite_module_eq : (2 * n) * (144 * n ^ 2 + 12 * n * ld + 16 * n) ≤ (320 + 24 * ld) * n ^ 3 := by nlinarith
  have hc0 : 0 ≤ (640 + 48 * ld) * n := by positivity
  have hR1 : (640 + 48 * ld) * n * (n ^ 2 * (1 / 2)) ≤ (640 + 48 * ld) * n * (S + n ^ 2 * RationalMatrixFamilyBounds) := by
    apply mul_le_mul_of_nonneg_left _ hc0
    have : n ^ 2 * (1 / 2) ≤ n ^ 2 * RationalMatrixFamilyBounds := mul_le_mul_of_nonneg_left h_loc_21703 (by positivity)
    linarith
  have h_le_389 : (640 + 48 * ld) * n * (n ^ 2 * (1 / 2)) = (320 + 24 * ld) * n ^ 3 := by ring
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (2 * x + 1) * (G + (2 * h_arg_8019 + 2 * m * ld) + 4 * (e + 2 * x)) =
      (2 * x + 1) * G + (2 * x + 1) * (2 * h_arg_8019 + 2 * m * ld + 4 * (e + 2 * x)) := by ring
  linarith

end NumberFieldHaarMeasure

open NumberFieldHaarMeasure in
theorem exists_unimodular_filtration_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralUnimodularLifts k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons →
    -h.finite_model_statistic (E.map_product_le_add_degree e (e + 2 * E.arithmetic_compatibility_of_three_comparisons)) ≤ (2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * -h.finite_model_statistic (E.map_111 e) + unimodular_lift_bound_3 h c E 1 := by
  have h_diff_61 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  refine ⟨640 + 48 * Real.log (Fintype.card h.D), by positivity, fun {k} E e he1 intertwine_transformed_operator => ?_⟩
  have blo_104 : E.map_product_le_add_degree e (e + 2 * E.arithmetic_compatibility_of_three_comparisons) = Finset.univ.sup (fun i : Fin (e + 2 * E.arithmetic_compatibility_of_three_comparisons - e + 1) =>
      (E.map_111 e).map (weighted_atlas_transform.rectangular_polynomial_matrix ((Polynomial.X : Polynomial L) ^ (i : ℕ)) e (e + 2 * E.arithmetic_compatibility_of_three_comparisons))) := by
    rw [Finset.sup_univ_eq_iSup]; rfl
  have key := (generated_sup_and_bound h (fun i : Fin (e + 2 * E.arithmetic_compatibility_of_three_comparisons - e + 1) =>
      (E.map_111 e).map (weighted_atlas_transform.rectangular_polynomial_matrix ((Polynomial.X : Polynomial L) ^ (i : ℕ)) e (e + 2 * E.arithmetic_compatibility_of_three_comparisons)))
    (fun i => (weighted_exp_sum_bound h E e _ i).1) (fun i => (weighted_exp_sum_bound h E e _ i).2) Finset.univ).2
  rw [← blo_104] at key
  have hc : e + 2 * E.arithmetic_compatibility_of_three_comparisons - e + 1 = 2 * E.arithmetic_compatibility_of_three_comparisons + 1 := by omega
  simp only [Finset.card_univ, Fintype.card_fin, hc] at key
  push_cast at key
  have hR : 1 ≤ E.arithmetic_compatibility_of_three_comparisons := by omega
  have hx : (1 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := by exact_mod_cast hR
  have h_lt_922 : (1 : ℝ) ≤ e := by exact_mod_cast he1
  have h_loc_21604 : (e : ℝ) ≤ 2 * E.arithmetic_compatibility_of_three_comparisons := by exact_mod_cast intertwine_transformed_operator
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h2 : (2 : ℝ) ≤ 2 * E.H * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) := by nlinarith
  have h_loc_21703 : 1 / 2 ≤ Real.log (2 * E.H * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) := by
    have := Real.log_le_log (by norm_num) h2
    have := Real.log_two_gt_d9
    linarith
  have exists_homogeneous_specialization := log_bound_of_le_sq (e + (e + 2 * E.arithmetic_compatibility_of_three_comparisons))
  push_cast at exists_homogeneous_specialization
  unfold unimodular_lift_bound_3
  simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
  exact sum_log_bounds_le hx h_lt_922 h_loc_21604 h_diff_61 (sum_height_nonneg h E) h_loc_21703 exists_homogeneous_specialization key

end com_125.Field.AdelicMeasure_6.GaloisMeasure_2
