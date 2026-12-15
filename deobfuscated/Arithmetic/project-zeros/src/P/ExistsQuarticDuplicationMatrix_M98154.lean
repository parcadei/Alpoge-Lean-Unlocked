module

public import P.AlgebraicIndependentOfAdjoinEqTop_M41141
public import P.DistLeOfObservableFamilyClose_M80661
import P.BoundedThetaMeasureWitness_M80052
import P.UniformizationRowSum_M01645
import P.ConeOfNonnegativeFamily_M90789
import P.UniformizationRowSum_M79874
import P.RealPlaceFactorCongr_M90316
import P.LieRepresentationOfAdjointGeneration_M73837
import P.MatrixFamilyPairingComm_M10674
import P.MeasurableSetPrimeRegion_M78908

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.IsSaturated_1.PrimeDensity_8
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.IsSaturated_1 ExtendedRiemannHypothesis_1.bounded_reduction_analytic_differentiability

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private def scale_sign_order (m k : ℕ) (f : ℝ → ℕ) : SignOrderData m :=
  fun i j μ => if j < f μ then μ.toNNReal * ((m - (i : ℕ) + k : ℕ) : ℝ≥0) else 0

private def sign_order_of_function (m k : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) : SignOrderData m :=
  fun i j μ => if j < f μ then (4 * (ϖ : ℝ) - μ).toNNReal * ((m - (i : ℕ) + k : ℕ) : ℝ≥0) else 0

private def sign_order_data_of_scale_and_function (m : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) : SignOrderData m :=
  fun i j μ => if j < f μ then ϖ * ((3 * (m - (i : ℕ)) : ℕ) : ℝ≥0) else 0

private theorem scaled_sign_data_eq : (ϖ • sign_order_data_of_coefficients (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) f) = sign_order_data_of_scale_and_function m ϖ f := by
  funext i j μ
  simp only [sign_order_data_of_scale_and_function, sign_order_data_of_coefficients, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  unfold ExtendedRiemannHypothesis_1.IsSaturated_1.algebraic_independent_of_adjoin_eq_top
  by_cases h : j < f μ <;> simp [h]

private theorem sign_order_of_supported (hf : SupportedCountingFunction p n ϖ f) : sign_order_condition_1 n (scale_sign_order m k f) :=
  sign_order_condition_cutoff hf _ (fun _ => measurable_id.real_toNNReal.mul_const _) ((4 * ϖ) * ((m + k : ℕ) : ℝ≥0))
    fun i μ h => by
      have hμ := mem_interval_of_count_pos hf h
      gcongr
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by have := hμ.1; have := ϖ.2; linarith)]
        push_cast; exact hμ.2
      · exact_mod_cast (by omega)

private theorem sign_order_of_supported_function (hf : SupportedCountingFunction p n ϖ f) : sign_order_condition_1 n (sign_order_of_function m k ϖ f) :=
  sign_order_condition_cutoff hf _ (fun _ => (measurable_const.sub measurable_id).real_toNNReal.mul_const _)
    ((4 * ϖ) * ((m + k : ℕ) : ℝ≥0))
    fun i μ h => by
      have hμ := mem_interval_of_count_pos hf h
      gcongr
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [hμ.2])]
        push_cast; have := hμ.1; linarith [ϖ.2]
      · exact_mod_cast (by omega)

private theorem sign_order_data_of_support (hf : SupportedCountingFunction p n ϖ f) : sign_order_condition_1 n (sign_order_data_of_scale_and_function m ϖ f) :=
  sign_order_condition_cutoff hf _ (fun _ => measurable_const) (ϖ * ((3 * m : ℕ) : ℝ≥0))
    fun i μ _ => by gcongr; exact_mod_cast (by omega)

private theorem denominator_growth_base_weights : denominator_growth_condition p (scale_sign_order m k f) := by
  intro i j μ _
  simp only [scale_sign_order, Fin.val_succ, Fin.val_castSucc]
  split_ifs
  · gcongr; omega
  · exact le_rfl

private theorem denominator_growth_sign_weights : denominator_growth_condition p (sign_order_of_function m k ϖ f) := by
  intro i j μ _
  simp only [sign_order_of_function, Fin.val_succ, Fin.val_castSucc]
  split_ifs
  · gcongr; omega
  · exact le_rfl

private theorem base_weight_le_succ_add (i : Fin m) (l : ℕ) (μ : ℝ) :
    scale_sign_order m k f i.castSucc l μ ≤ scale_sign_order m k f i.succ l μ + μ.toNNReal := by
  simp only [scale_sign_order, Fin.val_succ, Fin.val_castSucc]
  split_ifs
  · have e : m - (i : ℕ) + k = (m - ((i : ℕ) + 1) + k) + 1 := by omega
    rw [e, Nat.cast_succ, mul_add, mul_one]
  · simp

private theorem sign_weight_le_succ_add (hf : SupportedCountingFunction p n ϖ f) (i : Fin m) (l : ℕ) (μ : ℝ) :
    sign_order_data_of_scale_and_function m ϖ f i.castSucc l μ ≤ sign_order_data_of_scale_and_function m ϖ f i.succ l μ + μ.toNNReal := by
  simp only [sign_order_data_of_scale_and_function, Fin.val_succ, Fin.val_castSucc]
  split_ifs with h
  · have hμ := mem_interval_of_count_pos hf (by omega : 0 < f μ)
    have e : 3 * (m - (i : ℕ)) = 3 * (m - ((i : ℕ) + 1)) + 3 := by omega
    have h3 : 3 * ϖ ≤ μ.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by have := hμ.1; have := ϖ.2; linarith)]
      push_cast; exact hμ.1
    rw [e, Nat.cast_add, mul_add]
    gcongr
    calc ϖ * ((3 : ℕ) : ℝ≥0) = 3 * ϖ := by push_cast; ring
      _ ≤ μ.toNNReal := h3
  · simp

open Classical in
private def cyclotomic_coordinate_map (m k : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) (v : OnePoint (ZMod p)) : SignOrderData m :=
  if v = OnePoint.infty then scale_sign_order m k f else sign_order_data_of_scale_and_function m ϖ f

open Classical in
private def projective_sign_order (m k : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) (v : OnePoint (ZMod p)) : SignOrderData m :=
  if v = OnePoint.infty then sign_order_of_function m k ϖ f else 0

private def lift (p : ℕ) (v : OnePoint (ZMod p)) : marked_geometric_fiber :=
  Option.elim v none fun a => some (if a = -1 then -1 else if a = -2 then -2 else ((ZMod.val a : ℕ) : ℤ))

private theorem projective_reduce_lift (v : OnePoint (ZMod p)) : (lift p v).exists_multiple_of_eigenvalue_mem p = v := by
  rcases v with _ | a
  · rfl
  · simp only [lift, Option.elim, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
    split_ifs with h1 h2
    · subst h1; push_cast; rfl
    · subst h2; push_cast; rfl
    · simp only [Int.cast_natCast, ZMod.natCast_zmod_val]; rfl

private theorem neg_one_ne_neg_two : ((-1 : ℤ) : ZMod p) ≠ ((-2 : ℤ) : ZMod p) := by
  intro h
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub (-1) (-2) p).1 h
  have h2 : (p : ℤ) ∣ 1 := by have := h1.neg_right; simpa using this
  have h3 := Int.eq_one_of_dvd_one (by positivity) h2
  have := (Fact.out : p.Prime).one_lt
  omega

private theorem zero_admissible : admissible_parameter (0 : W.M.F) := ⟨∅, Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain.bounded_parameter_set_at_zero _⟩

private theorem theta_cone_zero {Z : characteristic_locus → Fin (m + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) (v : ℤ) :
    theta_signed_value S n (0 : SignOrderData m) Z v = 0 := by
  unfold theta_signed_value
  have h0 : (0 : SignOrderData m) = (0 : ℝ≥0) • (0 : SignOrderData m) := (_root_.zero_smul ℝ≥0 (0 : SignOrderData m)).symm
  rw [h0, com_125.Cone.weighted_span_nnreal_smul S (fun _ => sign_order_zero_2 _) 0 (ExtendedRiemannHypothesis_1.PrimeMeasureTheory.witt_coefficient_submodule_membership.uniformization_int_smul int_109 _), MetricCone.nnreal_zero_smul]

private theorem scaled_weights_eq_base_add_sign (hf : SupportedCountingFunction p n ϖ f) :
    (ϖ • sign_order_data_of_coefficients (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) f) = scale_sign_order m k f + sign_order_of_function m k ϖ f := by
  funext i j μ
  simp only [sign_order_data_of_coefficients, Pi.smul_apply, Pi.add_apply, scale_sign_order, sign_order_of_function]
  simp only [ExtendedRiemannHypothesis_1.IsSaturated_1.algebraic_independent_of_adjoin_eq_top, smul_eq_mul, nsmul_eq_mul]
  by_cases h : j < f μ
  · simp only [h, if_true, mul_one]
    have hμ := mem_interval_of_count_pos hf (by omega : 0 < f μ)
    rw [← NNReal.coe_inj]
    push_cast
    rw [Real.coe_toNNReal _ (by have := hμ.1; have := ϖ.2; linarith),
      Real.coe_toNNReal _ (by linarith [hμ.2])]
    ring
  · simp [h]

private theorem neg_two_ne_neg_one : (-2 : ZMod p) ≠ -1 := fun h =>
  neg_one_ne_neg_two (by push_cast; exact h.symm)

private theorem optional_residue_weight_sum (hf : SupportedCountingFunction p n ϖ f) {Z : characteristic_locus → Fin (m + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) :
    ∀ v ∈ projective_residue_finset p, (optional_residue_weight S n (cyclotomic_coordinate_map m k ϖ f v) Z (lift p v) ⊞₂ optional_residue_weight S n (projective_sign_order m k ϖ f v) Z (lift p v) ⊞₂
      (0 : W.M.F)) = theta_triple_profile S n (ϖ • sign_order_data_of_coefficients (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) f)
        (ϖ • sign_order_data_of_coefficients (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) f)
        (ϖ • sign_order_data_of_coefficients (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) f) Z v := by
  intro v wed_100
  rw [scaled_sign_data_eq]
  simp only [projective_residue_finset, Finset.mem_insert, Finset.mem_singleton] at wed_100
  rcases wed_100 with rfl | rfl | rfl
  · have hne1 : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-1)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have h_ne_44 : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-1)) ≠ marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p none := hne1
    have hne2 : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-1)) ≠ marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-2)) := fun h =>
      neg_one_ne_neg_two (Option.some_injective _ h)
    have hl : lift p (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-1))) = some (-1) := by
      simp only [lift, Option.elim, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
      push_cast
      rw [if_pos rfl]
    rw [show cyclotomic_coordinate_map m k ϖ f (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-1))) = sign_order_data_of_scale_and_function m ϖ f from if_neg hne1,
      show projective_sign_order m k ϖ f (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-1))) = 0 from if_neg hne1, hl]
    simp only [theta_triple_profile, if_neg h_ne_44, if_neg hne2, optional_residue_weight, theta_cone_zero S int_109, MetricCone.box_zero_eq_top]
  · have hne1 : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-2)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have h_ne_44 : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-2)) ≠ marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p none := hne1
    have hl : lift p (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-2))) = some (-2) := by
      simp only [lift, Option.elim, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
      push_cast
      rw [if_neg neg_two_ne_neg_one, if_pos rfl]
    rw [show cyclotomic_coordinate_map m k ϖ f (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-2))) = sign_order_data_of_scale_and_function m ϖ f from if_neg hne1,
      show projective_sign_order m k ϖ f (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-2))) = 0 from if_neg hne1, hl]
    simp only [theta_triple_profile, if_neg h_ne_44, optional_residue_weight, theta_cone_zero S int_109, MetricCone.box_zero_eq_top, ite_true]
  · rw [show cyclotomic_coordinate_map m k ϖ f (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p none) = scale_sign_order m k f from if_pos rfl,
      show projective_sign_order m k ϖ f (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p none) = sign_order_of_function m k ϖ f from if_pos rfl,
      show lift p (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p none) = none from rfl]
    simp only [theta_triple_profile, optional_residue_weight, MetricCone.box_zero_eq_top]
    rw [scaled_weights_eq_base_add_sign hf]
    unfold signed_theta_value
    exact (com_125.Cone.weighted_construction_add S (fun α => sign_order_of_supported hf _) (fun α => sign_order_of_supported_function hf _) int_109).symm

private theorem exists_power_sum_representation (hf : SupportedCountingFunction p n ϖ f) (uniform_intermediate_valuation_condition_1 : m + k = r) (μ : ℝ) :
    (∑ i, ∑ j ∈ Finset.range n, (com_125.mat_100 p (sign_order_data_of_scale_and_function m ϖ f i j) μ : ℝ) * (com_125.mat_100 p (CoordinateComplexityBounds r m k f i j) μ : ℝ))
    + (∑ i, ∑ j ∈ Finset.range n, (com_125.mat_100 p (sign_order_data_of_scale_and_function m ϖ f i j) μ : ℝ) * (com_125.mat_100 p (CoordinateComplexityBounds r m k f i j) μ : ℝ))
    + (∑ i, ∑ j ∈ Finset.range n, (com_125.mat_100 p (scale_sign_order m k f i j) μ : ℝ) * (com_125.mat_100 p (CoordinateComplexityBounds r m k f i j) μ : ℝ))
    + (∑ i, ∑ j ∈ Finset.range n,
        (com_125.mat_100 p ((sign_order_of_function m k ϖ f ∘ Fin.rev) i j) μ : ℝ) * (com_125.mat_100 p (CoordinateComplexityBounds r m k f i j) μ : ℝ))
    - 2 * ∑ i, ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation m i * ∑ j ∈ Finset.range n,
        (com_125.mat_100 p (CoordinateComplexityBounds r m k f i j) μ : ℝ) * (com_125.mat_100 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)
    - (ϖ : ℝ) * (∑ i, ∑ j ∈ Finset.range n,
        (com_125.mat_100 p (CoordinateComplexityBounds r m k f i j) μ : ℝ) * (com_125.mat_100 p (CoordinateComplexityBounds r m k f i j) μ : ℝ)) = 0 := by
  by_cases hμ : μ ∈ ima_100 p
  · simp only [com_125.mat_100, Set.indicator_of_mem hμ]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_).trans
      (weighted_antidiagonal_sum_zero m n (f μ) (hf.le μ) (fun ν => (ϖ : ℝ) * ((5 * r - k + (m - ν) : ℕ) : ℝ)))
    simp only [sign_order_data_of_scale_and_function, scale_sign_order, sign_order_of_function, CoordinateComplexityBounds, Function.comp_apply, Fin.val_rev, ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation]
    by_cases h : (i : ℕ) + j < f μ
    · have hj : j < f μ := by omega
      have hI := mem_interval_of_count_pos       hf (by omega : 0 < f μ)
      have hi : (i : ℕ) ≤ m := by omega
      have ht : m - ((i : ℕ) + j) ≤ m := Nat.sub_le _ _
      have h0 : 0 ≤ μ := by have := hI.1; have := ϖ.2; linarith
      have h4 : 0 ≤ 4 * (ϖ : ℝ) - μ := by linarith [hI.2]
      simp only [h, hj, if_true,
        show m - (m + 1 - ((i : ℕ) + 1)) + k = (i : ℕ) + k by omega,
        show 5 * r - k + (m - (i : ℕ) - j) = 5 * m + 4 * k + (m - ((i : ℕ) + j)) by omega,
        show 5 * r - k + (m - ((i : ℕ) + j)) = 5 * m + 4 * k + (m - ((i : ℕ) + j)) by omega]
      have hA : ((m - (i : ℕ) : ℕ) : ℝ) = (m : ℝ) - ((i : ℕ) : ℝ) := Nat.cast_sub hi
      have hB : ((m - (m - ((i : ℕ) + j)) : ℕ) : ℝ) = (m : ℝ) - ((m - ((i : ℕ) + j) : ℕ) : ℝ) :=
        Nat.cast_sub ht
      generalize m - ((i : ℕ) + j) = t at hB ⊢
      generalize m - (i : ℕ) = a at hA ⊢
      generalize m - t = b at hB ⊢
      push_cast
      rw [hA, hB, Real.coe_toNNReal _ h0, Real.coe_toNNReal _ h4]
      ring
    · simp [h]
  · simp [com_125.mat_100, Set.indicator_of_notMem hμ]

private theorem exists_quartic_duplication_matrix (hW : com_125.pri_102) (hf : SupportedCountingFunction p n ϖ f) (uniform_intermediate_valuation_condition_1 : m + k = r) :
    sign_order_distance p n (sign_order_data_of_scale_and_function m ϖ f) (CoordinateComplexityBounds r m k f) + sign_order_distance p n (sign_order_data_of_scale_and_function m ϖ f) (CoordinateComplexityBounds r m k f) +
      sign_order_distance p n (scale_sign_order m k f) (CoordinateComplexityBounds r m k f) + sign_order_pairing p n (sign_order_of_function m k ϖ f) (CoordinateComplexityBounds r m k f) - sign_order_measure p n (CoordinateComplexityBounds r m k f) =
      ϖ * sign_order_distance p n (CoordinateComplexityBounds r m k f) (CoordinateComplexityBounds r m k f) := by
  have hP : sign_order_condition_1 n (CoordinateComplexityBounds r m k f) := sign_order_of_measurable_depth hf
  have h_loc_12931 : sign_order_condition_1 n (sign_order_of_function m k ϖ f ∘ Fin.rev) := fun i => sign_order_of_supported_function hf _
  rw [sign_order_pairing_eq_rev_distance, integral_local_mean_sum (sign_order_data_of_support hf) hP, integral_local_mean_sum (sign_order_of_supported hf) hP, integral_local_mean_sum h_loc_12931 hP,
    local_mean_square_matrix_bound hW hP, integral_local_mean_sum hP hP]
  exact integral_linear_relation (integrable_local_mean_family (sign_order_data_of_support hf) hP) (integrable_local_mean_family (sign_order_of_supported hf) hP) (integrable_local_mean_family h_loc_12931 hP)
    (local_mean_square_weighted_sum hW hP) (integrable_local_mean_family hP hP) _ (exists_power_sum_representation hf uniform_intermediate_valuation_condition_1)

theorem coordinate_order_distance_bound (hW : com_125.pri_102) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : SupportedCountingFunction p n ϖ f)
    (uniform_intermediate_valuation_condition_1 : m + k = r) {Z : characteristic_locus → Fin (m + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) :
    sign_order_distance p n (CoordinateComplexityBounds r m k f) (CoordinateComplexityBounds r m k f) ≤ matrix_family_bilinear_form (exists_congruent_factor S n ϖ m k f Z) (theta_signed_value S n (CoordinateComplexityBounds r m k f) Z 0) := by
  classical
  have h_le_7061 : sign_order_condition_1 n (CoordinateComplexityBounds r m k f) := sign_order_of_measurable_depth hf
  have hy : ∀ v : OnePoint (ZMod p), sign_order_condition_1 n (cyclotomic_coordinate_map m k ϖ f v) := by
    intro v
    by_cases wed_100 : v = OnePoint.infty
    · rw [cyclotomic_coordinate_map, if_pos wed_100]; exact sign_order_of_supported hf
    · rw [cyclotomic_coordinate_map, if_neg wed_100]; exact sign_order_data_of_support hf
  have hy₀ : ∀ v : OnePoint (ZMod p), sign_order_condition_1 n (projective_sign_order m k ϖ f v) := by
    intro v
    by_cases wed_100 : v = OnePoint.infty
    · rw [projective_sign_order, if_pos wed_100]; exact sign_order_of_supported_function hf
    · rw [projective_sign_order, if_neg wed_100]; exact sign_order_zero_2
  have h_loc_13143 : ∀ v : OnePoint (ZMod p), denominator_growth_condition p (projective_sign_order m k ϖ f v) := by
    intro v
    by_cases wed_100 : v = OnePoint.infty
    · rw [projective_sign_order, if_pos wed_100]; exact denominator_growth_sign_weights
    · rw [projective_sign_order, if_neg wed_100]; exact fun _ _ _ _ => le_rfl
  have weight_difference_bound : ∀ (v : OnePoint (ZMod p)) (i : Fin m) (l : ℕ), ∀ μ ∈ ima_100 p, (∃ i' l', CoordinateComplexityBounds r m k f i' l' μ ≠ 0) →
      cyclotomic_coordinate_map m k ϖ f v i.castSucc l μ ≤ cyclotomic_coordinate_map m k ϖ f v i.succ l μ + μ.toNNReal := by
    intro v i l μ _ _
    by_cases wed_100 : v = OnePoint.infty
    · rw [cyclotomic_coordinate_map, if_pos wed_100]; exact base_weight_le_succ_add i l μ
    · rw [cyclotomic_coordinate_map, if_neg wed_100]; exact sign_weight_le_succ_add hf i l μ
  have h_loc_16416 : ∀ v : OnePoint (ZMod p), lift p v = none → denominator_growth_condition p (cyclotomic_coordinate_map m k ϖ f v) := fun v wed_100 => by
    have : v = OnePoint.infty := by rw [← projective_reduce_lift v, wed_100]; rfl
    subst this
    rw [cyclotomic_coordinate_map, if_pos rfl]
    exact denominator_growth_base_weights
  have key := sign_order_family_bound_1 S hW hn int_109 h_le_7061 coordinate_complexity_prime_sign (projective_residue_finset p) (cyclotomic_coordinate_map m k ϖ f) (projective_sign_order m k ϖ f) hy hy₀
    h_loc_13143 weight_difference_bound (lift p) (lift p) projective_reduce_lift projective_reduce_lift h_loc_16416 (fun _ => (0 : W.M.F)) (fun _ => zero_admissible) (some 0)
  have outside_exceptional_primes := Ari_102.PrimeLocalAnalysis.real_place_factor_congr_1 (C := projective_residue_finset p) (optional_residue_weight_sum S (k := k) hf int_109) (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0))
  have hsum : ∑ v ∈ projective_residue_finset p, (sign_order_distance p n (cyclotomic_coordinate_map m k ϖ f v) (CoordinateComplexityBounds r m k f) + sign_order_pairing p n (projective_sign_order m k ϖ f v) (CoordinateComplexityBounds r m k f))
      - sign_order_measure p n (CoordinateComplexityBounds r m k f) = ϖ * sign_order_distance p n (CoordinateComplexityBounds r m k f) (CoordinateComplexityBounds r m k f) := by
    have hne1 : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-1)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have hne2 : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-2)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have h_ne_226 : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-1)) ≠ marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-2)) := fun h =>
      neg_one_ne_neg_two (Option.some_injective _ h)
    have hN : projective_residue_finset p = {marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-1)), marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-2)), marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p none} := by
      ext x; simp [projective_residue_finset]
    have h1 : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-1)) ∉ ({marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-2)), marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p none} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h_ne_226, hne1⟩
    have h2 : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-2)) ∉ ({marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p none} : Finset (OnePoint (ZMod p))) := by
      simp only [Finset.mem_singleton]
      exact hne2
    rw [hN, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
      show cyclotomic_coordinate_map m k ϖ f (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-1))) = sign_order_data_of_scale_and_function m ϖ f from if_neg hne1,
      show projective_sign_order m k ϖ f (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-1))) = 0 from if_neg hne1,
      show cyclotomic_coordinate_map m k ϖ f (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-2))) = sign_order_data_of_scale_and_function m ϖ f from if_neg hne2,
      show projective_sign_order m k ϖ f (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-2))) = 0 from if_neg hne2,
      show cyclotomic_coordinate_map m k ϖ f (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p none) = scale_sign_order m k f from if_pos rfl,
      show projective_sign_order m k ϖ f (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p none) = sign_order_of_function m k ϖ f from if_pos rfl, sign_order_pairing_zero]
    have := exists_quartic_duplication_matrix hW hf uniform_intermediate_valuation_condition_1
    linarith
  rw [hsum] at key
  have h_irred : (0 : ℝ) < (ϖ : ℝ) := by exact_mod_cast hϖ
  unfold exists_congruent_factor
  rw [MetricCone.bilinear_form_smul_left, ← outside_exceptional_primes, NNReal.coe_inv, ← div_eq_inv_mul, le_div_iff₀ h_irred]
  calc sign_order_distance p n (CoordinateComplexityBounds r m k f) (CoordinateComplexityBounds r m k f) * ϖ = ϖ * sign_order_distance p n (CoordinateComplexityBounds r m k f) (CoordinateComplexityBounds r m k f) := mul_comm _ _
    _ ≤ _ := key

end ExtendedRiemannHypothesis_1.IsSaturated_1.PrimeDensity_8
