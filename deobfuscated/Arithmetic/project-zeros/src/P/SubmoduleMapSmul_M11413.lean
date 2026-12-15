module
public import P.MapPolynomialFamilyComp_M57794
public import P.EvalSumElimEqAlgebraMapMul_M21259
public import P.IsTranscendenceBasisSumElim_M58153
public import P.SubmoduleValueEqLimit_M62837
public import P.MemReindexIff_M52419
public import P.SubspaceBoundOfTrivialKernel_M29584

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring

open Ari_102 com_125 com_125.Field MetricCone
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

namespace ArithmeticMeasure_2

variable {h} {k : ℕ}

theorem constant_coeff_eq_product (E : h.IntegralUnimodularLifts k) : (exists_germ_action_hom E).coeff 0 = ∏ v, E.exists_factorial_unit_threshold_of_std v 0 1 := by
  simp [exists_germ_action_hom, exists_monic_annihilator_of_commute, weighted_atlas_transform.matrix_row_polynomial, coeff_zero_prod]

theorem constant_coeff_map_ne_zero (E : h.IntegralUnimodularLifts k) (h₀ : E.uniform_polynomial_criterion (0, 1)) :
    algebraMap (𝓞 L) L ((exists_germ_action_hom E).coeff 0) ≠ 0 := by
  rw [constant_coeff_eq_product, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  have wed_100 := h₀.2 v
  simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, mul_zero, mul_one, zero_add] at wed_100
  rw [E.cast v] at wed_100
  simpa only [toF, Matrix.map_apply] using wed_100

theorem composition_entry_zero_of_lt (E : h.IntegralUnimodularLifts k) (b : ℕ) {r m : Fin (antilinear_part_eq k b)} (hrm : r < m) : map_polynomial_family_comp E b r m = 0 := by
  simp only [map_polynomial_family_comp, coeff_mul_X_pow']
  rw [if_neg (not_le.mpr (Fin.lt_def.mp hrm))]

theorem composition_diagonal_eq_pow (E : h.IntegralUnimodularLifts k) (b : ℕ) (m : Fin (antilinear_part_eq k b)) :
    map_polynomial_family_comp E b m m = (exists_germ_action_hom E).coeff 0 ^ ((antilinear_part_eq k b - 1 - m) / k) := by
  simp only [map_polynomial_family_comp, coeff_mul_X_pow', le_refl, if_true, Nat.sub_self, coeff_zero_eq_eval_zero, eval_pow]

theorem coefficient_matrix_above_diag_zero (E : h.IntegralUnimodularLifts k) (b : ℕ) {r m : Fin (antilinear_part_eq k b)} (hrm : r < m) :
    (toF (map_polynomial_family_comp E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin (antilinear_part_eq k b)) L) r m = 0 := by
  simp only [toF, Matrix.map_apply, composition_entry_zero_of_lt E b hrm, map_zero]

theorem coefficient_matrix_diag_ne_zero (E : h.IntegralUnimodularLifts k) (h₀ : E.uniform_polynomial_criterion (0, 1)) (b : ℕ) (m : Fin (antilinear_part_eq k b)) :
    (toF (map_polynomial_family_comp E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin (antilinear_part_eq k b)) L) m m ≠ 0 := by
  simp only [toF, Matrix.map_apply, composition_diagonal_eq_pow, map_pow]
  exact pow_ne_zero _ (constant_coeff_map_ne_zero E h₀)

theorem det_ne_zero_of_lower_triangular {r : ℕ} {B : Matrix (Fin r) (Fin r) L} (hB : ∀ i j : Fin r, i < j → B i j = 0)
    (hd : ∀ i, B i i ≠ 0) : B.det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular B (by
    unfold Matrix.IsLowerTriangular Matrix.BlockTriangular
    intro i j hij
    exact hB i j hij)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i

theorem triangular_action_eq_diagonal {r : ℕ} {B : Matrix (Fin r) (Fin r) L} (hB : ∀ i j : Fin r, i < j → B i j = 0)
    {y : Fin r → h.W.M.W} {j : Fin r} (hy : ∀ m : Fin r, m < j → y m = 0) :
    Ari_102.arithmeticAction_1 h.W.M.W B y j = B j j • y j := by
  rw [Ari_102.binary_map_apply_eq_sum, Finset.sum_eq_single j]
  · intro m _ hm
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · rw [hy m hlt, _root_.smul_zero]
    · rw [hB j m hgt, _root_.zero_smul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem submodule_map_smul {ι κ : Type} [Fintype ι] [Fintype κ] {c : L} (hc : c ≠ 0) (t : Matrix κ ι L)
    (A : h.W.M.Sub ι) : int_102.Sub.map (c • t) A = int_102.Sub.map t A := by
  apply Subtype.ext
  ext y
  rw [int_102.Sub.variable_pow_eq_sum_iff_map, int_102.Sub.variable_pow_eq_sum_iff_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c • x, A.1.smul_mem c hx, by rw [Ari_102.matrix_action_smul, map_smul]⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨c⁻¹ • x, A.1.smul_mem _ hx, ?_⟩
    rw [Ari_102.matrix_action_smul, map_smul, _root_.smul_smul, mul_inv_cancel₀ hc, _root_.one_smul]

theorem submodule_value_preimage_eq {r : ℕ} (B : Matrix (Fin r) (Fin r) L) (hB : ∀ i j : Fin r, i < j → B i j = 0)
    (hd : ∀ i, B i i ≠ 0) (G : h.W.M.Sub (Fin r)) (i : ℕ) :
    ArithmeticMeasures.submodule_value_eq_limit h i (int_102.Sub.exi_108 B G) = ArithmeticMeasures.submodule_value_eq_limit h i G := by
  by_cases hi : i < r
  · apply Subtype.ext
    ext c
    constructor
    · intro hc
      rw [ArithmeticMeasures.MaskedCoefficients.mem_coordinate_image_iff_2 hi] at hc
      obtain ⟨y, hy, h0, hyc⟩ := hc
      have key : (fun _ : Unit => B ⟨i, hi⟩ ⟨i, hi⟩ • c ()) ∈ (ArithmeticMeasures.submodule_value_eq_limit h i G).1 := by
        rw [ArithmeticMeasures.MaskedCoefficients.mem_coordinate_image_iff_2 hi]
        refine ⟨Ari_102.arithmeticAction_1 h.W.M.W B y, int_102.Sub.mem_matrix_preimage_iff.mp hy, fun j hj => ?_, ?_⟩
        · rw [triangular_action_eq_diagonal hB (fun m hm => h0 m (lt_trans (Fin.lt_def.mp hm) hj)), h0 j hj, _root_.smul_zero]
        · rw [triangular_action_eq_diagonal hB (fun m hm => h0 m (Fin.lt_def.mp hm)), hyc]
      have e : c = (B ⟨i, hi⟩ ⟨i, hi⟩)⁻¹ • (fun _ : Unit => B ⟨i, hi⟩ ⟨i, hi⟩ • c ()) := by
        funext u
        simp [_root_.smul_smul, inv_mul_cancel₀ (hd _)]
      rw [e]
      exact Submodule.smul_mem _ _ key
    · intro hc
      rw [ArithmeticMeasures.MaskedCoefficients.mem_coordinate_image_iff_2 hi] at hc
      obtain ⟨g, hg, h0, mem_bot_of_is_algebraic⟩ := hc
      have hg' : g ∈ ((int_102.Sub.exi_108 B G).map B).1 := by
        rw [Ari_102.weighted_atlas_transform.PolynomialMatrixAction.map_inverse_image_of_det_ne_zero (det_ne_zero_of_lower_triangular hB hd)]
        exact hg
      obtain ⟨y, hy, hyg⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.mp hg'
      have hy0 : ∀ n, ∀ j : Fin r, (j : ℕ) = n → n < i → y j = 0 := by
        intro n
        refine Nat.strong_induction_on n ?_
        intro n ih j hjn hn
        have hei_109 : ∀ m : Fin r, m < j → y m = 0 := fun m hm =>
          ih m (by rw [← hjn]; exact Fin.lt_def.mp hm) m rfl (by have := Fin.lt_def.mp hm; omega)
        have hj := triangular_action_eq_diagonal hB hei_109
        rw [hyg, h0 j (by omega)] at hj
        exact (_root_.smul_eq_zero.mp hj.symm).resolve_left (hd j)
      have key : (fun _ : Unit => y ⟨i, hi⟩) ∈ (ArithmeticMeasures.submodule_value_eq_limit h i (int_102.Sub.exi_108 B G)).1 := by
        rw [ArithmeticMeasures.MaskedCoefficients.mem_coordinate_image_iff_2 hi]
        exact ⟨y, hy, fun j hj => hy0 _ j rfl hj, rfl⟩
      have hi' := triangular_action_eq_diagonal (j := ⟨i, hi⟩) hB (fun m hm => hy0 _ m rfl (Fin.lt_def.mp hm))
      rw [hyg, mem_bot_of_is_algebraic] at hi'
      have e : c = B ⟨i, hi⟩ ⟨i, hi⟩ • (fun _ : Unit => y ⟨i, hi⟩) := by
        funext u
        simpa using hi'
      rw [e]
      exact Submodule.smul_mem _ _ key
  · have e : ArithmeticMeasures.drop_coordinates h i (int_102.Sub.exi_108 B G) = ArithmeticMeasures.drop_coordinates h i G := by
      apply Subtype.ext
      ext x
      have hx : x = 0 := funext fun j => absurd j.isLt (by omega)
      subst hx
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    unfold ArithmeticMeasures.submodule_value_eq_limit
    rw [e]

theorem coefficient_matrix_det_ne_zero (E : h.IntegralUnimodularLifts k) (h₀ : E.uniform_polynomial_criterion (0, 1)) (b : ℕ) :
    (toF (map_polynomial_family_comp E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin (antilinear_part_eq k b)) L).det ≠ 0 :=
  det_ne_zero_of_lower_triangular (fun _ _ hij => coefficient_matrix_above_diag_zero E b hij) (coefficient_matrix_diag_ne_zero E h₀ b)

theorem to_field_mul_eq_smul {κ μ ι : Type} [Fintype μ] (A : Matrix κ μ (𝓞 L)) (B : Matrix μ ι (𝓞 L)) (c : 𝓞 L)
    (P : Matrix κ ι (𝓞 L)) (hAB : ∀ i j, ∑ m, A i m * B m j = c * P i j) :
    (toF A * toF B : Matrix κ ι L) = algebraMap (𝓞 L) L c • toF P := by
  ext i j
  show ∑ m, (toF A : Matrix κ μ L) i m * (toF B : Matrix μ ι L) m j = (algebraMap (𝓞 L) L c • toF P) i j
  simp only [toF, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← map_mul, ← hAB i j, map_sum]
  simp only [map_mul]

end ArithmeticMeasure_2

theorem composition_mul_vec {k : ℕ} (E : h.IntegralUnimodularLifts k) (h₀ : E.uniform_polynomial_criterion (0, 1)) (b : ℕ) :
    Function.Injective (toF (map_polynomial_family_comp E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin (antilinear_part_eq k b)) L).mulVec := by
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact ArithmeticMeasure_2.coefficient_matrix_det_ne_zero E h₀ b

theorem lift_subspace_value_eq {k : ℕ} (E : h.IntegralUnimodularLifts k) (h₀ : E.uniform_polynomial_criterion (0, 1)) (z : Fin k → h.W.M.F) (b i : ℕ) :
    ArithmeticMeasures.submodule_value_eq_limit h i (lift_subspace_1 h E z b) = ArithmeticMeasures.submodule_value_eq_limit h i (recursive_weight_bound h E z b) := by
  unfold lift_subspace_1
  exact ArithmeticMeasure_2.submodule_value_preimage_eq _ (fun _ _ hij => ArithmeticMeasure_2.coefficient_matrix_above_diag_zero E b hij)
    (ArithmeticMeasure_2.coefficient_matrix_diag_ne_zero E h₀ b) _ i

theorem composition_matrix_action (k H : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (E : h.IntegralUnimodularLifts k), E.H ≤ H → E.uniform_polynomial_criterion (0, 1) → ∀ b : ℕ,
    ∃ Q : Matrix (Fin (antilinear_part_eq k b)) (Fin k × Fin (2 * b)) (𝓞 L),
      (toF (map_polynomial_family_comp E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin (antilinear_part_eq k b)) L) * toF Q = (((exists_germ_action_hom E).coeff 0 : 𝓞 L) : L) ^ antilinear_part_eq k b • toF (exists_simple_lie_algebra_realization E b) ∧
        ∀ r p, NumberField.house ((Q r p : 𝓞 L) : L) ≤ C ^ antilinear_part_eq k b := by
  obtain ⟨bounded_hypersurface_transform, h_loc_2273⟩ : ∃ bounded_hypersurface_transform : ℝ, bounded_hypersurface_transform = max 1 (H : ℝ) := ⟨_, rfl⟩
  have h_le_4784 : 1 ≤ bounded_hypersurface_transform := h_loc_2273 ▸ le_max_left _ _
  obtain ⟨K, h_loc_10744⟩ : ∃ K : ℝ, K = NumberFieldPolynomial_9.arithmetic_size_bound_1 bounded_hypersurface_transform k := ⟨_, rfl⟩
  have hp : 0 ≤ (2 * bounded_hypersurface_transform) ^ k := pow_nonneg (by linarith) _
  have hK0 : 0 ≤ K := by
    rw [h_loc_10744]
    unfold NumberFieldPolynomial_9.arithmetic_size_bound_1
    exact mul_nonneg (by linarith) (add_nonneg (add_nonneg (by linarith) zero_le_one)
      (mul_nonneg (Nat.cast_nonneg _) hp))
  refine ⟨max 1 ((2 * bounded_hypersurface_transform) ^ k) * max 1 K,
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro E h_loc_6884 h₀ b
  by_cases residue_matrix_finset_property : k = 0 ∨ b = 0
  · have he : antilinear_part_eq k b = 0 := by
      rcases residue_matrix_finset_property with rfl | rfl <;> simp [antilinear_part_eq]
    refine ⟨0, ?_, fun r _ => absurd r.isLt (by omega)⟩
    ext r p
    exact absurd r.isLt (by omega)
  push_neg at residue_matrix_finset_property
  obtain ⟨matrix_comparison_of_local_data, analytic_polynomial_condition_of_special_linear⟩ := residue_matrix_finset_property
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr matrix_comparison_of_local_data
  have he1 : 1 ≤ antilinear_part_eq k b :=
    Nat.mul_pos (Nat.mul_pos two_pos (Nat.pos_of_ne_zero matrix_comparison_of_local_data)) (Nat.pos_of_ne_zero analytic_polynomial_condition_of_special_linear)
  have noe_100 : ∀ v i j, NumberFieldPolynomial_9.power_series_lift_of_generators (E.exists_factorial_unit_threshold_of_std v i j) ≤ bounded_hypersurface_transform := fun v i j =>
    (E.bound v i j).trans ((Nat.cast_le.mpr h_loc_6884).trans (h_loc_2273 ▸ le_max_right _ _))
  have h_loc_20177 : exists_germ_action_hom E = ∏ v ∈ Finset.univ, (C (E.exists_factorial_unit_threshold_of_std v 0 0) * X + C (E.exists_factorial_unit_threshold_of_std v 0 1)) := rfl
  have hcard : (Finset.univ : Finset (Fin k)).card = k := by simp
  have hP : exists_germ_action_hom E = C ((exists_germ_action_hom E).coeff 0) +
      X * ∑ l ∈ Finset.range k, C ((exists_germ_action_hom E).coeff (l + 1)) * X ^ l := by
    refine NumberFieldPolynomial_9.eq_constant_add_x_mul_sum ?_
    have := NumberFieldPolynomial_9.nat_degree_prod_linear_le_card_1 (Finset.univ : Finset (Fin k)) (fun v => E.exists_factorial_unit_threshold_of_std v 0 0)
      (fun v => E.exists_factorial_unit_threshold_of_std v 0 1)
    rw [hcard] at this
    rw [h_loc_20177]
    exact this
  have hK : ∀ a' b' : 𝓞 L, NumberFieldPolynomial_9.power_series_lift_of_generators a' ≤ bounded_hypersurface_transform → NumberFieldPolynomial_9.power_series_lift_of_generators b' ≤ bounded_hypersurface_transform →
      NumberFieldPolynomial_9.power_series_lift_of_generators ((exists_germ_action_hom E).coeff 0) * NumberFieldPolynomial_9.power_series_lift_of_generators a' + NumberFieldPolynomial_9.power_series_lift_of_generators b' *
        (NumberFieldPolynomial_9.power_series_lift_of_generators ((exists_germ_action_hom E).coeff 0) + 1 +
          ∑ l ∈ Finset.range k, NumberFieldPolynomial_9.power_series_lift_of_generators ((exists_germ_action_hom E).coeff (l + 1))) ≤ K := by
    intro a' b' ha hb
    have := NumberFieldPolynomial_9.witt_level_representation_bound (Finset.univ : Finset (Fin k)) (fun v => E.exists_factorial_unit_threshold_of_std v 0 0) (fun v => E.exists_factorial_unit_threshold_of_std v 0 1)
      (by linarith) (fun v _ => noe_100 v 0 0) (fun v _ => noe_100 v 0 1) ha hb
    rw [hcard, ← h_loc_10744] at this
    exact this
  have hπ : NumberFieldPolynomial_9.power_series_lift_of_generators ((exists_germ_action_hom E).coeff 0) ≤ (2 * bounded_hypersurface_transform) ^ k := by
    have := NumberFieldPolynomial_9.coeff_product_linear_factors_le (Finset.univ : Finset (Fin k)) (fun v => E.exists_factorial_unit_threshold_of_std v 0 0)
      (fun v => E.exists_factorial_unit_threshold_of_std v 0 1) (by linarith) (fun v _ => noe_100 v 0 0) (fun v _ => noe_100 v 0 1) 0
    rw [hcard] at this
    exact this
  have hrep : ∀ p : Fin k × Fin (2 * b), ∃ q : ℕ → 𝓞 L,
      C ((exists_germ_action_hom E).coeff 0) ^ (antilinear_part_eq k b - 1) * (exists_monic_annihilator_of_commute E p.1 ^ (p.2 : ℕ) * lift_polynomial E p.1 ^ (2 * b - 1 - p.2) *
        ∏ v' ∈ Finset.univ.erase p.1, exists_monic_annihilator_of_commute E v' ^ (2 * b)) =
        ∑ m ∈ Finset.range (antilinear_part_eq k b - 1 + 1), C (q m) * NumberFieldPolynomial_9.is_transcendence_basis_sum_elim (exists_germ_action_hom E) k (antilinear_part_eq k b - 1) m ∧
      ∑ m ∈ Finset.range (antilinear_part_eq k b - 1 + 1), NumberFieldPolynomial_9.power_series_lift_of_generators (q m) ≤ K ^ (antilinear_part_eq k b - 1) := by
    rintro ⟨v, i⟩
    have hi : (i : ℕ) < 2 * b := i.isLt
    have r1 := (NumberFieldPolynomial_9.exists_submodule_limit_model_1 (P := exists_germ_action_hom E) (k := k) ((exists_germ_action_hom E).coeff 0)).submodule_limit_estimate hk hP
      (E.exists_factorial_unit_threshold_of_std v 0 0) (E.exists_factorial_unit_threshold_of_std v 0 1) (hK _ _ (noe_100 v 0 0) (noe_100 v 0 1)) (i : ℕ)
    have r2 := r1.submodule_limit_estimate hk hP (E.exists_factorial_unit_threshold_of_std v 1 0) (E.exists_factorial_unit_threshold_of_std v 1 1) (hK _ _ (noe_100 v 1 0) (noe_100 v 1 1))
      (2 * b - 1 - i)
    have add_le_mul_add_div := r2.linear_factor_product_identity_1 hk hP (Finset.univ.erase v) (fun v' => E.exists_factorial_unit_threshold_of_std v' 0 0) (fun v' => E.exists_factorial_unit_threshold_of_std v' 0 1)
      (fun v' _ => hK _ _ (noe_100 v' 0 0) (noe_100 v' 0 1)) (2 * b)
    have hce : (Finset.univ.erase v).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), hcard]
    rw [hce] at add_le_mul_add_div
    have hD : 0 + (i : ℕ) + (2 * b - 1 - i) + (k - 1) * (2 * b) = antilinear_part_eq k b - 1 := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have e : 2 * (k' + 1) * b = k' * (2 * b) + 2 * b := by ring
      simp only [antilinear_part_eq, Nat.add_sub_cancel, e]
      omega
    rw [hD] at add_le_mul_add_div
    obtain ⟨q, hq, hqb⟩ := add_le_mul_add_div
    refine ⟨q, ?_, hqb.trans (le_of_eq ?_)⟩
    · rw [← hq]
      simp only [exists_monic_annihilator_of_commute, lift_polynomial, weighted_atlas_transform.matrix_row_polynomial, one_mul]
    · rw [← hD]
      ring
  choose q hq hqb using hrep
  have key : ∀ (r : Fin (antilinear_part_eq k b)) (p : Fin k × Fin (2 * b)),
      ∑ m : Fin (antilinear_part_eq k b), map_polynomial_family_comp E b r m * ((exists_germ_action_hom E).coeff 0 * q p m) =
        (exists_germ_action_hom E).coeff 0 ^ antilinear_part_eq k b * exists_simple_lie_algebra_realization E b r p := by
    intro r p
    have h1 := congrArg (fun F => Polynomial.coeff F (r : ℕ)) (hq p)
    simp only [finset_sum_coeff, coeff_C_mul, ← C_pow] at h1
    rw [Nat.sub_add_cancel he1] at h1
    have h2 : ∑ m : Fin (antilinear_part_eq k b), map_polynomial_family_comp E b r m * ((exists_germ_action_hom E).coeff 0 * q p m) =
        (exists_germ_action_hom E).coeff 0 * ∑ m ∈ Finset.range (antilinear_part_eq k b),
          q p m * (NumberFieldPolynomial_9.is_transcendence_basis_sum_elim (exists_germ_action_hom E) k (antilinear_part_eq k b - 1) m).coeff r := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun m => (exists_germ_action_hom E).coeff 0 *
        (q p m * (NumberFieldPolynomial_9.is_transcendence_basis_sum_elim (exists_germ_action_hom E) k (antilinear_part_eq k b - 1) m).coeff r))]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [map_polynomial_family_comp, NumberFieldPolynomial_9.is_transcendence_basis_sum_elim]
      ring
    have h3 : (exists_germ_action_hom E).coeff 0 ^ antilinear_part_eq k b = (exists_germ_action_hom E).coeff 0 * (exists_germ_action_hom E).coeff 0 ^ (antilinear_part_eq k b - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h2, ← h1, h3]
    simp only [exists_simple_lie_algebra_realization]
    ring
  refine ⟨fun r p => (exists_germ_action_hom E).coeff 0 * q p r, ?_, ?_⟩
  · have M := ArithmeticMeasure_2.to_field_mul_eq_smul (map_polynomial_family_comp E b) (fun r p => (exists_germ_action_hom E).coeff 0 * q p r) _ (exists_simple_lie_algebra_realization E b) key
    rw [map_pow] at M
    exact M
  · intro r p
    have tangent_size_one_of_height_axioms : NumberFieldPolynomial_9.power_series_lift_of_generators (q p r) ≤ K ^ (antilinear_part_eq k b - 1) :=
      (Finset.single_le_sum (fun m _ => NumberFieldPolynomial_9.power_series_lift_nonneg (q p m))
        (Finset.mem_range.mpr (by have := r.isLt; omega))).trans (hqb p)
    have hA : (2 * bounded_hypersurface_transform) ^ k ≤ max 1 ((2 * bounded_hypersurface_transform) ^ k) := le_max_right _ _
    have hM : K ^ (antilinear_part_eq k b - 1) ≤ max 1 K ^ (antilinear_part_eq k b - 1) := pow_le_pow_left₀ hK0 (le_max_right _ _) _
    have hA1 : max 1 ((2 * bounded_hypersurface_transform) ^ k) ≤ max 1 ((2 * bounded_hypersurface_transform) ^ k) ^ antilinear_part_eq k b :=
      le_self_pow₀ (le_max_left _ _) (by omega)
    have hM1 : max 1 K ^ (antilinear_part_eq k b - 1) ≤ max 1 K ^ antilinear_part_eq k b := pow_le_pow_right₀ (le_max_left _ _) (by omega)
    have h_ne_zero_861 : 0 ≤ max 1 ((2 * bounded_hypersurface_transform) ^ k) ^ antilinear_part_eq k b := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
    have first_period_eq : 0 ≤ max 1 K ^ antilinear_part_eq k b := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
    calc NumberField.house ((((exists_germ_action_hom E).coeff 0 * q p r : 𝓞 L)) : L)
        ≤ NumberFieldPolynomial_9.power_series_lift_of_generators ((exists_germ_action_hom E).coeff 0) * NumberFieldPolynomial_9.power_series_lift_of_generators (q p r) := NumberFieldPolynomial_9.mul_mem_finite_place_sum _ _
      _ ≤ (2 * bounded_hypersurface_transform) ^ k * K ^ (antilinear_part_eq k b - 1) := mul_le_mul hπ tangent_size_one_of_height_axioms (NumberFieldPolynomial_9.power_series_lift_nonneg _) hp
      _ ≤ max 1 ((2 * bounded_hypersurface_transform) ^ k) ^ antilinear_part_eq k b * max 1 K ^ antilinear_part_eq k b :=
          mul_le_mul (hA.trans hA1) (hM.trans hM1) (pow_nonneg hK0 _) h_ne_zero_861
      _ = (max 1 ((2 * bounded_hypersurface_transform) ^ k) * max 1 K) ^ antilinear_part_eq k b := (mul_pow _ _ _).symm

theorem polynomial_family_nondegeneracy {k : ℕ} (E : h.IntegralUnimodularLifts k) (h₀ : E.uniform_polynomial_criterion (0, 1)) (z : Fin k → h.W.M.F) (b : ℕ)
    (Q : Matrix (Fin (antilinear_part_eq k b)) (Fin k × Fin (2 * b)) (𝓞 L)) {c : L} (hc : c ≠ 0)
    (hQ : (toF (map_polynomial_family_comp E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin (antilinear_part_eq k b)) L) * toF Q = c • toF (exists_simple_lie_algebra_realization E b)) :
    int_102.Sub.map (toF Q) (siegel_geometry_of_analytic_data h z b) = lift_subspace_1 h E z b := by
  have dif_105 := ArithmeticMeasure_2.coefficient_matrix_det_ne_zero E h₀ b
  replace hQ : (toF (map_polynomial_family_comp E b) * toF Q : Matrix (Fin (antilinear_part_eq k b)) (Fin k × Fin (2 * b)) L) = c • toF (exists_simple_lie_algebra_realization E b) := hQ
  unfold lift_subspace_1
  rw [map_siegel_subspace, Ari_102.weighted_atlas_transform.PolynomialMatrixAction.matrix_preimage_eq_map_inverse dif_105, int_102.Sub.ring_map_comp_compatible]
  have hPb : (toF (exists_simple_lie_algebra_realization E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin k × Fin (2 * b)) L) =
      c⁻¹ • (toF (map_polynomial_family_comp E b) * toF Q : Matrix (Fin (antilinear_part_eq k b)) (Fin k × Fin (2 * b)) L) := by
    have := congrArg (fun M => c⁻¹ • M) hQ
    simp only [_root_.smul_smul, inv_mul_cancel₀ hc, _root_.one_smul] at this
    exact this.symm
  rw [hPb, Matrix.mul_smul, ArithmeticMeasure_2.submodule_map_smul (inv_ne_zero hc)]
  congr 1
  exact (Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr dif_105)).symm

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring
