import Mathlib
import P.CubicSplittingHeightData_M33870
import P.ExistsAevalCompatibleSpecialization_M00242
import P.RealPlaceFactor_M01772

namespace Deduction_1

namespace graded_family_bound_2

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical Matrix

private noncomputable def infinite_place_weight_1 (K : Type*) [Field K] [NumberField K] : InfinitePlace K → ℝ :=
  fun v ↦ if v = w₀ then 1 else 2 / (v.mult : ℝ)

private noncomputable def infinite_place_weight (K : Type*) [Field K] [NumberField K] : InfinitePlace K → ℝ :=
  fun u ↦ if u = w₀ then 0 else (u.mult : ℝ) / ((w₀ : InfinitePlace K).mult : ℝ)

private noncomputable def paired_compatibility_data (K : Type*) [Field K] [NumberField K] : InfinitePlace K → ℝ :=
  fun u ↦ if u = w₀ then 1 else 0

private noncomputable def infinite_place_matrix (K : Type*) [Field K] [NumberField K] :
    Matrix (InfinitePlace K) (InfinitePlace K) ℝ :=
  (1 + Matrix.replicateCol Unit (fun u ↦ 1 - paired_compatibility_data K u) *
      Matrix.replicateRow Unit (fun u ↦ paired_compatibility_data K u + infinite_place_weight K u)) *
    ((1 + Matrix.replicateCol Unit (fun u ↦ -paired_compatibility_data K u) * Matrix.replicateRow Unit (infinite_place_weight K)) *
      Matrix.diagonal (infinite_place_weight_1 K))

private theorem rank_one_update_mul_vec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u r x : ι → ℝ) :
    (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit r) *ᵥ x =
      fun i ↦ x i + u i * (r ⬝ᵥ x) := by
  funext i
  simp [Matrix.add_mulVec, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, mul_assoc,
    add_mul, Finset.sum_add_distrib, Matrix.one_apply]

private theorem sum_place_coeff_mul (x : InfinitePlace K → ℝ) :
    infinite_place_weight K ⬝ᵥ (fun u ↦ infinite_place_weight_1 K u * x u) =
      2 / ((w₀ : InfinitePlace K).mult : ℝ) * ∑ w : {w : InfinitePlace K // w ≠ w₀}, x w := by
  rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K), Finset.mul_sum]
  simp only [infinite_place_weight, infinite_place_weight_1, ↓reduceIte, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [w.2, ↓reduceIte]
  have h1 : ((w : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
  have h2 : ((w₀ : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
  field_simp

private theorem compatibility_dot_eq_zero : infinite_place_weight K ⬝ᵥ paired_compatibility_data K = 0 := by
  rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K)]
  simp only [infinite_place_weight, paired_compatibility_data, ↓reduceIte, zero_mul, zero_add]
  exact Finset.sum_eq_zero fun w _ ↦ by simp only [w.2, ↓reduceIte, mul_zero]

private theorem dot_product_eq_distinguished (y : InfinitePlace K → ℝ) : paired_compatibility_data K ⬝ᵥ y = y w₀ := by
  rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K)]
  simp only [paired_compatibility_data, ↓reduceIte, one_mul]
  rw [Finset.sum_eq_zero fun w _ ↦ by simp only [w.2, ↓reduceIte, zero_mul], add_zero]

private theorem log_matrix_mul_vec (x : InfinitePlace K → ℝ) (v : InfinitePlace K) :
    (infinite_place_matrix K *ᵥ x) v = x w₀ + log_place_coordinate_1 (fun w ↦ x w.1) v := by
  have con_105 : Matrix.diagonal (infinite_place_weight_1 K) *ᵥ x = fun u ↦ infinite_place_weight_1 K u * x u :=
    funext fun u ↦ Matrix.mulVec_diagonal _ _ _
  rw [infinite_place_matrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, con_105,
    rank_one_update_mul_vec, rank_one_update_mul_vec]
  have hb : (fun i ↦ infinite_place_weight_1 K i * x i + -paired_compatibility_data K i * (infinite_place_weight K ⬝ᵥ fun u ↦ infinite_place_weight_1 K u * x u)) =
      (fun u ↦ infinite_place_weight_1 K u * x u) + (-(infinite_place_weight K ⬝ᵥ fun u ↦ infinite_place_weight_1 K u * x u)) • paired_compatibility_data K := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hd : (fun u ↦ paired_compatibility_data K u + infinite_place_weight K u) = paired_compatibility_data K + infinite_place_weight K := rfl
  rw [hb, hd, add_dotProduct, dot_product_eq_distinguished, dotProduct_add, dotProduct_smul, compatibility_dot_eq_zero, sum_place_coeff_mul x]
  by_cases wed_100 : v = w₀
  · subst wed_100
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, paired_compatibility_data, infinite_place_weight_1, log_place_coordinate_1, ↓reduceIte, ↓reduceDIte]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, paired_compatibility_data, infinite_place_weight_1, log_place_coordinate_1, wed_100, ↓reduceIte,
      ↓reduceDIte]
    ring


private theorem place_matrix_det : (infinite_place_matrix K).det =
    (Module.finrank ℚ K : ℝ) * 2 ^ rank K / 2 ^ nrComplexPlaces K := by
  have hm0 : ((w₀ : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
  have hn : (Module.finrank ℚ K : ℝ) = ((w₀ : InfinitePlace K).mult : ℝ) +
      ∑ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [← sum_mult_eq, Nat.cast_sum,
      Fintype.sum_eq_add_sum_subtype_ne (fun w : InfinitePlace K ↦ (w.mult : ℝ)) w₀]
  have hp : (2 : ℝ) ^ nrComplexPlaces K = ((w₀ : InfinitePlace K).mult : ℝ) *
      ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [← Fintype.prod_eq_mul_prod_subtype_ne (fun w : InfinitePlace K ↦ (w.mult : ℝ)) w₀,
      prod_eq_prod_mul_prod]
    simp [nrComplexPlaces]
  have hcard : Fintype.card {w : InfinitePlace K // w ≠ w₀} = rank K := by
    rw [rank, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hP : ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ ↦ mult_coe_ne_zero
  have h1 : (fun u ↦ paired_compatibility_data K u + infinite_place_weight K u) ⬝ᵥ (fun u ↦ 1 - paired_compatibility_data K u) =
      (∑ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ)) /
        ((w₀ : InfinitePlace K).mult : ℝ) := by
    rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K), Finset.sum_div]
    simp only [paired_compatibility_data, infinite_place_weight, ↓reduceIte, sub_self, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [w.2, ↓reduceIte, zero_add, sub_zero, mul_one]
  have h2 : infinite_place_weight K ⬝ᵥ (fun u ↦ -paired_compatibility_data K u) = 0 := by
    rw [show (fun u ↦ -paired_compatibility_data K u) = -paired_compatibility_data K from rfl, dotProduct_neg, compatibility_dot_eq_zero, neg_zero]
  have h3 : ∏ v, infinite_place_weight_1 K v = 2 ^ rank K /
      ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ (w₀ : InfinitePlace K)]
    have : ∀ w : {w : InfinitePlace K // w ≠ w₀}, infinite_place_weight_1 K w = 2 / ((w : InfinitePlace K).mult : ℝ) :=
      fun w ↦ by simp only [infinite_place_weight_1, w.2, ↓reduceIte]
    rw [Finset.prod_congr rfl fun w _ ↦ this w]
    simp only [infinite_place_weight_1, ↓reduceIte, one_mul]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, hcard]
  rw [infinite_place_matrix, Matrix.det_mul, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow,
    Matrix.det_one_add_replicateCol_mul_replicateRow, Matrix.det_diagonal, h1, h2, h3, hn, hp]
  field_simp
  ring

private theorem place_matrix_det_pos : 0 < (infinite_place_matrix K).det := by
  have := Module.finrank_pos (R := ℚ) (M := K)
  rw [place_matrix_det]
  positivity

private noncomputable def log_space_measurable_equiv (K : Type*) [Field K] [NumberField K] :
    (ℝ × logSpace K) ≃ᵐ (InfinitePlace K → ℝ) :=
  ((MeasurableEquiv.funUnique {w : InfinitePlace K // w = w₀} ℝ).symm.prodCongr
    (MeasurableEquiv.refl (logSpace K))).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : InfinitePlace K ↦ ℝ) (· = w₀)).symm

private theorem measure_preserving_field_coordinates : MeasurePreserving (log_space_measurable_equiv K) volume volume := by
  have h1 : MeasurePreserving
      (Prod.map ⇑(MeasurableEquiv.funUnique {w : InfinitePlace K // w = w₀} ℝ).symm id)
      (volume : Measure (ℝ × logSpace K))
      ((Measure.pi fun _ : {w : InfinitePlace K // w = w₀} ↦ (volume : Measure ℝ)).prod
        (Measure.pi fun _ : {w : InfinitePlace K // w ≠ w₀} ↦ (volume : Measure ℝ))) := by
    rw [Measure.volume_eq_prod, ← volume_pi, ← volume_pi]
    exact (volume_preserving_funUnique _ ℝ).symm.prod (MeasurePreserving.id volume)
  have h2 := (measurePreserving_piEquivPiSubtypeProd
    (fun _ : InfinitePlace K ↦ (volume : Measure ℝ)) (· = w₀)).symm
  refine h2.comp ?_
  convert h1
  funext p
  rfl

private theorem place_coordinates_distinguished (p : ℝ × logSpace K) : log_space_measurable_equiv K p w₀ = p.1 := by
  simp [log_space_measurable_equiv]
  rfl

private theorem place_coordinates_restrict (p : ℝ × logSpace K) :
    (fun w : {w : InfinitePlace K // w ≠ w₀} ↦ log_space_measurable_equiv K p w.1) = p.2 := by
  funext w
  simp [log_space_measurable_equiv, w.2]
  rfl

private noncomputable def infinite_place_linear_map (K : Type*) [Field K] [NumberField K] :
    (InfinitePlace K → ℝ) →ₗ[ℝ] (InfinitePlace K → ℝ) :=
  Matrix.toLin' (infinite_place_matrix K)

private theorem place_map_det_ne_zero : LinearMap.det (infinite_place_linear_map K) ≠ 0 := by
  rw [infinite_place_linear_map, LinearMap.det_toLin']
  exact place_matrix_det_pos.ne'

private noncomputable def infinite_place_measurable_equiv (K : Type*) [Field K] [NumberField K] :
    (InfinitePlace K → ℝ) ≃ᵐ (InfinitePlace K → ℝ) :=
  ((infinite_place_linear_map K).equivOfDetNeZero place_map_det_ne_zero).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

private theorem place_map_eq_mul_vec (x : InfinitePlace K → ℝ) : infinite_place_measurable_equiv K x = infinite_place_matrix K *ᵥ x := rfl

private theorem translated_threshold_left_inverse (p : ℝ × logSpace K) :
    (fun v ↦ p.1 + log_place_coordinate_1 p.2 v) = infinite_place_measurable_equiv K (log_space_measurable_equiv K p) := by
  funext v
  rw [place_map_eq_mul_vec, log_matrix_mul_vec, place_coordinates_distinguished, place_coordinates_restrict]

private theorem map_volume_eq_scaled_volume : Measure.map (infinite_place_measurable_equiv K) volume =
    ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K)) • volume := by
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (InfinitePlace K → ℝ)) (place_map_det_ne_zero (K := K))
  have hpos := place_matrix_det_pos (K := K)
  rw [show ⇑(infinite_place_measurable_equiv K) = ⇑(infinite_place_linear_map K) from rfl, this, infinite_place_linear_map, LinearMap.det_toLin',
    abs_of_pos (inv_pos.mpr hpos), place_matrix_det, inv_div]

theorem integral_log_place_coordinates (h : (InfinitePlace K → ℝ) → ℂ) :
    ∫ p : ℝ × logSpace K, h (fun v ↦ p.1 + log_place_coordinate_1 p.2 v) =
      (((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K) : ℝ) : ℂ) * ∫ x, h x := by
  have hf : (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + log_place_coordinate_1 p.2 v)) =
      fun p ↦ h (infinite_place_measurable_equiv K (log_space_measurable_equiv K p)) := funext fun p ↦ by rw [translated_threshold_left_inverse]
  rw [hf, measure_preserving_field_coordinates.integral_comp' (fun x ↦ h (infinite_place_measurable_equiv K x)),
    ← integral_map_equiv (infinite_place_measurable_equiv K) h, map_volume_eq_scaled_volume, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul]

theorem integrable_log_place_coordinates_iff (h : (InfinitePlace K → ℝ) → ℂ) :
    Integrable (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + log_place_coordinate_1 p.2 v)) ↔ Integrable h := by
  have hf : (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + log_place_coordinate_1 p.2 v)) =
      (h ∘ infinite_place_measurable_equiv K) ∘ log_space_measurable_equiv K := funext fun p ↦ by rw [Function.comp_apply, Function.comp_apply, translated_threshold_left_inverse]
  have hc0 : ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K)) ≠ 0 := by
    have := Module.finrank_pos (R := ℚ) (M := K)
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [hf, measure_preserving_field_coordinates.integrable_comp_emb (log_space_measurable_equiv K).measurableEmbedding,
    ← integrable_map_equiv (infinite_place_measurable_equiv K) h, map_volume_eq_scaled_volume, integrable_smul_measure hc0 ENNReal.ofReal_ne_top]

theorem lintegral_mixed_space_formula (h : (InfinitePlace K → ℝ) → ENNReal) (hh : Measurable h) :
    ∫⁻ p : ℝ × logSpace K, h (fun v ↦ p.1 + log_place_coordinate_1 p.2 v) =
      ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K)) * ∫⁻ x, h x := by
  have hf : (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + log_place_coordinate_1 p.2 v)) =
      fun p ↦ h (infinite_place_measurable_equiv K (log_space_measurable_equiv K p)) := funext fun p ↦ by rw [translated_threshold_left_inverse]
  rw [hf, measure_preserving_field_coordinates.lintegral_comp_emb (log_space_measurable_equiv K).measurableEmbedding
      (fun x ↦ h (infinite_place_measurable_equiv K x)),
    ← lintegral_map_equiv h (infinite_place_measurable_equiv K), map_volume_eq_scaled_volume, lintegral_smul_measure, smul_eq_mul]

end graded_family_bound_2

end Deduction_1
