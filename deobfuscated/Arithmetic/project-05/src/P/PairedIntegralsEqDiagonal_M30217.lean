module
public import P.WeightedIrreducibilityBounds_M30832
import P.MemLpTwoOfBoundedOnInterval_M01807
import P.FinsetSumCharacterCongr_M94857
import P.ExistsFiniteMeasureRepresentation_M48627

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone

theorem gaussian_linear_combination_law {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (h : ∀ a : ι → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun x => ∑ i, (a i : ℝ) * x i) = gaussianReal 0 v) (c : ι → ℝ) :
    μ.map (fun x => ∑ i, c i * x i) = gaussianReal 0 (∑ i, ∑ k, c i * c k * ∫ x, x i * x k ∂μ).toNNReal :=
  ValuationIntegralityCriterion.gaussian_linear_combination_law (X := fun i (x : ι → ℝ) => x i) measurable_pi_apply h c

theorem eq_product_gaussian_of_projections {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] (v : ι → ℝ≥0)
    (h : ∀ c : ι → ℝ, μ.map (fun x => ∑ i, c i * x i) = gaussianReal 0 (∑ i, (c i ^ 2).toNNReal * v i)) :
    μ = Measure.pi fun i => gaussianReal 0 (v i) := by
  classical
  refine Measure.ext_of_charFunDual (funext fun φ => ?_)
  set c : ι → ℝ := fun i => φ (Pi.single i 1) with hc
  have form : ⇑φ = fun x => ∑ i, c i * x i := funext fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [map_sum, _root_.map_smul, smul_eq_mul, hc, mul_comm]
  have single : ∀ i, ⇑(φ.comp (.single ℝ (fun _ => ℝ) i)) = (c i * ·) := fun i => funext fun t => by
    simp [form, Pi.single_apply]
  rw [charFunDual_pi]
  simp only [charFunDual_eq_charFun_map_one, single, gaussianReal_map_const_mul]
  rw [form, h]
  simp only [charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  simp [Finset.sum_div, Real.coe_toNNReal _ (sq_nonneg _)]

variable {L : Type} [CompleteValuedLattice L]

theorem RelatedMatrixImages.ultrafilter_family_condition_congr {y : Mri_100 L} {v : ℝ≥0} (h : y.exists_computable_theta_level = gaussianReal 0 v) : RelatedMatrixImages y := by
  rw [RelatedMatrixImages, Mri_100.norm_sq_eq_integral_sq, h, ValuationIntegralityCriterion.integral_sq_centered_gaussian, Real.toNNReal_coe]
theorem RelatedMatrixImages.measure_singleton_eq_zero {y : Mri_100 L} (h : RelatedMatrixImages y) (h0 : y ≠ 0) (a : ℝ) : y.exists_computable_theta_level {a} = 0 := by
  have pos : 0 < isi_100 y ^ 2 := pow_pos ((matrix_norm_nonneg y).lt_of_ne' (mt gauge_eq_zero_iff.1 h0)) 2
  have := nullSingletonClass_gaussianReal (μ := 0) (Real.toNNReal_pos.2 pos).ne'
  rw [h, measure_singleton]
theorem RelatedMatrixImages.paired_integrals_eq_diagonal {y : Mri_100 L} (h : RelatedMatrixImages y) : paired_integrals_eq_diagonal L = 1 := by
  rw [← Mri_100.measure_real_univ y, h, probReal_univ]
theorem RelatedMatrixImages.integrable_character_sum {y : Mri_100 L} (h : RelatedMatrixImages y) : PrimeLocalAnalysis.filtration_integrability_condition y := fun k => by
  rw [h, ValuationIntegralityCriterion.gaussian_eq_map_mul_standard, integrable_map_measure (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, mul_pow, integral_const_mul, gaussian_even_moment]
  exact ⟨(integrable_standard_gaussian_pow _).const_mul _, (mul_comm _ _).le⟩

section Cells
variable {Ω : Type} [MeasurableSpace Ω] (C : Fin_102 Ω L)

private theorem coordinate_sum_commutes_finset_sum {J : Type} (s : Finset J) (g : J → Lp ℝ 2 C.ν) :
    C.norm_kronecker_eq_mul (∑ j ∈ s, g j) = PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum s fun j => C.norm_kronecker_eq_mul (g j) := by
  rw [PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => exact C.zero_backward_orbit
  | cons j l ih => rw [List.map_cons, List.sum_cons, C.second_derivative_add, ih, List.map_cons, List.foldr_cons]

private theorem probability_measure_of_integral_one (h : paired_integrals_eq_diagonal L = 1) : IsProbabilityMeasure C.ν :=
  isProbabilityMeasure_iff_real.2 (by rw [← C.val_cell _ .univ, C.cell_univ]; exact h)

variable {C} {z : Mri_100 L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (h_measurable_19 : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  {g : Lp ℝ 2 C.ν} {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include h_measurable_19 hg eg

private theorem joint_measure_as_pushforward : Mri_100.theta_add_two_smul (C.norm_kronecker_eq_mul g) z = μ.map fun q => (g' q.1, q.2) :=
  Mri_100.joint_measure_eq_of_upper_rectangles _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.coordinate_relation_bound g hg eg]
    exact h_measurable_19 _ _ (hg measurableSet_Ici)

private theorem distribution_smul_add_eq_map (b : ℝ≥0) : (b • z ⊞₂ C.norm_kronecker_eq_mul g).exists_computable_theta_level = μ.map fun q => g' q.1 + b * q.2 := by
  have scale := Mri_100.paired_measure_smul 1 b (C.norm_kronecker_eq_mul g) z
  rw [Mri_100.weighted_scale_one, ← Mri_100.smul_eq_left_mul_matrix, joint_measure_as_pushforward h_measurable_19 hg eg, Measure.map_map (by fun_prop) (by fun_prop)] at scale
  rw [binary_sum_comm, Mri_100.theta_level_add_eq_map, scale, Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, NNReal.coe_one, one_mul]

end Cells

section affine_ratio_cover_point_coordinates
variable {J : Type} [Fintype J] (C : Fin_102 (J → ℝ) L) {x : J → Mri_100 L} {f : J → Lp ℝ 2 C.ν}
  (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.norm_kronecker_eq_mul (f j) = x j)
include hf hx

private theorem exists_weighted_sum_representative (a : J → ℝ≥0) : ∃ g : Lp ℝ 2 C.ν, (g =ᵐ[C.ν] fun q => ∑ j, (a j : ℝ) * q j) ∧
    C.norm_kronecker_eq_mul g = PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum Finset.univ fun j => a j • x j := by
  refine ⟨∑ j, (a j : ℝ) • f j, ?_, by simp only [coordinate_sum_commutes_finset_sum, C.kronecker_norm_nonneg_smul, hx]⟩
  have term : ∀ j, ⇑((a j : ℝ) • f j) =ᵐ[C.ν] fun q => (a j : ℝ) * q j :=
    fun j => (Lp.coeFn_smul _ _).trans ((hf j).const_smul (a j : ℝ))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun j => (a j : ℝ) • f j, ae_all_iff.2 term] with q sum hq
  rw [sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hq j

omit [Fintype J] in
private theorem integral_coordinate_mul (j k : J) : ∫ q, q j * q k ∂C.ν = matrix_family_bilinear_form (x j) (x k) := by
  rw [← hx, ← hx, Mri_100.independent_sum_matrix_estimate, C.joint_measure_as_pushforward, Measure.map_congr ((hf j).prodMk (hf k)),
    integral_map (by fun_prop) (by fun_prop)]

end affine_ratio_cover_point_coordinates

theorem coordinate_filtration_compatibility {J : Type} [Fintype J] (C : Fin_102 (J → ℝ) L) {x : J → Mri_100 L} {f : J → Lp ℝ 2 C.ν}
    (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.norm_kronecker_eq_mul (f j) = x j) {z : Mri_100 L} (hz : ∀ a, C.filtration_pair_compatible_1 (z.step a))
    (h : ∀ (a : J → ℝ≥0) (b : ℝ≥0), RelatedMatrixImages (b • z ⊞₂ PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum Finset.univ fun j => a j • x j)) :
    ∃ μ : Measure ((J → ℝ) × ℝ), IsProbabilityMeasure μ ∧ μ.map Prod.fst = C.ν ∧
      (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
      ∀ (c : J → ℝ) (b : ℝ), μ.map (fun q => ∑ j, c j * q.1 j + b * q.2) = gaussianReal 0
        (∑ j, ∑ k, c j * c k * matrix_family_bilinear_form (x j) (x k) + 2 * b * ∑ j, c j * matrix_family_bilinear_form (x j) z + b ^ 2 * isi_100 z ^ 2).toNNReal := by
  obtain ⟨μ, _, fst, snd, h_measurable_19, -⟩ := C.exists_joint_measure_of_steps hz
  have analytic_component_size : IsProbabilityMeasure μ := isProbabilityMeasure_iff_real.2 (by
    rw [← (h 0 0).paired_integrals_eq_diagonal, ← Mri_100.measure_real_univ z, ← snd, map_measureReal_apply measurable_snd .univ, Set.preimage_univ])
  refine ⟨μ, analytic_component_size, fst, h_measurable_19, fun c b => ?_⟩
  let X : Option J → (J → ℝ) × ℝ → ℝ := fun i q => i.elim q.2 q.1
  have mea_102 : ∀ i, Measurable (X i) := by rintro (_ | j) <;> simp only [X, Option.elim] <;> fun_prop
  have cone : ∀ a : Option J → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun q => ∑ i, (a i : ℝ) * X i q) = gaussianReal 0 v := by
    intro a
    obtain ⟨g, eg, norm_kronecker_eq_mul⟩ := exists_weighted_sum_representative C hf hx fun j => a (some j)
    have normal := h (fun j => a (some j)) (a none)
    rw [RelatedMatrixImages, ← norm_kronecker_eq_mul, distribution_smul_add_eq_map h_measurable_19 (by fun_prop) eg] at normal
    exact ⟨_, by simpa only [Fintype.sum_option, X, Option.elim, add_comm] using normal⟩
  have indexed_univariate_polynomial : ∀ j k, ∫ q, q.1 j * q.1 k ∂μ = matrix_family_bilinear_form (x j) (x k) := fun j k => by
    rw [← integral_coordinate_mul C hf hx, ← fst, integral_map (by fun_prop) (by fun_prop)]
  have xz : ∀ j, ∫ q, q.1 j * q.2 ∂μ = matrix_family_bilinear_form (x j) z := fun j => by
    rw [← hx, Mri_100.independent_sum_matrix_estimate, joint_measure_as_pushforward h_measurable_19 (measurable_pi_apply j) (hf j), integral_map (by fun_prop) (by fun_prop)]
  have smul_mixed_monomial_inl : ∀ j, ∫ q, q.2 * q.1 j ∂μ = matrix_family_bilinear_form (x j) z := fun j => by simpa only [mul_comm] using xz j
  have adjoint_conjugate_bracket_coordinates : ∫ q, q.2 * q.2 ∂μ = isi_100 z ^ 2 := by
    rw [Mri_100.norm_sq_eq_integral_sq, ← snd, integral_map (by fun_prop) (by fun_prop)]
    simp only [sq]
  have law := ValuationIntegralityCriterion.gaussian_linear_combination_law mea_102 cone fun i => i.elim b c
  simp only [Fintype.sum_option, X, Option.elim, indexed_univariate_polynomial, xz, smul_mixed_monomial_inl, adjoint_conjugate_bracket_coordinates, Finset.sum_add_distrib] at law
  simp only [add_comm (∑ j, c j * _) (b * _)]
  rw [law]
  congr 2
  simp only [mul_comm (c _) b, mul_assoc, ← Finset.mul_sum]
  ring

theorem related_images_weighted_sum {J : Type} [Fintype J] (C : Fin_102 (J → ℝ) L) {x : J → Mri_100 L} {f : J → Lp ℝ 2 C.ν}
    (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.norm_kronecker_eq_mul (f j) = x j)
    (h : ∀ a : J → ℝ≥0, RelatedMatrixImages (PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum Finset.univ fun j => a j • x j))
    (ske_100 : ∀ j k, j ≠ k → matrix_family_bilinear_form (x j) (x k) = 0) :
    C.ν = Measure.pi fun j => gaussianReal 0 (isi_100 (x j) ^ 2).toNNReal := by
  have := probability_measure_of_integral_one C (h 0).paired_integrals_eq_diagonal
  refine eq_product_gaussian_of_projections _ _ fun c => (gaussian_linear_combination_law C.ν (fun a => ?_) c).trans ?_
  · obtain ⟨g, eg, norm_kronecker_eq_mul⟩ := exists_weighted_sum_representative C hf hx a
    have normal := h a
    rw [RelatedMatrixImages, ← norm_kronecker_eq_mul, C.kronecker_distribution_eq_map, Measure.map_congr eg] at normal
    exact ⟨_, normal⟩
  · have diag : ∀ j, ∑ k, c j * c k * matrix_family_bilinear_form (x j) (x k) = c j ^ 2 * isi_100 (x j) ^ 2 := fun j => by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ hk => by rw [ske_100 j k hk.symm, mul_zero],
        pairing_self_eq_norm_sq, ← sq]
    simp only [integral_coordinate_mul C hf hx, diag, ← Real.toNNReal_mul (sq_nonneg _)]
    rw [Real.toNNReal_sum_of_nonneg fun j _ => by positivity]

theorem related_images_add_smul {V V' z : Mri_100 L} (o : Mri_100.compatible_ring_filtrations V V') (k : Mri_100.weighted_witt_matrix_condition V V' z)
    (h : ∀ a b : ℝ≥0, RelatedMatrixImages (a • z ⊞₂ b • V)) (c : ℝ≥0) : RelatedMatrixImages (z ⊞₂ c • V') := by
  have comm : Mri_100.Pai_100 (fun _ : Unit => V) fun _ => V' := ⟨fun _ => o, fun _ _ => ⟨o.weighted_matrix_condition_self, o.weighted_matrix_self⟩⟩
  obtain ⟨C, coord, the_104⟩ := comm.exists_cell_measure_of_steps
  obtain ⟨f, lie_generators_eq_smul, norm_kronecker_eq_mul, coordinate_relation_of_dependence⟩ := Mri_100.exists_ltwo_coordinate C coord ()
  obtain ⟨μ, _, -, h_measurable_19, law⟩ := coordinate_filtration_compatibility C (x := fun _ => V) (f := fun _ => f) (fun _ => lie_generators_eq_smul) (fun _ => norm_kronecker_eq_mul)
    (fun a => the_104 _ fun _ => k a) fun a b => by simpa using h b (a ())
  have eg : ⇑((c : ℝ) • -f) =ᵐ[C.ν] fun q => ∑ j, -(c : ℝ) * q j := by
    filter_upwards [Lp.coeFn_smul (c : ℝ) (-f), Lp.coeFn_neg f, lie_generators_eq_smul] with q h₁ h₂ h₃
    rw [h₁, Pi.smul_apply, h₂, Pi.neg_apply, h₃]
    simp
  have box := distribution_smul_add_eq_map h_measurable_19 (by fun_prop) eg 1
  rw [one_smul, C.kronecker_norm_nonneg_smul, coordinate_relation_of_dependence] at box
  exact .ultrafilter_family_condition_congr (box.trans (law (fun _ => -c) _))

end Ari_102.Pri_101
