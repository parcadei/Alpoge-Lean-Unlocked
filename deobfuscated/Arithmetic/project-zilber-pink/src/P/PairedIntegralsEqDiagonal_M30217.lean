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
    (h : ∀ a : ι → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun x => ∑ i, (a i : ℝ) * x i) = gaussianReal 0 v)
    (c : ι → ℝ) : μ.map (fun x => ∑ i, c i * x i) =
      gaussianReal 0 (∑ i, ∑ k, c i * c k * ∫ x, x i * x k ∂μ).toNNReal := by
  exact ValuationIntegralityCriterion.gaussian_linear_combination_law (X := fun i (x : ι → ℝ) => x i) (fun i => measurable_pi_apply i) h c

theorem eq_product_gaussian_of_projections {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (v : ι → ℝ≥0) (h : ∀ c : ι → ℝ,
      μ.map (fun x => ∑ i, c i * x i) = gaussianReal 0 (∑ i, (c i ^ 2).toNNReal * v i)) :
    μ = Measure.pi fun i => gaussianReal 0 (v i) := by
  classical
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  set c : ι → ℝ := fun i => L (Pi.single i 1)
  have hc : ∀ i, ⇑(L.comp (.single ℝ (fun _ : ι => ℝ) i)) = (c i * ·) := fun i => funext fun t => by
    simp [c, mul_comm,
      show (Pi.single i t : ι → ℝ) = t • Pi.single i 1 by ext j; by_cases j = i <;> simp [*]]
  have hL : ⇑L = fun x => ∑ i, c i * x i := funext fun x => by
    rw [← ContinuousLinearMap.sum_comp_single (L := L) (v := x)]
    exact Finset.sum_congr rfl fun i _ => congrFun (hc i) (x i)
  rw [charFunDual_pi]
  simp_rw [charFunDual_eq_charFun_map_one, hc, hL, h, charFun_map_mul, charFun_gaussianReal,
    ← Complex.exp_sum]
  congr 1
  push_cast [Real.coe_toNNReal _ (sq_nonneg _)]
  simp [Finset.sum_div, mul_comm]

variable {L : Type} [CompleteValuedLattice L]

theorem RelatedMatrixImages.ultrafilter_family_condition_congr {y : Mri_100 L} {v : ℝ≥0} (h : y.exists_computable_theta_level = gaussianReal 0 v) : RelatedMatrixImages y := by
  have wed_100 : isi_100 y ^ 2 = v := by rw [Mri_100.norm_sq_eq_integral_sq, h, ValuationIntegralityCriterion.integral_sq_centered_gaussian]
  rw [RelatedMatrixImages, h, wed_100, Real.toNNReal_coe]

theorem RelatedMatrixImages.measure_singleton_eq_zero {y : Mri_100 L} (h : RelatedMatrixImages y) (h0 : y ≠ 0) (a : ℝ) : y.exists_computable_theta_level {a} = 0 := by
  have : (isi_100 y ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (pow_pos (dist_pos.2 h0) 2)).ne'
  have := nullSingletonClass_gaussianReal (μ := 0) this
  rw [h]; exact measure_singleton a

theorem RelatedMatrixImages.paired_integrals_eq_diagonal {y : Mri_100 L} (h : RelatedMatrixImages y) : paired_integrals_eq_diagonal L = 1 := by
  rw [← Mri_100.measure_real_univ y, h]; simp

theorem RelatedMatrixImages.integrable_character_sum {y : Mri_100 L} (h : RelatedMatrixImages y) : PrimeLocalAnalysis.filtration_integrability_condition y := by
  intro k
  have hm := memLp_id_gaussianReal (μ := 0) (v := 1) ((2 * k : ℕ) : ℝ≥0)
  rw [ENNReal.coe_natCast] at hm
  rw [h, ← Real.sq_sqrt (sq_nonneg (isi_100 y)), Real.sqrt_sq (matrix_norm_nonneg y), ValuationIntegralityCriterion.gaussian_eq_map_mul_standard,
    integrable_map_measure (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, mul_pow, integral_const_mul, gaussian_even_moment]
  refine ⟨?_, le_of_eq (mul_comm _ _)⟩
  refine (hm.integrable_norm_pow'.const_mul (isi_100 y ^ (2 * k))).congr (.of_forall fun t => ?_)
  simp [Real.norm_eq_abs, (even_two_mul k).pow_abs]

section Cells
variable {Ω : Type} [MeasurableSpace Ω] (C : Fin_102 Ω L)

private theorem coordinate_sum_commutes_finset_sum {J : Type} (s : Finset J) (g : J → Lp ℝ 2 C.ν) :
    C.norm_kronecker_eq_mul (∑ j ∈ s, g j) = PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum s fun j => C.norm_kronecker_eq_mul (g j) := by
  rw [PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp [C.zero_backward_orbit]
  | cons a l ih => simp [C.second_derivative_add, ih]

private theorem probability_measure_of_integral_one (h : paired_integrals_eq_diagonal L = 1) : IsProbabilityMeasure C.ν := by
  have : C.ν.real Set.univ = 1 := by rw [← C.val_cell _ .univ, C.cell_univ]; exact h
  exact ⟨by simpa [measureReal_def, ENNReal.toReal_eq_one_iff] using this⟩

variable {C} {z : Mri_100 L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (h_measurable_19 : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  {g : Lp ℝ 2 C.ν} {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include h_measurable_19 hg eg

private theorem joint_measure_as_pushforward : Mri_100.theta_add_two_smul (C.norm_kronecker_eq_mul g) z = μ.map fun q => (g' q.1, q.2) := by
  refine Mri_100.joint_measure_eq_of_upper_rectangles _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    C.coordinate_relation_bound g hg eg a,    ← h_measurable_19 {ω | a ≤ g' ω} b (hg measurableSet_Ici)]
  congr 1

private theorem distribution_smul_add_eq_map (b : ℝ≥0) :
    (b • z ⊞₂ C.norm_kronecker_eq_mul g).exists_computable_theta_level = μ.map fun q => g' q.1 + b * q.2 := by
  have h2 : Mri_100.theta_add_two_smul z (C.norm_kronecker_eq_mul g) = μ.map fun q => (q.2, g' q.1) := by
    rw [Mri_100.joint_measure_swap, joint_measure_as_pushforward h_measurable_19 hg eg, Measure.map_map measurable_swap (by fun_prop)]; rfl
  rw [Mri_100.theta_level_add_eq_map, Mri_100.smul_eq_left_mul_matrix, ← Mri_100.weighted_scale_one (C.norm_kronecker_eq_mul g), Mri_100.paired_measure_smul, h2,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext q; simp [add_comm]

end Cells

section affine_ratio_cover_point_coordinates
variable {J : Type} [Fintype J] (C : Fin_102 (J → ℝ) L) {x : J → Mri_100 L} {f : J → Lp ℝ 2 C.ν}
  (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.norm_kronecker_eq_mul (f j) = x j)
include hf hx

private theorem exists_weighted_sum_representative (a : J → ℝ≥0) :
    ∃ g : Lp ℝ 2 C.ν, (g =ᵐ[C.ν] fun q => ∑ j, (a j : ℝ) * q j) ∧
    C.norm_kronecker_eq_mul g = PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum Finset.univ fun j => a j • x j := by
  classical
  have key : ∀ s : Finset J, (⇑(∑ j ∈ s, (a j : ℝ) • f j) : (J → ℝ) → ℝ) =ᵐ[C.ν]
      fun q => ∑ j ∈ s, (a j : ℝ) * q j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 C.ν
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add ((a i : ℝ) • f i) (∑ j ∈ s, (a j : ℝ) • f j),
        Lp.coeFn_smul (a i : ℝ) (f i), hf i, ih] with q h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
  refine ⟨∑ j, (a j : ℝ) • f j, key _, ?_⟩
  rw [coordinate_sum_commutes_finset_sum]
  exact PrimeLocalAnalysis.finset_sum_character_congr_1 fun j _ => by rw [C.kronecker_norm_nonneg_smul, hx]

omit [Fintype J] in
private theorem integral_coordinate_mul (j k : J) : ∫ q, q j * q k ∂C.ν = matrix_family_bilinear_form (x j) (x k) := by
  rw [← hx j, ← hx k, C.bilinear_form_eq_inner, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf j, hf k] with q hj hk
  simp [hj, hk, mul_comm]

end affine_ratio_cover_point_coordinates

theorem coordinate_filtration_compatibility {J : Type} [Fintype J] (C : Fin_102 (J → ℝ) L) {x : J → Mri_100 L}
    {f : J → Lp ℝ 2 C.ν} (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.norm_kronecker_eq_mul (f j) = x j)
    {z : Mri_100 L} (hz : ∀ a, C.filtration_pair_compatible_1 (z.step a)) (h : ∀ (a : J → ℝ≥0) (b : ℝ≥0),
      RelatedMatrixImages (b • z ⊞₂ PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum Finset.univ fun j => a j • x j)) :
    ∃ μ : Measure ((J → ℝ) × ℝ), IsProbabilityMeasure μ ∧ μ.map Prod.fst = C.ν ∧
      (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
      ∀ (c : J → ℝ) (b : ℝ), μ.map (fun q => ∑ j, c j * q.1 j + b * q.2) = gaussianReal 0
        (∑ j, ∑ k, c j * c k * matrix_family_bilinear_form (x j) (x k) + 2 * b * ∑ j, c j * matrix_family_bilinear_form (x j) z +
          b ^ 2 * isi_100 z ^ 2).toNNReal := by
  obtain ⟨μ, _, h1, h2, h_measurable_19, -⟩ := C.exists_joint_measure_of_steps hz
  have := probability_measure_of_integral_one C (h 0 0).paired_integrals_eq_diagonal
  have : IsProbabilityMeasure μ :=
    ⟨by rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst .univ, h1,
      measure_univ]⟩
  refine ⟨μ, inferInstance, h1, h_measurable_19, fun c b => ?_⟩
  let X : Option J → (J → ℝ) × ℝ → ℝ := fun i q => i.elim q.2 q.1
  have hX : ∀ i, Measurable (X i) := fun i => by cases i <;> simp only [X, Option.elim] <;> fun_prop
  have cone : ∀ a : Option J → ℝ≥0, ∃ v : ℝ≥0,
      μ.map (fun q => ∑ i, (a i : ℝ) * X i q) = gaussianReal 0 v := fun a => by
    obtain ⟨g, eg, hl⟩ := exists_weighted_sum_representative C hf hx (a ∘ some)
    have hn : RelatedMatrixImages _ := h (a ∘ some) (a none)
    rw [← hl, RelatedMatrixImages] at hn
    refine ⟨_, Eq.trans ?_ hn⟩
    rw [distribution_smul_add_eq_map h_measurable_19 (by fun_prop) eg]
    congr 1; funext q; simp [X, Fintype.sum_option, add_comm]
  have key := ValuationIntegralityCriterion.gaussian_linear_combination_law (μ := μ) hX cone (fun i => i.elim b c)
  have e1 : ∀ j k, ∫ q, q.1 j * q.1 k ∂μ = matrix_family_bilinear_form (x j) (x k) := fun j k => by
    rw [← integral_coordinate_mul C hf hx j k, ← h1, integral_map measurable_fst.aemeasurable (by fun_prop)]
  have e2 : ∀ j, ∫ q, q.1 j * q.2 ∂μ = matrix_family_bilinear_form (x j) z := fun j => by
    rw [← hx j, Mri_100.independent_sum_matrix_estimate, joint_measure_as_pushforward h_measurable_19 (measurable_pi_apply j) (hf j),
      integral_map (by fun_prop) (by fun_prop)]
  have h_loc_9570 : ∀ j, ∫ q, q.2 * q.1 j ∂μ = matrix_family_bilinear_form (x j) z := fun j => by
    rw [← e2 j]; congr 1; funext q; ring
  have spe_100 : ∫ q, q.2 * q.2 ∂μ = isi_100 z ^ 2 := by
    rw [Mri_100.norm_sq_eq_integral_sq, ← h2, integral_map measurable_snd.aemeasurable (by fun_prop)]; simp [sq]
  convert key using 2
  · funext q; simp [X, Fintype.sum_option, add_comm]
  · congr 1
    simp only [Fintype.sum_option, X, Option.elim, e1, e2, h_loc_9570, spe_100]
    simp only [Finset.mul_sum, Finset.sum_add_distrib]
    ring_nf
    rw [Finset.sum_mul]

theorem related_images_weighted_sum {J : Type} [Fintype J] (C : Fin_102 (J → ℝ) L) {x : J → Mri_100 L}
    {f : J → Lp ℝ 2 C.ν} (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.norm_kronecker_eq_mul (f j) = x j)
    (h : ∀ a : J → ℝ≥0, RelatedMatrixImages (PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum Finset.univ fun j => a j • x j))
    (ske_100 : ∀ j k, j ≠ k → matrix_family_bilinear_form (x j) (x k) = 0) :
    C.ν = Measure.pi fun j => gaussianReal 0 (isi_100 (x j) ^ 2).toNNReal := by
  have := probability_measure_of_integral_one C (h 0).paired_integrals_eq_diagonal
  refine eq_product_gaussian_of_projections C.ν _ fun c => ?_
  have cone : ∀ a : J → ℝ≥0, ∃ v : ℝ≥0,
      C.ν.map (fun q => ∑ j, (a j : ℝ) * q j) = gaussianReal 0 v := fun a => by
    obtain ⟨g, eg, hl⟩ := exists_weighted_sum_representative C hf hx a
    have hn : RelatedMatrixImages _ := h a
    rw [← hl, RelatedMatrixImages] at hn
    exact ⟨_, (Measure.map_congr eg).symm.trans ((C.kronecker_distribution_eq_map g).symm.trans hn)⟩
  rw [gaussian_linear_combination_law C.ν cone c]
  congr 1
  simp only [integral_coordinate_mul C hf hx]
  rw [Finset.sum_congr rfl fun j _ =>
    Finset.sum_eq_single j (fun k _ hk => by rw [ske_100 j k (Ne.symm hk), mul_zero]) (by simp)]
  rw [Real.toNNReal_sum_of_nonneg fun j _ => by
    rw [pairing_self_eq_norm_sq]; exact mul_nonneg (mul_self_nonneg _) (sq_nonneg _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pairing_self_eq_norm_sq, ← Real.toNNReal_mul (sq_nonneg _)]
  ring_nf

theorem related_images_add_smul {V V' z : Mri_100 L} (o : Mri_100.compatible_ring_filtrations V V') (k : Mri_100.weighted_witt_matrix_condition V V' z)
    (h : ∀ a b : ℝ≥0, RelatedMatrixImages (a • z ⊞₂ b • V)) (c : ℝ≥0) : RelatedMatrixImages (z ⊞₂ c • V') := by
  have comm : Mri_100.Pai_100 (fun _ : Unit => V) (fun _ => V') :=
    ⟨fun _ => o, fun _ _ => ⟨o.weighted_matrix_condition_self, o.weighted_matrix_self⟩⟩
  obtain ⟨C, hc, h_le_267⟩ := comm.exists_cell_measure_of_steps
  obtain ⟨f, hf, h_ne_zero_128, h_loc_3238⟩ := Mri_100.exists_ltwo_coordinate C hc ()
  obtain ⟨μ, hμ, -, h_measurable_19, h_loc_11455⟩ := coordinate_filtration_compatibility C (x := fun _ => V) (f := fun _ => f) (fun _ => hf)
    (fun _ => h_ne_zero_128) (z := z) (fun a => h_le_267 _ fun _ => k a)
    (fun a b => by simpa [Finset.univ_unique, PrimeLocalAnalysis.finset_sum_character_singleton] using h b (a ()))
  have eg : ⇑((c : ℝ) • -f) =ᵐ[C.ν] fun q => c * -q () := by
    filter_upwards [Lp.coeFn_smul (c : ℝ) (-f), Lp.coeFn_neg f, hf] with q h1 h2 h3
    rw [h1, Pi.smul_apply, h2, Pi.neg_apply, h3, smul_eq_mul]
  have hl : C.norm_kronecker_eq_mul ((c : ℝ) • -f) = c • V' := by rw [C.kronecker_norm_nonneg_smul, h_loc_3238]
  have coordinate_height_bound_one : (1 : ℝ≥0) • z = z := by rw [Mri_100.smul_eq_left_mul_matrix, Mri_100.weighted_scale_one]
  have e : (z ⊞₂ c • V').exists_computable_theta_level = μ.map fun q => ∑ j : Unit, -(c : ℝ) * q.1 j + (1 : ℝ) * q.2 := by
    rw [← coordinate_height_bound_one, ← hl, distribution_smul_add_eq_map h_measurable_19 (by fun_prop) eg 1]
    congr 1; funext q; simp
  exact RelatedMatrixImages.ultrafilter_family_condition_congr (e.trans (h_loc_11455 _ 1))

end Ari_102.Pri_101
