module

public import P.ProjectiveDifferentialForm_M39175
public import P.ExistsBasisOfAlgebraicAdjoin_M33533
public import P.NumberFieldAnalyticEstimate_M39027
public import P.SmoothHomogeneousPresentation_M58529
public import P.AnalyticNumberFieldProperty_M50897
public import P.AnalyticFinitenessPrinciple_M79849
public import P.MatrixFunctionBoundHolds_M63911
public import P.ContinuousMatrixSpec_M50149

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory Filter Topology IntermediateFieldDifferential

private def augmented_derivative_matrix {g : ℕ} (h : Fin (g + 1) → (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  Matrix.of fun s t => Fin.cases (h s z) (fun j => fderiv ℂ (h s) z (Pi.single j 1)) t

private theorem det_augmented_derivative_div {g : ℕ} (h : Fin (g + 1) → (Fin g → ℂ) → ℂ)
    (q : (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) (hh : ∀ s, DifferentiableAt ℂ (h s) z)
    (hq : DifferentiableAt ℂ q z) (tan_101 : q z ≠ 0) :
    (augmented_derivative_matrix (fun s w => h s w / q w) z).det =
      (augmented_derivative_matrix h z).det / q z ^ (g + 1) := by
  classical
  set U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ := Matrix.of fun a t =>
    if a = t then 1 else if a = 0 then
      Fin.cases (0 : ℂ) (fun j => -fderiv ℂ q z (Pi.single j 1) / q z) t else 0 with hU
  have h_loc_7886 : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [hU]
    · intro a t global_bound_of_local_estimates
      have eva_108 : a ≠ t := fun h => lt_irrefl _ (h ▸ global_bound_of_local_estimates)
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact Fin.not_lt_zero _ global_bound_of_local_estimates
      simp [hU, eva_108, ha0]
  have hderiv : ∀ s (v : Fin g → ℂ), fderiv ℂ (fun w => h s w / q w) z v =
      fderiv ℂ (h s) z v / q z - h s z * fderiv ℂ q z v / q z ^ 2 := by
    intro s v
    have hinv := (hasFDerivAt_inv tan_101).comp z hq.hasFDerivAt
    have hm := (hh s).hasFDerivAt.mul hinv
    have h_loc_24996 : (fun w => h s w / q w) = fun w => h s w * ((fun x => x⁻¹) ∘ q) w := by
      funext w; simp [div_eq_mul_inv]
    rw [h_loc_24996, show (fun w => h s w * ((fun x => x⁻¹) ∘ q) w) = h s * ((fun x => x⁻¹) ∘ q) from rfl,
      hm.fderiv]
    simp [ContinuousLinearMap.comp_apply]
    field_simp
    ring
  have h_loc_21243 : augmented_derivative_matrix (fun s w => h s w / q w) z =
      (q z)⁻¹ • (augmented_derivative_matrix h z * U) := by
    ext s t
    refine Fin.cases ?_ (fun j => ?_) t
    · simp [augmented_derivative_matrix, Matrix.mul_apply, hU, div_eq_mul_inv, mul_comm]
    · simp only [augmented_derivative_matrix, Matrix.of_apply, Fin.cases_succ, Matrix.smul_apply,
        Matrix.mul_apply, hderiv, smul_eq_mul]
      rw [Fin.sum_univ_succ]
      simp [hU, Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm, Fin.succ_inj]
      field_simp
      ring
  rw [h_loc_21243, Matrix.det_smul, Matrix.det_mul, h_loc_7886, Fintype.card_fin, mul_one, inv_pow,
    eq_div_iff (pow_ne_zero _ tan_101), mul_comm, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ tan_101),
    one_mul]

private theorem theta_augmented_determinant {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (e : Fin (g + 1) → Der_100 g M) :
    period_frame_value M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) =
      (augmented_derivative_matrix (fun s w => the_102 M τ w (e s)) z).det := by
  rw [← Matrix.det_reindex_self (_root_.finSuccEquiv g) (augmented_derivative_matrix _ z), period_frame_value]
  congr 1
  ext s t
  cases s <;> cases t <;> simp [augmented_derivative_matrix, Matrix.reindex_apply]

private theorem derivative_minor_det {g : ℕ} (h : Fin (g + 1) → (Fin g → ℂ) → ℂ)
    (z : Fin g → ℂ) :
    (augmented_derivative_matrix h z).det = ∑ k : Fin (g + 1), (-1) ^ (k : ℕ) * h k z *
      (Matrix.of fun j l : Fin g => fderiv ℂ (h (k.succAbove j)) z (Pi.single l 1)).det := by
  rw [augmented_derivative_matrix, Matrix.det_succ_column_zero]
  rfl

private theorem smooth_multiplier_parameter_ne_zero {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K]
    [Algebra L K] (m : AffineFunctionFieldModel L K g) : m.base_change_volume_form L K ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have : Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) K :=
    m.isTranscendenceBasis.isAlgebraic_field
  have : CharZero (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) :=
    charZero_of_injective_algebraMap (algebraMap L _).injective
  have hsep : Algebra.IsSeparable
      (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨hli, commuting_matrix_polynomial_relation⟩ := intermediate_field_polynomial_condition_holds_4 intermediate_field_linear_independence
    polynomial_subfield_condition_holds_1 L K g (fun j => (m.coord j : K)) ⟨m.isTranscendenceBasis, hsep⟩
  have hb := prime_abs_value_condition.exterior_product_basis_ne_zero (Module.Basis.mk hli commuting_matrix_polynomial_relation.ge)
  rw [Module.Basis.coe_mk] at hb
  have hc : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  simp only [AffineFunctionFieldModel.base_change_volume_form, Algebra.algebraMap_self, RingHom.id_apply]
  exact smul_ne_zero hc hb

theorem twisted_eval_ae_eq_theta_derivative_ratio : arithmetic_polynomial_bound_9 := by
  intro g M hM τ hτ L _ _ i y κ hθ hκ F _ _ ρ hρ m₀ h_loc_23040 b e V hyb hW
  have h_loc_2886 := analytic_number_field_property matrix_function_bound_holds analytic_finiteness_principle
  have hS : SmoothHomogeneousPresentation i τ ρ := ⟨hρ, fun c =>
    differentiableOn_univ.1 (matrix_function_bound_holds g M τ hτ c).differentiableOn,
    fun Q hQ => h_loc_2886 g M τ hτ L i Q hQ⟩
  have hdiff : ∀ c, Differentiable ℂ fun z => the_102 M τ z c := hS.differentiable
  set c₀ := standard_derivation_conditions (g := g) hM with hc₀
  set r : Fin (g + 1) → evaluation_field hM ρ := fun j => evaluation_coordinate hM ρ (e j) with hr
  set root_weight_of_positive_form : Fin (g + 1) → evaluation_field hM ρ :=
    fun k => algebraMap L (evaluation_field hM ρ) ((-1 : L) ^ (k : ℕ)) with h_loc_2871
  have h_loc_3995 := fun k : Fin (g + 1) => number_field_analytic_estimate matrix_function_bound_holds h_loc_2886 g M hM τ hτ
    L i F ρ hρ m₀ (fun j => r (k.succAbove j))
  choose J blo_104 h_arg_9452 using h_loc_3995
  have hω : (∑ k, root_weight_of_positive_form k * r k * J k) = V * algebraMap L (evaluation_field hM ρ) (y b ^ 2) := by
    apply smul_left_injective (evaluation_field hM ρ) (smooth_multiplier_parameter_ne_zero m₀)
    show (∑ k, root_weight_of_positive_form k * r k * J k) • m₀.base_change_volume_form L _ =
      (V * algebraMap L (evaluation_field hM ρ) (y b ^ 2)) • m₀.base_change_volume_form L _
    rw [mul_smul, ← hW, projective_differential_form, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [blo_104 k, smul_smul]
    simp [h_loc_2871, hr]
  have h_ne_zero_1249 : ρ (X c₀) ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ := continuous_matrix_spec g M τ hτ c₀
    have h1 := complex_eval_zero_of_relation hρ h0 z
    simp [complex_polynomial_evaluation, twisted_theta_evaluation] at h1
    exact hz h1
  have h_loc_12721 : ∀ c, ∀ᶠ z in complex_vector_filter g, ∀ᶠ w in 𝓝 z,
      the_102 M τ w c₀ ≠ 0 ∧
        evaluation_field_function i τ (evaluation_coordinate hM ρ c) w = the_102 M τ w c / the_102 M τ w c₀ := by
    intro c
    have h1 := evaluation_div hS h_ne_zero_1249 (P := X c) (k := ((evaluation_coordinate hM ρ c : _) : F)) rfl
    filter_upwards [eventually_nhds_of_eventually_vector_filter h1] with z hz
    filter_upwards [hz] with w hw
    simpa [complex_polynomial_evaluation, twisted_theta_evaluation] using hw
  have h_loc_19173 : ∀ k, ∀ᶠ z in complex_vector_filter g, evaluation_field_function i τ (root_weight_of_positive_form k) z = (-1) ^ (k : ℕ) := by
    intro k
    filter_upwards [evaluation_extends_embedding (hM := hM) hS ((-1 : L) ^ (k : ℕ))] with z hz
    rw [h_loc_2871]
    simpa using hz
  have hopen : ∀ᶠ z in complex_vector_filter g,
      (∀ k, ∀ᶠ w in 𝓝 z, the_102 M τ w c₀ ≠ 0 ∧
        evaluation_field_function i τ (r k) w = the_102 M τ w (e k) / the_102 M τ w c₀) ∧
      (∀ k, evaluation_field_function i τ (root_weight_of_positive_form k) z = (-1) ^ (k : ℕ)) ∧
      (∀ k, evaluation_field_function i τ (root_weight_of_positive_form k * r k * J k) z =
        evaluation_field_function i τ (root_weight_of_positive_form k * r k) z * evaluation_field_function i τ (J k) z) ∧
      (∀ k, evaluation_field_function i τ (root_weight_of_positive_form k * r k) z = evaluation_field_function i τ (root_weight_of_positive_form k) z * evaluation_field_function i τ (r k) z) ∧
      evaluation_field_function i τ (∑ k, root_weight_of_positive_form k * r k * J k) z = ∑ k, evaluation_field_function i τ (root_weight_of_positive_form k * r k * J k) z ∧
      evaluation_field_function i τ (V * algebraMap L (evaluation_field hM ρ) (y b ^ 2)) z =
        evaluation_field_function i τ V z * evaluation_field_function i τ (algebraMap L (evaluation_field hM ρ) (y b ^ 2)) z ∧
      evaluation_field_function i τ (algebraMap L (evaluation_field hM ρ) (y b ^ 2)) z = i (y b ^ 2) := by
    refine (eventually_all.2 fun k => h_loc_12721 (e k)).and ((eventually_all.2 h_loc_19173).and
      ((eventually_all.2 fun k => evaluation_field_mul hS (root_weight_of_positive_form k * r k) (J k)).and
      ((eventually_all.2 fun k => evaluation_field_mul hS (root_weight_of_positive_form k) (r k)).and
      ((evaluation_field_function_sum hS Finset.univ fun k => root_weight_of_positive_form k * r k * J k).and
      ((evaluation_field_mul hS V _).and (evaluation_extends_embedding hS _))))))
  filter_upwards [ae_of_eventually hopen, h_loc_23040, ae_all_iff.2 h_arg_9452] with z hz h_lt_573 h_loc_7022
  obtain ⟨h_ne_zero_640, log_height_le_of_size_bound, hm1, par_101, hsum, h_mem_291, hya⟩ := hz
  have h_loc_23999 := fun k => (h_ne_zero_640 k).self_of_nhds
  have tan_101 : the_102 M τ z c₀ ≠ 0 := (h_loc_23999 0).1
  have has_deriv_at_radial_eval : ∀ k (v : Fin g → ℂ), fderiv ℂ (evaluation_field_function i τ (r k)) z v =
      fderiv ℂ (fun w => the_102 M τ w (e k) / the_102 M τ w c₀) z v := by
    intro k v
    rw [Filter.EventuallyEq.fderiv_eq ((h_ne_zero_640 k).mono fun w hw => hw.2)]
  have hlo_102 : evaluation_field_function i τ V z * i (y b) ^ 2 * (κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) =
      period_frame_value M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) /
        the_102 M τ z c₀ ^ (g + 1) := by
    rw [theta_augmented_determinant, ← det_augmented_derivative_div _ _ z (fun s => hdiff _ z) (hdiff _ z) tan_101,
      derivative_minor_det, ← h_lt_573, ← map_pow, ← hya, ← h_mem_291, ← hω, hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hm1, par_101, log_height_le_of_size_bound, (h_loc_23999 k).2, mul_assoc, h_loc_7022 k]
    congr 1
    congr 1
    ext j l
    simp only [Matrix.of_apply]
    exact has_deriv_at_radial_eval _ _
  have hb : theta_value_at_level M τ b = κ * i (y b) := by
    simpa using congrFun hθ b
  have hi : i (y b) ≠ 0 := (map_ne_zero i).2 hyb
  have h_loc_10413 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  show evaluation_field_function i τ V z = _
  rw [theta_derivative_coordinate, hb, div_div, eq_div_iff (by
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_loc_10413) (pow_ne_zero _ (mul_ne_zero hκ hi)))
      (pow_ne_zero _ tan_101))]
  rw [eq_div_iff (pow_ne_zero _ tan_101)] at hlo_102
  linear_combination hlo_102

end w_arith.AbelianHeights_1
