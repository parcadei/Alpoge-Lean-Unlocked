import P.FieldRangeLeOfRatiosGenerate_M76016
import P.UniformBoundOfProjectiveGenerators_M47899
import P.ExistsContinuousPolynomialDividedDiffe_M48218
import P.FgAdjoinAndIsTranscendenceBasis_M18852

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace finite_scale_index.RationalBoxApproximation
open Matrix Complex Set Filter Topology Sym_100.B Sym_100.MatrixDifferential
open finite_scale_index.analytic_on_complex_ball (local_parameter has_normalized_inverse_data)
open differential_continuity_condition.ClosedProjectiveEmbedding
open differential_continuity_condition.ControlledDifferentialFactorization (saturation_of_divisor_data)
open finite_scale_index.analytic_on_complex_ball (sum_100)
variable {D : IsHypersurfacePresentation} {x y : complex_coordinate_condition D.n ℝ} {f f' : complex_coordinate_condition D.n ℝ → ℂ} {Γ : Subgroup (matrix_transformation_group D.n)} {k : ℕ}

def function_subring_on {n : ℕ} (S : Set (complex_coordinate_condition n ℝ)) (K : Type) [NormedField K] : Subring (complex_coordinate_condition n ℝ → K) where
  carrier := {f | ∃ (C : ℝ) (k : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k}
  one_mem' := ⟨1, 0, fun _ _ => by simp⟩
  zero_mem' := ⟨0, 0, fun _ _ => by simp⟩
  neg_mem' := fun ⟨C, k, h⟩ => ⟨C, k, fun y u => (norm_neg _).trans_le (h y u)⟩
  mul_mem' := fun ⟨C, k, h⟩ ⟨C', k', h'⟩ => ⟨C * C', k + k', fun y u => by
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h y u) (h' y u) (norm_nonneg _) ((norm_nonneg _).trans (h y u))⟩
  add_mem' := fun ⟨C, k, h⟩ ⟨C', k', h'⟩ => ⟨|C| + |C'|, k + k', fun y u => by
    have q : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((h y u).trans (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ q (k.le_add_right k')) (by positivity) (abs_nonneg _)))
      ((h' y u).trans (mul_le_mul (le_abs_self C') (pow_le_pow_right₀ q (k'.le_add_left k)) (by positivity)
        (abs_nonneg _))))⟩
section
variable {n : ℕ} {S : Set (complex_coordinate_condition n ℝ)} {K a b a' : Type} [NormedField K]
theorem const_mem_function_subring (z : K) : (fun _ => z) ∈ function_subring_on S K := ⟨‖z‖, 0, fun _ _ => by simp⟩
theorem pointwise_sum_mem {A ι : Type} {R : Subring (A → K)} {s : Finset ι} {g : ι → A → K} (h : ∀ i ∈ s, g i ∈ R) :
    (fun y => ∑ i ∈ s, g i y) ∈ R := Finset.sum_fn s g ▸ R.sum_mem h
theorem mul_prod_mem_lie_word_functional {A ι : Type} {R : Subring (A → K)} {s : Finset ι} {g : ι → A → K} (h : ∀ i ∈ s, g i ∈ R) :
    (fun y => ∏ i ∈ s, g i y) ∈ R := Finset.prod_fn s g ▸ R.prod_mem h
def ReducedPeriodMatrixBounds (S : Set (complex_coordinate_condition n ℝ)) (A : complex_coordinate_condition n ℝ → Matrix a b K) : Prop := ∀ i j, (fun y => A y i j) ∈ function_subring_on S K
theorem ReducedPeriodMatrixBounds.c (A : Matrix a b K) : ReducedPeriodMatrixBounds S fun _ => A := fun _ _ => const_mem_function_subring _
theorem ReducedPeriodMatrixBounds.mul [Fintype b] {A : complex_coordinate_condition n ℝ → Matrix a b K} {B : complex_coordinate_condition n ℝ → Matrix b a' K} (h : ReducedPeriodMatrixBounds S A) (h' : ReducedPeriodMatrixBounds S B) :
    ReducedPeriodMatrixBounds S fun y => A y * B y := fun i j => pointwise_sum_mem fun l _ => mul_mem (h i l) (h' l j)
theorem ReducedPeriodMatrixBounds.polynomial_expression_bound_map_of_monomials {A B : complex_coordinate_condition n ℝ → Matrix a b K} (h : ReducedPeriodMatrixBounds S A) (z : K) (h' : ReducedPeriodMatrixBounds S B) : ReducedPeriodMatrixBounds S fun y => A y + z • B y :=
  fun i j => add_mem (h i j) (mul_mem (const_mem_function_subring z) (h' i j))
theorem ReducedPeriodMatrixBounds.ad (L : IntegralLieBracket n) {v : complex_coordinate_condition n ℝ → complex_coordinate_condition n K} (h : ∀ y i, ‖v y i‖ ≤ ‖y i‖) : ReducedPeriodMatrixBounds S fun y => ad L K (v y) := fun i j => by
  simp only [finite_scale_index.ad, Matrix.sum_apply]
  exact pointwise_sum_mem fun l _ => mul_mem ⟨1, 1, fun y _ => (h y l).trans ((norm_le_pi_norm y l).trans (by simp))⟩ (const_mem_function_subring _)
end
theorem differentiable_germ_inv (h : D.DifferentiablePointGerm f) (h0 : ∀ y ∈ D.X, f y ≠ 0) : D.DifferentiablePointGerm f⁻¹ :=
  let ⟨φ, a, b⟩ := h
  ⟨φ⁻¹, a.inv (forall_mem_image.2 fun y u => b y u ▸ h0 y u), fun y u => congrArg Inv.inv (b y u)⟩
def integral_of_derivation_valuation_bounds (D : IsHypersurfacePresentation) : Subring (complex_coordinate_condition D.n ℝ → ℂ) where
  carrier := {f | D.DifferentiablePointGerm f}
  one_mem' := ⟨1, differentiableOn_const _, fun _ _ => rfl⟩
  zero_mem' := ⟨0, differentiableOn_const _, fun _ _ => rfl⟩
  neg_mem' := fun ⟨φ, a, b⟩ => ⟨-φ, a.neg, fun y u => congrArg Neg.neg (b y u)⟩
  mul_mem' := fun ⟨φ, a, b⟩ ⟨ψ, a', b'⟩ => ⟨φ * ψ, a.mul a', fun y u => congrArg₂ (· * ·) (b y u) (b' y u)⟩
  add_mem' := fun ⟨φ, a, b⟩ ⟨ψ, a', b'⟩ => ⟨φ + ψ, a.add a', fun y u => congrArg₂ (· + ·) (b y u) (b' y u)⟩
def dyadic_quadratic_valuation_bound (D : IsHypersurfacePresentation) : Subring (complex_coordinate_condition D.n ℝ → ℂ) := integral_of_derivation_valuation_bounds D ⊓ function_subring_on D.X ℂ
theorem constant_mem_dyadic_bound (z : ℂ) : (fun _ => z) ∈ dyadic_quadratic_valuation_bound D := ⟨⟨fun _ => z, differentiableOn_const _, fun _ _ => rfl⟩, const_mem_function_subring z⟩
theorem mv_polynomial_eval_mem {κ : Type} {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} (h : ∀ i, (fun y => θ y i) ∈ dyadic_quadratic_valuation_bound D) (P : MvPolynomial κ ℂ) :
    (fun y => MvPolynomial.eval (θ y) P) ∈ dyadic_quadratic_valuation_bound D := by
  simp only [MvPolynomial.eval_eq]
  exact pointwise_sum_mem fun _ _ => mul_mem (constant_mem_dyadic_bound _) (mul_prod_mem_lie_word_functional fun i _ => pow_mem (h i) _)
theorem matrix_mul_action_eq_comp_apply {n : ℕ} (γ δ : matrix_transformation_group n) (y) : arithmeticAction_1 (γ * δ) y = arithmeticAction_1 γ (arithmeticAction_1 δ y) :=
  (congrArg (· *ᵥ y) (lift_mul_eq_lift_add γ δ)).trans (mulVec_mulVec _ _ _).symm
theorem one_matrix_action {n : ℕ} (y) : arithmeticAction_1 (1 : matrix_transformation_group n) y = y := (congrArg (· *ᵥ y) matrix_lift_one).trans (one_mulVec y)
theorem inverse_action_action {n : ℕ} (γ : matrix_transformation_group n) (y) : arithmeticAction_1 γ⁻¹ (arithmeticAction_1 γ y) = y := by rw [← matrix_mul_action_eq_comp_apply, inv_mul_cancel, one_matrix_action]
theorem algebraic_adjoin_of_dimension_gap (lv : F.CanonicalHeights_1) {M : ℕ} {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul M) : real_matrix_condition D.L D.y₀ γ := (((lv D M).1 γ).1 h).1
theorem matrix_action_mem_of_maps_le (lv : F.CanonicalHeights_1) {M : ℕ} {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul M) (u : y ∈ D.X) : arithmeticAction_1 γ y ∈ D.X :=
  (algebraic_adjoin_of_dimension_gap lv h).2.le ⟨y, u, rfl⟩
theorem mem_unit_bound_of_transformation (lv : F.CanonicalHeights_1) {γ : matrix_transformation_group D.n} (h : real_matrix_condition D.L D.y₀ γ) : γ ∈ D.norm_kronecker_eq_mul 1 :=
  ((lv D 1).1 γ).2 ⟨h, fun _ _ => one_dvd _⟩
theorem saturation_eq_self_iff {n : ℕ} {Γ : Subgroup (matrix_transformation_group n)} {W : Set (complex_coordinate_condition n ℝ)} : mem_of_iterate_smul_relation Γ W = W ↔ ∀ γ ∈ Γ, ∀ x ∈ W, arithmeticAction_1 γ x ∈ W :=
  ⟨fun e γ u x v => e.le ⟨γ, u, x, v, rfl⟩, fun h => Subset.antisymm (fun _ ⟨γ, u, x, v, e⟩ => e ▸ h γ u x v)
    fun x v => ⟨1, one_mem _, x, v, (one_matrix_action x).symm⟩⟩
theorem dyadic_bound_arithmetic_pullback (ho : analytic_differential_condition_7) {γ : matrix_transformation_group D.n} (a : real_matrix_condition D.L D.y₀ γ) (h : f ∈ dyadic_quadratic_valuation_bound D) : (fun y => f (arithmeticAction_1 γ y)) ∈ dyadic_quadratic_valuation_bound D := by
  obtain ⟨C, k, b⟩ := h.2
  obtain ⟨B, constantZero_1, hB⟩ := (exists_congruent_lift_of_small_coordinates ℝ γ).mulVecLin.toContinuousLinearMap.bound
  refine ⟨((ho D).2.1 f h.1).2.2 γ a, |C| * (1 + B) ^ k, k, fun y u => (b _ (a.2.le ⟨y, u, rfl⟩)).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  have : ‖arithmeticAction_1 γ y‖ ≤ B * ‖y‖ := hB y
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg _)

theorem automorphy_factor_action (fr : weighted_irreducibility_automorphism_condition) {γ : matrix_transformation_group D.n} (a : real_matrix_condition D.L D.y₀ γ) (u : y ∈ D.X) :
    ‖D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y‖ ^ 2 * sum_100 D (arithmeticAction_1 γ y) = sum_100 D y ∧ ∀ g, D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D γ) y = D.automorphy_factor_pow_ne_zero_and_continuous g (arithmeticAction_1 γ y) * D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y := by
  obtain ⟨B, _, d, c, c0, -, ⟨E, e⟩, h⟩ := fr D
  obtain ⟨f, -, -, g1, derivation_coordinate_eq_sum, -⟩ := h y u
  obtain ⟨-, -, -, g2, deriv_eq_sub_base_value, k⟩ := h _ (a.2.le ⟨y, u, rfl⟩)
  obtain ⟨w, -, tez_100, twm_100⟩ := (k _ (exists_transformed_coordinate_family a f)).2
  replace tez_100 : exists_congruent_lift_of_small_coordinates ℂ γ * projection_inverse_identities D B y = projection_inverse_identities D B (arithmeticAction_1 γ y) * w := tez_100
  replace e : ∀ F : Matrix (Fin D.n) (Fin (mollify_support_and_fderiv D.L D.y₀)) ℂ, d F = (E * F).det := e
  clear h k
  rw [(derivation_coordinate_eq_sum (local_parameter D γ)).symm.trans twm_100]
  refine ⟨mul_left_cancel₀ c0.ne' (by rw [← g1, ← preserves_hermitian_gram a, tez_100, Sym_100.MatrixDifferential.sum_100, g2, mul_left_comm]), fun g => ?_⟩
  rw [← derivation_coordinate_eq_sum, ← deriv_eq_sub_base_value, e, e, ← det_mul]
  exact congrArg det (show E * (g * exists_congruent_lift_of_small_coordinates ℂ γ * projection_inverse_identities D B y) = E * (g * projection_inverse_identities D B (arithmeticAction_1 γ y)) * w by
    simp only [Matrix.mul_assoc, tez_100])
theorem exists_exponential_counting_parameters : finite_fiber_closure_of_canonical_heights := fun lv cone fr D => by
  obtain ⟨-, -, -, -, C, c, c1, -⟩ := cone D
  refine ⟨⟨C, c, fun y u => (c1 y u).2.2.2.1.trans_eq (mul_right_comm _ _ _)⟩, fun Γ le =>
    ⟨fun γ _ u => matrix_action_mem_of_maps_le lv (le γ.2) u, fun y _ => one_matrix_action y, fun γ δ y u => ⟨matrix_mul_action_eq_comp_apply _ _ y,
    (congrArg (D.automorphy_factor_pow_ne_zero_and_continuous · y) (lift_mul_eq_lift_add γ.1 δ.1)).trans ((automorphy_factor_action fr (algebraic_adjoin_of_dimension_gap lv (le δ.2)) u).2 _)⟩, fun γ y u => ?_,
    fun y u => ⟨Real.sqrt_pos.2 (c1 y u).1, le_add_of_nonneg_right (norm_nonneg y)⟩, ⟨1 + C, 2, two_pos, fun y u => ?_⟩, ?_⟩⟩
  · rw [← (automorphy_factor_action fr (algebraic_adjoin_of_dimension_gap lv (le γ.2)) u).1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  · rw [Real.sq_sqrt (c1 y u).1.le, mul_add, mul_one, mul_comm]
    exact add_le_add (c1 y u).2.1 (c1 y u).2.2.1
  clear c1
  have a : ReducedPeriodMatrixBounds D.X (ad D.L ℝ) := ReducedPeriodMatrixBounds.ad D.L fun _ _ => le_rfl
  have t := (ReducedPeriodMatrixBounds.c 1).polynomial_expression_bound_map_of_monomials 2 (a.mul a)
  obtain ⟨B, k, hB⟩ := pointwise_sum_mem (s := Finset.univ) fun i _ => add_mem ((ReducedPeriodMatrixBounds.c (-scaled_mul_mem_filtration D.L ℝ)).mul t i i)
    (t.mul (ReducedPeriodMatrixBounds.c (-(scaled_mul_mem_filtration D.L ℝ)⁻¹)) i i)
  have b : ∀ y ∈ D.X, ∀ i, D.exists_exponential_summability y i i ≤ |B| * (1 + ‖y‖) ^ k ∧ (D.exists_exponential_summability y)⁻¹ i i ≤ |B| * (1 + ‖y‖) ^ k := fun y u i => by
    have p : (D.exists_exponential_summability y).PosDef := (field_range_le_of_ratios_generate u).2
    have e : (D.exists_exponential_summability y)⁻¹ = (1 + (2 : ℝ) • (ad D.L ℝ y * ad D.L ℝ y)) * -(scaled_mul_mem_filtration D.L ℝ)⁻¹ := inv_eq_left_inv (by
      have := (field_range_le_of_ratios_generate u).1
      rw [IsHypersurfacePresentation.exists_exponential_summability, mul_assoc, neg_mul_neg, nonsing_inv_mul_cancel_left _ _ (killing_det_ne_zero D.mem).isUnit, two_smul, two_smul]
      linear_combination (norm := noncomm_ring) 4 * ad D.L ℝ y * this)
    have q := (le_abs_self _).trans ((hB y u).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)))
    simp only [Pi.add_apply, ← e, neg_mul] at q
    rw [← sq] at q
    have r := (Finset.single_le_sum (fun l _ => (add_pos p.diag_pos p.inv.diag_pos).le) (Finset.mem_univ i)).trans q
    exact ⟨by linarith [p.inv.diag_pos (i := i)], by linarith [p.diag_pos (i := i)]⟩
  have r : ∀ γ : Γ, 0 ≤ ∑ p : Fin D.n × Fin D.n, |(γ.1.1 p.1 p.2 : ℝ)| := fun γ => by positivity
  obtain ⟨m, hm⟩ := exists_summable_inverse_power (fun (γ : Γ) (p : Fin D.n × Fin D.n) => γ.1.1 p.1 p.2)
    (fun _ _ e => Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j)))) _ 1 1
    (fun γ => le_add_of_nonneg_right (r γ)) fun γ p => by
      linarith [Finset.single_le_sum (f := fun p : Fin D.n × Fin D.n => |(γ.1.1 p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ p)]
  refine ⟨k * m, _, hm.mul_left ((1 + Fintype.card (Fin D.n × Fin D.n) * (2 * |B|)) ^ m), fun γ y u => ?_⟩
  have weighted_projectors_mul_inverse := algebraic_adjoin_of_dimension_gap lv (le γ.2)
  have u' := matrix_action_mem_of_maps_le lv (le γ.2) u
  have e : (exists_congruent_lift_of_small_coordinates ℝ γ.1)ᵀ * (D.exists_exponential_summability (arithmeticAction_1 γ.1 y) * exists_congruent_lift_of_small_coordinates ℝ γ.1) = D.exists_exponential_summability y := by
    have := mul_ad_eq_ad_mul (R := ℝ) weighted_projectors_mul_inverse y
    conv_rhs => rw [IsHypersurfacePresentation.exists_exponential_summability, ← transpose_mul_form_mul_eq_1 weighted_projectors_mul_inverse]
    simp only [IsHypersurfacePresentation.exists_exponential_summability, sq, neg_mul, mul_neg, mul_assoc, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm]
    rw [← mul_assoc (exists_congruent_lift_of_small_coordinates ℝ γ.1), this, mul_assoc, this]
    rfl
  have p1 := one_le_pow₀ (n := k) (le_add_of_nonneg_right (norm_nonneg y))
  have p2 := one_le_pow₀ (n := k) (le_add_of_nonneg_right (norm_nonneg (arithmeticAction_1 γ.1 y)))
  have projection_eq_of_bracket_eq_zero := r γ
  have transpose_mul_form_eq_form_mul := Finset.sum_le_card_nsmul Finset.univ (fun p : Fin D.n × Fin D.n => |(γ.1.1 p.1 p.2 : ℝ)|)
    (2 * |B| * ((1 + ‖y‖) ^ k * (1 + ‖arithmeticAction_1 γ.1 y‖) ^ k)) fun p _ => by
      have c := coeff_le_valuation_sum (Q := D.exists_exponential_summability (arithmeticAction_1 γ.1 y)) (field_range_le_of_ratios_generate u').2 (exists_congruent_lift_of_small_coordinates ℝ γ.1 *ᵥ Pi.single p.2 1) p.1
      rw [mulVec_mulVec, ← vecMul_transpose (exists_congruent_lift_of_small_coordinates ℝ γ.1), ← dotProduct_mulVec, mulVec_mulVec, e, single_dotProduct,
        one_mul, mulVec_single_one, col_apply, vecMul_transpose, mulVec_single_one] at c
      refine c.trans ((add_le_add (b _ u' _).2 (b _ u _).1).trans ?_)
      nlinarith [mul_nonneg (abs_nonneg B) (mul_nonneg (sub_nonneg.2 p1) (zero_le_one.trans p2)),
        mul_nonneg (abs_nonneg B) (mul_nonneg (sub_nonneg.2 p2) (zero_le_one.trans p1))]
  rw [Finset.card_univ, nsmul_eq_mul] at transpose_mul_form_eq_form_mul
  rw [pow_mul, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  rw [inv_pow, mul_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [one_le_mul_of_one_le_of_one_le p1 p2]

theorem dyadic_bound_of_normalized_inverse (nu : finite_fiber_closure) (h : D.DifferentiablePointGerm f) (b : has_normalized_inverse_data D k f) : f ∈ dyadic_quadratic_valuation_bound D := by
  obtain ⟨C, n, hν⟩ := (nu D).1
  obtain ⟨B, b⟩ := b
  refine ⟨h, 1 + B * C ^ k, n * k, fun x v => ?_⟩
  have def_100 := one_le_pow₀ (n := n * k) (le_add_of_nonneg_right (norm_nonneg x))
  have par_102 : 0 < C := pos_of_mul_pos_left (pos_of_mul_pos_left (one_pos.trans_le (hν x v)) (by positivity)) (norm_nonneg _)
  have auxiliary_height_bound := (le_mul_of_one_le_right (sq_nonneg ‖f x‖) (one_le_pow₀ (n := k) (hν x v))).trans (le_of_eq_of_le
    (by rw [mul_pow, mul_pow, ← pow_mul]; ring) (mul_le_mul_of_nonneg_right (b x v)
      (show 0 ≤ C ^ k * (1 + ‖x‖) ^ (n * k) by positivity)))
  nlinarith [sq_nonneg (‖f x‖ - 1), norm_nonneg (f x)]
theorem derivative_bounds_iff_list : has_normalized_inverse_data D k f ↔ ∃ B : ℝ, ∀ y ∈ D.X, ‖f y‖ * √(sum_100 D y) ^ k ≤ B := by
  have e : ∀ y, ‖f y‖ ^ 2 * sum_100 D y ^ k = (‖f y‖ * √(sum_100 D y) ^ k) ^ 2 := fun y => by
    rw [mul_pow, pow_right_comm, Real.sq_sqrt (show 0 ≤ sum_100 D y from norm_nonneg _)]
  simp only [has_normalized_inverse_data, e]
  exact ⟨fun ⟨B, h⟩ => ⟨√B, fun y u => Real.le_sqrt_of_sq_le (h y u)⟩,
    fun ⟨B, h⟩ => ⟨B ^ 2, fun y u => pow_le_pow_left₀ (by positivity) (h y u) 2⟩⟩
theorem constant_mem_function_closure (z : ℂ) : (fun _ => z) ∈ finite_closure_of_mul_sub_mul D Γ := ⟨0, (constant_mem_dyadic_bound z).1, fun _ _ _ _ => by simp, ‖z‖ ^ 2, fun _ _ => by simp⟩
theorem mul_mem_product_model (h : f ∈ finite_closure_of_mul_sub_mul D Γ) (h' : f' ∈ finite_closure_of_mul_sub_mul D Γ) : f * f' ∈ finite_closure_of_mul_sub_mul D Γ := by
  obtain ⟨k, a, b, C, c⟩ := h
  obtain ⟨k', a', b', C', c'⟩ := h'
  refine ⟨k + k', (integral_of_derivation_valuation_bounds D).mul_mem a a', fun γ u y v => by rw [Pi.mul_apply, b γ u y v, b' γ u y v, Pi.mul_apply]; ring,
    C * C', fun y v => ?_⟩
  have : 0 ≤ sum_100 D y := norm_nonneg _
  rw [Pi.mul_apply, norm_mul, mul_pow, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (c y v) (c' y v) (by positivity) (le_trans (by positivity) (c y v))
theorem map_coefficients_of_algebra_compatibility (ch : differential_continuity_condition_36) (hx : x ∈ D.X) {T : Set (complex_coordinate_condition D.n ℝ)} (hT : T.Finite) :
    T ⊆ D.X → ∃ f ∈ dyadic_quadratic_valuation_bound D, f x ≠ 0 ∧ ∀ y ∈ T, y ≠ x → f y = 0 := fun s => by
  classical
  obtain ⟨-, b, -, -, ψ, -, c⟩ := ch D
  obtain ⟨B, hB⟩ := b.exists_norm_le
  have : ∀ y ∈ T, ∃ f ∈ dyadic_quadratic_valuation_bound D, f x ≠ 0 ∧ (y ≠ x → f y = 0) := fun y u => by
    by_cases e : y = x
    · exact ⟨1, one_mem _, one_ne_zero, fun n => absurd e n⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 fun z : D.co D.y₀ x = D.co D.y₀ y => e (by rw [← c y (s u), ← z, c x hx])
    exact ⟨_, (dyadic_quadratic_valuation_bound D).sub_mem (x := fun z => D.co D.y₀ z i) ⟨⟨_, (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩, B, 0,
      fun z v => by simpa using (norm_le_pi_norm _ i).trans (hB _ ⟨z, v, rfl⟩)⟩ (constant_mem_dyadic_bound (D.co D.y₀ y i)),
      sub_ne_zero.2 hi, fun _ => sub_self _⟩
  choose! g g1 g2 lift_compatibility_of_intertwining using this
  exact ⟨_, mul_prod_mem_lie_word_functional (s := hT.toFinset) fun y u => g1 y (hT.mem_toFinset.1 u),
    Finset.prod_ne_zero_iff.2 fun y u => g2 y (hT.mem_toFinset.1 u),
    fun y u n => Finset.prod_eq_zero (hT.mem_toFinset.2 u) (lift_compatibility_of_intertwining y u n)⟩
theorem lie_word_functional_of_index_bounds (lv : F.CanonicalHeights_1) (ho : analytic_differential_condition_7) (nu : finite_fiber_closure) (le : Γ ≤ D.norm_kronecker_eq_mul 1) (h : f ∈ dyadic_quadratic_valuation_bound D) : ∀ᶠ k in atTop, exists_etale_chart_auxiliary D Γ k f ∈ D.affine_pullback_mem ∧
    AdicLiftingConditions D Γ k (exists_etale_chart_auxiliary D Γ k f) ∧ has_normalized_inverse_data D k (exists_etale_chart_auxiliary D Γ k f) ∧
      ∀ y ∈ D.X, Summable fun γ : Γ => f (arithmeticAction_1 γ.1 y) / D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ.1) y ^ k := by
  have K := (nu D).2 Γ le
  obtain ⟨C, n, hν⟩ := (nu D).1
  filter_upwards [K.derivation_coordinate_valuation h.2, K.exists_exponential_summability h.2] with k mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have m : ∀ R : ℝ, ∃ u : Γ → ℝ, Summable u ∧ ∀ γ, ∀ y ∈ D.X, 1 + ‖y‖ ≤ R →
      ‖f (arithmeticAction_1 γ.1 y) / D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ.1) y ^ k‖ ≤ u γ := fun R => by
    obtain ⟨w, tez_100, twm_100⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection R
    refine ⟨_, tez_100.mul_right (√(C * R ^ n) ^ k), fun γ y t r => ?_⟩
    have integer_ring_criterion_of_saturation : 1 ≤ √(sum_100 D y) * √(C * R ^ n) := by
      rw [← Real.sqrt_mul (show 0 ≤ sum_100 D y from norm_nonneg _), Real.one_le_sqrt, ← mul_assoc, mul_comm (sum_100 D y)]
      exact (hν y t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) r n)
        (pos_of_mul_pos_left (one_pos.trans_le (hν y t)) (by positivity)).le)
    refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) integer_ring_criterion_of_saturation)).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (twm_100 γ y t r) (by positivity)
  exact ⟨dyadic_bound_of_normalized_inverse nu ((ho D).2.2 Γ _ (fun γ => (integral_of_derivation_valuation_bounds D).mul_mem (dyadic_bound_arithmetic_pullback ho (algebraic_adjoin_of_dimension_gap lv (le γ.2)) h).1
    (differentiable_germ_inv ((integral_of_derivation_valuation_bounds D).pow_mem ((ho D).1 (local_parameter D γ.1)) k) fun y t => pow_ne_zero _ (K.derivation_criterion_of_generators γ t))) m) (derivative_bounds_iff_list.2 mul_106),
    fun γ v y t => K.exists_computable_theta_level k ⟨γ, v⟩ t, derivative_bounds_iff_list.2 mul_106, fun y t => (m _).elim fun u a =>
      a.1.of_norm_bounded fun γ => a.2 γ y t le_rfl⟩
theorem analytic_differentiation_property_2 : analytic_derivative_condition_107 := fun lv ch ho nu D Γ le => ⟨fun _ h => lie_word_functional_of_index_bounds lv ho nu le h, fun p hp => by
  have K := (nu D).2 Γ le
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := map_coefficients_of_algebra_compatibility ch hp ((K.fin hp).image fun γ : Γ => arithmeticAction_1 γ.1 p) (forall_mem_image.2 fun γ _ => K.mem γ p hp)
  obtain ⟨e, c, e0, c0, l⟩ := K.uniform_bound_of_projective_generators hp
  exact ⟨Q, bracket_quadratic_form_le, e, e0, fun h u => ⟨(dyadic_quadratic_valuation_bound D).mul_mem u bracket_quadratic_form_le, fun h0 => (l _ ((dyadic_quadratic_valuation_bound D).mul_mem u bracket_quadratic_form_le).2 fun γ a b =>
    mul_eq_zero_of_right _ (eva_104 _ ⟨γ, a, rfl⟩ b)).eventually_ne (mul_ne_zero c0 (mul_ne_zero h0 definable_formula_exists_arrays))⟩⟩⟩
theorem closed_or_finite_span_obstruction : analytic_derivative_condition_26 := fun lv ch ho nu D Γ le => by
  have K := (nu D).2 Γ le
  have s : finite_closure_of_mul_sub_mul D Γ ⊆ D.affine_pullback_mem := fun f ⟨_, a, _, b⟩ => dyadic_bound_of_normalized_inverse nu a b
  refine ⟨s, fun W => ⟨fun ⟨T, t, e⟩ => ⟨⟨T, t.trans s, e⟩, saturation_eq_self_iff.2 fun γ u x v => e.ge ⟨K.mem ⟨γ, u⟩ x (e.le v).1,
    fun f b => (t b).elim fun k c => by rw [c.2.1 γ u x (e.le v).1, (e.le v).2 f b, mul_zero]⟩⟩, fun ⟨h, e⟩ =>
      saturation_of_divisor_data.2 ⟨(saturation_of_divisor_data.1 h).1, fun x u z => ?_⟩⟩, fun y hy T t1 t2 n => ?_⟩
  · obtain ⟨f, evr_100, blm_100, def_100⟩ := (saturation_of_divisor_data.1 h).2 x u z
    obtain ⟨Q, -, d, d0, q⟩ := (analytic_differentiation_property_2 lv ch ho nu D Γ le).2 x u
    obtain ⟨m, m1, dot_product_singleton_words⟩ := (((q f evr_100).2 blm_100).and ((tendsto_id.const_mul_atTop' d0).eventually
      (lie_word_functional_of_index_bounds lv ho nu le (q f evr_100).1))).exists
    exact ⟨_, ⟨_, dot_product_singleton_words.1.1, dot_product_singleton_words.2.1, dot_product_singleton_words.2.2.1⟩, m1, fun y t => (tsum_congr fun γ : Γ => div_eq_zero_iff.2
      (.inl (mul_eq_zero_of_left (def_100 _ (saturation_eq_self_iff.1 e γ.1 γ.2 y t)) _))).trans tsum_zero⟩
  have : ∀ t ∈ T, ∃ f ∈ finite_closure_of_mul_sub_mul D Γ, f y ≠ 0 ∧ f t = 0 := fun t u => by
    have ht := t1 u
    have F := ((K.fin hy).image fun γ : Γ => arithmeticAction_1 γ.1 y).union ((K.fin ht).image fun γ : Γ => arithmeticAction_1 γ.1 t)
    have F' := union_subset (forall_mem_image.2 fun γ (_ : γ ∈ {γ : Γ | √(sum_100 D y) ≤ √(sum_100 D (arithmeticAction_1 γ.1 y))}) => K.mem γ y hy)
      (forall_mem_image.2 fun γ (_ : γ ∈ {γ : Γ | √(sum_100 D t) ≤ √(sum_100 D (arithmeticAction_1 γ.1 t))}) => K.mem γ t ht)
    obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := map_coefficients_of_algebra_compatibility ch hy F F'
    obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := map_coefficients_of_algebra_compatibility ch ht F F'
    obtain ⟨d, c, d0, c0, l⟩ := K.uniform_bound_of_projective_generators hy
    obtain ⟨e, c', e0, h_loc_2249, l'⟩ := K.uniform_bound_of_projective_generators ht
    have n1 : ∀ γ : Γ, arithmeticAction_1 γ.1 t ≠ y := fun γ z => n ⟨γ.1, γ.2, t, u, z.symm⟩
    have i := tendsto_id.const_mul_atTop' d0
    have i' := tendsto_id.const_mul_atTop' e0
    have a := (((l' Q bracket_quadratic_form_le.2 fun γ a => eva_104 _ (.inr ⟨γ, a, rfl⟩)).comp i).mul
      ((l P p1.2 fun γ a => projection_eq_of_bracket_eq_zero _ (.inl ⟨γ, a, rfl⟩)).comp i')).sub
      (((l' P p1.2 fun γ a _ => projection_eq_of_bracket_eq_zero _ (.inr ⟨γ, a, rfl⟩) (n1 γ)).comp i).mul
      ((l Q bracket_quadratic_form_le.2 fun γ a _ => eva_104 _ (.inl ⟨γ, a, rfl⟩) fun z => n1 γ⁻¹ (z ▸ inverse_action_action γ.1 y)).comp i'))
    rw [projection_eq_of_bracket_eq_zero t (.inr ⟨1, (congrArg (fun z => √(sum_100 D z)) (one_matrix_action t)).ge, one_matrix_action t⟩) (one_matrix_action t ▸ n1 1 :), mul_zero,
      zero_mul, sub_zero] at a
    obtain ⟨m, m1, ⟨a1, a2, a3, -⟩, evr_100, blm_100, def_100, -⟩ := ((a.eventually_ne (mul_ne_zero (mul_ne_zero h_loc_2249 definable_formula_exists_arrays)
      (mul_ne_zero c0 p2))).and ((i.comp i').eventually ((lie_word_functional_of_index_bounds lv ho nu le p1).and (lie_word_functional_of_index_bounds lv ho nu le bracket_quadratic_form_le)))).exists
    simp only [Function.comp, id, mul_left_comm e] at m1 a1 a2 a3 evr_100 blm_100 def_100
    obtain ⟨A, a3⟩ := derivative_bounds_iff_list.1 a3
    obtain ⟨B, def_100⟩ := derivative_bounds_iff_list.1 def_100
    generalize d * (e * m) = k at *
    refine ⟨fun z => exists_etale_chart_auxiliary D Γ k Q t * exists_etale_chart_auxiliary D Γ k P z - exists_etale_chart_auxiliary D Γ k P t * exists_etale_chart_auxiliary D Γ k Q z, ⟨k, (integral_of_derivation_valuation_bounds D).sub_mem
      ((integral_of_derivation_valuation_bounds D).mul_mem (constant_mem_dyadic_bound _).1 a1.1) ((integral_of_derivation_valuation_bounds D).mul_mem (constant_mem_dyadic_bound _).1 evr_100.1), fun γ v z w => by
        simp only [a2 γ v z w, blm_100 γ v z w]; ring, derivative_bounds_iff_list.2 ⟨‖exists_etale_chart_auxiliary D Γ k Q t‖ * A + ‖exists_etale_chart_auxiliary D Γ k P t‖ * B, fun z w => ?_⟩⟩, m1,
      sub_eq_zero.2 (mul_comm _ _)⟩
    refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans ?_
    rw [norm_mul, norm_mul, add_mul, mul_assoc, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (a3 z w) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (def_100 z w) (norm_nonneg _))
  clear t1 n
  induction T, t2 using Set.Finite.induction_on with
  | empty => exact ⟨_, constant_mem_function_closure 1, one_ne_zero, nofun⟩
  | insert _ _ ih =>
    obtain ⟨⟨f, a, b, c⟩, h⟩ := forall_mem_insert.1 this
    obtain ⟨f', a', b', c'⟩ := ih h
    exact ⟨_, mul_mem_product_model a a', mul_ne_zero b b', forall_mem_insert.2 ⟨mul_eq_zero_of_left c _,
      fun t u => mul_eq_zero_of_right _ (c' t u)⟩⟩
theorem adic_lifting_conditions_pow (h : AdicLiftingConditions D Γ k f) (n : ℕ) : AdicLiftingConditions D Γ (n * k) (f ^ n) := fun γ u y v => by
  rw [Pi.pow_apply, h γ u y v, Pi.pow_apply]
  ring
theorem homogeneous_pullback_vanishing : valuation_of_canonical_heights_and_embedding := fun lv zero_free_polydisc_iff_ring_bifiltration D M κ _ θ 𝒯 _ _ b W => by
  obtain ⟨s, c, -⟩ := zero_free_polydisc_iff_ring_bifiltration D (D.norm_kronecker_eq_mul M) fun _ u => mem_unit_bound_of_transformation lv (algebraic_adjoin_of_dimension_gap lv u)
  obtain ⟨k, com_109, transform_polynomial_pair⟩ := b.full
  refine ⟨fun ⟨T, t, e⟩ => ⟨⟨T, fun f u => ?_, e⟩, saturation_eq_self_iff.2 fun γ u x v => e.ge ⟨matrix_action_mem_of_maps_le lv u (e.le v).1, fun f z => ?_⟩⟩,
    fun h => saturation_of_divisor_data.2 ⟨(saturation_of_divisor_data.1 h.1).1, fun x u z => ?_⟩⟩
  · obtain ⟨j, P, p, -, rfl⟩ := t u
    exact ((transform_polynomial_pair j _).2 ⟨P, p, fun _ _ => rfl⟩).1
  · obtain ⟨j, P, p, -, rfl⟩ := t z
    exact (((transform_polynomial_pair j _).2 ⟨P, p, fun _ _ => rfl⟩).2 γ u x (e.le v).1).trans (mul_eq_zero_of_right _ ((e.le v).2 _ z))
  · obtain ⟨f, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := (saturation_of_divisor_data.1 ((c W).2 h)).2 x u z
    obtain ⟨j, -, l, -⟩ := id f1
    obtain ⟨P, p, e⟩ := (transform_polynomial_pair j (f ^ k)).1 ⟨(dyadic_quadratic_valuation_bound D).pow_mem (s f1) k, adic_lifting_conditions_pow l k⟩
    exact ⟨_, ⟨j, P, p, fun _ => trivial, rfl⟩, (e x u).symm.trans_ne (pow_ne_zero k f2), fun y v =>
      (e y ((saturation_of_divisor_data.1 h.1).1 v)).symm.trans ((pow_eq_zero_iff com_109.ne').2 (map_ring_bifiltration_exp_mul_exp y v))⟩

theorem exists_homogeneous_of_bounded_polynomial : dehomogenization_spec_of_canonical_heights := fun lv fr ho D Γ le W => by
  obtain ⟨B, T, d, c, c0, ana_103, ⟨E, e⟩, h⟩ := fr D
  have mollify_support_and_fderiv : ∀ (F : Matrix (Fin D.n) (Fin (finite_scale_index.mollify_support_and_fderiv D.L D.y₀)) ℂ) (u : transform_compatible (finite_scale_index.mollify_support_and_fderiv D.L D.y₀) ℂ), d (F * u :) = d F * u.det := fun F u =>
    (e _).trans (((congrArg det (Matrix.mul_assoc E F u).symm).trans (det_mul _ _)).trans (congrArg (· * _) (e F).symm))
  have up : ∀ f k, IsForm_1 D.L D.y₀ Γ k f → (fun y => f (projection_inverse_identities D B y)) ∈ finite_closure_of_mul_sub_mul D Γ ∧ ∀ y ∈ D.X, f (projection_inverse_identities D B y) = 0 ↔
      ∀ F, IntegralDifferentialBasis D.L D.y₀ y F → f F = 0 := fun f k a => by
    obtain ⟨C, hC⟩ := a.bdd
    refine ⟨⟨k, ⟨_, a.holo.differentiableOn.comp (f := fun ξ i j => (D.e2 ξ * of B) i j) (fun ξ _ =>
      ((analytic_at_matrix_entry ξ).mul (Sym_100.AnalyticCoordinates_1.analytic_on_complex_ball.const _)).wei_100.differentiableAt.differentiableWithinAt)
      (forall_mem_image.2 fun y u => ⟨y, (h y u).1⟩), fun _ _ => rfl⟩, fun γ v y u => ?_, C / c ^ k, fun y u => ?_⟩,
      fun y u => ⟨fun z F b => ?_, fun z => z _ (h y u).1⟩⟩
    · have u' := matrix_action_mem_of_maps_le lv (le v) u
      obtain ⟨w, wei_121, tez_100, twm_100⟩ := ((h _ u').2.2.2.2.2 _ (exists_transformed_coordinate_family (algebraic_adjoin_of_dimension_gap lv (le v)) (h y u).1)).2
      exact (a.wt _ _ (h _ u').1 w wei_121).symm.trans ((mul_comm _ _).trans (congrArg₂ (· ^ k * ·)
        (twm_100.symm.trans ((h y u).2.2.2.2.1 _)) ((congrArg f tez_100.symm).trans (a.inv γ v y _ (h y u).1))))
    · rw [le_div_iff₀ (by positivity), mul_assoc, ← mul_pow, mul_comm _ c, ← (h y u).2.2.2.1]
      exact hC y _ (h y u).1
    · obtain ⟨w, wei_121, tez_100, -⟩ := ((h y u).2.2.2.2.2 F b).2
      exact (congrArg f tez_100).trans ((mul_eq_zero_iff_right (pow_ne_zero k wei_121)).1 ((a.wt _ _ (h y u).1 w wei_121).trans z))
  have exi_145 : ∀ f ∈ finite_closure_of_mul_sub_mul D Γ, ∃ f' k, IsForm_1 D.L D.y₀ Γ k f' ∧ ∀ y ∈ D.X, f y = 0 ↔ f' (projection_inverse_identities D B y) = 0 := by
    rintro f ⟨k, a, l, C, hC⟩
    obtain ⟨φ, p1, p2⟩ := ((ho D).2.1 f a).2.1
    have v : ∀ y F, IntegralDifferentialBasis D.L D.y₀ y F → φ (T F) = f y ∧ d F ≠ 0 := fun y F b =>
      have := (h y b.1).2.2.2.2.2 F b
      ⟨(congrArg φ this.1).trans (p2 y b.1).symm, this.2.elim fun _ w => w.2.2.trans_ne w.1⟩
    refine ⟨fun F => φ (T F) / d F ^ k, k, ⟨fun F ⟨y, b⟩ => (((p1 _ ⟨y, b.1, ((h y b.1).2.2.2.2.2 F b).1.symm⟩).comp
      ((ana_103 F).2 (v y F b).2)).div ((ana_103 F).1.pow k) (pow_ne_zero _ (v y F b).2)).analyticWithinAt, fun y F b u u0 => ?_,
      fun γ t y F b => ?_, C * c ^ k, fun y F b => ?_⟩, fun y u => ?_⟩
    · rw [(v y _ (lifted_basis_of_det_ne_zero b u0)).1, (v y F b).1, mollify_support_and_fderiv, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ u0)]
      rfl
    · obtain ⟨w, -, tez_100, twm_100⟩ := ((h y b.1).2.2.2.2.2 F b).2
      obtain ⟨a1, a2⟩ := v _ _ (exists_transformed_coordinate_family (algebraic_adjoin_of_dimension_gap lv (le t)) b)
      have a3 : d (exists_congruent_lift_of_small_coordinates ℂ γ * of F :) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y * d F :=
        (congrArg d ((congrArg (exists_congruent_lift_of_small_coordinates ℂ γ * ·) tez_100).trans (Matrix.mul_assoc _ _ w).symm)).trans
          ((mollify_support_and_fderiv _ w).trans (congrArg₂ (· * ·) ((h y b.1).2.2.2.2.1 _) twm_100.symm))
      rw [a3] at a2
      rw [a1, a3, (v y F b).1, l γ t y b.1, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (left_ne_zero_of_mul a2))]
    · obtain ⟨w, wei_121, tez_100, twm_100⟩ := ((h y b.1).2.2.2.2.2 F b).2
      have := norm_pos_iff.2 wei_121
      have g : ‖((of F)ᴴ * scaled_mul_mem_filtration D.L ℂ * of F).det‖ = ‖w.det‖ ^ 2 * (c * analytic_on_complex_ball.sum_100 D y) :=
        (congrArg (fun G : Matrix (Fin D.n) (Fin (finite_scale_index.mollify_support_and_fderiv D.L D.y₀)) ℂ => ‖(Gᴴ * scaled_mul_mem_filtration D.L ℂ * G).det‖) tez_100).trans
          ((Sym_100.MatrixDifferential.sum_100 (projection_inverse_identities D B y) w).trans (congrArg (‖w.det‖ ^ 2 * ·) (h y b.1).2.2.2.1))
      have e2 : (‖w.det‖ ^ 2) ^ k = (‖w.det‖ ^ k) ^ 2 := pow_right_comm _ _ _
      show ‖φ (T F) / d F ^ k‖ ^ 2 * ‖((of F)ᴴ * scaled_mul_mem_filtration D.L ℂ * of F).det‖ ^ k ≤ _
      rw [(v y F b).1, g, twm_100, norm_div, norm_pow]
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (hC y b.1) (by positivity))
      rw [mul_pow, mul_pow, div_pow, e2, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      ring
    · simp only [(v y _ (h y u).1).1, div_eq_zero_iff, pow_ne_zero k (v y _ (h y u).1).2, or_false]
  refine ⟨fun ⟨S, s, e⟩ => ⟨(fun f y => f (projection_inverse_identities D B y)) '' S, forall_mem_image.2 fun f u => (s f u).elim fun k a =>
    (up f k a).1, e.trans (Set.ext fun y => and_congr_right fun u => ?_)⟩, fun ⟨S, s, e⟩ => ?_⟩
  · rw [forall_mem_image]
    exact forall₂_congr fun f v => (s f v).elim fun k a => ((up f k a).2 y u).symm
  · choose! g k g1 g2 using exi_145
    refine ⟨g '' S, forall_mem_image.2 fun f u => ⟨_, g1 f (s u)⟩, e.trans (Set.ext fun y => and_congr_right fun u => ?_)⟩
    rw [forall_mem_image]
    exact forall₂_congr fun f v => (g2 f (s v) y u).trans ((up _ _ (g1 f (s v))).2 y u)

end finite_scale_index.RationalBoxApproximation
