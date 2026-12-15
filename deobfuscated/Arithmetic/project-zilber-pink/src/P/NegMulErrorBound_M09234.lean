import P.ApproximateDerivation_M52891
import P.ExistsSymplecticActionWithShift_M15912
import P.CompatibleLevelOperators_M06135

set_option autoImplicit false

noncomputable section
namespace ArithmeticMatrixBounds
open NumberField Module

def neg_mul_error_bound (G : ℕ → ℕ) : NumberFieldPolynomials_6.One.ApproximateDerivation := fun n F _ _ =>
  ((G n * (3 * (G n).factorial) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| + finrank ℚ F * finrank ℚ F)

theorem log_abs_discr_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

section
open w_arith w_arith.V w_arith.V.EffectiveForm_1 w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error

theorem field_bound_le_log_discriminant (B : ℕ) (F : Type) [Field F] [NumberField F] : finrank ℚ F * recursive_complexity_bound B F ≤
    ((B * (3 * B.factorial) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| + finrank ℚ F * finrank ℚ F) := by
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have d0 : (0 : ℝ) < finrank ℚ F := by linarith
  have f1 : (1 : ℝ) ≤ B.factorial := Nat.one_le_cast.2 B.factorial_pos
  have h0 := Real.pow_div_factorial_le_exp _ (add_nonneg zero_le_one (Real.log_nonneg d1)) B
  rw [div_le_iff₀ (by linarith), Real.exp_add, Real.exp_log d0] at h0
  have h1 := mul_le_mul_of_nonneg_right (h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]) d0.le) (by linarith))) d0.le
  have h2 := mul_le_mul_of_nonneg_right f1 (log_abs_discr_nonneg F)
  have h3 : finrank ℚ F * log_discriminant F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ d0.ne'
  rw [recursive_complexity_bound, mul_left_comm, Nat.cast_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  push_cast
  linarith [log_abs_discr_nonneg F]

theorem polynomial_error_of_coefficient_bounds {G : ℕ → ℕ} (h : ExplicitInequalities_1.degree_coefficient_bounds G) : NumberFieldPolynomials_6.One.approximate_derivation_bound G (neg_mul_error_bound G) :=
  fun n σ ν B _ _ _ _ _ _ β ρ h1 h2 F _ _ x v shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq => (h n σ ν B β ρ h1 h2 F x v ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩).imp_right
    fun e => e.trans (add_le_add le_rfl (field_bound_le_log_discriminant _ F))

end

open SiegelGeometry SiegelGeometry.N is_admissible_matrix is_admissible_matrix.galois_equivariant_correspondence_growth

def constantSizeC_1 (G : ℕ → ℕ) (g M : ℕ) : ℕ :=
  arithmetic_bounds_of_common_scale G g * (ArithmeticAnalysis.cone_polynomial_complexity_bound (NumberFieldEmbeddings_1.three_parameter_matrix_size_bound g M (4 * (g + 1).factorial)) + 1) +
    ∑ n ∈ Finset.range (arithmetic_bounds_of_common_scale G g), G n * (3 * (G n).factorial)

open NumberFieldEmbeddings_1 in
theorem normalized_log_height_bound {G : ℕ → ℕ} (h : NumberFieldPolynomials_6.One.approximate_derivation_bound G (neg_mul_error_bound G)) {g M : ℕ} (M0 : M ≠ 0) (hM : matrix_dimension_bound G g ∣ M)
    (k : Equ_100) [NumberField k] (z : AlgebraicPeriodData g M k) :
    Height.logHeight z.y / finrank ℚ k ≤ constantSizeC_1 G g M * (field_height_constant k + finrank ℚ k) := by
  have is_compatible_lie_extension : matrix_dimension_bound_1 g ≠ 0 := by unfold matrix_dimension_bound_1; positivity
  have dedekind_model_condition_3 : 4 ∣ matrix_dimension_bound_1 g := Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _
  have analytic_at_of_local_condition := log_abs_discr_nonneg k
  have d1 : (1 : ℝ) ≤ finrank ℚ k := Nat.one_le_cast.2 finrank_pos
  have := frobenius_scaled_sum_le h mv_polynomial_property_holds polynomial_specialization_condition_holds_9 arithmetic_height_condition_holds
    (arithmetic_system_of_density mv_polynomial_property_holds polynomial_specialization_condition_holds_9 arithmetic_height_condition_holds) (even_iff_two_dvd.2 (dvd_trans (by norm_num) dedekind_model_condition_3))
    ((reduced_period_matrix_domain g).matrix_condition_of_reduction_domain finite_matrix_principle_2 finite_matrix_principle_1 is_compatible_lie_extension) M0 hM
    ((reduced_period_matrix_domain g).field_polynomial_complexity_bound finite_matrix_principle_2 finite_matrix_principle_1 exists_congruent_automorphic_nonzero derivation_tuple_condition_holds finite_matrix_estimate_holds (by positivity) M0 dedekind_model_condition_3
      ((dvd_mul_right _ _).trans hM)) k (fun m => by unfold neg_mul_error_bound; positivity) z
  rw [div_le_iff₀ (by linarith), mul_assoc, add_mul, field_height_constant, div_mul_cancel₀ _ (by linarith), constantSizeC_1, Nat.cast_add, add_mul,
    Nat.cast_sum, Finset.sum_mul]
  refine this.trans (add_le_add ?_ le_rfl)
  rw [← arithmetic_bounds_of_common_scale]
  push_cast
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

def number_field_family_bound_1 (g M C : ℕ) : Prop := ∀ τ ∈ exi_130 g, ∀ (k : Equ_100) [NumberField k] (y : FiniteRelationWitnesses g M × FiniteRelationWitnesses g M → k),
  galois_equivariant_correspondence_growth.dou_100 M ∈ k → (∀ c, (y c : ℂ) = number_field_evaluation_estimate M τ c.1 / number_field_evaluation_estimate M τ c.2) → ht y ≤ C * (field_height_constant k + finrank ℚ k)

open SiegelGeometry.SchemeSetting_1 w_arith.AbelianHeights_1 Complex in
theorem period_field_bound_of_log_height (h0 : integral_differential_tensor_lattice) {g M C : ℕ} (hM : 0 < M) (h : ∀ (k : Equ_100) [NumberField k] (z : NumberFieldEmbeddings_1.AlgebraicPeriodData g M k),
    Height.logHeight z.y / finrank ℚ k ≤ C * (field_height_constant k + finrank ℚ k)) : number_field_family_bound_1 g M (Fintype.card (FiniteRelationWitnesses g M) ^ 2 * C) := by
  haveI : NeZero M := ⟨hM.ne'⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  intro τ hτ k _ Y hζ hY
  have analytic_at_of_local_condition : 0 ≤ field_height_constant k := div_nonneg (log_abs_discr_nonneg k) (Nat.cast_nonneg _)
  rw [Nat.cast_mul, Nat.cast_pow]
  by_cases n0 : number_field_evaluation_estimate M τ = 0
  · have : Y = 0 := _root_.funext fun c => Subtype.ext (by simp [hY, n0])
    rw [this, ht]
    simp only [Pi.zero_apply, Height.logHeight₁_zero, Finset.sum_const_zero, zero_div]
    positivity
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 n0
  have hc₀ : number_field_evaluation_estimate M τ c₀ ≠ 0 := hc₀
  let y : FiniteRelationWitnesses g M → k := fun c => Y (c, c₀)
  choose n hn using fun i => theta_coefficient_reindex (M := M) hτ.1 i
  let ζ : k := ⟨_, hζ⟩
  have hζ1 : ζ ^ (8 * M ^ 2) = 1 := by
    refine Subtype.ext ?_
    show ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1
    rw [← zpow_natCast, ← ex_zpow]
    refine Eq.trans ?_ (quadratic_exp_invariant_int_shift 1)
    congr 1
    push_cast; field_simp
  have hb := h k ⟨τ, algebraMap k ℂ, fun c => y (exi_103.symm c) / ζ ^ n (exi_103.symm c), hτ, ⟨ζ ^ 4, by
      show ex (1 / (8 * M ^ 2)) ^ 4 = _
      rw [ex, ComplexArithmetic.K.ex, ← exp_nat_mul]
      congr 1
      push_cast; field_simp; ring⟩, number_field_evaluation_estimate M τ c₀, hc₀, _root_.funext fun c => by
      obtain ⟨i, rfl⟩ := exi_103.surjective c
      have h1 : algebraMap k ℂ (y i) = number_field_evaluation_estimate M τ i / number_field_evaluation_estimate M τ c₀ := hY (i, c₀)
      have h2 : algebraMap k ℂ ζ = ex (1 / (8 * M ^ 2)) := rfl
      have h3 := ex_pow_succ_ne_zero (1 / (8 * M ^ 2))
      simp only [Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply, map_div₀, map_pow, h1, h2,
        smul_eq_mul]
      rw [hn i]
      generalize ex (1 / (8 * M ^ 2)) = w at h3 ⊢
      field_simp⟩
  have he : Height.logHeight (fun c : Der_100 g M => y (exi_103.symm c) / ζ ^ n (exi_103.symm c)) =
      Height.logHeight y := by
    rw [← Height.logHeight_comp_equiv (exi_103 (g := g) (M := M)).symm y]
    refine NumberFieldEmbeddings_1.log_height_congr_abs fun v c => ?_
    have wed_100 : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (by positivity : 8 * M ^ 2 ≠ 0)).1
      (by rw [← map_pow, hζ1, map_one])
    rw [map_div₀, map_pow, wed_100, one_pow, div_one]
    rfl
  have e : complex_vector_height (number_field_evaluation_estimate M τ) = Height.logHeight y / Module.finrank ℚ k := ((h0.1 _ _).1 _ ⟨k, inferInstance, y, _, hc₀,
    fun c => by simpa [hc₀] using (hY (c₀, c₀)).symm.trans (congrArg Subtype.val (congrFun c c₀)),
    fun i => by rw [show (y i : ℂ) = _ from hY (i, c₀), mul_div_cancel₀ _ hc₀],
    (div_mul_cancel₀ _ (Nat.cast_pos.2 Module.finrank_pos).ne').symm⟩).1
  rw [mul_assoc]
  refine ((h0.1 _ _).2.2.2 k Y n0 hY).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [e, ← he]
  exact hb

theorem number_field_family_bound_1.mono {g M C C' : ℕ} (h : number_field_family_bound_1 g M C) (l : C ≤ C') : number_field_family_bound_1 g M C' := fun τ hτ k _ y h1 h2 =>
  (h τ hτ k y h1 h2).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l)
    (add_nonneg (div_nonneg (log_abs_discr_nonneg k) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))

open PolynomialMatrix_4 PolynomialMatrix_4.G in
theorem witness_card_sq_mul_size_le {c R g M : ℕ} {G : ℕ → ℕ} (h : CompatibleLevelOperators c G) (hR : ContainsSpecialLinear_1 R) (hg : g ≤ R) (hM : M ≤ R) (hc : c ≤ E 1 R) :
    Fintype.card (FiniteRelationWitnesses g M) ^ 2 * constantSizeC_1 G g M ≤ E 7 R := by
  have h0 := logarithmic_index_bound h hR hg hc
  have h1 : ∑ n ∈ Finset.range (arithmetic_bounds_of_common_scale G g), G n * (3 * (G n).factorial) ≤ E 6 R := up (con_101 (k := 4) hR (Le.pol_100
    (Le.measure_singleton_eq_zero (by rw [Finset.card_range]; exact up h0)) fun n hn => by
      have := h.up hR ((Finset.mem_range.1 hn).le.trans h0) (up hc)
      repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters))
  have h2 : arithmetic_bounds_of_common_scale G g * (ArithmeticAnalysis.cone_polynomial_complexity_bound (NumberFieldEmbeddings_1.three_parameter_matrix_size_bound g M (4 * (g + 1).factorial)) + 1) ≤ E 6 R :=
    (Nat.le_add_right _ _).trans (vanishing_bound_le_of_approx h hR hg hM hc).1
  have h3 := exists_alg_hom_of_relations 6 hg
  have h4 := exists_alg_hom_of_relations 6 hM
  refine con_101 (k := 6) hR ?_
  rw [constantSizeC_1, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin]
  repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters

open PolynomialMatrix_4 PolynomialMatrix_4.G in
theorem period_field_bound_of_level_divisibility (h0 : integral_differential_tensor_lattice) {R g M : ℕ} (hR : ContainsSpecialLinear_1 R) (hg : g ≤ R) (hM : 0 < M) (hR' : M ≤ R) (hd : matrix_dimension_bound FiniteMatrixOperators.size g ∣ M) :
    number_field_family_bound_1 g M (E 7 R) :=
  (period_field_bound_of_log_height h0 hM (normalized_log_height_bound (polynomial_error_of_coefficient_bounds FiniteMatrixOperators.degree_coefficient_bounds_size) hM.ne' hd)).mono (witness_card_sq_mul_size_le compatible_finite_matrix_operators hR hg hR' (exists_uniform_auxiliary_threshold hR))

end ArithmeticMatrixBounds
