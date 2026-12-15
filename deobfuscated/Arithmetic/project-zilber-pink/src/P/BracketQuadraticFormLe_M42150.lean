import P.ExistsFixedTripotentOfIdempotent_M84990
import P.ExistsBoundedEliminantOfInvariantFamil_M74086

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticMatrix.ZeroFreePolydisc
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.S Set Filter Topology
open is_admissible_matrix (eval_product_coeff_relation exists_nonzero_twisted_power_sum)
variable {n : ℕ} {D : ApproximateRootTranslations n} {J χ : complex_coordinate_condition n ℝ} {x y z s : complex_coordinate_condition n ℂ} {a b : transform_compatible n ℝ} {k : ℕ}

def complex_coordinates_of_translations (D : ApproximateRootTranslations n) (J : complex_coordinate_condition n ℝ) : complex_coordinate_condition n ℂ := -I • block_mem_lie_algebra_iff J - (2 : ℂ)⁻¹ • derivation_valuation_bound_mono ℂ D.w
def ScaledAdjointWitness (D : ApproximateRootTranslations n) (J : complex_coordinate_condition n ℝ) (x : complex_coordinate_condition n ℂ) : Prop := x ∈ G D ℂ 1 ∧ ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ x = -x
def theta_relation_polynomial (D : ApproximateRootTranslations n) (J : complex_coordinate_condition n ℝ) (x : complex_coordinate_condition n ℂ) : Prop := x ∈ G D ℂ 1 ∧ ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ x = 0
def transform_lift_condition_1 (D : ApproximateRootTranslations n) (χ : complex_coordinate_condition n ℝ) (x : complex_coordinate_condition n ℂ) : ℝ := (block_mem_lie_algebra_iff χ ⬝ᵥ ad D.L ℂ x *ᵥ star x).im
structure InvariantTensorStabilizer (D : ApproximateRootTranslations n) (a : transform_compatible n ℝ) : Prop where
  hm : SurjectiveParabolicLieEndomorphism D.L a
  fix : ∀ s ∈ G D ℂ 2, exists_nonzero_twisted_power_sum a *ᵥ s = s
  w : local_matrix_subgroup D ℂ *ᵥ exists_nonzero_twisted_power_sum a *ᵥ derivation_valuation_bound_mono ℂ D.w = derivation_valuation_bound_mono ℂ D.w
theorem degree_zero_bracket_mem {R : Type} [Field R] [CharZero R] {x y : complex_coordinate_condition n R} (h : x ∈ G D R 0) (h' : y ∈ G D R k) : ad D.L R x *ᵥ y ∈ G D R k := by
  simpa using ad_mem_add_grade h h'
theorem bracket_degree_one_mem_degree_two (h : x ∈ G D ℂ 1) (h' : y ∈ G D ℂ 1) : ad D.L ℂ x *ᵥ y ∈ G D ℂ 2 := ad_mem_add_grade (j := 1) (k := 1) h h'
theorem star_real_matrix_mul_vec {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : complex_coordinate_condition n ℂ) : star (exists_nonzero_twisted_power_sum A *ᵥ x) = exists_nonzero_twisted_power_sum A *ᵥ star x :=
  funext fun i => by simp [exists_nonzero_twisted_power_sum, mulVec, dotProduct]
theorem star_bracket (x y : complex_coordinate_condition n ℂ) : star (ad D.L ℂ x *ᵥ y) = ad D.L ℂ (star x) *ᵥ star y :=
  funext fun i => by simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem star_complexification_eq_self (v : complex_coordinate_condition n ℝ) : star (block_mem_lie_algebra_iff v) = block_mem_lie_algebra_iff v := funext fun _ => conj_ofReal _
theorem star_mem_graded (h : x ∈ G D ℂ k) : star x ∈ G D ℂ k := map_mem_generated_group (starRingEnd ℂ) h
theorem complexification_eq_complex_spaces : exists_nonzero_twisted_power_sum (local_matrix_subgroup D ℝ) = local_matrix_subgroup D ℂ ∧ exists_nonzero_twisted_power_sum (scaled_corrections_mem_valuation_subring D ℝ) = scaled_corrections_mem_valuation_subring D ℂ ∧ exists_nonzero_twisted_power_sum (BinaryPolynomial_1 D ℝ) = BinaryPolynomial_1 D ℂ := ⟨map_local_matrix_subgroup ofRealHom, map_scaled_corrections ofRealHom, map_binary_polynomial ofRealHom⟩
theorem complexify_distinguished_vector : block_mem_lie_algebra_iff (derivation_valuation_bound_mono ℝ D.w) = derivation_valuation_bound_mono ℂ D.w := map_derivation_bound_1 ofRealHom _
theorem ad_mul_vec_base_change (u v : complex_coordinate_condition n ℝ) : ad D.L ℂ (block_mem_lie_algebra_iff u) *ᵥ block_mem_lie_algebra_iff v = block_mem_lie_algebra_iff (ad D.L ℝ u *ᵥ v) := by rw [ad_complexification, complexify_mul_vec_1]
theorem exists_real_imaginary_decomposition (h : x ∈ G D ℂ k) : ∃ p ∈ G D ℝ k, ∃ q ∈ G D ℝ k, x = block_mem_lie_algebra_iff p + I • block_mem_lie_algebra_iff q := by
  have := mem_weight_space_iff.1 h
  rw [← map_weight_matrix ofRealHom] at this
  exact ⟨_, funext fun i => by simpa [W, mulVec, dotProduct, -map_matrix_ad] using congrArg re (congrFun this i), _,
    funext fun i => by simpa [W, mulVec, dotProduct, -map_matrix_ad] using congrArg im (congrFun this i), fixed_real_and_imag x⟩
theorem ad_on_graded (u : x ∈ G D ℂ k) : ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ x = -I • ad D.L ℂ (block_mem_lie_algebra_iff J) *ᵥ x - ((2 : ℂ)⁻¹ * k) • x := by
  rw [complex_coordinates_of_translations, ad_sub_1, ad_smul_of_comm_ring, ad_smul_of_comm_ring, sub_mulVec, smul_mulVec, smul_mulVec, ← W, mem_weight_space_iff.1 u, smul_smul]
theorem translation_coordinate_neg_formula : star (complex_coordinates_of_translations D J) = -derivation_valuation_bound_mono ℂ D.w - complex_coordinates_of_translations D J := funext fun i => by simp [complex_coordinates_of_translations, block_mem_lie_algebra_iff, derivation_valuation_bound_mono]; ring
theorem ScaledAdjointWitness.optional_place_transition (u : ScaledAdjointWitness D J x) : theta_relation_polynomial D J (star x) := ⟨star_mem_graded u.1, by
  have := congrArg star u.2
  rw [star_bracket, translation_coordinate_neg_formula, ad_sub_1, ad_neg_2, sub_mulVec, neg_mulVec, ← W, mem_weight_space_iff.1 (star_mem_graded u.1), star_neg] at this
  simpa using this⟩
theorem theta_relation_polynomial.optional_place_transition (u : theta_relation_polynomial D J x) : ScaledAdjointWitness D J (star x) := ⟨star_mem_graded u.1, by
  have := congrArg star u.2
  rw [star_bracket, translation_coordinate_neg_formula, ad_sub_1, ad_neg_2, sub_mulVec, neg_mulVec, ← W, mem_weight_space_iff.1 (star_mem_graded u.1), star_zero, sub_eq_zero] at this
  simpa using this.symm⟩
theorem symplectic_similitude_product_transport {c : ℂ} (h : ∀ s ∈ G D ℂ 2, ad D.L ℂ y *ᵥ s = -s) (u : x ∈ G D ℂ 1) (v : z ∈ G D ℂ 1) (e : ad D.L ℂ y *ᵥ x = c • x)
    (e' : ad D.L ℂ y *ᵥ z = c • z) (c0 : 2 * c + 1 ≠ 0) : ad D.L ℂ x *ᵥ z = 0 := by
  have := exists_section_derivative_matrix (L := D.L) y x z
  rw [h _ (bracket_degree_one_mem_degree_two u v), e, e', ad_smul_of_comm_ring, smul_mulVec, mulVec_smul] at this
  exact (smul_eq_zero_iff_right c0).1 (by linear_combination (norm := module) -this)
theorem complex_pairing_eq_real_bracket (p q : complex_coordinate_condition n ℝ) : transform_lift_condition_1 D χ (block_mem_lie_algebra_iff p + I • block_mem_lie_algebra_iff q) = -2 * χ ⬝ᵥ ad D.L ℝ p *ᵥ q := by
  have : ad D.L ℂ (block_mem_lie_algebra_iff p + I • block_mem_lie_algebra_iff q) *ᵥ star (block_mem_lie_algebra_iff p + I • block_mem_lie_algebra_iff q) = (-2 * I) • block_mem_lie_algebra_iff (ad D.L ℝ p *ᵥ q) := by
    rw [star_add, star_smul, star_complexification_eq_self, star_complexification_eq_self, star_def, conj_I, ad_add_3, ad_smul_of_comm_ring, add_mulVec, smul_mulVec, mulVec_add, mulVec_add, mulVec_smul,
      mulVec_smul, ad_mul_vec_self_1, ad_mul_vec_self_1, ad_mul_vec_eq_neg_swap (block_mem_lie_algebra_iff q), ad_mul_vec_base_change]
    module
  rw [transform_lift_condition_1, this]; simp [block_mem_lie_algebra_iff, dotProduct, Finset.mul_sum, mul_left_comm]
theorem transform_star_eq_neg (x : complex_coordinate_condition n ℂ) : transform_lift_condition_1 D χ (star x) = -transform_lift_condition_1 D χ x := by rw [transform_lift_condition_1, star_star, ad_mul_vec_eq_neg_swap, dotProduct_neg, neg_im, transform_lift_condition_1]
theorem transform_smul_eq_norm_sq_mul (c : ℂ) (x : complex_coordinate_condition n ℂ) : transform_lift_condition_1 D χ (c • x) = ‖c‖ ^ 2 * transform_lift_condition_1 D χ x := by
  rw [transform_lift_condition_1, star_smul, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, smul_smul, dotProduct_smul, star_def, mul_conj, normSq_eq_norm_sq, smul_eq_mul,
    im_ofReal_mul, transform_lift_condition_1]
theorem ScaledAdjointWitness.exi_106 (P : GeneratedDegreeBound D J χ) (u : ScaledAdjointWitness D J x) (v : 0 ≤ transform_lift_condition_1 D χ x) : x = 0 := by
  obtain ⟨p, p1, q, -, rfl⟩ := exists_real_imaginary_decomposition u.1
  have e := u.2
  rw [ad_on_graded u.1, mulVec_add, mulVec_smul, ad_mul_vec_base_change, ad_mul_vec_base_change] at e
  obtain rfl : q = (2 : ℝ) • ad D.L ℝ J *ᵥ p := funext fun i => by
    have := congrArg im (congrFun e i)
    simp [block_mem_lie_algebra_iff] at this ⊢
    linarith
  rw [complex_pairing_eq_real_bracket, mulVec_smul, dotProduct_smul, smul_eq_mul] at v
  rw [show p = 0 from by_contra fun c => by linarith [P p p1 c]]
  exact funext fun i => by simp [block_mem_lie_algebra_iff]
theorem ScaledAdjointWitness.le (P : GeneratedDegreeBound D J χ) (u : ScaledAdjointWitness D J x) : transform_lift_condition_1 D χ x ≤ 0 := (le_total _ _).elim id fun v => by simp [u.exi_106 P v, transform_lift_condition_1]
theorem theta_relation_polynomial.finrank_le_sum_local_contributions (P : GeneratedDegreeBound D J χ) (u : theta_relation_polynomial D J x) : 0 ≤ transform_lift_condition_1 D χ x := by simpa [transform_star_eq_neg] using u.optional_place_transition.le P
theorem InvariantTensorStabilizer.exists_integral_commutator_expansion (A : InvariantTensorStabilizer D a) (x y : complex_coordinate_condition n ℂ) : exists_nonzero_twisted_power_sum a *ᵥ ad D.L ℂ x *ᵥ y = ad D.L ℂ (exists_nonzero_twisted_power_sum a *ᵥ x) *ᵥ exists_nonzero_twisted_power_sum a *ᵥ y := (parabolic_lie_automorphism_transform A.hm).exists_integral_commutator_expansion x y
theorem InvariantTensorStabilizer.ad_sq_sub_two_i_smul_ad_eq_zero (A : InvariantTensorStabilizer D a) (u : x ∈ G D ℂ 1) : local_matrix_subgroup D ℂ *ᵥ exists_nonzero_twisted_power_sum a *ᵥ x = 0 := by
  have := congrArg (local_matrix_subgroup D ℂ *ᵥ ·) (A.exists_integral_commutator_expansion (derivation_valuation_bound_mono ℂ D.w) x)
  simpa only [(exists_uniform_witnesses _ _).1, A.w, ← W.eq_1, mem_weight_space_iff.1 u, mem_weight_space_iff.1 (local_matrix_mul_vec_mem _), Nat.cast_one, Nat.cast_zero, one_smul, zero_smul] using this
theorem InvariantTensorStabilizer.analytic_composition_bound (A : InvariantTensorStabilizer D a) (y) (u : x ∈ G D ℂ 1) :
    scaled_corrections_mem_valuation_subring D ℂ *ᵥ exists_nonzero_twisted_power_sum a *ᵥ ad D.L ℂ y *ᵥ x = ad D.L ℂ (local_matrix_subgroup D ℂ *ᵥ exists_nonzero_twisted_power_sum a *ᵥ y) *ᵥ scaled_corrections_mem_valuation_subring D ℂ *ᵥ exists_nonzero_twisted_power_sum a *ᵥ x := by
  rw [A.exists_integral_commutator_expansion, (exists_uniform_witnesses _ _).2.1, A.ad_sq_sub_two_i_smul_ad_eq_zero u, mulVec_zero, add_zero]
theorem InvariantTensorStabilizer.weighted_product_bound (A : InvariantTensorStabilizer D a) (u : x ∈ G D ℂ 1) : transform_lift_condition_1 D χ (scaled_corrections_mem_valuation_subring D ℂ *ᵥ exists_nonzero_twisted_power_sum a *ᵥ x) = transform_lift_condition_1 D χ x := by
  have := congrArg (BinaryPolynomial_1 D ℂ *ᵥ ·) (A.exists_integral_commutator_expansion x (star x))
  simp only [A.fix _ (bracket_degree_one_mem_degree_two u (star_mem_graded u)), (exists_evaluation_multiplier (bracket_degree_one_mem_degree_two u (star_mem_graded u))).2.2, (exists_uniform_witnesses (exists_nonzero_twisted_power_sum a *ᵥ x) _).2.2, A.ad_sq_sub_two_i_smul_ad_eq_zero u, A.ad_sq_sub_two_i_smul_ad_eq_zero (star_mem_graded u), ad_zero_2, zero_mulVec,
    mulVec_zero, add_zero, zero_add] at this
  rw [transform_lift_condition_1, transform_lift_condition_1, this, ← complexification_eq_complex_spaces.2.1, star_real_matrix_mul_vec, star_real_matrix_mul_vec]
theorem InvariantTensorStabilizer.adj_100 (A : InvariantTensorStabilizer D a) (P : GeneratedDegreeBound D J χ) (u : theta_relation_polynomial D J x) (v : ScaledAdjointWitness D J (scaled_corrections_mem_valuation_subring D ℂ *ᵥ exists_nonzero_twisted_power_sum a *ᵥ x)) : x = 0 :=
  star_eq_zero.1 (u.optional_place_transition.exi_106 P (by rw [transform_star_eq_neg, ← A.weighted_product_bound u.1]; exact neg_nonneg.2 (v.le P)))
theorem InvariantTensorStabilizer.twisted_sum_commutes_on_vector (A : InvariantTensorStabilizer D a) (x) : local_matrix_subgroup D ℂ *ᵥ exists_nonzero_twisted_power_sum a *ᵥ local_matrix_subgroup D ℂ *ᵥ x = local_matrix_subgroup D ℂ *ᵥ exists_nonzero_twisted_power_sum a *ᵥ x := by
  conv_rhs => rw [← exists_approx_of_decomposition_invariant (D := D) x, mulVec_add, mulVec_add, mulVec_add, mulVec_add, A.ad_sq_sub_two_i_smul_ad_eq_zero (supported_monomial_degree_bound x), A.fix _ (dot_product_singleton_words x), (exists_evaluation_multiplier (dot_product_singleton_words x)).1, add_zero,
    add_zero]
variable (h : PrincipalPartBasis D J)
include h
theorem translation_coordinates_mem_degree_zero : complex_coordinates_of_translations D J ∈ G D ℂ 0 := sub_mem (Submodule.smul_mem _ _ (complexify_mem_graded h.1)) (Submodule.smul_mem _ _ wei_121)
theorem ad_translation_on_second_grade (u : s ∈ G D ℂ 2) : ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ s = -s := by
  rw [ad_on_graded u, refinement_smul_identity (nhds_within_eq_of_generation_bounds h) _ u, refinement_vanishes_on_domain h]; simp
theorem theta_relation_ad_decomposition (u : x ∈ G D ℂ 1) : ScaledAdjointWitness D J (ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ x) ∧ theta_relation_polynomial D J (x + ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ x) := by
  have e : ∀ v ∈ G D ℝ 1, ad D.L ℂ (block_mem_lie_algebra_iff J) *ᵥ ad D.L ℂ (block_mem_lie_algebra_iff J) *ᵥ block_mem_lie_algebra_iff v = -(4 : ℂ)⁻¹ • block_mem_lie_algebra_iff v := fun v m => by
    have := (h.2.2.1.choose_spec v m).1
    rw [smul_mulVec, pow_two, ← mulVec_mulVec] at this
    rw [ad_mul_vec_base_change, ad_mul_vec_base_change, show ad D.L ℝ J *ᵥ _ = -(4 : ℝ)⁻¹ • v by linear_combination (norm := module) (4 : ℝ)⁻¹ • this]
    exact funext fun i => by simp [block_mem_lie_algebra_iff]
  have e' : ad D.L ℂ (block_mem_lie_algebra_iff J) *ᵥ ad D.L ℂ (block_mem_lie_algebra_iff J) *ᵥ x = -(4 : ℂ)⁻¹ • x := by
    obtain ⟨p, p1, q, bracket_quadratic_form_le, rfl⟩ := exists_real_imaginary_decomposition u
    simp only [mulVec_add, mulVec_smul, e p p1, e q bracket_quadratic_form_le]; module
  have : ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ x = -(ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ x) := by
    rw [ad_on_graded (degree_zero_bracket_mem (translation_coordinates_mem_degree_zero h) u), ad_on_graded u, mulVec_sub, mulVec_smul, mulVec_smul, e']
    linear_combination (norm := module) I_mul_I • (-(4 : ℂ)⁻¹ • x)
  exact ⟨⟨degree_zero_bracket_mem (translation_coordinates_mem_degree_zero h) u, this⟩, add_mem u (degree_zero_bracket_mem (translation_coordinates_mem_degree_zero h) u), by rw [mulVec_add, this, add_neg_cancel]⟩
theorem ad_translation_complexification (u : x ∈ G D ℂ 0) : ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ x = ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ x := by
  have e : ∀ v ∈ G D ℝ 0, ad D.L ℂ (block_mem_lie_algebra_iff J) *ᵥ ad D.L ℂ (block_mem_lie_algebra_iff J) *ᵥ ad D.L ℂ (block_mem_lie_algebra_iff J) *ᵥ block_mem_lie_algebra_iff v = -(ad D.L ℂ (block_mem_lie_algebra_iff J) *ᵥ block_mem_lie_algebra_iff v) := fun v m => by
    have := (h.2.1 v m).1
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at this
    rw [ad_mul_vec_base_change, ad_mul_vec_base_change, ad_mul_vec_base_change, this]
    exact funext fun i => ofReal_neg _
  have e' : ad D.L ℂ (block_mem_lie_algebra_iff J) *ᵥ ad D.L ℂ (block_mem_lie_algebra_iff J) *ᵥ ad D.L ℂ (block_mem_lie_algebra_iff J) *ᵥ x = -(ad D.L ℂ (block_mem_lie_algebra_iff J) *ᵥ x) := by
    obtain ⟨p, p1, q, bracket_quadratic_form_le, rfl⟩ := exists_real_imaginary_decomposition u
    simp only [mulVec_add, mulVec_smul, e p p1, e q bracket_quadratic_form_le]; module
  rw [ad_on_graded (degree_zero_bracket_mem (translation_coordinates_mem_degree_zero h) (degree_zero_bracket_mem (translation_coordinates_mem_degree_zero h) u)), ad_on_graded (degree_zero_bracket_mem (translation_coordinates_mem_degree_zero h) u), ad_on_graded u]
  simp only [Nat.cast_zero, mul_zero, zero_smul, sub_zero, mulVec_smul, e']
  linear_combination (norm := module) I_mul_I • (I • ad D.L ℂ (block_mem_lie_algebra_iff J) *ᵥ x)
theorem ad_commutes_with_local_operators (x : complex_coordinate_condition n ℂ) : local_matrix_subgroup D ℂ *ᵥ ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ x = ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ local_matrix_subgroup D ℂ *ᵥ x ∧
    scaled_corrections_mem_valuation_subring D ℂ *ᵥ ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ x = ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ scaled_corrections_mem_valuation_subring D ℂ *ᵥ x ∧
    BinaryPolynomial_1 D ℂ *ᵥ ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ x = ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ BinaryPolynomial_1 D ℂ *ᵥ x := by
  simpa only [zero_grade_matrix_actions (translation_coordinates_mem_degree_zero h), ad_zero_2, zero_mulVec, add_zero] using exists_uniform_witnesses (D := D) (complex_coordinates_of_translations D J) x
theorem negative_eigenvector_commutes_degree_two (u : ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ x = -x) (v : s ∈ G D ℂ 2) : ad D.L ℂ x *ᵥ s = 0 := by
  rw [← neg_neg x, ← u, ad_neg_2, neg_mulVec, refinement_smul_identity (nhds_within_eq_of_generation_bounds h) _ v, functional_vanishes_on_bracket, mul_zero, zero_smul, neg_zero]
theorem pow_dvd_of_mem_sup_span (A : InvariantTensorStabilizer D a) (B : InvariantTensorStabilizer D b) (e : a * b = 1) {η : complex_coordinate_condition n ℂ} (t : ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ η = -η)
    (f : ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ exists_nonzero_twisted_power_sum b *ᵥ (complex_coordinates_of_translations D J + η) = ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ exists_nonzero_twisted_power_sum b *ᵥ (complex_coordinates_of_translations D J + η)) :
    ScaledAdjointWitness D J (scaled_corrections_mem_valuation_subring D ℂ *ᵥ η) ∧ (∀ χ, GeneratedDegreeBound D J χ → -transform_lift_condition_1 D χ (scaled_corrections_mem_valuation_subring D ℂ *ᵥ η) ≤ 4 * (block_mem_lie_algebra_iff χ ⬝ᵥ BinaryPolynomial_1 D ℂ *ᵥ η).im) ∧
      ad D.L ℂ (local_matrix_subgroup D ℂ *ᵥ exists_nonzero_twisted_power_sum a *ᵥ complex_coordinates_of_translations D J) *ᵥ (scaled_corrections_mem_valuation_subring D ℂ *ᵥ exists_nonzero_twisted_power_sum a *ᵥ derivation_valuation_bound_mono ℂ D.w + scaled_corrections_mem_valuation_subring D ℂ *ᵥ η) = 0 := by
  have P : GeneratedDegreeBound D J h.2.2.1.choose := fun v m => (h.2.2.1.choose_spec v m).2
  have norm_bound_operator_action : ∀ x, exists_nonzero_twisted_power_sum a *ᵥ exists_nonzero_twisted_power_sum b *ᵥ x = x := fun x => by rw [mulVec_mulVec, ← matrix_projection_mul, e, twisted_power_sum_one, one_mulVec]
  have t0 : ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ local_matrix_subgroup D ℂ *ᵥ η = -(local_matrix_subgroup D ℂ *ᵥ η) := by rw [← (ad_commutes_with_local_operators h η).1, t, mulVec_neg]
  have t1 : ScaledAdjointWitness D J (scaled_corrections_mem_valuation_subring D ℂ *ᵥ η) := ⟨supported_monomial_degree_bound η, by rw [← (ad_commutes_with_local_operators h η).2.1, t, mulVec_neg]⟩
  obtain ⟨c0, c1, c2⟩ : local_matrix_subgroup D ℂ *ᵥ (complex_coordinates_of_translations D J + η) = complex_coordinates_of_translations D J + local_matrix_subgroup D ℂ *ᵥ η ∧ scaled_corrections_mem_valuation_subring D ℂ *ᵥ (complex_coordinates_of_translations D J + η) = scaled_corrections_mem_valuation_subring D ℂ *ᵥ η ∧
    BinaryPolynomial_1 D ℂ *ᵥ (complex_coordinates_of_translations D J + η) = BinaryPolynomial_1 D ℂ *ᵥ η := by simp only [mulVec_add, zero_grade_matrix_actions (translation_coordinates_mem_degree_zero h), zero_add, and_self]
  have y2 : ∀ s ∈ G D ℂ 2, ad D.L ℂ (complex_coordinates_of_translations D J + η) *ᵥ s = -s ∧ ad D.L ℂ (local_matrix_subgroup D ℂ *ᵥ (complex_coordinates_of_translations D J + η)) *ᵥ s = -s := fun s u => by
    rw [c0, ad_add_3, ad_add_3, add_mulVec, add_mulVec, ad_translation_on_second_grade h u, negative_eigenvector_commutes_degree_two h t u, negative_eigenvector_commutes_degree_two h t0 u, add_zero, and_self]
  have mixed_anticommutator_eq_scaled_delta : ∀ x ∈ G D ℂ 1, ScaledAdjointWitness D J (ad D.L ℂ (local_matrix_subgroup D ℂ *ᵥ (complex_coordinates_of_translations D J + η)) *ᵥ x) := fun x u => ⟨degree_zero_bracket_mem (local_matrix_mul_vec_mem _) u, by
    have j : ∀ x, ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ ad D.L ℂ (local_matrix_subgroup D ℂ *ᵥ η) *ᵥ x = -(ad D.L ℂ (local_matrix_subgroup D ℂ *ᵥ η) *ᵥ x) +
      ad D.L ℂ (local_matrix_subgroup D ℂ *ᵥ η) *ᵥ ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ x := fun x => by rw [exists_section_derivative_matrix, t0, ad_neg_2, neg_mulVec]
    have r := (theta_relation_ad_decomposition h (degree_zero_bracket_mem (local_matrix_mul_vec_mem η) u)).1.2
    rw [j, mulVec_add, mulVec_neg, j, j, (theta_relation_ad_decomposition h u).1.2, mulVec_neg] at r
    rw [c0, ad_add_3, add_mulVec, mulVec_add, j, (theta_relation_ad_decomposition h u).1.2]
    linear_combination (norm := module) -(2 : ℂ)⁻¹ • r⟩
  generalize complex_coordinates_of_translations D J + η = y at f c0 c1 c2 y2 mixed_anticommutator_eq_scaled_delta
  have determinant_product_equations_of_fintype : BinaryPolynomial_1 D ℂ *ᵥ exists_nonzero_twisted_power_sum b *ᵥ y = 0 := by
    have := congrArg (BinaryPolynomial_1 D ℂ *ᵥ ·) f
    simp only [(ad_commutes_with_local_operators h _).2.2, ad_translation_on_second_grade h (dot_product_singleton_words _), mulVec_neg, neg_neg] at this
    linear_combination (norm := module) (2 : ℂ)⁻¹ • this
  have map_zeta_ratio_inv_action : theta_relation_polynomial D J (scaled_corrections_mem_valuation_subring D ℂ *ᵥ exists_nonzero_twisted_power_sum b *ᵥ y) := ⟨supported_monomial_degree_bound _, by
    have := congrArg (scaled_corrections_mem_valuation_subring D ℂ *ᵥ ·) f
    simp only [(ad_commutes_with_local_operators h _).2.1, (theta_relation_ad_decomposition h (supported_monomial_degree_bound _)).1.2] at this
    linear_combination (norm := module) -(2 : ℂ)⁻¹ • this⟩
  have k := A.exists_integral_commutator_expansion (derivation_valuation_bound_mono ℂ D.w) (exists_nonzero_twisted_power_sum b *ᵥ y)
  rw [norm_bound_operator_action, ← exists_approx_of_decomposition_invariant (D := D) (exists_nonzero_twisted_power_sum b *ᵥ y), determinant_product_equations_of_fintype, add_zero, ← W, mulVec_add, mem_weight_space_iff.1 (local_matrix_mul_vec_mem _), mem_weight_space_iff.1 (supported_monomial_degree_bound _), Nat.cast_zero, zero_smul, zero_add,
    Nat.cast_one, one_smul] at k
  have shifted_commutator_sandwich_eq_zero := congrArg (scaled_corrections_mem_valuation_subring D ℂ *ᵥ ·) k
  have mul_106 := congrArg (BinaryPolynomial_1 D ℂ *ᵥ ·) k
  simp only [(exists_uniform_witnesses (exists_nonzero_twisted_power_sum a *ᵥ _) y).2, A.w, ← W.eq_1, c1, c2, mem_weight_space_iff.1 (supported_monomial_degree_bound _), mem_weight_space_iff.1 (dot_product_singleton_words _), Nat.cast_one, one_smul,
    ad_mul_vec_eq_neg_swap _ (local_matrix_subgroup D ℂ *ᵥ y), (y2 _ (dot_product_singleton_words _)).2, neg_neg] at shifted_commutator_sandwich_eq_zero mul_106
  have h_loc_22897 := A.adj_100 P map_zeta_ratio_inv_action (shifted_commutator_sandwich_eq_zero ▸ ⟨add_mem (supported_monomial_degree_bound _) (neg_mem (mixed_anticommutator_eq_scaled_delta _ (supported_monomial_degree_bound _)).1), by
    rw [mulVec_add, mulVec_neg, t1.2, (mixed_anticommutator_eq_scaled_delta _ (supported_monomial_degree_bound _)).2, neg_add]⟩)
  have z0 : local_matrix_subgroup D ℂ *ᵥ exists_nonzero_twisted_power_sum b *ᵥ y = exists_nonzero_twisted_power_sum b *ᵥ y := by simpa only [determinant_product_equations_of_fintype, h_loc_22897, add_zero] using exists_approx_of_decomposition_invariant (D := D) (exists_nonzero_twisted_power_sum b *ᵥ y)
  rw [h_loc_22897, mulVec_zero, mulVec_zero] at shifted_commutator_sandwich_eq_zero mul_106
  have tt : ad D.L ℂ (local_matrix_subgroup D ℂ *ᵥ η) *ᵥ scaled_corrections_mem_valuation_subring D ℂ *ᵥ η = 0 := by
    have r := (mixed_anticommutator_eq_scaled_delta _ t1.1).2
    rw [c0, ad_add_3, add_mulVec, t1.2, mulVec_add, mulVec_neg, t1.2, exists_section_derivative_matrix, t0, t1.2, ad_neg_2, neg_mulVec, mulVec_neg] at r
    linear_combination (norm := module) -r
  have U := add_mem (supported_monomial_degree_bound (D := D) (exists_nonzero_twisted_power_sum a *ᵥ derivation_valuation_bound_mono ℂ D.w)) (supported_monomial_degree_bound η)
  have u0 : ad D.L ℂ (local_matrix_subgroup D ℂ *ᵥ y) *ᵥ (scaled_corrections_mem_valuation_subring D ℂ *ᵥ exists_nonzero_twisted_power_sum a *ᵥ derivation_valuation_bound_mono ℂ D.w + scaled_corrections_mem_valuation_subring D ℂ *ᵥ η) = 0 := by
    rw [mulVec_add, ← add_neg_eq_zero.1 shifted_commutator_sandwich_eq_zero.symm, c0, ad_add_3, add_mulVec, t1.2, tt, add_zero, add_neg_cancel]
  have wed_100 : ∀ χ, transform_lift_condition_1 D χ (scaled_corrections_mem_valuation_subring D ℂ *ᵥ exists_nonzero_twisted_power_sum a *ᵥ derivation_valuation_bound_mono ℂ D.w + scaled_corrections_mem_valuation_subring D ℂ *ᵥ η) - transform_lift_condition_1 D χ (scaled_corrections_mem_valuation_subring D ℂ *ᵥ η) = 4 * (block_mem_lie_algebra_iff χ ⬝ᵥ BinaryPolynomial_1 D ℂ *ᵥ η).im := fun χ => by
    have r : ∀ M : transform_compatible n ℝ, exists_nonzero_twisted_power_sum M *ᵥ exists_nonzero_twisted_power_sum a *ᵥ derivation_valuation_bound_mono ℂ D.w = block_mem_lie_algebra_iff (M *ᵥ a *ᵥ derivation_valuation_bound_mono ℝ D.w) := fun M => by rw [complexify_mul_vec_1, complexify_mul_vec_1, complexify_distinguished_vector]; rfl
    obtain ⟨p, -, q, -, o⟩ := exists_real_imaginary_decomposition (supported_monomial_degree_bound (D := D) η)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := congrArg (fun v => (block_mem_lie_algebra_iff χ ⬝ᵥ v).im) mul_106
    generalize BinaryPolynomial_1 D ℂ *ᵥ η = ζ at ad_mul_vec_eq_inclusion_mul_ad_mul_projection ⊢
    rw [o, ← complexification_eq_complex_spaces.2.1, r] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection ⊢
    rw [← add_assoc, show block_mem_lie_algebra_iff _ + block_mem_lie_algebra_iff _ = block_mem_lie_algebra_iff (_ + _) from funext fun _ => (ofReal_add _ _).symm, complex_pairing_eq_real_bracket, complex_pairing_eq_real_bracket, ad_add_3, add_mulVec, dotProduct_add]
    simp only [← complexification_eq_complex_spaces.2.2, r, mulVec_add, mulVec_smul, ad_mul_vec_base_change, dotProduct_add, dotProduct_smul, smul_eq_mul,
      show ∀ v, block_mem_lie_algebra_iff χ ⬝ᵥ block_mem_lie_algebra_iff v = ((χ ⬝ᵥ v : ℝ) : ℂ) from fun v => by simp [block_mem_lie_algebra_iff, dotProduct]] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    simp [-mulVec_mulVec] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    linarith
  generalize scaled_corrections_mem_valuation_subring D ℂ *ᵥ exists_nonzero_twisted_power_sum a *ᵥ derivation_valuation_bound_mono ℂ D.w + scaled_corrections_mem_valuation_subring D ℂ *ᵥ η = u at U u0 wed_100
  have symmetric_shear_conjugation : exists_nonzero_twisted_power_sum b *ᵥ y ∈ G D ℂ 0 := z0 ▸ local_matrix_mul_vec_mem _
  have valuation_specialization_of_integral_generator : ∀ x, theta_relation_polynomial D J x → ad D.L ℂ (exists_nonzero_twisted_power_sum b *ᵥ y) *ᵥ x = 0 := fun x v => A.adj_100 P ⟨degree_zero_bracket_mem symmetric_shear_conjugation v.1, by
    have r := (theta_relation_ad_decomposition h (degree_zero_bracket_mem symmetric_shear_conjugation v.1)).1.2
    rw [exists_section_derivative_matrix _ _ x, v.2, mulVec_zero, add_zero] at r ⊢
    rw [exists_section_derivative_matrix, f, v.2, mulVec_zero, add_zero] at r
    linear_combination (norm := module) (2 : ℂ)⁻¹ • r⟩ (by rw [A.analytic_composition_bound _ v.1, norm_bound_operator_action]; exact mixed_anticommutator_eq_scaled_delta _ (supported_monomial_degree_bound _))
  have det_is_unit_1 : ad D.L ℂ (exists_nonzero_twisted_power_sum b *ᵥ y) *ᵥ scaled_corrections_mem_valuation_subring D ℂ *ᵥ exists_nonzero_twisted_power_sum b *ᵥ u = 0 := by rw [← z0, ← B.twisted_sum_commutes_on_vector, ← B.analytic_composition_bound _ U, u0, mulVec_zero, mulVec_zero]
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := theta_relation_ad_decomposition h (supported_monomial_degree_bound (D := D) (exists_nonzero_twisted_power_sum b *ᵥ u))
  have up : theta_relation_polynomial D J (scaled_corrections_mem_valuation_subring D ℂ *ᵥ exists_nonzero_twisted_power_sum b *ᵥ u) := ⟨supported_monomial_degree_bound _, bracket_quadratic_form_le.exi_106 P (by
    have := valuation_specialization_of_integral_generator _ definable_formula_exists_arrays
    rw [mulVec_add, det_is_unit_1, zero_add] at this
    rw [transform_lift_condition_1, symplectic_similitude_product_transport (y := exists_nonzero_twisted_power_sum b *ᵥ y) (c := 0) (fun s v => by rw [← B.fix s v, ← B.exists_integral_commutator_expansion, (y2 s v).1, mulVec_neg]) bracket_quadratic_form_le.1 bracket_quadratic_form_le.optional_place_transition.1
      (by rw [this, zero_smul]) (by rw [valuation_specialization_of_integral_generator _ bracket_quadratic_form_le.optional_place_transition, zero_smul]) (by simp)]
    simp)⟩
  refine ⟨t1, fun χ v => by linarith [wed_100 χ, up.finrank_le_sum_local_contributions v, B.weighted_product_bound (χ := χ) U], ?_⟩
  have := A.analytic_composition_bound (complex_coordinates_of_translations D J) up.1
  rw [up.2, mulVec_zero, mulVec_zero, eq_sub_of_add_eq (show scaled_corrections_mem_valuation_subring D ℂ *ᵥ exists_nonzero_twisted_power_sum b *ᵥ u + _ = _ by
    simpa only [B.ad_sq_sub_two_i_smul_ad_eq_zero U, zero_add] using exists_approx_of_decomposition_invariant (D := D) (exists_nonzero_twisted_power_sum b *ᵥ u)), mulVec_sub, norm_bound_operator_action, A.fix _ (dot_product_singleton_words _), mulVec_sub, (matrix_actions_of_mem_middle U).2.1,
    (exists_evaluation_multiplier (dot_product_singleton_words _)).2.1, sub_zero] at this
  exact this.symm
omit h in
theorem det_add_lower_bound {X : transform_compatible n ℂ} (h : ∀ (c : ℂ) x, x ≠ 0 → X *ᵥ x = c • x → 1 ≤ ‖c‖) : 1 ≤ ‖X.det‖ := by
  rw [det_eq_prod_roots_charpoly]
  refine Multiset.prod_induction (fun z : ℂ => 1 ≤ ‖z‖) _ (fun a b u v => norm_mul a b ▸ one_le_mul_of_one_le_of_one_le u v) norm_one.ge
    fun c u => ?_
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly X c).symm.trans (Polynomial.isRoot_of_mem_roots u))
  exact h c x x0 ((sub_eq_zero.1 (sub_mulVec _ _ x ▸ e)).symm.trans (funext fun i => by simp [scalar_apply, mulVec_diagonal]))
def ad_eigenvector_blocks (D : ApproximateRootTranslations n) (J : complex_coordinate_condition n ℝ) : transform_compatible n ℂ := (2 : ℂ)⁻¹ • (ad D.L ℂ (complex_coordinates_of_translations D J) - 1) * ad D.L ℂ (complex_coordinates_of_translations D J) * local_matrix_subgroup D ℂ
def bracket_quadratic_form_le (D : ApproximateRootTranslations n) (J : complex_coordinate_condition n ℝ) : transform_compatible n ℂ := -(ad D.L ℂ (complex_coordinates_of_translations D J) * scaled_corrections_mem_valuation_subring D ℂ)
theorem bordered_matrix_identity (B : InvariantTensorStabilizer D b) : 1 ≤ ‖(1 + bracket_quadratic_form_le D J * (exists_nonzero_twisted_power_sum b - 1)).det‖ := det_add_lower_bound fun c x x0 e => by
  have P : GeneratedDegreeBound D J h.2.2.1.choose := fun v m => (h.2.2.1.choose_spec v m).2
  by_cases c1 : c = 1
  · rw [c1, norm_one]
  have cont_diff_at_smul_fderiv_apply : ∀ (c : ℂ) x, ScaledAdjointWitness D J x → ScaledAdjointWitness D J (c • x) := fun c x u => ⟨Submodule.smul_mem _ _ u.1, by rw [mulVec_smul, u.2, smul_neg]⟩
  rw [add_mulVec, one_mulVec, bracket_quadratic_form_le, ← mulVec_mulVec, neg_mulVec, ← mulVec_mulVec] at e
  have u : ScaledAdjointWitness D J x := by
    have := cont_diff_at_smul_fderiv_apply (1 - c)⁻¹ _ (theta_relation_ad_decomposition h (supported_monomial_degree_bound ((exists_nonzero_twisted_power_sum b - 1) *ᵥ x))).1
    rwa [show _ *ᵥ _ *ᵥ _ = (1 - c) • x by linear_combination (norm := module) -e, inv_smul_smul₀ (sub_ne_zero.2 (Ne.symm c1))] at this
  rw [sub_mulVec, one_mulVec, mulVec_sub, (matrix_actions_of_mem_middle u.1).2.1, mulVec_sub, u.2] at e
  have v := (theta_relation_ad_decomposition h (supported_monomial_degree_bound (exists_nonzero_twisted_power_sum b *ᵥ x))).2
  have k := B.weighted_product_bound (χ := h.2.2.1.choose) u.1
  rw [show scaled_corrections_mem_valuation_subring D ℂ *ᵥ exists_nonzero_twisted_power_sum b *ᵥ x = (scaled_corrections_mem_valuation_subring D ℂ *ᵥ exists_nonzero_twisted_power_sum b *ᵥ x + ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ scaled_corrections_mem_valuation_subring D ℂ *ᵥ exists_nonzero_twisted_power_sum b *ᵥ x) + c • x by
    linear_combination (norm := module) e] at k
  have u' := cont_diff_at_smul_fderiv_apply c x u
  generalize _ + ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ _ = z at v k
  rw [transform_lift_condition_1, star_add, ad_add_3, add_mulVec, mulVec_add, mulVec_add, symplectic_similitude_product_transport (c := 0) (fun _ => ad_translation_on_second_grade h) v.1 u'.optional_place_transition.1 (by rw [v.2, zero_smul])
    (by rw [u'.optional_place_transition.2, zero_smul]) (by simp), symplectic_similitude_product_transport (c := -1) (fun _ => ad_translation_on_second_grade h) u'.1 v.optional_place_transition.1 (by rw [u'.2, neg_one_smul])
    (by rw [v.optional_place_transition.2, neg_one_smul]) (by norm_num), add_zero, zero_add, dotProduct_add, add_im, ← transform_lift_condition_1, ← transform_lift_condition_1, transform_smul_eq_norm_sq_mul] at k
  have := v.finrank_le_sum_local_contributions P
  have := lt_of_not_ge (mt (u.exi_106 P) x0)
  exact (one_le_sq_iff_one_le_abs _).1 (by nlinarith) |>.trans (abs_norm c).le
theorem invariant_tensor_determinant_identity (B : InvariantTensorStabilizer D b) : (1 + (ad_eigenvector_blocks D J + bracket_quadratic_form_le D J + BinaryPolynomial_1 D ℂ) * (exists_nonzero_twisted_power_sum b - 1)).det = (1 + ad_eigenvector_blocks D J * (exists_nonzero_twisted_power_sum b - 1)).det * (1 + bracket_quadratic_form_le D J * (exists_nonzero_twisted_power_sum b - 1)).det := by
  have map_zeta_ratio_inv_action : ad_eigenvector_blocks D J * (exists_nonzero_twisted_power_sum b - 1) * bracket_quadratic_form_le D J = 0 := matrix_ext_of_eval_eq fun v => by
    have u := neg_mem (degree_zero_bracket_mem (translation_coordinates_mem_degree_zero h) (supported_monomial_degree_bound v))
    simp only [ad_eigenvector_blocks, bracket_quadratic_form_le, ← mulVec_mulVec, neg_mulVec, sub_mulVec (exists_nonzero_twisted_power_sum b), one_mulVec, mulVec_sub (local_matrix_subgroup D ℂ), B.ad_sq_sub_two_i_smul_ad_eq_zero u, (matrix_actions_of_mem_middle u).1, sub_zero,
      mulVec_zero, zero_mulVec]
  have determinant_product_equations_of_fintype : (exists_nonzero_twisted_power_sum b - 1) * BinaryPolynomial_1 D ℂ = 0 := matrix_ext_of_eval_eq fun v => by rw [← mulVec_mulVec, sub_mulVec, B.fix _ (dot_product_singleton_words v), one_mulVec, sub_self, zero_mulVec]
  generalize exists_nonzero_twisted_power_sum b - 1 = c at map_zeta_ratio_inv_action determinant_product_equations_of_fintype
  rw [show 1 + (ad_eigenvector_blocks D J + bracket_quadratic_form_le D J + BinaryPolynomial_1 D ℂ) * c = (1 + ad_eigenvector_blocks D J * c) * (1 + bracket_quadratic_form_le D J * c) * (1 + BinaryPolynomial_1 D ℂ * c) by
    linear_combination (norm := noncomm_ring) -(map_zeta_ratio_inv_action * c * (1 + BinaryPolynomial_1 D ℂ * c)) - (ad_eigenvector_blocks D J + bracket_quadratic_form_le D J) * determinant_product_equations_of_fintype * c, det_mul, det_mul,
    det_one_add_mul_comm (BinaryPolynomial_1 D ℂ), determinant_product_equations_of_fintype, add_zero, det_one, mul_one]
theorem evaluated_matrix_inverse (cone : analytic_on_complex_ball.smooth_continuity_condition_2) : ∃ C : ℝ, ∀ a b J', InvariantTensorStabilizer D a → InvariantTensorStabilizer D b → a * b = 1 → J' ∈ val_166 D J → local_matrix_subgroup D ℂ *ᵥ exists_nonzero_twisted_power_sum a *ᵥ complex_coordinates_of_translations D J = complex_coordinates_of_translations D J' →
    1 ≤ ‖(1 + ad_eigenvector_blocks D J * (exists_nonzero_twisted_power_sum b - 1)).det‖ ∧ ‖J'‖ ≤ C * ‖(1 + ad_eigenvector_blocks D J * (exists_nonzero_twisted_power_sum b - 1)).det‖ ^ 2 := by
  obtain ⟨m, L', α, β, A⟩ := exists_spanning_families_of_power_bound D
  obtain ⟨c1, -, -, -, C, _, c2, -⟩ := cone ⟨m, L', _, A.homogeneous_system_of_integral_extension h⟩
  obtain ⟨K, -, k⟩ := ((minpoly_eq_of_monic_irreducible ℝ α).mulVecLin.domRestrict (G D ℝ 0 ⊓ ⨅ z ∈ {z ∈ G D ℝ 0 | minpoly_eq_of_monic_irreducible ℝ α *ᵥ z = 0},
    LinearMap.ker (dotProductBilin ℝ ℝ z ∘ₗ (scaled_mul_mem_filtration D.L ℝ).mulVecLin))).exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 fun ⟨d, d0, d1⟩ q => by
      simp only [SetLike.mem_coe, Submodule.mem_iInf] at d1
      exact Subtype.ext (A.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero h d0 q (d1 _ ⟨wei_121, A.localize_at_element⟩) (d1 _ ⟨d0, q⟩)))
  refine ⟨‖J‖ + K * (C + ‖minpoly_eq_of_monic_irreducible ℝ α *ᵥ J‖), fun a b J' eventual_valuation_property Ab e p f => ?_⟩
  have norm_bound_operator_action : minpoly_eq_of_monic_irreducible ℂ α * minpoly_eq_of_monic_irreducible ℂ β = 1 := by rw [← map_rational_matrix_mul_1, A.inv, matrix_invariant_one]
  have com_109 : ∀ v, local_matrix_subgroup D ℂ * ad D.L ℂ (minpoly_eq_of_monic_irreducible ℂ β *ᵥ minpoly_eq_of_monic_irreducible ℂ α *ᵥ v - v) = 0 := fun v => A.factor_of_mul_period_eq_zero.1 (by rw [mulVec_sub, A.inverse_matrix_action_cancel_1, sub_self])
  have t : ∀ a b, InvariantTensorStabilizer D a → a * b = 1 → minpoly_eq_of_monic_irreducible ℂ α * exists_nonzero_twisted_power_sum a * minpoly_eq_of_monic_irreducible ℂ β * minpoly_eq_of_monic_irreducible ℂ α = minpoly_eq_of_monic_irreducible ℂ α * exists_nonzero_twisted_power_sum a := fun a b u e => matrix_ext_of_eval_eq fun v => by
    simp only [← mulVec_mulVec]
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub, A.factor_of_mul_period_eq_zero, (parabolic_lie_automorphism_transform u.hm).adjoint_matrix_eq (g' := exists_nonzero_twisted_power_sum b) (by rw [← matrix_projection_mul, e, twisted_power_sum_one])]
    refine matrix_ext_of_eval_eq fun z => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← u.twisted_sum_commutes_on_vector, mulVec_mulVec _ (local_matrix_subgroup D ℂ) (ad D.L ℂ _), com_109, zero_mulVec, mulVec_zero,
      mulVec_zero, zero_mulVec]
  have t1 := t a b eventual_valuation_property e
  have st : (minpoly_eq_of_monic_irreducible ℂ α * exists_nonzero_twisted_power_sum a * minpoly_eq_of_monic_irreducible ℂ β).map star = minpoly_eq_of_monic_irreducible ℂ α * exists_nonzero_twisted_power_sum a * minpoly_eq_of_monic_irreducible ℂ β := by ext; simp [mul_apply, minpoly_eq_of_monic_irreducible, exists_nonzero_twisted_power_sum]
  have exists_uniform_adjoint_residual_bound : minpoly_eq_of_monic_irreducible ℂ α * exists_nonzero_twisted_power_sum a * minpoly_eq_of_monic_irreducible ℂ β * (minpoly_eq_of_monic_irreducible ℂ α * exists_nonzero_twisted_power_sum b * minpoly_eq_of_monic_irreducible ℂ β) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, t1, Matrix.mul_assoc _ (exists_nonzero_twisted_power_sum a), ← matrix_projection_mul, e, twisted_power_sum_one, Matrix.mul_one, norm_bound_operator_action]
  have am : ∀ J, minpoly_eq_of_monic_irreducible ℂ α *ᵥ complex_coordinates_of_translations D J = -I • block_mem_lie_algebra_iff (minpoly_eq_of_monic_irreducible ℝ α *ᵥ J) := fun J => by
    rw [complex_coordinates_of_translations, mulVec_sub, mulVec_smul, mulVec_smul, A.localize_at_element, smul_zero, sub_zero, complexify_mul_vec_1, ← map_rational_transform ofRealHom]; rfl
  have d1 : (1 + ad_eigenvector_blocks D J * (exists_nonzero_twisted_power_sum b - 1)).det = (1 + (minpoly_eq_of_monic_irreducible ℂ α * exists_nonzero_twisted_power_sum b * minpoly_eq_of_monic_irreducible ℂ β - 1) * IsHypersurfacePresentation.pm ⟨m, L', _, A.homogeneous_system_of_integral_extension h⟩ (minpoly_eq_of_monic_irreducible ℝ α *ᵥ J)).det := by
    have e1 : ad_eigenvector_blocks D J = ad_eigenvector_blocks D J * minpoly_eq_of_monic_irreducible ℂ β * minpoly_eq_of_monic_irreducible ℂ α := matrix_ext_of_eval_eq fun v => by
      have := congrArg (· *ᵥ complex_coordinates_of_translations D J) (com_109 v)
      simp only [← mulVec_mulVec, ad_mul_vec_eq_neg_swap _ (complex_coordinates_of_translations D J), mulVec_neg, (ad_commutes_with_local_operators h _).1, zero_mulVec, neg_eq_zero, mulVec_sub, sub_eq_zero] at this
      simp only [ad_eigenvector_blocks, ← mulVec_mulVec, this]
    have e2 : minpoly_eq_of_monic_irreducible ℂ α * ad_eigenvector_blocks D J = IsHypersurfacePresentation.pm ⟨m, L', _, A.homogeneous_system_of_integral_extension h⟩ (minpoly_eq_of_monic_irreducible ℝ α *ᵥ J) * minpoly_eq_of_monic_irreducible ℂ α := matrix_ext_of_eval_eq fun v => by
      simp only [ad_eigenvector_blocks, IsHypersurfacePresentation.pm, IsHypersurfacePresentation.complex_structure_intertwine, pow_two, ← mulVec_mulVec, smul_mulVec, sub_mulVec, one_mulVec, mulVec_smul, mulVec_sub, A.fixed_vector_theta_identity, am, ad_smul_of_comm_ring]
      rw [mulVec_mulVec v, A.mul_local_matrix_subgroup_eq_self]
      linear_combination (norm := module) I_mul_I • ((2 : ℂ)⁻¹ • ad L' ℂ (block_mem_lie_algebra_iff (minpoly_eq_of_monic_irreducible ℝ α *ᵥ J)) *ᵥ ad L' ℂ (block_mem_lie_algebra_iff (minpoly_eq_of_monic_irreducible ℝ α *ᵥ J)) *ᵥ minpoly_eq_of_monic_irreducible ℂ α *ᵥ v)
    have t2 := t b a Ab (mul_eq_one_comm.1 e)
    generalize minpoly_eq_of_monic_irreducible ℂ α * exists_nonzero_twisted_power_sum b * minpoly_eq_of_monic_irreducible ℂ β = b' at t2
    rw [e1, Matrix.mul_assoc, det_one_add_mul_comm, Matrix.mul_sub, ← t2, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc b',
      ← Matrix.mul_assoc (minpoly_eq_of_monic_irreducible ℂ α), e2, Matrix.mul_assoc _ (minpoly_eq_of_monic_irreducible ℂ α), norm_bound_operator_action, Matrix.mul_one, sub_mul, one_mul]
  have ay : (minpoly_eq_of_monic_irreducible ℂ α * exists_nonzero_twisted_power_sum a * minpoly_eq_of_monic_irreducible ℂ β) *ᵥ block_mem_lie_algebra_iff (minpoly_eq_of_monic_irreducible ℝ α *ᵥ J) = block_mem_lie_algebra_iff (minpoly_eq_of_monic_irreducible ℝ α *ᵥ J') := smul_right_injective _ (neg_ne_zero.2 I_ne_zero) (by
    show -I • _ = -I • _
    rw [← mulVec_smul, ← am, ← am, mulVec_mulVec, t1, ← f, mulVec_mulVec _ _ (local_matrix_subgroup D ℂ), A.mul_local_matrix_subgroup_eq_self, mulVec_mulVec])
  have hm : SurjectiveParabolicLieEndomorphism L' (minpoly_eq_of_monic_irreducible ℂ α * exists_nonzero_twisted_power_sum a * minpoly_eq_of_monic_irreducible ℂ β) := fun u => matrix_ext_of_eval_eq fun v => by
    rw [← mulVec_mulVec, ← A.inverse_matrix_action_cancel_1 u, ← A.inverse_matrix_action_cancel_1 v, ← A.fixed_vector_theta_identity, ← mulVec_mulVec _ (ad L' ℂ _)]
    simp only [mulVec_mulVec _ (minpoly_eq_of_monic_irreducible ℂ α * exists_nonzero_twisted_power_sum a * minpoly_eq_of_monic_irreducible ℂ β) (minpoly_eq_of_monic_irreducible ℂ α), t1]
    simp only [← mulVec_mulVec, eventual_valuation_property.exists_integral_commutator_expansion, A.fixed_vector_theta_identity]
  generalize minpoly_eq_of_monic_irreducible ℂ α * exists_nonzero_twisted_power_sum a * minpoly_eq_of_monic_irreducible ℂ β = a' at st exists_uniform_adjoint_residual_bound ay hm
  generalize minpoly_eq_of_monic_irreducible ℂ α * exists_nonzero_twisted_power_sum b * minpoly_eq_of_monic_irreducible ℂ β = b' at exists_uniform_adjoint_residual_bound d1
  have frame_residual := A.exists_map_of_embedding_families h (mem_connectedComponentIn h)
  have mixed_anticommutator_eq_scaled_delta := A.exists_map_of_embedding_families h p
  have u := isUnit_det_of_right_inverse exists_uniform_adjoint_residual_bound
  have g := (c1 a' ⟨u, hm⟩ _ frame_residual _ ⟨mixed_anticommutator_eq_scaled_delta, by rw [ay, sub_self, mulVec_zero]⟩).2.2
  obtain ⟨g1, g2, lift_compatibility_of_intertwining, -⟩ := c2 _ mixed_anticommutator_eq_scaled_delta
  have nm := ZeroHomClass.bound_of_antilipschitz _ k ⟨J' - J, sub_mem (S := Submodule ℝ _) (val_166.integral_factor_of_commuting_transform p).1 h.1, by
    simp only [SetLike.mem_coe, Submodule.mem_iInf]; exact fun z v => (A.transcendence_basis_specialization_step h p).2 z v.1 v.2⟩
  replace nm : ‖J' - J‖ ≤ K * ‖minpoly_eq_of_monic_irreducible ℝ α *ᵥ J' - minpoly_eq_of_monic_irreducible ℝ α *ᵥ J‖ := nm.trans_eq (congrArg (K * ‖·‖) (mulVec_sub (minpoly_eq_of_monic_irreducible ℝ α) J' J))
  have eventually_one_le_weighted_norm_sq : ad L' ℂ (block_mem_lie_algebra_iff (minpoly_eq_of_monic_irreducible ℝ α *ᵥ J)) * (ad L' ℂ (block_mem_lie_algebra_iff (minpoly_eq_of_monic_irreducible ℝ α *ᵥ J)) * ad L' ℂ (block_mem_lie_algebra_iff (minpoly_eq_of_monic_irreducible ℝ α *ᵥ J))) = -ad L' ℂ (block_mem_lie_algebra_iff (minpoly_eq_of_monic_irreducible ℝ α *ᵥ J)) := by
    have := congrArg ofRealHom.mapMatrix (A.homogeneous_system_of_integral_extension h).1
    rw [map_pow, map_neg, pow_three] at this
    rw [ad_complexification]; exact this
  clear c1 c2 k
  have mul_ad_eq_zero_of_weights := killing_det_ne_zero (R := ℂ) (A.homogeneous_system_of_integral_extension h)
  have mem_level_three_of_related := transpose_ad_mul_eq_neg_mul_ad (L := L') (block_mem_lie_algebra_iff (minpoly_eq_of_monic_irreducible ℝ α *ᵥ J))
  have analytic_growth_bound_of_local_estimates : scaled_mul_mem_filtration L' ℂ * b' = a'ᵀ * scaled_mul_mem_filtration L' ℂ := by rw [← mul_one (a'ᵀ * _), ← exists_uniform_adjoint_residual_bound, ← mul_assoc, hm.scaled_mul_mem_filtration exists_uniform_adjoint_residual_bound]
  rw [st, nonsing_inv_mul_cancel_right _ _ u] at g
  simp only [analytic_on_complex_ball.exists_bounded_integer_kernel_generators, IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, IsHypersurfacePresentation.co, IsHypersurfacePresentation.e2, IsHypersurfacePresentation.pm, IsHypersurfacePresentation.exi_101, IsHypersurfacePresentation.complex_structure_intertwine, pow_two, smul_mulVec, sub_mulVec, ← mulVec_mulVec, ad_mul_vec_self_1, mulVec_zero, smul_zero,
    sub_zero, star_zero, neg_zero, ad_zero_2, mul_zero, add_zero, mul_one] at g d1
  generalize ad L' ℂ (block_mem_lie_algebra_iff (minpoly_eq_of_monic_irreducible ℝ α *ᵥ J)) = Y at g d1 eventually_one_le_weighted_norm_sq mem_level_three_of_related
  have pp : -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) * -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) = -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) := by
    simp only [neg_mul, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, eventually_one_le_weighted_norm_sq, mul_neg]
    linear_combination (norm := module) I_mul_I • ((4 : ℂ)⁻¹ • (Y * Y))
  have valuation_specialization_of_integral_generator : scaled_mul_mem_filtration L' ℂ * (2 : ℂ)⁻¹ • (I • Y - Y * Y) = (-((2 : ℂ)⁻¹ • (I • Y + Y * Y)))ᵀ * scaled_mul_mem_filtration L' ℂ := by
    simp only [transpose_neg, transpose_smul, transpose_add, transpose_mul, neg_mul, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub,
      mul_assoc, mem_level_three_of_related, mul_neg, ← mul_assoc Yᵀ (scaled_mul_mem_filtration L' ℂ), neg_neg]
    module
  generalize -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) = pl at g pp valuation_specialization_of_integral_generator
  generalize (2 : ℂ)⁻¹ • (I • Y - Y * Y) = pm at d1 valuation_specialization_of_integral_generator
  have d2 : (1 + (b' - 1) * pm).det = (pl * a' * pl + (1 - pl)).det := mul_left_cancel₀ mul_ad_eq_zero_of_weights (by
    rw [show pl * a' * pl + (1 - pl) = 1 + pl * (a' - 1) * pl by linear_combination (norm := noncomm_ring) pp, det_one_add_mul_comm _ pl,
      ← mul_assoc pl, pp, ← det_mul, ← det_transpose (1 + pl * _), mul_comm (det _), ← det_mul]
    simp only [transpose_add, transpose_mul, transpose_sub, transpose_one]
    exact congrArg det (by linear_combination (norm := noncomm_ring) analytic_growth_bound_of_local_estimates * pm + (a'ᵀ - 1) * valuation_specialization_of_integral_generator))
  rw [pp, add_sub_cancel, det_one, norm_one, ← d2, ← d1, ← pow_two] at g
  have δ0 := norm_nonneg (1 + ad_eigenvector_blocks D J * (exists_nonzero_twisted_power_sum b - 1)).det
  generalize ‖(1 + ad_eigenvector_blocks D J * (exists_nonzero_twisted_power_sum b - 1)).det‖ = δ at g δ0
  have h_le_8259 : 1 ≤ δ ^ 2 := by nlinarith
  have a1 : ‖minpoly_eq_of_monic_irreducible ℝ α *ᵥ J'‖ ≤ C * δ ^ 2 := by
    have := mul_le_mul_of_nonneg_right lift_compatibility_of_intertwining (sq_nonneg δ)
    rwa [mul_assoc, g, mul_one] at this
  have a2 := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add a1 (le_mul_of_one_le_right (norm_nonneg (minpoly_eq_of_monic_irreducible ℝ α *ᵥ J)) h_le_8259))) K.2
  exact ⟨by nlinarith, by
    linarith [norm_le_insert' J' J, le_mul_of_one_le_right (norm_nonneg J) h_le_8259, show (K : ℝ) * _ ≤ K * _ from a2]⟩
end ArithmeticMatrix.ZeroFreePolydisc
