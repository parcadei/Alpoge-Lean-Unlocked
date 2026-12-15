import P.AdjointOrbitApproximation_M06423
import P.MapAevalEqZeroOfKerLe_M64456
import P.AnalyticBallFilterCondition_M42457
import P.IntegerMatrixCertificateSpec_M43568
import P.HomIntertwinesAd_M13423
import P.OneMatrixAction_M12715

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.U
open Matrix finite_scale_index.L
open W (bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation rational_matrix_bound_2 WronskianValuationBounds ThetaLevelHypotheses SubspaceDivisorData GermExpressionBound valuative_differential_condition)
open N.A (ApproximateQuadraticForm LocalProjectiveCoordinates BoundedLieFiltration Dual OrbitChartFamily PolynomialExpressionBound transfer_invariant_valuation_predicate mem_orbit_chart_family_iff orbit_chart_family_le orbit_chart_family_antitone mem_orbit_chart_family_self approximate_quadratic_form_smul_diag)
open N.monodromy_comparison_condition (valuation_specialization_of_integral_generator coordinate_field_condition_matrix summand_witt_lift matrix_family_regular_at quotient_mk_eq_of_eventually_eq exists_image_pair_of_cartier)
open scoped N.monodromy_comparison_condition
scoped notation:max "𝐐[" D ", " y "]" => N.A.ApproximateQuadraticForm (N.monodromy_comparison_condition.valuation_specialization_of_integral_generator D) (N.monodromy_comparison_condition.coordinate_field_condition_matrix D y)
variable {n : ℕ} {D : IsHypersurfacePresentation} {x y u v h : complex_coordinate_condition D.n ℝ} {g : transform_compatible D.n ℝ} {P : matrix_transformation_group D.n} {T : ℝ}

theorem quadratic_form_eq_neg_dot_product (y v : complex_coordinate_condition D.n ℝ) : quadratic_forms_eq_sum_embeddings D y v = 𝐐[D, y] v v := (quotient_mk_eq_of_eventually_eq y v v).symm
theorem auxiliary_minor_bound (D : IsHypersurfacePresentation) : matrix_family_regular_at D := N.monodromy_comparison_condition.mollify_support_and_fderiv spec_of_arithmetic_atlas joint_weights_integral_and_abs_sum_le_two analytic_derivative_property_1 N.ContinuousMatrix.exp_ad_mul_vec
  (N.AnalyticContinuity_9.valuation_lt_one_of_tendsto_zero hypersurface_analytic_matrix_condition zilber_pink_height_bound_holds_2 (N.AnalyticDerivative_5.mem_of_iterate_smul_relation hypersurface_analytic_matrix_condition zilber_pink_height_bound_holds_2) N.ContinuousMatrix.exp_ad_mul_vec)
theorem matrix_reduction_of_auxiliary_bounds (h : y ∈ D.X) : LocalProjectiveCoordinates (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D y) := exists_image_pair_of_cartier (mem_homogeneous_system_1 h)

theorem padic_inv_norm_le_of_dvd {m : ℕ} (l : m ≤ n) (t : 2 ≤ T) : (m : ℝ) + 1 ≤ T ^ n := by
  have : (m : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast l.trans_lt Nat.lt_two_pow_self
  exact this.trans (pow_le_pow_left₀ zero_le_two t n)
theorem nat_cast_le_pow_of_le {m : ℕ} (l : m ≤ n) (t : 2 ≤ T) : (m : ℝ) ≤ T ^ n := by linarith [padic_inv_norm_le_of_dvd l t]
theorem pow_le_restrict_scalars (t : 2 ≤ T) {i j : ℕ} (l : i ≤ j) : T ^ i ≤ T ^ j := pow_le_pow_right₀ (by linarith) l
theorem zero_free_polydisc_add (t : 2 ≤ T) {i : ℕ} {a b : ℝ} (k : a ≤ T ^ i) (l : b ≤ T ^ i) : a + b ≤ T ^ (i + 1) := by
  have : 0 ≤ T ^ i := by positivity
  rw [pow_succ]
  nlinarith
theorem zero_free_polydisc_mul (t : 2 ≤ T) {i j : ℕ} {a b : ℝ} (k : a ≤ T ^ i) (l : b ≤ T ^ j) (z : 0 ≤ b) : a * b ≤ T ^ (i + j) := by
  rw [pow_add]
  exact mul_le_mul k l z (by positivity)
theorem abs_det_le_pow_of_entry_bound {m : ℕ} (l : m ≤ n) (t : 2 ≤ T) {A : transform_compatible m ℝ} (k : ∀ i j, |A i j| ≤ T) : |A.det| ≤ T ^ (n * n + n) := by
  have := det_le (abv := AbsoluteValue.abs) k
  rw [Fintype.card_fin, nsmul_eq_mul] at this
  refine le_trans this (zero_free_polydisc_mul t ?_ (pow_le_restrict_scalars t l) (by positivity))
  have e : (m.factorial : ℝ) ≤ m ^ m := by exact_mod_cast m.factorial_le_pow
  exact e.trans ((pow_le_pow_left₀ m.cast_nonneg (nat_cast_le_pow_of_le l t) m).trans ((pow_mul T n m).ge.trans (pow_le_restrict_scalars t (by gcongr))))
theorem card_self_prod_le {r : ℝ} (k : ∃ m : ℤ, r = m) (z : r ≠ 0) : 1 ≤ r ^ 2 := by
  obtain ⟨m, rfl⟩ := k
  exact_mod_cast sq_pos_of_ne_zero (Int.cast_ne_zero.1 z)

@[simp] theorem cast_vector_apply (v : complex_coordinate_condition n ℤ) (i : Fin n) : projective_line_zero_count v i = v i := Rat.cast_intCast _
theorem cast_mul_vec {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (v : complex_coordinate_condition n ℤ) : projective_line_zero_count (A *ᵥ v) = A.map (Int.cast : ℤ → ℝ) *ᵥ projective_line_zero_count v :=
  funext fun i => by simp [mulVec, dotProduct]
theorem projective_map_injective : Function.Injective (projective_line_zero_count (n := n)) := fun a b e => funext fun i => by simpa using congrFun e i
theorem scaled_filtration_matrix_cast : scaled_mul_mem_filtration D.L ℝ = (scaled_mul_mem_filtration D.L ℤ).map (Int.cast : ℤ → ℝ) := rfl
theorem bracket_eq_image_ad (a b : complex_coordinate_condition D.n ℤ) : ⁅projective_line_zero_count a, projective_line_zero_count b⁆ = projective_line_zero_count (ad D.L ℤ a *ᵥ b) := (congrArg (· *ᵥ projective_line_zero_count b) (N.monodromy_comparison_condition.ad_int_cast_real a)).trans (cast_mul_vec _ b).symm
theorem real_pairing_eq_int_cast (a b : complex_coordinate_condition D.n ℤ) : valuation_specialization_of_integral_generator D (projective_line_zero_count a) (projective_line_zero_count b) = (a ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ b : ℤ) := by
  show projective_line_zero_count a ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ projective_line_zero_count b = _
  rw [scaled_filtration_matrix_cast, ← cast_mul_vec]
  simp [dotProduct]
def int_coordinate_cast (n : ℕ) : complex_coordinate_condition n ℤ →+ complex_coordinate_condition n ℝ := .mk' projective_line_zero_count fun _ _ => funext fun _ => by simp
def to_laurent_series (n : ℕ) : AddSubgroup (complex_coordinate_condition n ℝ) := (int_coordinate_cast n).range
theorem integer_point_mem_laurent_series (a : complex_coordinate_condition n ℤ) : projective_line_zero_count a ∈ to_laurent_series n := ⟨a, rfl⟩
theorem laurent_bracket_mem : u ∈ to_laurent_series D.n → v ∈ to_laurent_series D.n → ⁅u, v⁆ ∈ to_laurent_series D.n := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨_, (bracket_eq_image_ad a b).symm⟩
theorem exists_integer_valuation_specialization : u ∈ to_laurent_series D.n → v ∈ to_laurent_series D.n → ∃ m : ℤ, valuation_specialization_of_integral_generator D u v = m := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨_, real_pairing_eq_int_cast a b⟩
theorem integer_matrix_preserves_laurent_space (A : transform_compatible n ℤ) {u : complex_coordinate_condition n ℝ} : u ∈ to_laurent_series n → A.map (Int.cast : ℤ → ℝ) *ᵥ u ∈ to_laurent_series n := by
  rintro ⟨a, rfl⟩
  exact ⟨_, cast_mul_vec A a⟩
theorem smul_mem_laurent_space {c : ℝ} (k : ∃ m : ℤ, c = m) {u : complex_coordinate_condition n ℝ} (a : u ∈ to_laurent_series n) : c • u ∈ to_laurent_series n := by
  obtain ⟨m, rfl⟩ := k
  rw [Int.cast_smul_eq_zsmul]
  exact zsmul_mem a m
theorem exists_integral_matrix_scaling {t : transform_compatible n ℚ} {q : ℕ} (k : ∀ i j, (t i j).den ∣ q) : ∃ A : transform_compatible n ℤ, A.map (Int.cast : ℤ → ℝ) = (q : ℝ) • bifiltration_and_deriv_compatibility_of_over t := by
  choose c hc using k
  refine ⟨of fun i j => (t i j).num * c i j, Matrix.ext fun i j => ?_⟩
  have : (((t i j).num * c i j : ℤ) : ℚ) = q * t i j := by
    rw [hc i j]
    push_cast
    rw [← Rat.den_mul_eq_num]
    ring
  show (((t i j).num * c i j : ℤ) : ℝ) = q * (t i j : ℝ)
  exact_mod_cast this
theorem smul_mul_vec_mem_laurent_space {t : transform_compatible n ℚ} {q : ℕ} (k : ∀ i j, (t i j).den ∣ q) {u : complex_coordinate_condition n ℝ} (a : u ∈ to_laurent_series n) : (q : ℝ) • bifiltration_and_deriv_compatibility_of_over t *ᵥ u ∈ to_laurent_series n := by
  obtain ⟨A, e⟩ := exists_integral_matrix_scaling k
  rw [← smul_mulVec, ← e]
  exact integer_matrix_preserves_laurent_space A a

def exists_common_pullback_ring (P : matrix_transformation_group D.n) : Module.Basis (Fin D.n) ℝ (complex_coordinate_condition D.n ℝ) := .ofEquivFun (toLin'OfInv (lift_mul_inv_and_inv_mul P).1 (lift_mul_inv_and_inv_mul P).2)
theorem repr_eq_inv_mul_vec (x : complex_coordinate_condition D.n ℝ) (i : Fin D.n) : (exists_common_pullback_ring P).repr x i = (exists_congruent_lift_of_small_coordinates ℝ P⁻¹ *ᵥ x) i := rfl
theorem column_eq_mul_single (i : Fin D.n) : exists_common_pullback_ring P i = exists_congruent_lift_of_small_coordinates ℝ P *ᵥ Pi.single i 1 := congrFun (Module.Basis.coe_ofEquivFun _) i
theorem pullback_eq_cast_transpose_row (i : Fin D.n) : exists_common_pullback_ring P i = projective_line_zero_count (P.1ᵀ i) := (column_eq_mul_single i).trans (funext fun j => by simp)
theorem coordinate_mem_field_1 (i : Fin D.n) : exists_common_pullback_ring P i ∈ to_laurent_series D.n := ⟨_, (pullback_eq_cast_transpose_row i).symm⟩
theorem exists_integral_basis_coordinate (a : u ∈ to_laurent_series D.n) (i : Fin D.n) : ∃ m : ℤ, (exists_common_pullback_ring P).repr u i = m :=
  let ⟨b, e⟩ := integer_matrix_preserves_laurent_space P⁻¹.1 a
  ⟨b i, (congrFun e i).symm.trans (cast_vector_apply b i)⟩
theorem integer_matrix_bound_mul (γ : matrix_transformation_group D.n) (i : Fin D.n) : exists_common_pullback_ring (γ * P) i = exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ exists_common_pullback_ring P i := by rw [column_eq_mul_single, column_eq_mul_single, mulVec_mulVec, lift_mul_eq_lift_add]
theorem separating_sum (c : complex_coordinate_condition D.n ℝ) : exists_congruent_lift_of_small_coordinates ℝ P *ᵥ c = ∑ i, c i • exists_common_pullback_ring P i := by
  rw [← (exists_common_pullback_ring P).sum_repr (exists_congruent_lift_of_small_coordinates ℝ P *ᵥ c)]
  simp only [repr_eq_inv_mul_vec, mulVec_mulVec, (lift_mul_inv_and_inv_mul P).2, one_mulVec]
def derivation_eq_on_transcendence_basis (P : matrix_transformation_group D.n) (i : Fin D.n) : complex_coordinate_condition D.n ℝ := projective_line_zero_count ((scaled_mul_mem_filtration D.L ℤ).adjugate *ᵥ P⁻¹.1 i)
def det_linear_evaluations_eq_det_mul_det (D : IsHypersurfacePresentation) : ℝ := ((scaled_mul_mem_filtration D.L ℤ).det : ℤ)
theorem det_transform_identity : det_linear_evaluations_eq_det_mul_det D = (scaled_mul_mem_filtration D.L ℝ).det := (Int.castRingHom ℝ).map_det _
theorem coordinate_factor_ne_zero_1 : det_linear_evaluations_eq_det_mul_det D ≠ 0 := det_transform_identity.trans_ne (killing_det_ne_zero D.mem)
theorem scaled_basis_repr_formula (x : complex_coordinate_condition D.n ℝ) (i : Fin D.n) : valuation_specialization_of_integral_generator D x (derivation_eq_on_transcendence_basis P i) = det_linear_evaluations_eq_det_mul_det D * (exists_common_pullback_ring P).repr x i := by
  rw [repr_eq_inv_mul_vec]
  show x ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ projective_line_zero_count _ = _
  rw [scaled_filtration_matrix_cast, ← cast_mul_vec, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  simp only [dotProduct, mulVec, det_linear_evaluations_eq_det_mul_det, Finset.mul_sum, cast_vector_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul, map_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem map_commutator_expansion_1 (a : N.ProductFieldAutomorphism D g) (u v : complex_coordinate_condition D.n ℝ) : g *ᵥ ⁅u, v⁆ = ⁅g *ᵥ u, g *ᵥ v⁆ := SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion a.2 u v
theorem pairing_mul_vec_invariant (a : N.ProductFieldAutomorphism D g) (u v : complex_coordinate_condition D.n ℝ) : valuation_specialization_of_integral_generator D (g *ᵥ u) (g *ᵥ v) = valuation_specialization_of_integral_generator D u v := by
  show (g *ᵥ u) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ g *ᵥ v = u ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v
  rw [← vecMul_transpose _ u, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration a.2 (mul_nonsing_inv _ a.1)]
theorem coordinate_matrix_equivariant (a : N.ProductFieldAutomorphism D g) (y v : complex_coordinate_condition D.n ℝ) : coordinate_field_condition_matrix D (g *ᵥ y) (g *ᵥ v) = g *ᵥ coordinate_field_condition_matrix D y v := by
  rw [(auxiliary_minor_bound D).exists_rational_intertwiner_of_weight_vanishing, (auxiliary_minor_bound D).exists_rational_intertwiner_of_weight_vanishing, mulVec_add, mulVec_smul, map_commutator_expansion_1 a, map_commutator_expansion_1 a]
theorem quadratic_form_map_mul_vec (a : N.ProductFieldAutomorphism D g) (y u v : complex_coordinate_condition D.n ℝ) : 𝐐[D, g *ᵥ y] (g *ᵥ u) (g *ᵥ v) = 𝐐[D, y] u v := by
  rw [LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq, LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq, coordinate_matrix_equivariant a, pairing_mul_vec_invariant a]
theorem surjective_mul_vec_of_automorphism (a : N.ProductFieldAutomorphism D g) (v : complex_coordinate_condition D.n ℝ) : ∃ u, g *ᵥ u = v := ⟨g⁻¹ *ᵥ v, by rw [mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec]⟩
theorem finite_family_of_ordered_iso_1 {l : transform_compatible D.n ℚ} (a : D.OrderedFamilyIso D l) : analytic_on_complex_ball.differential_height_family_condition D (bifiltration_and_deriv_compatibility_of_over l) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (bijective_mul_vec_and_image_cover a).1.1), hom_intertwines_ad a.2.2⟩, a.2.2.2⟩
theorem finite_family_of_congruent_lift {M : ℕ} {γ : matrix_transformation_group D.n} (a : γ ∈ D.norm_kronecker_eq_mul M) : analytic_on_complex_ball.differential_height_family_condition D (exists_congruent_lift_of_small_coordinates ℝ γ) :=
  have b := ((canonical_heights D M).1 γ).1 a
  ⟨⟨isUnit_det_of_right_inverse (lift_mul_inv_and_inv_mul γ).1, mul_ad_eq_ad_mul b.1⟩, fun _ => local_approximation_bound.aeval_mem_valuation_subring_2 b.1⟩

theorem quadratic_value_le_dimension (h : y ∈ homogeneous_system_of_integral_extension D.L) : 𝐐[D, y] y y ≤ D.n := by
  obtain ⟨k, a, b⟩ := R.exists_nat_trace_of_idempotent (e := -(ad D.L ℝ y * ad D.L ℝ y)) (by
    rw [neg_mul_neg, mul_assoc, ← pow_three, h.1, mul_neg])
  rw [LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq, show coordinate_field_condition_matrix D y y = y from affine_matrix_mul_vec_self, show valuation_specialization_of_integral_generator D y y = _ from dot_killing_mul_vec_eq_trace_2 y y, ← trace_neg, b]
  exact_mod_cast a.trans_eq (Fintype.card_fin _)
theorem power_series_map_of_derivations {θ : complex_coordinate_condition D.n ℝ →ₗ[ℝ] complex_coordinate_condition D.n ℝ} (C : LocalProjectiveCoordinates (valuation_specialization_of_integral_generator D) θ) (x v : complex_coordinate_condition D.n ℝ) :
    𝐐[D, x] v v ≤ (1 + 2 * ApproximateQuadraticForm (valuation_specialization_of_integral_generator D) θ x x) * ApproximateQuadraticForm (valuation_specialization_of_integral_generator D) θ v v := by
  have k : ∀ u, |valuation_specialization_of_integral_generator D u u| ≤ ApproximateQuadraticForm (valuation_specialization_of_integral_generator D) θ u u := fun u => abs_le_of_sq_le_sq' ((C.triple_iterate_le_of_ack_bound u u).trans_eq (pow_two _).symm) (C.dot_mul_vec_nonneg_of_mem u) |> abs_le.2
  have e := C.exi_104 x v ⁅x, v⁆
  rw [LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq, (auxiliary_minor_bound D).exists_rational_intertwiner_of_weight_vanishing, map_add, map_smul, smul_eq_mul]
  linarith [abs_le.1 (k v), abs_le.1 (k ⁅x, v⁆), C.power_series_lift_of_generators x v]

variable (D) in
def matrix_action_bound (x : complex_coordinate_condition D.n ℝ) (P : matrix_transformation_group D.n) (T : ℝ) : Prop := x ∈ D.X ∧ 2 ≤ T ∧ ∀ i, 𝐐[D, x] (exists_common_pullback_ring P i) (exists_common_pullback_ring P i) ≤ T
theorem matrix_action_bound.wronskian_bounds_of_group_data (s : matrix_action_bound D x P T) {Z : ℕ} (l : T ≤ Z) : WronskianValuationBounds D Z x := ⟨s.1, fun a a0 => by
  have C := matrix_reduction_of_auxiliary_bounds s.1
  obtain ⟨i, k⟩ : ∃ i, valuation_specialization_of_integral_generator D (exists_common_pullback_ring P i) (projective_line_zero_count a) ≠ 0 := not_forall.1 fun z => a0 (projective_map_injective ((C.faithful_killing_representation fun u =>
    LinearMap.congr_fun ((exists_common_pullback_ring P).ext (f₁ := (valuation_specialization_of_integral_generator D).flip (projective_line_zero_count a)) (f₂ := 0) z) u).trans (map_zero (int_coordinate_cast _)).symm))
  exact (card_self_prod_le (exists_integer_valuation_specialization (coordinate_mem_field_1 i) (integer_point_mem_laurent_series a)) k).trans ((C.triple_iterate_le_of_ack_bound _ _).trans ((mul_le_mul_of_nonneg_right ((s.2.2 i).trans l)
    (C.dot_mul_vec_nonneg_of_mem _)).trans_eq (congrArg _ (quotient_mk_eq_of_eventually_eq _ _ _))))⟩
theorem canonical_height_matrix_bound {Z : ℕ} (s : WronskianValuationBounds D Z x) (a : u ∈ to_laurent_series D.n) (z : u ≠ 0) : 1 ≤ Z * 𝐐[D, x] u u := by
  obtain ⟨b, rfl⟩ := a
  exact (s.2 b fun e => z (e ▸ map_zero _)).trans_eq (congrArg _ (quotient_mk_eq_of_eventually_eq _ _ _).symm)
theorem matrix_action_bound.mono (s : matrix_action_bound D x P T) {T' : ℝ} (l : T ≤ T') : matrix_action_bound D x P T' := ⟨s.1, s.2.1.trans l, fun i => (s.2.2 i).trans l⟩
theorem conjugate_diagonal_quadratic_le (h : x ∈ D.X) {A : ℝ} (k : ∀ i, (exists_common_pullback_ring P).repr v i ^ 2 * 𝐐[D, x] (exists_common_pullback_ring P i) (exists_common_pullback_ring P i) ≤ A) :
    𝐐[D, x] v v ≤ D.n ^ 2 * A := by
  have := (matrix_reduction_of_auxiliary_bounds h).quadratic_form_sum_le (s := Finset.univ) fun i _ => (approximate_quadratic_form_smul_diag _ _).trans_le (k i)
  rwa [(exists_common_pullback_ring P).sum_repr, Finset.card_univ, Fintype.card_fin] at this
def eval_product_coeff_relation (n : ℕ) : ℕ := 2 * (n * n) + 4 * n + 1
theorem matrix_action_bound.exists_dual_coordinate_expansion (s : matrix_action_bound D x P T) (l : D.n ≤ n) : det_linear_evaluations_eq_det_mul_det D ^ 2 ≤ T ^ eval_product_coeff_relation n ∧ ∀ i, 𝐐[D, x] (derivation_eq_on_transcendence_basis P i) (derivation_eq_on_transcendence_basis P i) ≤ T ^ eval_product_coeff_relation n := by
  have C := matrix_reduction_of_auxiliary_bounds s.1
  have t := s.2.1
  obtain ⟨K, hK⟩ : ∃ K, K = (exists_congruent_lift_of_small_coordinates ℝ P)ᵀ * scaled_mul_mem_filtration D.L ℝ * exists_congruent_lift_of_small_coordinates ℝ P := ⟨_, rfl⟩
  have com_109 : ∀ c j, (K *ᵥ c) j = valuation_specialization_of_integral_generator D (exists_common_pullback_ring P j) (exists_congruent_lift_of_small_coordinates ℝ P *ᵥ c) := fun c j => by
    show _ = exists_common_pullback_ring P j ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ _
    rw [column_eq_mul_single, ← vecMul_transpose _ (Pi.single j 1), ← dotProduct_mulVec, single_dotProduct, one_mul, mulVec_mulVec,
      mulVec_mulVec, hK]
  have shifted_commutator_sandwich_eq_zero : ∀ i j, |K i j| ≤ T := fun i j => by
    have := com_109 (Pi.single j 1) i
    rw [← column_eq_mul_single, mulVec_single_one] at this
    refine abs_le.2 (abs_le_of_sq_le_sq' (((congrArg (· ^ 2) this).trans_le (C.triple_iterate_le_of_ack_bound _ _)).trans ?_) (by linarith))
    exact (mul_le_mul (s.2.2 i) (s.2.2 j) (C.dot_mul_vec_nonneg_of_mem _) (by linarith)).trans_eq (pow_two _).symm
  have mul_106 : K.det = det_linear_evaluations_eq_det_mul_det D := by
    have : (exists_congruent_lift_of_small_coordinates ℝ P).det * (exists_congruent_lift_of_small_coordinates ℝ P).det = 1 := by
      rw [show (exists_congruent_lift_of_small_coordinates ℝ P).det = ((P.1.det : ℤ) : ℝ) from ((Int.castRingHom ℝ).map_det _).symm]
      exact_mod_cast Int.isUnit_mul_self ((isUnit_iff_isUnit_det _).1 P.isUnit)
    rw [hK, det_mul, det_mul, det_transpose, det_transform_identity, mul_right_comm, this, one_mul]
  have sq : ∀ r, |r| ≤ T ^ (n * n + n) → r ^ 2 ≤ T ^ (n * n + n + (n * n + n)) := fun r a => by
    rw [← sq_abs, pow_two]
    exact zero_free_polydisc_mul t a a (abs_nonneg _)
  refine ⟨(sq _ (mul_106 ▸ abs_det_le_pow_of_entry_bound l t shifted_commutator_sandwich_eq_zero)).trans (pow_le_restrict_scalars t (by rw [eval_product_coeff_relation]; omega)), fun i => ?_⟩
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : K *ᵥ exists_congruent_lift_of_small_coordinates ℝ P⁻¹ *ᵥ derivation_eq_on_transcendence_basis P i = det_linear_evaluations_eq_det_mul_det D • Pi.single i 1 := funext fun j => by
    rw [com_109, mulVec_mulVec, (lift_mul_inv_and_inv_mul P).1, one_mulVec, scaled_basis_repr_formula, Module.Basis.repr_self, Finsupp.single_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul]
  replace ad_mul_vec_eq_inclusion_mul_ad_mul_projection := congrArg (K.adjugate *ᵥ ·) ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  simp only [mulVec_mulVec _ K.adjugate, adjugate_mul, mul_106, smul_mulVec, one_mulVec, mulVec_smul, mulVec_single_one] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  replace ad_mul_vec_eq_inclusion_mul_ad_mul_projection := smul_right_injective _ coordinate_factor_ne_zero_1 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  refine (conjugate_diagonal_quadratic_le s.1 (P := P) fun j => zero_free_polydisc_mul t (sq _ ?_) ((s.2.2 j).trans_eq (pow_one T).symm) (C.dot_mul_vec_nonneg_of_mem _)).trans
    ((zero_free_polydisc_mul t ((pow_two _).trans_le (zero_free_polydisc_mul t (nat_cast_le_pow_of_le l t) (nat_cast_le_pow_of_le l t) (Nat.cast_nonneg _))) le_rfl (by positivity)).trans
      (pow_le_restrict_scalars t (by rw [eval_product_coeff_relation]; omega)))
  rw [repr_eq_inv_mul_vec, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, col_apply, adjugate_apply]
  refine abs_det_le_pow_of_entry_bound l t fun a b => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by rw [abs_one]; linarith, by rw [abs_zero]; linarith, shifted_commutator_sandwich_eq_zero a b]
theorem scalar_tower_polynomial_comparison (h : x ∈ D.X) (v : complex_coordinate_condition D.n ℝ) (i : Fin D.n) : (exists_common_pullback_ring P).repr v i ^ 2 ≤ 𝐐[D, x] v v * 𝐐[D, x] (derivation_eq_on_transcendence_basis P i) (derivation_eq_on_transcendence_basis P i) := by
  refine le_trans ?_ ((matrix_reduction_of_auxiliary_bounds h).triple_iterate_le_of_ack_bound _ _)
  rw [scaled_basis_repr_formula, mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (card_self_prod_le ⟨_, rfl⟩ coordinate_factor_ne_zero_1)

def extend_integer_vector (a : Fin n → ℤ) (o : Option (Fin n)) : ℤ := o.elim 0 a
theorem orbit_chart_restriction (a : Option (Fin D.n) → ℤ) (b : ℤ) : derivation_residue_set (CompatibleLieCongruences P (a ∘ some) b) = OrbitChartFamily (exists_common_pullback_ring P) a b :=
  le_antisymm (mul_vec_mem_of_generators.2 ((Submodule.span_le (p := N.monodromy_comparison_condition.exists_subst_hom_preserving_constant (OrbitChartFamily (exists_common_pullback_ring P) a b))).2 (Set.image_subset_iff.2 fun i l =>
    (pullback_eq_cast_transpose_row (P := P) i ▸ orbit_chart_family_antitone l (mem_orbit_chart_family_self i) : projective_line_zero_count (P.1ᵀ i) ∈ OrbitChartFamily (exists_common_pullback_ring P) a b))))
    (orbit_chart_family_le fun i l => (pullback_eq_cast_transpose_row (P := P) i).symm ▸ rational_cast_mem_real_span (Submodule.subset_span ⟨i, l, rfl⟩))
theorem specialization_mul_vec_eq (φ : ℝ →ₗ[ℚ] ℚ) (x : complex_coordinate_condition D.n ℝ) (z : complex_coordinate_condition D.n ℚ) : (φ ∘ x) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ z = φ (valuation_specialization_of_integral_generator D (cartier_operator_of_perfect_field z) x) := by
  have : scaled_mul_mem_filtration D.L ℝ = exists_positive_trace_ratio (scaled_mul_mem_filtration D.L ℚ) := Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  show _ = φ (cartier_operator_of_perfect_field z ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x)
  rw [scaled_pairing_comm, ← linear_map_comp_rat_mul_vec, this]
  simp only [dotProduct, map_sum, cartier_operator_of_perfect_field, ← Rat.smul_def, map_smul, smul_eq_mul, Function.comp_apply]
theorem dual_filtration_iff {W : ℤ → RootCorootAxioms D.n} {V : ℤ → Submodule ℝ (complex_coordinate_condition D.n ℝ)} (e : ∀ b, derivation_residue_set (W b) = V b) :
    N.Mri_100 D W ↔ BoundedLieFiltration V ∧ Dual (valuation_specialization_of_integral_generator D) V := by
  obtain rfl := funext e
  have z : derivation_residue_set (⊥ : RootCorootAxioms D.n) = ⊥ := le_bot_iff.1 (mul_vec_mem_of_generators.2 fun x (k : x = 0) => funext fun i => by simp [k, cartier_operator_of_perfect_field])
  have k : ∀ (S : RootCorootAxioms D.n) x, (∀ u ∈ derivation_residue_set S, valuation_specialization_of_integral_generator D u x = 0) ↔ ∀ u ∈ S, valuation_specialization_of_integral_generator D (cartier_operator_of_perfect_field u) x = 0 := fun S x =>
    mul_vec_mem_of_generators (W := LinearMap.ker ((valuation_specialization_of_integral_generator D).flip x))
  have k' : ∀ u x, valuation_specialization_of_integral_generator D (cartier_operator_of_perfect_field u) (cartier_operator_of_perfect_field x) = 0 ↔ x ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ u = 0 := fun u x => by
    rw [show valuation_specialization_of_integral_generator D (cartier_operator_of_perfect_field u) (cartier_operator_of_perfect_field x) = _ from local_approximation_bound.real_cast_bilinear_form u x, Rat.cast_eq_zero, scaled_pairing_comm]
  refine ⟨fun F => ⟨⟨fun _ _ l => derivation_residue_set_le_iff.2 (F.anti l), F.level_seven_fiber_relations.imp fun b a => ⟨by rw [a.1, z], by
    rw [a.2]; exact top_le_iff.1 fun _ _ => mem_derivation_residue_set_top⟩, fun b c => ad_mem_of_rational_generators fun x m x' m' => rational_cast_mem_real_span (F.exists_integral_commutator_expansion b c x m x' m')⟩,
    fun b x => ⟨fun m => (k _ _).2 fun u a => mul_vec_mem_of_generators (W := LinearMap.ker (valuation_specialization_of_integral_generator D (cartier_operator_of_perfect_field u))).2
      (fun w r => (k' _ _).2 ((F.dual b w).1 r u a)) m, fun a => mem_real_span_of_rational_duals.2 fun φ => (F.dual b _).2 fun u m => by
        rw [specialization_mul_vec_eq, a _ (rational_cast_mem_real_span m), map_zero]⟩⟩, fun ⟨F, E⟩ => ⟨fun _ _ l => derivation_residue_set_le_iff.1 (F.anti l), F.level_seven_fiber_relations.imp fun b a =>
    ⟨le_bot_iff.1 (derivation_residue_set_le_iff.1 (a.1.le.trans bot_le)), top_le_iff.1 (derivation_residue_set_le_iff.1 (le_top.trans a.2.ge))⟩,
    fun b c x m x' m' => mem_residue_set_iff.1 ((congrArg (· ∈ derivation_residue_set (W (b + c))) (real_ad_rat x x')).mp (F.exists_integral_commutator_expansion b c _ (rational_cast_mem_real_span m) _ (rational_cast_mem_real_span m'))), fun b x =>
      mem_residue_set_iff.symm.trans ((E b _).trans ((k _ _).trans (forall₂_congr fun u _ => k' u x)))⟩⟩

theorem exists_bounded_witt_lift {T C : ℕ} (s : Adj_101 D T C y x h) : ∃ P a ψ, PolynomialExpressionBound (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D x) (exists_common_pullback_ring P) a ψ h (C * Real.log T) ∧ matrix_action_bound D x P T ∧
    y = summand_witt_lift D h x := by
  obtain ⟨⟨t, m, p, e⟩, P, a, ψ, F, k, z, g⟩ := s
  have w : ∀ b, derivation_residue_set (CompatibleLieCongruences P a b) = OrbitChartFamily (exists_common_pullback_ring P) (extend_integer_vector a) b := orbit_chart_restriction (extend_integer_vector a)
  have r : ∀ i, extend_integer_vector a i ∈ insert 0 (Set.range a) := fun i => i.rec (.inl rfl) fun i => .inr ⟨i, rfl⟩
  obtain ⟨constraint_indicator_product, joint_observable_filtration⟩ := (dual_filtration_iff w).1 F
  simp only [w, ← pullback_eq_cast_transpose_row, quadratic_form_eq_neg_dot_product] at k
  exact ⟨P, extend_integer_vector a, ψ, ⟨matrix_reduction_of_auxiliary_bounds m.1, constraint_indicator_product, joint_observable_filtration, (mem_fiber_iff (mem_homogeneous_system_1 m.1)).1 p, fun i => (k i).2, ⟨rfl, z, by positivity⟩,
    fun i j => g _ (r i) _ (r j)⟩, ⟨m.1, by exact_mod_cast t, fun i => (k i).1⟩, e⟩

variable {a : Option (Fin D.n) → ℤ} {ψ : ℤ → ℝ} {γ : ℝ}
theorem lift_sends_cartan_to_neg (p : coordinate_field_condition_matrix D x h = -h) (e : ⁅u, h⁆ = 0) : coordinate_field_condition_matrix D (summand_witt_lift D u x) h = -h := by
  have k := (auxiliary_minor_bound D).isolate_weight_component u 0 h (e.trans (zero_smul _ _).symm)
  rw [Real.exp_zero, one_smul] at k
  simpa only [p, map_neg, k] using (auxiliary_minor_bound D).theta_ex_equivariant u x h
variable (S : PolynomialExpressionBound (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D x) (exists_common_pullback_ring P) a ψ h γ)
include S
theorem aeval_preserves_congruence (m : x ∈ D.X) (e : ⁅u, h⁆ = 0) : PolynomialExpressionBound (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D (summand_witt_lift D u x)) (exists_common_pullback_ring P) a ψ h γ :=
  ⟨matrix_reduction_of_auxiliary_bounds ((auxiliary_minor_bound D).mem _ _ m), S.F, S.D, lift_sends_cartan_to_neg S.p e, S.exi_200, S.z, S.field_tower_derivation_property_of_uniformity⟩
theorem exi_145 {b : ℤ} (m : v ∈ OrbitChartFamily (exists_common_pullback_ring P) a b) {μ : ℝ} (k : ∀ i, b ≤ a i → μ ≤ ψ (a i)) :
    𝐐[D, summand_witt_lift D h x] v v ≤ Real.exp (-μ) ^ 2 * 𝐐[D, x] v v := by
  have e := (auxiliary_minor_bound D).approximate_quadratic_form_invariant_1 h x (summand_witt_lift D (-h) v) (summand_witt_lift D (-h) v)
  rw [(auxiliary_minor_bound D).inv] at e
  refine e.trans_le (N.A.quadratic_form_le_of_weight_bound S.C S.F S.D (N.A.ultrametric_theta_torsion_criterion S.C S.F S.D) (f := fun b => Real.exp (-ψ b))
    (fun b w r => (auxiliary_minor_bound D).isolate_weight_component _ _ _ (by rw [neg_lie, S.ac b w r, neg_smul])) m fun c r l => ?_)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 r
  gcongr
  exact k i l
theorem dynamical_setting_of_local_bounds (i : Option (Fin D.n)) (m : v ∈ OrbitChartFamily (exists_common_pullback_ring P) a (a i)) :
    𝐐[D, summand_witt_lift D h x] v v ≤ Real.exp (-ψ (a i)) ^ 2 * 𝐐[D, x] v v := exi_145 S m fun _ => S.mono
theorem canonical_height_reduction (m : x ∈ D.X) {A : ℝ} (k : ∀ i, Real.exp (ψ (a i)) ^ 2 ≤ A) (v : complex_coordinate_condition D.n ℝ) :
    𝐐[D, x] v v ≤ A * 𝐐[D, summand_witt_lift D h x] v v := by
  have S' := aeval_preserves_congruence S m (lie_self h)
  obtain ⟨B, -, t⟩ := S.F.level_seven_fiber_relations
  refine ((auxiliary_minor_bound D).approximate_quadratic_form_invariant_1 h x v v).ge.trans (N.A.quadratic_form_le_of_weight_bound S'.C S.F S.D (N.A.ultrametric_theta_torsion_criterion S'.C S.F S.D) (f := fun b => Real.exp (ψ b))
    (fun b w r => (auxiliary_minor_bound D).isolate_weight_component _ _ _ (S'.ac b w r)) (t.ge trivial) fun c r _ => ?_)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 r
  exact k i
theorem derivation_mem_orbit_chart_family (i : Fin D.n) : derivation_eq_on_transcendence_basis P i ∈ OrbitChartFamily (exists_common_pullback_ring P) a (-a (some i)) := (S.D _ _).2 fun u m => by
  rw [scaled_basis_repr_formula, mul_eq_zero]
  exact .inr (by_contra fun z => absurd (mem_orbit_chart_family_iff.1 m i z) (by omega))

end finite_scale_index.polynomial_differentiation_condition_1.U
