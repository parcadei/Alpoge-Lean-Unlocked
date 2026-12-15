import P.LieWordBoundOfInjectiveSumElim_M13999

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.U
open Matrix finite_scale_index.L
open W (bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation rational_matrix_bound_2 WronskianValuationBounds ThetaLevelHypotheses SubspaceDivisorData GermExpressionBound valuative_differential_condition)
open N.A (ApproximateQuadraticForm LocalProjectiveCoordinates BoundedLieFiltration Dual OrbitChartFamily PolynomialExpressionBound transfer_invariant_valuation_predicate mem_orbit_chart_family_iff orbit_chart_family_le orbit_chart_family_antitone mem_orbit_chart_family_self approximate_quadratic_form_smul_diag)
open N.monodromy_comparison_condition (valuation_specialization_of_integral_generator coordinate_field_condition_matrix summand_witt_lift matrix_family_regular_at quotient_mk_eq_of_eventually_eq exists_image_pair_of_cartier)
open scoped N.monodromy_comparison_condition
variable {n : ℕ} {D : IsHypersurfacePresentation} {x u : complex_coordinate_condition D.n ℝ} {P : matrix_transformation_group D.n} {T : ℝ}

theorem int_cast_dot_product (a b : complex_coordinate_condition n ℤ) : ((a ⬝ᵥ b : ℤ) : ℝ) = projective_line_zero_count a ⬝ᵥ projective_line_zero_count b := by simp [dotProduct]
theorem row {F : complex_coordinate_condition D.n ℝ →ₗ[ℝ] ℝ} {r : complex_coordinate_condition D.n ℤ} (h : ∀ j, F (exists_common_pullback_ring P j) = r j) (c : complex_coordinate_condition D.n ℝ) : projective_line_zero_count r ⬝ᵥ c = F (exists_congruent_lift_of_small_coordinates ℝ P *ᵥ c) := by
  simp only [separating_sum, map_sum, map_smul, h, dotProduct, cast_vector_apply, smul_eq_mul, mul_comm]
theorem matrix_bound_of_compatible_representation (m : x ∈ D.X) {ι : Type} [Fintype ι] {v : ι → complex_coordinate_condition D.n ℝ} {A : ℝ} (h : ∀ j, 𝐐[D, x] (v j) (v j) ≤ A)
    (k : u ∈ Submodule.span ℝ (Set.range v)) : ∃ c : ι → ℤ,
      𝐐[D, x] (∑ j, (c j : ℝ) • v j - u) (∑ j, (c j : ℝ) • v j - u) ≤ Fintype.card ι ^ 2 * A := by
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 k
  refine ⟨fun j => ⌊t j⌋, ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine (matrix_reduction_of_auxiliary_bounds m).quadratic_form_sum_le fun j _ => ?_
  rw [← sub_smul, approximate_quadratic_form_smul_diag]
  exact (mul_le_of_le_one_left ((matrix_reduction_of_auxiliary_bounds m).dot_mul_vec_nonneg_of_mem _) (by nlinarith [Int.floor_le (t j), Int.lt_floor_add_one (t j)])).trans (h j)
theorem matrix_action_bound.analytic_growth_bound_of_local_estimates (s : matrix_action_bound D x P T) (h : 𝐐[D, x] u u ≤ T) (i : Fin D.n) {m : ℤ} (e : valuation_specialization_of_integral_generator D (exists_common_pullback_ring P i) u = m) : |m| ≤ ⌈T⌉₊ := by
  have k := abs_le.2 (abs_le_of_sq_le_sq' (((matrix_reduction_of_auxiliary_bounds s.1).triple_iterate_le_of_ack_bound _ _).trans (zero_free_polydisc_mul s.2.1 (s.tendsto_of_flat_valuation_transfer i) (h.trans_eq (pow_one T).symm)
    ((matrix_reduction_of_auxiliary_bounds s.1).dot_mul_vec_nonneg_of_mem _))) (by linarith [s.2.1]))
  rw [e] at k
  exact_mod_cast k.trans (Nat.le_ceil T)

variable (D) in
def bounded_linear_family (x : complex_coordinate_condition D.n ℝ) (B : ℝ) {ι : Type} (A : ι → complex_coordinate_condition D.n ℝ →ₗ[ℝ] complex_coordinate_condition D.n ℝ) (v : Fin D.n → complex_coordinate_condition D.n ℝ) : Prop :=
  (∀ j, v j ∈ to_laurent_series D.n ∧ 𝐐[D, x] (v j) (v j) ≤ B ∧ ∀ a, A a (v j) = 0) ∧
  (∀ u, (∀ a, A a u = 0) → u ∈ Submodule.span ℝ (Set.range v)) ∧ ((∀ u, (∀ a, A a u = 0) → valuation_specialization_of_integral_generator D u u = 0 → u = 0) →
    ∃ N : ℕ, 0 < N ∧ N ≤ B ∧ ∀ a : complex_coordinate_condition D.n ℤ, ∃ b : complex_coordinate_condition D.n ℤ, (∀ i, A i (projective_line_zero_count b) = 0) ∧
      ∀ u, (∀ i, A i u = 0) → valuation_specialization_of_integral_generator D ((N : ℝ) • projective_line_zero_count a - projective_line_zero_count b) u = 0)

theorem derivation_constraint_of_nonsingular_jacobian (z : power_series_evaluation_valuation_condition) (n : ℕ) : ∃ c : ℕ, ∀ (D : IsHypersurfacePresentation) x P (T : ℝ) (ι : Type) (A : ι → complex_coordinate_condition D.n ℝ →ₗ[ℝ] complex_coordinate_condition D.n ℝ), D.n ≤ n → matrix_action_bound D x P T →
    (∀ a i, A a (exists_common_pullback_ring P i) ∈ to_laurent_series D.n ∧ 𝐐[D, x] (A a (exists_common_pullback_ring P i)) (A a (exists_common_pullback_ring P i)) ≤ T) → ∃ v, bounded_linear_family D x (T ^ c) A v := by
  choose c z using z
  obtain ⟨c', hc⟩ := ((Set.finite_Iic n).image c).bddAbove
  refine ⟨n + n + (3 * c' + 3 * c' + 1), fun D x P T ι A l s h => ?_⟩
  have t := s.2.1
  have C := matrix_reduction_of_auxiliary_bounds s.1
  have b : (⌈T⌉₊ + 2 : ℝ) ^ c D.n ≤ T ^ (3 * c') := (pow_le_pow_left₀ (by positivity) (show _ ≤ T ^ 3 by
    nlinarith [Nat.ceil_lt_add_one (show 0 ≤ T by linarith), pow_le_pow_left₀ zero_le_two t 2]) _).trans
      ((pow_mul T 3 _).ge.trans (pow_le_restrict_scalars t (Nat.mul_le_mul_left _ (hc ⟨_, l, rfl⟩))))
  choose r hr using fun a i j => exists_integer_valuation_specialization (coordinate_mem_field_1 (P := P) i) (h a j).1
  choose K hK using fun i j => exists_integer_valuation_specialization (coordinate_mem_field_1 (P := P) i) (coordinate_mem_field_1 (P := P) j)
  have com_109 : ∀ c, (∀ q ∈ Set.range (Function.uncurry r), projective_line_zero_count q ⬝ᵥ c = 0) ↔ ∀ a, A a (exists_congruent_lift_of_small_coordinates ℝ P *ᵥ c) = 0 := fun c => by
    rw [Set.forall_mem_range, Prod.forall]
    refine forall_congr' fun a => ?_
    simp only [Function.uncurry_apply_pair, fun i => row (F := valuation_specialization_of_integral_generator D (exists_common_pullback_ring P i) ∘ₗ A a) (hr a i) c, LinearMap.comp_apply]
    exact ⟨fun k => C.faithful_killing_representation (LinearMap.congr_fun ((exists_common_pullback_ring P).ext (f₁ := (valuation_specialization_of_integral_generator D).flip _) (f₂ := 0) k)), fun k i => by rw [k, map_zero]⟩
  have shifted_commutator_sandwich_eq_zero : ∀ c, (∀ q ∈ Set.range (Function.uncurry r), q ⬝ᵥ c = 0) ↔ ∀ a, A a (exists_congruent_lift_of_small_coordinates ℝ P *ᵥ projective_line_zero_count c) = 0 := fun c => by
    simp only [← com_109, ← int_cast_dot_product, Int.cast_eq_zero]
  have mul_106 : ∀ a b, a ⬝ᵥ of K *ᵥ b = 0 ↔ valuation_specialization_of_integral_generator D (exists_congruent_lift_of_small_coordinates ℝ P *ᵥ projective_line_zero_count a) (exists_congruent_lift_of_small_coordinates ℝ P *ᵥ projective_line_zero_count b) = 0 := fun a b => by
    rw [← Int.cast_eq_zero (α := ℝ), dotProduct_comm, int_cast_dot_product, row (P := P) (r := of K *ᵥ b) (F := (valuation_specialization_of_integral_generator D).flip (exists_congruent_lift_of_small_coordinates ℝ P *ᵥ projective_line_zero_count b)) fun i =>
      (row (hK i) _).symm.trans (int_cast_dot_product _ _).symm, LinearMap.flip_apply]
  have e : ∀ u, exists_congruent_lift_of_small_coordinates ℝ P *ᵥ exists_congruent_lift_of_small_coordinates ℝ P⁻¹ *ᵥ u = u := fun u => by rw [mulVec_mulVec, (lift_mul_inv_and_inv_mul P).1, one_mulVec]
  have e' : ∀ u, exists_congruent_lift_of_small_coordinates ℝ P⁻¹ *ᵥ exists_congruent_lift_of_small_coordinates ℝ P *ᵥ u = u := fun u => by rw [mulVec_mulVec, (lift_mul_inv_and_inv_mul P).2, one_mulVec]
  obtain ⟨v, v1, v2, v3⟩ := z D.n ⌈T⌉₊ (Set.range (Function.uncurry r)) (Set.forall_mem_range.2 fun p j =>
    s.analytic_growth_bound_of_local_estimates (h p.1 j).2 p.2 (hr p.1 p.2 j))
  have sp : ∀ u, (∀ a, A a u = 0) → u ∈ Submodule.span ℝ (Set.range fun j => exists_congruent_lift_of_small_coordinates ℝ P *ᵥ projective_line_zero_count (v j)) := fun u k => by
    obtain ⟨t, q⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (v2 (exists_congruent_lift_of_small_coordinates ℝ P⁻¹ *ᵥ u) ((com_109 _).2 (by rwa [e])))
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨t, by simpa only [e, mulVec_sum, mulVec_smul] using congrArg (exists_congruent_lift_of_small_coordinates ℝ P *ᵥ ·) q⟩
  have or : ∀ w, (∀ j, w ⬝ᵥ of K *ᵥ v j = 0) → ∀ u, (∀ a, A a u = 0) → valuation_specialization_of_integral_generator D (exists_congruent_lift_of_small_coordinates ℝ P *ᵥ projective_line_zero_count w) u = 0 := fun w q u k =>
    (Submodule.span_le (p := LinearMap.ker (valuation_specialization_of_integral_generator D _))).2 (Set.range_subset_iff.2 fun j => (mul_106 _ _).1 (q j)) (sp u k)
  refine ⟨_, fun j => ⟨integer_matrix_preserves_laurent_space _ (integer_point_mem_laurent_series _), (conjugate_diagonal_quadratic_le s.1 (P := P) fun i => zero_free_polydisc_mul t ?_ (s.tendsto_of_flat_valuation_transfer i) (C.dot_mul_vec_nonneg_of_mem _)).trans
    (zero_free_polydisc_mul t (sq_le_pow_add_of_le_pow t (Nat.cast_nonneg _) (nat_cast_le_pow_of_le l t)) le_rfl (by positivity)), (shifted_commutator_sandwich_eq_zero _).1 (v1 j).2⟩, sp, fun nd => ?_⟩
  · rw [repr_eq_inv_mul_vec, e', cast_vector_apply, ← sq_abs]
    exact sq_le_pow_add_of_le_pow t (abs_nonneg _) (le_trans (by exact_mod_cast (v1 j).1 i) b)
  obtain ⟨N, n0, n1, q⟩ := v3 (of K) (fun i j => s.analytic_growth_bound_of_local_estimates (s.2.2 j) i (hK i j)) (Matrix.ext fun i j => Int.cast_injective (α := ℝ)
    ((hK j i).symm.trans ((C.symm _ _).trans (hK i j)))) fun w a o => projective_map_injective (by
      rw [← e' (projective_line_zero_count w), nd _ ((shifted_commutator_sandwich_eq_zero w).1 a) (or w o _ ((shifted_commutator_sandwich_eq_zero w).1 a)), mulVec_zero]
      exact (map_zero (int_coordinate_cast _)).symm)
  refine ⟨N, n0, le_trans (by exact_mod_cast n1) (b.trans (pow_le_restrict_scalars t (by omega))), fun a => ?_⟩
  obtain ⟨b, evr_100, blm_100⟩ := q (P⁻¹.1 *ᵥ a)
  refine ⟨P.1 *ᵥ b, by simpa only [cast_mul_vec] using (shifted_commutator_sandwich_eq_zero b).1 evr_100, fun u k => ?_⟩
  have := or _ blm_100 u k
  rwa [show projective_line_zero_count (N • P⁻¹.1 *ᵥ a - b) = (N : ℝ) • projective_line_zero_count (P⁻¹.1 *ᵥ a) - projective_line_zero_count b from funext fun i => by simp, mulVec_sub, mulVec_smul,
    cast_mul_vec, e, ← cast_mul_vec] at this

theorem local_bound_matrix_image (z : power_series_evaluation_valuation_condition) (n j : ℕ) : ∃ c : ℕ, ∀ (D : IsHypersurfacePresentation) x P (T : ℝ) (ι : Type) (A : ι → complex_coordinate_condition D.n ℝ →ₗ[ℝ] complex_coordinate_condition D.n ℝ), D.n ≤ n → matrix_action_bound D x P T →
    (∀ a i, A a (exists_common_pullback_ring P i) ∈ to_laurent_series D.n ∧ 𝐐[D, x] (A a (exists_common_pullback_ring P i)) (A a (exists_common_pullback_ring P i)) ≤ T ^ (j + 1)) → ∃ v, bounded_linear_family D x (T ^ c) A v :=
  let ⟨c, h⟩ := derivation_constraint_of_nonsingular_jacobian z n
  ⟨(j + 1) * c, fun D x P T ι A l s k => pow_mul T _ c ▸ h D x P _ ι A l
    (s.mono (le_self_pow₀ (by linarith [s.2.1]) j.succ_ne_zero)) k⟩

theorem exists_nonzero_specialization_factor {B B' : ℝ} {w x' : complex_coordinate_condition D.n ℝ} {c v : Fin D.n → complex_coordinate_condition D.n ℝ} (m : x' ∈ D.X) (shifted_commutator_sandwich_eq_zero : bounded_linear_family D x B (fun _ : Unit => N.A.ad w) c)
    (mul_106 : bounded_linear_family D x B' (fun j => N.A.ad (c j)) v) (e : ⁅w, x'⁆ = 0) (h : ∀ u : complex_coordinate_condition D.n ℝ, ⁅w, u⁆ = 0 → ⁅x', u⁆ = 0) :
    D.sd x' = 0 ∧ ∃ N : ℕ, N ≤ B' ∧ D.BoundedCoefficientFamily x' N := by
  have C := matrix_reduction_of_auxiliary_bounds m
  obtain ⟨S, hS⟩ : ∃ S : Submodule ℝ (complex_coordinate_condition D.n ℝ), ∀ u, u ∈ S ↔ ∀ j, N.A.ad (c j) u = 0 :=
    ⟨⨅ j, LinearMap.ker (N.A.ad (c j)), fun u => by simp only [Submodule.mem_iInf, LinearMap.mem_ker]⟩
  have sk : ∀ {a b : complex_coordinate_condition D.n ℝ}, ⁅a, b⁆ = 0 → ⁅b, a⁆ = 0 := fun q => by rw [← lie_skew, q, neg_zero]
  have a1 : ∀ u ∈ S, ∀ u' : complex_coordinate_condition D.n ℝ, ⁅w, u'⁆ = 0 → ⁅u, u'⁆ = 0 := fun u a u' b =>
    (Submodule.span_le (p := LinearMap.ker (N.A.ad u))).2 (Set.range_subset_iff.2 fun j => sk ((hS u).1 a j)) (shifted_commutator_sandwich_eq_zero.2.1 u' fun _ => b)
  have a2 : ∀ a ∈ N.monodromy_comparison_condition.exists_subst_hom_preserving_constant S, ∀ b ∈ N.monodromy_comparison_condition.exists_subst_hom_preserving_constant S, ad D.L ℚ a *ᵥ b = 0 := fun a p b q => funext fun i => Rat.cast_eq_zero.1
    (congrFun ((real_ad_rat a b).symm.trans (a1 _ p _ (sk (a1 _ q w (lie_self w))))) i)
  have a3 : D.SmallRangeSequence (N.monodromy_comparison_condition.exists_subst_hom_preserving_constant S) x' := ⟨m, fun a p b q => a2 a p b q ▸ zero_mem _, Submodule.span_le.2 (Set.range_subset_iff.2 fun j => by
    obtain ⟨⟨a, r⟩, -, q⟩ := mul_106.1 j
    rw [← r] at q ⊢
    exact rational_cast_mem_real_span ((hS _).2 q)) (mul_106.2.1 x' fun j => sk (h _ ((shifted_commutator_sandwich_eq_zero.1 j).2.2 ())))⟩
  obtain ⟨N, n0, n1, q⟩ := mul_106.2.2 fun u a b => C.scalar_eq_zero_of_zero_map (by
    rw [LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq, (auxiliary_minor_bound D).exists_rational_intertwiner_of_weight_vanishing, sk (a1 u ((hS u).2 a) _ e), lie_zero, smul_zero, add_zero, b, neg_zero])
  refine ⟨?_, N, n1, _, a3, fun a p b q => a2 a p b q ▸ zero_mem _, n0, fun a => (q a).imp fun b r => ⟨(hS _).2 r.1, fun u p => ?_⟩⟩
  · rw [IsHypersurfacePresentation.sd, IsHypersurfacePresentation.dyadic_quadratic_valuation_bound, Submodule.finrank_eq_zero.2 (le_bot_iff.1 fun u a => ?_)]
    have := ad_sq_eq_neg m a.2
    rw [show ad D.L ℝ x' *ᵥ u = 0 from sk (a1 u (mul_vec_mem_of_generators.2 (fun _ p => (sInf_le a3.2 : D.subobject_of_weighted_submodule x' ≤ _) p) a.1) _ e), mulVec_zero] at this
    exact neg_eq_zero.1 this.symm
  · have := r.2 _ ((hS _).1 p)
    rw [show (N : ℝ) • projective_line_zero_count a - projective_line_zero_count b = cartier_operator_of_perfect_field ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) from funext fun i => by simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]] at this
    exact Rat.cast_eq_zero.1 ((local_approximation_bound.real_cast_bilinear_form _ _).symm.trans this)

theorem finite_condition_of_valuation (w : adjoint_differential_measure_condition) (z : power_series_evaluation_valuation_condition) (Z : bounded_relation_of_valuation_cover) : differential_valuation_condition_5 := fun n => by
  obtain ⟨c, w⟩ := exists_matrix_action_bound w n
  obtain ⟨ζ, -, Z⟩ := Z n
  obtain ⟨c1, map_zeta_ratio_inv_action⟩ := local_bound_matrix_image z n 4
  obtain ⟨c2, determinant_product_equations_of_fintype⟩ := local_bound_matrix_image z n (2 + (ζ + (n + n + c1)) + (2 + (ζ + (n + n + c1))) + n + 1 + 1)
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, unit_equation_ratio_height_le⟩ := local_bound_matrix_image z n c2
  refine ⟨c * (n + 4 + curve_point_vanishing_of_fiber_hypotheses), fun D X l s d B α x constantZero_1 h k => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  obtain ⟨P, S⟩ := w B x k
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have evr_100 : (1 : ℝ) ≤ B := Nat.one_le_cast.2 constantZero_1
  have tb : (B : ℝ) ≤ ((X + B + 2) ^ c) ^ 1 := by
    linarith [pow_one ((X + B + 2 : ℝ) ^ c), le_self_pow₀ (show (1 : ℝ) ≤ X + B + 2 by linarith) c0.ne']
  have fin : ((X + B + 2 : ℝ) ^ c) ^ (n + 4 + curve_point_vanishing_of_fiber_hypotheses) = ((X + B + 2) ^ (c * (n + 4 + curve_point_vanishing_of_fiber_hypotheses)) : ℕ) := by rw [← pow_mul]; norm_cast
  generalize (X + B + 2 : ℝ) ^ c = T at S tb fin
  have t := S.2.1
  have C := matrix_reduction_of_auxiliary_bounds S.1
  choose q q0 bracket_quadratic_form_le exi_145 using fun i => (h i).2.1
  have r := fun i => finite_family_of_ordered_iso_1 (h i).1
  have e : ∀ i, bifiltration_and_deriv_compatibility_of_over (α i) *ᵥ x = x := fun i => (h i).2.2
  have fx : ∀ i u, ((q i : ℝ) • ((bifiltration_and_deriv_compatibility_of_over (α i)).mulVecLin - LinearMap.id) : complex_coordinate_condition D.n ℝ →ₗ[ℝ] complex_coordinate_condition D.n ℝ) u = 0 ↔ bifiltration_and_deriv_compatibility_of_over (α i) *ᵥ u = u := fun i u => by
    show (q i : ℝ) • (bifiltration_and_deriv_compatibility_of_over (α i) *ᵥ u - u) = 0 ↔ _
    rw [smul_eq_zero_iff_right (Nat.cast_ne_zero.2 (q0 i).ne'), sub_eq_zero]
  obtain ⟨v, v1, v2, -⟩ := map_zeta_ratio_inv_action D x P T _ (fun i => (q i : ℝ) • ((bifiltration_and_deriv_compatibility_of_over (α i)).mulVecLin - LinearMap.id)) l S fun i j => by
    show (q i : ℝ) • (bifiltration_and_deriv_compatibility_of_over (α i) *ᵥ exists_common_pullback_ring P j - exists_common_pullback_ring P j) ∈ _ ∧ 𝐐[D, x] ((q i : ℝ) • (bifiltration_and_deriv_compatibility_of_over (α i) *ᵥ exists_common_pullback_ring P j - exists_common_pullback_ring P j)) ((q i : ℝ) • _) ≤ _
    have := quadratic_form_map_mul_vec (r i).1 x (exists_common_pullback_ring P j) (exists_common_pullback_ring P j)
    have a := zero_free_polydisc_add t (S.tendsto_of_flat_valuation_transfer j) (S.tendsto_of_flat_valuation_transfer j)
    rw [e] at this
    exact ⟨smul_sub (q i : ℝ) _ (exists_common_pullback_ring P j) ▸ sub_mem (smul_mul_vec_mem_laurent_space (exi_145 i) (coordinate_mem_field_1 j)) (smul_mem_laurent_space ⟨q i, rfl⟩ (coordinate_mem_field_1 j)), (approximate_quadratic_form_smul_diag _ _).trans_le
      ((zero_free_polydisc_mul t (sq_le_pow_add_of_le_pow t (q i).cast_nonneg ((Nat.cast_le.2 (bracket_quadratic_form_le i)).trans tb)) ((C.quadratic_sub_le _ _).trans
        (by linarith [zero_free_polydisc_add t a a] : _ ≤ T ^ (1 + 1 + 1))) (C.dot_mul_vec_nonneg_of_mem _)).trans (pow_le_restrict_scalars t (by omega)))⟩
  simp only [fx] at v1 v2
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 2 + (ζ + (n + n + c1)) := ⟨_, rfl⟩
  rw [← hρ] at determinant_product_equations_of_fintype
  obtain ⟨μ, a1⟩ := matrix_bound_of_compatible_representation S.1 (fun j => (v1 j).2.1) (Submodule.smul_mem _ (T ^ ρ) (v2 x e))
  have tez_100 : ∑ j, (μ j : ℝ) • v j ∈ to_laurent_series D.n := sum_mem fun j _ => smul_mem_laurent_space ⟨_, rfl⟩ (v1 j).1
  have twm_100 : ∀ i, bifiltration_and_deriv_compatibility_of_over (α i) *ᵥ ∑ j, (μ j : ℝ) • v j = ∑ j, (μ j : ℝ) • v j := fun i => by
    simp only [mulVec_sum, mulVec_smul, fun j => (v1 j).2.2 i]
  generalize ∑ j, (μ j : ℝ) • v j = u at a1 tez_100 twm_100
  have p : 0 < T ^ ρ := pow_pos (by linarith) _
  have indexed_univariate_polynomial := (quadratic_value_le_dimension (mem_homogeneous_system_1 S.1)).trans (nat_cast_le_pow_of_le l t)
  rw [Fintype.card_fin] at a1
  replace a1 := a1.trans (zero_free_polydisc_mul t (sq_le_pow_add_of_le_pow t (Nat.cast_nonneg _) (nat_cast_le_pow_of_le l t)) le_rfl (by positivity))
  have a2 : ζ * deriv_div_sub_of_eigenvectors D x ((T ^ ρ)⁻¹ • u) ≤ (1 / B) ^ 2 := by
    rw [deriv_div_sub_of_eigenvectors, quadratic_form_eq_neg_dot_product, show (T ^ ρ)⁻¹ • u - x = (T ^ ρ)⁻¹ • (u - T ^ ρ • x) by rw [smul_sub, inv_smul_smul₀ p.ne'], approximate_quadratic_form_smul_diag, one_div,
      inv_pow, inv_pow, mul_left_comm, inv_mul_le_iff₀ (pow_pos p 2), le_mul_inv_iff₀ (by positivity), mul_comm, ← pow_mul]
    exact (zero_free_polydisc_mul t (sq_le_pow_add_of_le_pow t B.cast_nonneg tb) (zero_free_polydisc_mul t (nat_cast_le_pow_of_le le_rfl t) a1 (C.dot_mul_vec_nonneg_of_mem _)) (mul_nonneg ζ.cast_nonneg (C.dot_mul_vec_nonneg_of_mem _))).trans
      (pow_le_restrict_scalars t (by omega))
  have a3 : (1 / B : ℝ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 evr_100)
  obtain ⟨x', m, d1, d2, d3⟩ := Z D l x S.1 _ (a2.trans a3)
  simp only [ad_smul_of_comm_ring, smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero p.ne')] at d2 d3
  replace d1 := d1.trans a2
  have e0 : ⁅u, x'⁆ = 0 := (d2 x' m).2 rfl
  have le_one_sub_inv_mul : 𝐐[D, x] u u ≤ T ^ (ρ + ρ + n + 1 + 1) := by
    have := C.quadratic_add_rat_smul (u - T ^ ρ • x) (T ^ ρ • x)
    have a := zero_free_polydisc_add t (a1.trans (pow_le_restrict_scalars t (by omega))) (zero_free_polydisc_mul t (sq_le_pow_add_of_le_pow t p.le le_rfl) indexed_univariate_polynomial (C.dot_mul_vec_nonneg_of_mem _))
    rw [sub_add_cancel, approximate_quadratic_form_smul_diag] at this
    linarith [zero_free_polydisc_add t a a]
  have exists_integral_commutator_expansion : ∀ u ∈ to_laurent_series D.n, ∀ j, 𝐐[D, x] u u ≤ T ^ j → ∀ i, N.A.ad u (exists_common_pullback_ring P i) ∈ to_laurent_series D.n ∧
      𝐐[D, x] (N.A.ad u (exists_common_pullback_ring P i)) (N.A.ad u (exists_common_pullback_ring P i)) ≤ T ^ (j + 1) := fun u a j b i =>
    ⟨laurent_bracket_mem a (coordinate_mem_field_1 i), (C.power_series_lift_of_generators _ _).trans (zero_free_polydisc_mul t b (S.tendsto_of_flat_valuation_transfer i) (C.dot_mul_vec_nonneg_of_mem _))⟩
  obtain ⟨γ, g1⟩ := determinant_product_equations_of_fintype D x P T Unit (fun _ => N.A.ad u) l S fun _ => exists_integral_commutator_expansion u tez_100 _ le_one_sub_inv_mul
  obtain ⟨γ', g2⟩ := unit_equation_ratio_height_le D x P T _ (fun j => N.A.ad (γ j)) l S fun j => exists_integral_commutator_expansion _ (g1.1 j).1 _ (g1.1 j).2.1
  obtain ⟨s0, M, s1, s2⟩ := exists_nonzero_specialization_factor m g1 g2 e0 d3
  refine ⟨x', ⟨matrix_action_bound.wronskian_bounds_of_group_data (P := P) ⟨m, t.trans (le_self_pow₀ (by linarith) (by omega)), fun i => (power_series_map_of_derivations C x' _).trans
    ((zero_free_polydisc_mul t (i := n + 3) ?_ (S.tendsto_of_flat_valuation_transfer i) (C.dot_mul_vec_nonneg_of_mem _)).trans (pow_le_restrict_scalars t (by omega)))⟩ fin.le, s0, M,
      Nat.cast_le.1 (s1.trans ((pow_le_restrict_scalars t (by omega)).trans fin.le)), s2⟩, ⟨m, d1⟩, fun i => (d2 _ ((r i).2 _ m)).1 ?_⟩
  · have := C.quadratic_add_rat_smul (x' - x) x
    rw [sub_add_cancel, ← quadratic_form_eq_neg_dot_product x (x' - x)] at this
    rw [deriv_div_sub_of_eigenvectors] at d1
    rw [pow_add]
    nlinarith [quadratic_value_le_dimension (mem_homogeneous_system_1 S.1), padic_inv_norm_le_of_dvd l t, pow_le_pow_left₀ zero_le_two t 3, D.n.cast_nonneg (α := ℝ)]
  · have := map_commutator_expansion_1 (r i).1 u x'
    rw [e0, twm_100, mulVec_zero] at this
    exact this.symm

theorem matrix_analytic_differential : analytic_differential_condition_89 := fun _ => finite_condition_of_valuation

end finite_scale_index.polynomial_differentiation_condition_1.U
