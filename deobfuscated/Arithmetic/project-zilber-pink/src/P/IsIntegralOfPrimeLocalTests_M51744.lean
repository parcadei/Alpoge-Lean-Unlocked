import P.EqZeroOfGridVanishing_M36505

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E7
open Matrix finite_scale_index.L finite_scale_index.indexed_polynomial_row finite_scale_index.E finite_scale_index.E.ArithmeticCoordinates_2 finite_scale_index.Top.U Module finite_scale_index.fib_100 IsUltrametricDist Filter Topology
open finite_scale_index.E.comm_ring_condition hiding map_matrix_ad map_matrix_mul_vec_1
open scoped finite_scale_index.E.comm_ring_condition
open W (bounded_presentation_embedding aeval_eq_zero_iff_of_prime_relation valuative_differential_condition)
open multivariate_polynomial_analytic_hypothesis (polynomial_ideal_point_set_condition)
variable {n N : ℕ} {D₀ D : IsHypersurfacePresentation} {ι α : ThetaOrbitSeparation D₀ D} {β : transform_compatible n ℚ}
theorem matrix_extension_rational_smul {K : Type} [Field K] [CharZero K] {a b : Type} (c : ℚ) (A : Matrix a b ℚ) : minpoly_eq_of_monic_irreducible K (c • A) = (c : K) • minpoly_eq_of_monic_irreducible K A :=
  Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem ideal_point_inv (h : polynomial_ideal_point_set_condition N β) : polynomial_ideal_point_set_condition N β⁻¹ :=
  let ⟨a, b, A, B, c, d⟩ := h
  ⟨a, (isUnit_nonsing_inv_det β b.isUnit).ne_zero, B, A, d, by rwa [nonsing_inv_nonsing_inv β b.isUnit]⟩
theorem ideal_point_of_dvd {M : ℕ} (h : polynomial_ideal_point_set_condition N β) (d : N ∣ M) (p : 0 < M) : polynomial_ideal_point_set_condition M β := by
  obtain ⟨k, rfl⟩ := d
  have e : multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le ((k : ℤ) • 1) = (k : ℚ) • (1 : transform_compatible n ℚ) := (local_parameter_nsmul_1 _ _).trans (by rw [map_one, Int.cast_natCast])
  exact mul_one β ▸ ideal_point_mul_left_right h ⟨Nat.pos_of_mul_pos_left p, by simp, _, _, e, by rwa [inv_one]⟩
theorem integral_lift_of_bounded_presentation (x : IntegralMatrixLift ι) {Y : ℕ} (b : bounded_presentation_embedding D₀ D ι 1 Y)
    (s : ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ Submodule.span ℤ {v | ∃ z x, E.matrix_sequence_congruence D ⊤ z ∧ v = multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le z *ᵥ ι *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x}) {β : transform_compatible D.n ℚ} (a : D.Hom D β)
    (l : β ∈ homogeneous_gluing_base_change D.L ℚ) (d : polynomial_ideal_point_set_condition N β) : bounded_presentation_embedding D₀ D (β * ι) N Y ∧ (∀ i j, ((β * ι) i j).den ∣ N) ∧
      (∀ ω ∈ W.matrix_sequence_congruence D₀, ∃ ω' ∈ W.matrix_sequence_congruence D, β * ι * ω = ω' * (β * ι) ∧ ι * ω = ω' * ι) ∧
      ∀ a, (N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ Submodule.span ℤ {v | ∃ z x, E.matrix_sequence_congruence D ⊤ z ∧ v = multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le z *ᵥ (β * ι) *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x} := by
  obtain ⟨p, z, A, B, e, e'⟩ := d
  have i := mul_nonsing_inv β z.isUnit
  have c : ∀ X ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ, ∀ v, β *ᵥ X *ᵥ ι *ᵥ v = X *ᵥ (β * ι) *ᵥ v := fun X q v => by
    rw [mulVec_mulVec _ β, exists_coeff_norm_iff_branched_fiber.1 l X q, ← mulVec_mulVec, mulVec_mulVec v]
  have exi_145 : ∀ i j, ((β * ι) i j).den ∣ N := fun i j => by
    have : fib_100.pairing_condition_of_abs_det_le (A * x.J) = (N : ℚ) • (β * ι) := (Matrix.map_mul (f := Int.castRingHom ℚ)).trans
      ((congrArg₂ (· * ·) e x.j).trans (Matrix.smul_mul _ _ _))
    rw [eq_div_of_mul_eq (Nat.cast_ne_zero.2 p.ne') ((mul_comm _ _).trans (congrFun₂ this i j).symm), ← Int.natCast_dvd_natCast]
    exact (show Rat.divInt ((A * x.J) i j) N = _ from Rat.divInt_eq_div _ _) ▸ Rat.den_dvd _ _
  refine ⟨⟨⟨N, p, le_rfl, exi_145⟩, (rank_mul_eq_right_of_isUnit_det _ _ z.isUnit).trans b.2.1, x.lie_hom_of_commutator.mul a.1, fun y u =>
    rational_action_mul β ι y ▸ a.2 _ (b.2.2.2.1 y u), b.2.2.2.2.1, fun v _ => ?_⟩, exi_145, fun ω w => (x.exists_common_valuation_denominator w).imp fun ω' q => ⟨q.1, by
      rw [Matrix.mul_assoc, q.2, ← Matrix.mul_assoc, base_change_iff_commutes.1 l _ q.1, Matrix.mul_assoc], q.2⟩, fun v => ?_⟩
  · rw [← one_mulVec v, ← i, ← mulVec_mulVec, ← mulVecLin_apply, ← Submodule.mem_comap]
    refine x.top (fun X q v => ?_) _
    exact Submodule.subset_span ⟨X, v, chain_matrix_conditions_iff_descends.1 q, c X q v⟩
  · rw [show (N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero v = β.mulVecLin.restrictScalars ℤ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (B *ᵥ v)) from show _ = β *ᵥ _ by
      rw [int_mul_vec_cast_rat, show fib_100.pairing_condition_of_abs_det_le B = _ from e', mulVec_mulVec, mul_smul_comm, i, smul_mulVec, one_mulVec], ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ (s _)
    rintro _ ⟨z, v, q, rfl⟩
    exact Submodule.subset_span ⟨z, v, q, c _ (determinant_mem_invariant_space q) _⟩
theorem exists_exponential_counting_parameters {l : ℕ} (h : 1 < l) (K Q c : ℕ) : ∃ m, 0 < m ∧ K * (Q * m) ^ c < l ^ m := by
  have := (tendsto_pow_const_div_const_pow_of_one_lt c (Nat.one_lt_cast (α := ℝ).2 h)).const_mul (K * Q ^ c : ℝ)
  obtain ⟨m, a, b⟩ := ((eventually_gt_atTop 0).and (this.eventually_lt_const (u := 1) (by simp))).exists
  rw [← mul_div_assoc, div_lt_one (by positivity), mul_assoc, ← mul_pow] at b
  exact ⟨m, a, by exact_mod_cast b⟩
variable {l : ℕ} [Fact l.Prime] {C₀ : D₀.LevelIndexedCoordinateFamily} {C : D.LevelIndexedCoordinateFamily} {k : Equ_100} {m : ℕ} {𝔥 : polynomial_base D.n ℚ_[l]} {ε : transform_compatible D.n ℚ_[l]}
theorem ideal_point_of_padic_norm_bounds {d j c : ℕ} (h : polynomial_ideal_point_set_condition (d * l ^ j) β) (a : ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] β‖ ≤ l ^ c) (b : ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] β⁻¹‖ ≤ l ^ c) : polynomial_ideal_point_set_condition (d * l ^ c) β := by
  have q : ∀ (β : transform_compatible n ℚ) A, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A = ((d * l ^ j : ℕ) : ℚ) • β → ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] β‖ ≤ l ^ c → ∃ A, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A = ((d * l ^ c : ℕ) : ℚ) • β :=
    fun β A e a => PrimePeriodMatrices.int (l := l) (generated_algebra_of_prime_scaling PrimePeriodMatrices.derivation_finset_prod (j := j) (A := (l ^ c : ℤ) • A) ((local_parameter_nsmul_1 _ _).trans (by
      rw [show local_parameter ℚ A = _ from e, smul_smul, smul_smul]; congr 1; push_cast; ring))) (by
        rw [complexify_matrix_rat_smul, norm_smul, Rat.cast_natCast, Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow, mul_assoc]
        exact mul_le_one₀ (norm_natCast_le_one _ d) (by positivity) (inv_mul_le_one_of_le₀ a (by positivity)))
  obtain ⟨p, z, A, B, e, e'⟩ := h
  obtain ⟨A', f⟩ := q _ A e a
  obtain ⟨B', f'⟩ := q _ B e' b
  exact ⟨Nat.mul_pos (Nat.pos_of_mul_pos_right p) (derivation_finset_prod c), z, A', B', f, f'⟩
theorem exists_two_point_transport (transform_polynomial_pair : galois_level_hom_compatibility) (a : D₀.Hom D α) {σ y u u'} {g : transform_compatible D₀.n ℚ_[l]} {g' : transform_compatible D.n ℚ_[l]} (p : C₀.GaloisLevelCompatibility σ y y u) (q : C.GaloisLevelCompatibility σ (aeval_eq_zero_iff_of_prime_relation α y) (aeval_eq_zero_iff_of_prime_relation α y) u')
    (t : TwoPointTestFunction u g) (t' : TwoPointTestFunction u' g') : ∃ β : ThetaOrbitSeparation D₀ D, D₀.Hom D β ∧ aeval_eq_zero_iff_of_prime_relation α y = aeval_eq_zero_iff_of_prime_relation β y ∧ g' * minpoly_eq_of_monic_irreducible ℚ_[l] α = minpoly_eq_of_monic_irreducible ℚ_[l] β * g := by
  obtain ⟨β, b, ⟨d, A, B, d0, e, e', c⟩, r⟩ := transform_polynomial_pair D₀ D C₀ C σ α y y _ u u' a p q
  have := (coordinate_transform_condition.mul t' (.const A)).eq ((coordinate_transform_condition.const B).mul t) fun j => c _ (derivation_finset_prod j)
  rw [← rational_matrix_cast_eq_frobenius_lift, ← rational_matrix_cast_eq_frobenius_lift, e, e', matrix_extension_rational_smul, matrix_extension_rational_smul, Matrix.smul_mul, Matrix.mul_smul] at this
  exact ⟨β, b, r, smul_right_injective _ (by simpa using d0.ne') this⟩
theorem exists_eventual_transform_lift (transform_polynomial_pair : galois_level_hom_compatibility) (tendsto_padic_of_pow_dvd_sub : polynomial_approximation_condition) (integral_base_of_positive_level : multivariate_polynomial_condition_29) (x : IntegralMatrixLift ι) (a : D₀.Hom D ι) {y} (exists_valuation_comparison_family : Top.CommonFormallyEtaleHypersurfaceChart D₀ (D₀.subobject_of_weighted_submodule y)) (h : C₀.GeneratedFunctionAlgebra k y) {g' : transform_compatible D.n ℚ_[l]}
    (m : g' ∈ eventual_transform_set l C k (aeval_eq_zero_iff_of_prime_relation ι y)) : ∃ g ∈ eventual_transform_set l C₀ k y, x.ex _ g = g' := by
  obtain ⟨u', ⟨σ, f, q⟩, t'⟩ := id m
  obtain ⟨u, p⟩ := (integral_base_of_positive_level D₀ C₀ k y h).2.1 σ f
  obtain ⟨g, t⟩ := exists_two_point_test_function (l := l) p
  have m' : g ∈ eventual_transform_set l C₀ k y := ⟨u, ⟨σ, f, p⟩, t⟩
  obtain ⟨β, b, r, e⟩ := exists_two_point_transport transform_polynomial_pair a p q t t'
  obtain rfl := sum_assignment_terms exists_valuation_comparison_family (app_eq_of_eq_on_unit a.1 b.1 r) fun ω w => (x.exists_common_valuation_denominator w).imp fun ω' s => ⟨s.2, Matrix.map_injective Rat.cast_injective
    (show minpoly_eq_of_monic_irreducible ℚ_[l] _ = minpoly_eq_of_monic_irreducible ℚ_[l] _ by
      have : minpoly_eq_of_monic_irreducible ℚ_[l] (β * ω) * g = minpoly_eq_of_monic_irreducible ℚ_[l] (ω' * β) * g :=
        calc minpoly_eq_of_monic_irreducible ℚ_[l] (β * ω) * g = minpoly_eq_of_monic_irreducible ℚ_[l] β * (g * minpoly_eq_of_monic_irreducible ℚ_[l] ω) := by
              rw [map_rational_matrix_mul_1, Matrix.mul_assoc, show g * minpoly_eq_of_monic_irreducible _ ω = minpoly_eq_of_monic_irreducible _ ω * g from parameter_identities_of_eventual_transform tendsto_padic_of_pow_dvd_sub m' ω w]
          _ = g' * minpoly_eq_of_monic_irreducible ℚ_[l] (ι * ω) := by rw [← Matrix.mul_assoc, ← e, Matrix.mul_assoc, map_rational_matrix_mul_1]
          _ = _ := by rw [s.2, map_rational_matrix_mul_1, ← Matrix.mul_assoc, show g' * minpoly_eq_of_monic_irreducible _ ω' = minpoly_eq_of_monic_irreducible _ ω' * g' from parameter_identities_of_eventual_transform tendsto_padic_of_pow_dvd_sub m ω' s.1, Matrix.mul_assoc, e,
              ← Matrix.mul_assoc, ← map_rational_matrix_mul_1]
      simpa only [Matrix.mul_assoc, (product_automorphism_inv (local_bracket_of_eventual_transform m').1).1, Matrix.mul_one] using congrArg (fun A : InvolutionPreservingRepresentation D.n D₀.n ℚ_[l] => A * g⁻¹) this)⟩
  exact ⟨g, m', x.exp_ad_and_neg_eq (graded_frame_matrix_comparison.1 (parameter_identities_of_eventual_transform tendsto_padic_of_pow_dvd_sub m')) (graded_frame_matrix_comparison.1 (parameter_identities_of_eventual_transform tendsto_padic_of_pow_dvd_sub m)) e⟩
theorem isi_100 (m0 : integer_exponent_data) {y} (h : ∀ g ∈ eventual_transform_set l C k y, ∀ a ∈ 𝔥, g *ᵥ a ∈ 𝔥) (p : 0 < N) (d : 3 ∣ N) (d' : l ^ m ∣ N) (u) (q : compatible_group_actions C k y u) :
    ∀ γ ∈ map_111 m 𝔥, ∃ γ' ∈ map_111 m 𝔥, ConjugatePeriodLattice N (u N * γ.1) (γ'.1 * u N) := fun γ w => by
  obtain ⟨σ, f, r⟩ := id q
  obtain ⟨g, t⟩ := exists_two_point_test_function (l := l) r
  obtain ⟨x', v, r', c⟩ := (graded_matrix_ring C).tot N σ y y u p d r _ (matrix_action_mem_of_maps_le w.1 (C.wf _ _ _ _ r).1)
  obtain ⟨β, b, -, c'⟩ := (m0 D (graded_matrix_ring C) σ y y u r).2.1 γ w.1 x' v r'
  have e := conjugate_period_lattice_trans (conjugate_period_lattice_mul (is_symm_congr c) conjugate_period_lattice_refl) (c' N p)
  obtain ⟨g, k, rfl⟩ := exists_subring_matrix_lift_1 (local_bracket_of_eventual_transform ⟨u, q, t⟩)
  have gp : g ∈ int_102 m D.L 𝔥 := ⟨k, lie_coordinate_transform_of_stable (h _ ⟨u, q, t⟩)⟩
  have s := (padic_inv_norm_le_of_dvd (by positivity)).2 (norm_sub_frobenius_lift_le r t p d' conjugate_period_lattice_refl)
  have o : (reduction_mod_prime l β * g)⁻¹ * (g * reduction_mod_prime l γ) ∈ int_102 m D.L 𝔥 := inv_mul_mem_congruence_of_close (mul_mem (reduction_mem_matrix_subring b) k) (mul_mem k (reduction_mem_matrix_subring w.1)) (by
    rw [Units.val_mul, Units.val_mul, reduction_mod_prime_val, reduction_mod_prime_val]
    refine exi_200 (exi_200 ?_ ((padic_inv_norm_le_of_dvd (by positivity)).2 (lattice_congruence_iff_entry_norm_bound.1 (conjugate_period_lattice_of_dvd_1 d' e)))) ?_
    · rw [frobenius_lift_mul, ← sub_mul]; exact (galois_valuation_estimate (nz γ.1) _).trans s
    · rw [frobenius_lift_mul, ← mul_sub]; exact (padic_value_prime_zpow (nz β.1) _).trans ((norm_sub_rev _ _).trans_le s))
  have := mul_mem (mul_mem (mul_mem gp (show reduction_mod_prime l γ ∈ _ from w.2)) (inv_mem o)) (inv_mem gp)
  rw [show g * reduction_mod_prime l γ * ((reduction_mod_prime l β * g)⁻¹ * (g * reduction_mod_prime l γ))⁻¹ * g⁻¹ = reduction_mod_prime l β by group] at this
  exact ⟨β, ⟨b, this⟩, e⟩
theorem frobenius_mul_mem_eventual_transform {γ : matrix_transformation_group D.n} (w : γ ∈ D.norm_kronecker_eq_mul 3) {x} (h : x ∈ D.X) {g} (m : g ∈ eventual_transform_set l C k (arithmeticAction_1 γ x)) :
    homogeneous_frobenius_lift l γ⁻¹.1 * (g * homogeneous_frobenius_lift l γ.1) ∈ eventual_transform_set l C k x :=
  let ⟨_, ⟨_, f, r⟩, t⟩ := m
  ⟨_, ⟨_, f, C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ ((C.one x h _ fun _ => γ.1).2 ⟨γ, w, rfl, fun _ _ => conjugate_period_lattice_refl⟩) r)
    ((C.one _ (matrix_action_mem_of_maps_le w h) x fun _ => γ⁻¹.1).2 ⟨γ⁻¹, inv_mem w, by rw [← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel, local_approximation_bound.one_matrix_action], fun _ _ => conjugate_period_lattice_refl⟩)⟩,
    (coordinate_transform_condition.const _).mul (coordinate_transform_condition.mul t (.const _))⟩
variable (l) in
theorem exists_congruent_reduction_lift (ul : period_isogeny_commutes_with_congruence) (x : IntegralMatrixLift ι) (a : D₀.Hom D ι) {γ : matrix_transformation_group D₀.n} (w : γ ∈ D₀.norm_kronecker_eq_mul 3) : ∃ γ' : matrix_transformation_group D.n, finitary_prime_condition.exists_factorial_unit_threshold_of_std γ' ∈ finitary_prime_condition.Q D ∧
    (finitary_prime_condition.exists_factorial_unit_threshold_of_std γ').1 * ι = ι * multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le γ.1 ∧ (reduction_mod_prime l γ').1 = x.ex _ (homogeneous_frobenius_lift l γ.1) := by
  have q := determinant_bound_mem_base_change ul w
  have i := x.exp_neg_mul_exp q (lift_mul_inv_and_inv_mul γ).1
  have e := fun A => x.map_exp_sub_of_intertwines (Int.castRingHom ℚ) A
  have i' : x.ex ℤ γ.1 * x.ex ℤ γ⁻¹.1 = 1 := Matrix.map_injective (Int.castRingHom ℚ).injective_int
    (show Matrix.map _ _ = Matrix.map _ _ by rw [Matrix.map_mul, e, e, Matrix.map_one _ (map_zero _) (map_one _)]; exact i)
  have frame_residual : D₀.y₀ ∈ D₀.X := mem_connectedComponentIn D₀.mem
  have r : x.ex ℚ (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le γ.1) * ι = ι * multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le γ.1 := x.extension_intertwines_inclusion q
  have e' : (finitary_prime_condition.exists_factorial_unit_threshold_of_std ⟨_, _, i', mul_eq_one_comm.1 i'⟩).1 = x.ex ℚ (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le γ.1) := e _
  refine ⟨_, ex_mem_closed_unit_ball (e' ▸ exists_alg_hom_of_same_relations (x.exp_ad_cube_zero_inverse q (mem_period_isogeny_data two_pos w).1.1) i (a.2 _ frame_residual) ?_) (e' ▸ x.extension_mem_base_change q), e' ▸ r,
    (reduction_mod_prime_val _).trans (x.map_exp_sub_of_intertwines (Int.castRingHom ℚ_[l]) γ.1)⟩
  rw [show ι.map _ *ᵥ _ = aeval_eq_zero_iff_of_prime_relation ι D₀.y₀ from rfl, ← rational_action_mul, r, rational_action_mul, determinant_lift_action]
  exact a.2 _ (matrix_action_mem_of_maps_le w frame_residual)
theorem component_mem_congruence {c : ε ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ_[l]} {i : ε * ε = ε} (z : 0 < m) {u : residue_subgroup l D.L} (d : ‖ε * (u.1.1 - 1)‖ ≤ ‖(l : ℚ_[l])‖ ^ m) :
    idempotent_component_hom c i u ∈ int_102 m D.L 𝔥 := by
  rw [show ε * (u.1.1 - 1) = (idempotent_component_hom c i u).1 - 1 from show _ = f670928 ε _ - 1 by rw [f670928]; noncomm_ring] at d
  obtain ⟨g', j, a, b⟩ := square_corner_bounds_inv (d.trans_lt (pow_lt_one₀ tendsto_inv_pow_at_top_zero.le intertwine_and_conjugate_hom z.ne'))
  exact ⟨⟨compression_preserves_automorphism c i u.2.1, a, Units.inv_eq_of_mul_eq_one_right j ▸ b⟩, lie_coordinate_transform_of_close (int_102 m D.L 𝔥).one_mem.2 d⟩
set_option maxHeartbeats 800000 in
theorem orthogonal_relation_expansion (c : ε ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ_[l]) (i : ε * ε = ε) (e1 : ‖ε‖ ≤ 1) (h : ∀ a ∈ 𝔥, ε *ᵥ a = a) {b t : finitary_prime_condition.growth_subalgebra D.n} {γ : matrix_transformation_group D.n}
    {ν g W v : prime_power_residue_ring D.n l} {κ G : transform_compatible D.n ℚ_[l]} {j d s : ℕ} (rational_matrix_bound_of_similitude : b ∈ finitary_prime_condition.Q D) (definable_chart_fiber_condition : t ∈ finitary_prime_condition.Q D) (q_ne_gamma : finitary_prime_condition.exists_factorial_unit_threshold_of_std γ ∈ finitary_prime_condition.Q D) (t1 : t ≠ 1)
    (pulled_back_operator_condition : polynomial_ideal_point_set_condition (l ^ j) b.1) (nb : ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] b.1‖ ≤ l ^ j ∧ ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] b.1⁻¹‖ ≤ l ^ j) (dt : polynomial_ideal_point_set_condition d t.1) (z : 0 < m) (exists_uniform_theta_exponent : m ≤ j)
    (shifted_commutator_sandwich_eq_zero : ‖κ - 1‖ < ‖(l : ℚ_[l])‖ ^ m) (mul_106 : intermediate_field_of_polynomial_hypotheses _ b.1 = κ * G) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : intermediate_field_of_polynomial_hypotheses _ b.1 * ε = κ * ε) (e : reduction_mod_prime l γ = ν * g * W * v)
    (hν : ν ∈ residue_subgroup l D.L) (n : ‖ν.1 - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ (3 * j)) (hg : g ∈ residue_subgroup l D.L) (function_subring_on : g ∈ int_102 m D.L 𝔥) (commuting_span_involution_bound : Commute v (finitary_prime_condition.admissible_polynomial_family_estimate l t))
    (norm_sq_mul_pow_le_sum_of_squares : ∀ T ∈ ({W * finitary_prime_condition.admissible_polynomial_family_estimate l t * W⁻¹, (W * finitary_prime_condition.admissible_polynomial_family_estimate l t * W⁻¹)⁻¹} : Set _), ‖G * g.1 * T.1 * (G * g.1)⁻¹‖ ≤ l ^ s) :
    b * finitary_prime_condition.exists_factorial_unit_threshold_of_std γ * t * (b * finitary_prime_condition.exists_factorial_unit_threshold_of_std γ)⁻¹ ∈ block_diagonal_sum m 𝔥 (W * finitary_prime_condition.admissible_polynomial_family_estimate l t * W⁻¹).1 c i (d * l ^ s) := by
  obtain ⟨κ', ist_101, -⟩ := square_corner_bounds_inv (shifted_commutator_sandwich_eq_zero.trans_le padic_norm_prime_pow_le_one)
  obtain ⟨κ, rfl⟩ := IsUnit.of_mul_eq_one _ ist_101
  obtain rfl : G = (κ⁻¹ * finitary_prime_condition.admissible_polynomial_family_estimate l b).1 := ((Units.inv_mul_eq_iff_eq_mul κ).2 mul_106).symm
  have q : finitary_prime_condition.admissible_polynomial_family_estimate l (b * finitary_prime_condition.exists_factorial_unit_threshold_of_std γ * t * (b * finitary_prime_condition.exists_factorial_unit_threshold_of_std γ)⁻¹) = finitary_prime_condition.admissible_polynomial_family_estimate l b * ν * g * (W * finitary_prime_condition.admissible_polynomial_family_estimate l t * W⁻¹) * (finitary_prime_condition.admissible_polynomial_family_estimate l b * ν * g)⁻¹ := by
    rw [map_mul, map_mul, map_inv, map_mul, show finitary_prime_condition.admissible_polynomial_family_estimate l (finitary_prime_condition.exists_factorial_unit_threshold_of_std γ) = _ from e, mul_assoc _ _ (finitary_prime_condition.admissible_polynomial_family_estimate l t), mul_assoc _ v, commuting_span_involution_bound.eq]
    group
  have n1 : ‖(finitary_prime_condition.admissible_polynomial_family_estimate l b * ν * (finitary_prime_condition.admissible_polynomial_family_estimate l b)⁻¹).1 - 1‖ < 1 := by
    rw [show (finitary_prime_condition.admissible_polynomial_family_estimate l b * ν * (finitary_prime_condition.admissible_polynomial_family_estimate l b)⁻¹).1 - 1 = intermediate_field_of_polynomial_hypotheses _ b.1 * (ν.1 - 1) * intermediate_field_of_polynomial_hypotheses _ b.1⁻¹ by
      rw [mul_sub, sub_mul, mul_one, ← map_mul, ← coe_units_inv, b.mul_inv, map_one]; rfl]
    refine ((norm_mul₃_le).trans (mul_le_mul (mul_le_mul nb.1 n (norm_nonneg _) (by positivity)) nb.2 (norm_nonneg _)
      (by positivity))).trans_lt (lt_of_eq_of_lt ?_ (pow_lt_one₀ (tendsto_inv_pow_at_top_zero (l := l)).le intertwine_and_conjugate_hom (z.trans_le exists_uniform_theta_exponent).ne'))
    have := (PrimePeriodMatrices.exists_quartic_decomposition (l := l)).trans' one_pos
    rw [Padic.norm_p, inv_pow, inv_pow, pow_mul']
    field_simp
  obtain ⟨κ₁, ite_101, a1, a2⟩ := square_corner_bounds_inv (mul_mem_analytic_subring le_rfl n1 (shifted_commutator_sandwich_eq_zero.trans_le padic_norm_prime_pow_le_one))
  rw [← Units.val_mul] at ite_101 a1
  rw [← Units.inv_eq_of_mul_eq_one_right ite_101] at a2
  have exists_uniform_period_bound_1 : ∀ T ∈ ({W * finitary_prime_condition.admissible_polynomial_family_estimate l t * W⁻¹, (W * finitary_prime_condition.admissible_polynomial_family_estimate l t * W⁻¹)⁻¹} : Set _),
      ‖(finitary_prime_condition.admissible_polynomial_family_estimate l b * ν * g * T * (finitary_prime_condition.admissible_polynomial_family_estimate l b * ν * g)⁻¹).1‖ ≤ l ^ s := fun T u => by
    have := norm_sq_mul_pow_le_sum_of_squares T u
    rw [← Units.val_mul, ← coe_units_inv, ← Units.val_mul, ← Units.val_mul] at this
    rw [show finitary_prime_condition.admissible_polynomial_family_estimate l b * ν * g * T * (finitary_prime_condition.admissible_polynomial_family_estimate l b * ν * g)⁻¹ = finitary_prime_condition.admissible_polynomial_family_estimate l b * ν * (finitary_prime_condition.admissible_polynomial_family_estimate l b)⁻¹ * κ * (κ⁻¹ * finitary_prime_condition.admissible_polynomial_family_estimate l b * g * T *
      (κ⁻¹ * finitary_prime_condition.admissible_polynomial_family_estimate l b * g)⁻¹) * (finitary_prime_condition.admissible_polynomial_family_estimate l b * ν * (finitary_prime_condition.admissible_polynomial_family_estimate l b)⁻¹ * κ)⁻¹ by group]
    exact (galois_valuation_estimate a2 _).trans ((padic_value_prime_zpow a1 _).trans this)
  have d1 := ideal_point_mul_left_right pulled_back_operator_condition (factorial_lift_level_one γ)
  refine ⟨mul_mem (mul_mem (mul_mem rational_matrix_bound_of_similitude q_ne_gamma) definable_chart_fiber_condition) (inv_mem (mul_mem rational_matrix_bound_of_similitude q_ne_gamma)), fun z => t1 (conj_eq_one_iff.1 z),
    ideal_point_of_padic_norm_bounds (j := j + j) ?_ ((congrArg (‖·.1‖) q).trans_le (exists_uniform_period_bound_1 _ (.inl rfl))) ?_, ⟨_, prime_estimate_mem_residue_subgroup rational_matrix_bound_of_similitude⟩ * ⟨ν, hν⟩ * ⟨g, hg⟩,
    congrArg Units.val ((congrArg (· * _) q).trans (inv_mul_cancel_right _ _)), ?_⟩
  · have := ideal_point_mul_left_right (ideal_point_mul_left_right d1 dt) (ideal_point_inv d1)
    rwa [mul_one, mul_comm _ d, mul_assoc d, ← pow_add, ← Units.val_mul, ← coe_units_inv] at this
  · have := exists_uniform_period_bound_1 _ (.inr rfl)
    rw [← conj_inv, ← q, ← map_inv] at this
    rwa [← coe_units_inv]
  · rw [map_mul, map_mul]
    refine mul_mem (mul_mem (component_mem_congruence z ?_) (component_mem_congruence z ((padic_value_prime_zpow e1 _).trans (n.trans (pow_le_pow_of_le_one tendsto_inv_pow_at_top_zero.le intertwine_and_conjugate_hom.le (by omega))))))
      ⟨component_matrix_integral e1 (norm_mul_le_one e1 function_subring_on.1.2.1) (norm_mul_le_one e1 function_subring_on.1.2.2), (component_lie_transform_iff h).2 function_subring_on.2⟩
    rw [mul_sub, ← exists_coeff_norm_iff_branched_fiber.1 (prime_estimate_mem_residue_subgroup rational_matrix_bound_of_similitude).2 ε c, show (finitary_prime_condition.admissible_polynomial_family_estimate l b).1 * ε = _ from ad_mul_vec_eq_inclusion_mul_ad_mul_projection, mul_one, ← sub_one_mul]
    exact (galois_valuation_estimate e1 _).trans shifted_commutator_sandwich_eq_zero.le
end finite_scale_index.E7
