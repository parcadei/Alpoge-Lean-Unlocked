import P.PolynomialExpressionBoundMapOfMonomial_M32854
import P.ProjectionEqOfBracketEqZero_M34072
import P.IntermediateFieldOfPolynomialHypothese_M50717

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E7
open Matrix Complex finite_scale_index.L finite_scale_index.indexed_polynomial_row finite_scale_index.E.ArithmeticCoordinates_2 finite_scale_index.Top.U Module Filter Topology finite_scale_index.fib_100 MvPolynomial
open finite_scale_index.E.comm_ring_condition hiding map_matrix_ad map_matrix_mul_vec_1
open scoped finite_scale_index.E.comm_ring_condition
open E (Equ_100 compatible_group_actions rational_matrix_point_condition complex_linear_map_of_rational PeriodIsogenyData)
open scoped IntermediateField
variable {l : ℕ} [Fact l.Prime] {D : IsHypersurfacePresentation} {x y : complex_coordinate_condition D.n ℝ} {k : Equ_100} {S : DerivationEmbeddingInvariance} {C : D.LevelIndexedCoordinateFamily} {U 𝔱 : RootCorootAxioms D.n} {ε : transform_compatible D.n (weighted_integrality_condition l)}
  {g : transform_compatible D.n ℚ_[l]}
omit [Fact l.Prime] in
theorem centralizes_of_mem_fixed_subspace (c : D.exists_common_valuation_denominator 𝔱 = 𝔱) {z} (u : z ∈ derivation_residue_set 𝔱) : ∀ a ∈ 𝔱, centralizes_rational_vector D z a := fun a v =>
  mem_centralizer_iff_ad_mul_vec_eq_zero.1 (c.symm ▸ rational_cast_mem_real_span v : cartier_operator_of_perfect_field a ∈ derivation_residue_set (D.exists_common_valuation_denominator 𝔱)) z u
omit [Fact l.Prime] in
theorem fixed_point_iff_eq_basepoint (polynomial_continuity_2 : F.polynomial_continuity_condition_17) {δ : transform_compatible D.n ℚ} (h : D.SmallRangeSequence 𝔱 x) (c : D.exists_common_valuation_denominator 𝔱 = 𝔱) (f : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) :
    ∀ z ∈ D.X, W.aeval_eq_zero_iff_of_prime_relation δ z = z ↔ z = x := by
  have a : ∀ z, W.aeval_eq_zero_iff_of_prime_relation δ z = z ↔ z ∈ derivation_residue_set 𝔱 := fun z => ⟨fun e => mem_real_span_of_rational_duals.2 fun φ => (f _).2 ((linear_map_comp_rat_mul_vec φ δ z).symm.trans
    (congrArg _ e)), fun u => (mul_vec_mem_of_generators (W := LinearMap.eqLocus (exists_positive_trace_ratio δ).mulVecLin LinearMap.id)).2 (fun b v =>
      (lifted_matrix_mul_vec δ b).trans (congrArg cartier_operator_of_perfect_field ((f b).1 v))) u⟩
  have b : ∀ z ∈ derivation_residue_set 𝔱, fib_100.ComplexVectorPairData D 𝔱 0 z := fun z u => ⟨aeval_complex_zero_iff ▸ zero_mem _, fun c' v _ => centralizes_of_mem_fixed_subspace c u c' v⟩
  exact fun z u => (a z).trans ⟨fun v => InvariantSubmodule.complex_vector_pair_unique polynomial_continuity_2 (lie_compatible_of_small_range h) ⟨u, sub_mem v h.2.2⟩ (b z v) (b x h.2.2), fun e => e ▸ h.2.2⟩
theorem map_matrix_commutes (h : ParameterIdentities D g) {X} (c : X ∈ eval_two_relation_of_algebraic_coefficients D.L (weighted_integrality_condition l)) : g.map (ack_lower_bounds l) * X = X * g.map (ack_lower_bounds l) := commute_of_chain_matrix (fun ω w => by
  rw [← map_minpoly_matrix (ack_lower_bounds l), ← Matrix.map_mul, ← Matrix.map_mul]
  exact congrArg (·.map (ack_lower_bounds l)) (h ω (chain_matrix_conditions_iff_descends.1 w))) c
theorem mul_vec_mem_of_mem_span {V : Set (complex_coordinate_condition D.n ℚ_[l])} {a} (h : a ∈ Submodule.span ℚ_[l] V) : ε *ᵥ (ack_lower_bounds l ∘ a) ∈ derivation_bound_of_galois ε V :=
  (Submodule.span_le (p := ((derivation_bound_of_galois ε V).restrictScalars ℚ_[l]).comap (ε.mulVecLin.restrictScalars ℚ_[l] ∘ₗ
    (Algebra.linearMap ℚ_[l] (weighted_integrality_condition l)).compLeft _))).2 (fun _ => mul_vec_mem_derivation_bound) h
omit [Fact l.Prime] in
theorem eq_zero_of_all_conjugates_killed (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (s : W.valuative_differential_condition D) {K : Type} [Field K] [CharZero K] {ε : transform_compatible D.n K} (c : ε ∈ eval_two_relation_of_algebraic_coefficients D.L K) (z : ε ≠ 0)
    (σ₀ : ℂ ≃+* K) {v : complex_coordinate_condition D.n ℂ} (h : ∀ σ : ℂ ≃+* K, ε *ᵥ (σ ∘ v) = 0) : v = 0 := by
  have c' := coeff_ratio_map σ₀.symm.toRingHom c
  let f := (ε.map σ₀.symm).mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℂ).compLeft (Fin D.n)
  have q : ∀ x, f (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x) = ε.map σ₀.symm *ᵥ LT.A.local_parameter x := fun x => congrArg _ (funext fun _ => Rat.cast_intCast _)
  refine LT.A.bounded_generated_family_transfer a2 (Θ := ε.map σ₀.symm) (fun a b e => integer_matrix_map_injective (LinearMap.ker_eq_bot (f := f).1 ((s.2 _ fun a b (u : _ *ᵥ exists_homogeneous_polynomial_over_algebra ℂ b = 0) =>
    show _ *ᵥ exists_homogeneous_polynomial_over_algebra ℂ _ = 0 from ?_).resolve_right fun t => z (Matrix.map_injective σ₀.symm.injective ?_))
      ((q a).trans (e.trans (q b).symm)))) v fun σ => ?_
  · rw [← rat_matrix_mul_vec_scalar_extension, ← ad_base_change_1]
    exact (ad_mul_vec_coordinates c' _ _).trans ((congrArg _ u).trans (mulVec_zero _))
  · refine (ext_iff_mulVec.2 fun w => ?_).trans (Matrix.map_zero _ (map_zero _)).symm
    exact (complex_coordinates_belong_to_neighborhood (V := LinearMap.ker (ε.map σ₀.symm).mulVecLin) (fun v => t.ge (Submodule.mem_top (x := v))) w).trans (zero_mulVec w).symm
  · have := (map_matrix_mul_vec_1 σ₀.symm.toRingHom _ _).symm.trans (congrArg _ (h (σ.trans σ₀)))
    exact (congrArg _ (funext fun i => (σ₀.symm_apply_apply _).symm)).trans (this.trans (funext fun _ => map_zero _))
variable (ε C k y) in
def Adj_101 : Set (transform_compatible D.n (weighted_integrality_condition l)) := {s | ∃ g ∈ eventual_transform_set l C k y, s = f670928 ε (g.map (ack_lower_bounds l))}
theorem exists_bounded_galois_extension (analytic_coordinates_of_injective_deriv : analytic_derivative_condition_77) (matrix_norm_property : intermediate_field_condition_10) (integral_field_realization_norm_of_coords : intermediate_field_condition_46) (tendsto_padic_of_pow_dvd_sub : polynomial_approximation_condition) (ht : MatrixReduction.even_theta_valuation_condition_2 S) (h : (S.C D).GeneratedFunctionAlgebra k y) (pr : satisfies_hypersurface_equations D ε)
    (exists_valuation_comparison_family : Top.CommonFormallyEtaleHypersurfaceChart D (D.aev_100 (D.subobject_of_weighted_submodule y))) {m : ℕ} (hm : ∀ s ∈ Adj_101 y k (S.C D) ε, (spectrum (weighted_integrality_condition l) s).ncard ≤ m) :
    ∃ h_arg_3013, derivation_bound_of_galois ε (exists_simple_lie_retract l (S.C D) k y) ≤ h_arg_3013 ∧ h_arg_3013 ≤ LinearMap.range ε.mulVecLin ⊓ exists_spanning_field_generators D.L (derivation_bound_of_galois ε (exists_simple_lie_retract l (S.C D) k y)) ∧ Lie.Sub D.L h_arg_3013 ∧
      (∀ σ : ℂ ≃+* weighted_integrality_condition l, ∃ (s : ℕ) (Z : Fin s → complex_coordinate_condition D.n ℂ) (b : _), (∀ i, ad D.L ℂ (Z i) ^ 3 = 0) ∧
        b = ε *ᵥ (σ ∘ ((List.ofFn fun i => D.e2 (Z i)).prod *ᵥ (-I • block_mem_lie_algebra_iff y))) ∧ b ∈ h_arg_3013 ∧ ad D.L _ b ^ 3 = ad D.L _ b) ∧
      ∀ b ∈ h_arg_3013, (spectrum (weighted_integrality_condition l) (ad D.L _ b)).ncard ≤ m := by
  have c := chain_matrix_conditions_iff_descends.2 pr.2.1
  have i := pr.1
  have cm := fun g (u : g ∈ eventual_transform_set l (S.C D) k y) => map_matrix_commutes (parameter_identities_of_eventual_transform tendsto_padic_of_pow_dvd_sub u) c
  obtain ⟨𝒮, h_arg_627⟩ := analytic_coordinates_of_injective_deriv (weighted_integrality_condition l) D.n ⟨⟨Adj_101 y k (S.C D) ε, by
    rintro _ _ ⟨g, u, rfl⟩ ⟨g', u', rfl⟩
    exact ⟨_, eventual_transform_mul u u', by rw [Matrix.map_mul, compression_mul i (cm g u)]⟩⟩, 1, one_mem_eventual_transform h.1, by
      rw [Matrix.map_one _ (map_zero _) (map_one _), compression_one]⟩
  replace h_arg_627 : ∀ g, g ∈ 𝒮 ↔ hypersurface_coefficient_family (Adj_101 y k (S.C D) ε) g := h_arg_627
  let 𝒢 : Submonoid (transform_compatible D.n (weighted_integrality_condition l)) := ⟨⟨{s | SurjectiveParabolicLieEndomorphism D.L s ∧ s * ε = ε * s ∧ s ∈ 𝒮 ∧ ∃ s' ∈ 𝒮, s * s' = 1},
    fun {a b} ⟨a1, a2, a3, a', le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ ⟨evr_100, blm_100, def_100, b', par_102, auxiliary_height_bound⟩ => ⟨a1.mul evr_100, Commute.mul_left a2 blm_100, mul_mem a3 def_100, _, mul_mem par_102 le_one_sub_inv_mul,
      by rw [mul_assoc, ← mul_assoc b, auxiliary_height_bound, one_mul, iterate_two_pow_le_ack]⟩⟩, (lie_matrix_submonoid D.L).one_mem.2, Commute.one_left ε, one_mem _, 1, one_mem _, mul_one 1⟩
  let T : Set (complex_coordinate_condition D.n (weighted_integrality_condition l)) := {b | ε *ᵥ b = b ∧ ∃ g : ℕ → _, (∀ j, g j ∈ 𝒢) ∧
    Tendsto (fun j => (ack_lower_bounds l (l ^ (j + 1)))⁻¹ • (g j - 1)) atTop (𝓝 (ad D.L _ b))}
  have valuation_specialization_of_integral_generator : ∀ V : polynomial_base D.n (weighted_integrality_condition l), (∀ s ∈ 𝒢, ∀ v ∈ V, s *ᵥ v ∈ V) → Submodule.span _ T ≤ exists_spanning_field_generators D.L V := fun V e =>
    Submodule.span_le.2 fun b ⟨_, g, u, t⟩ => lie_compatible_iff_le_normalizer.2 fun v w => mul_vec_mem_of_fixed_mod_submodule t fun j => sub_mem (e _ (u j) v w) w
  have g1 : ∀ g ∈ eventual_transform_set l (S.C D) k y, f670928 ε (g.map (ack_lower_bounds l)) ∈ 𝒢 := fun g u => by
    obtain ⟨g', u', e⟩ := eventual_transform_exists_left_inv u
    exact ⟨compression_preserves_automorphism c i (parabolic_automorphism_map (ack_lower_bounds l) (parabolic_of_mem_eventual_transform u)), (compression_mul_idempotent i (cm g u)).trans (idempotent_mul_extension i).symm, (h_arg_627 _).2 fun Q q => q _ ⟨g, u, rfl⟩, _,
      (h_arg_627 _).2 fun Q q => q _ ⟨g', u', rfl⟩, by
        rw [← compression_mul i (cm g u), ← Matrix.map_mul, mul_eq_one_comm.1 e, Matrix.map_one _ (map_zero _) (map_one _), compression_one]⟩
  refine ⟨Submodule.span _ T, span_mul_vec_le (retract_le_of_generators_mem (V := ((Submodule.span _ T).restrictScalars ℚ_[l]).comap (ε.mulVecLin.restrictScalars ℚ_[l] ∘ₗ
    (Algebra.linearMap ℚ_[l] (weighted_integrality_condition l)).compLeft _)) fun ω w g u a ⟨e, e0, t⟩ => show ε *ᵥ (ack_lower_bounds l ∘ _) ∈ Submodule.span _ T from ?_),
    le_inf (Submodule.span_le.2 fun b u => ⟨b, u.1⟩) (valuation_specialization_of_integral_generator _ fun s u => ?_), fun a u => lie_compatible_iff_le_normalizer.1 (valuation_specialization_of_integral_generator _ (fun s u => ?_) u),
    fun σ => ?_, fun b u => ?_⟩
  · obtain ⟨z, q⟩ := exists_scalar_mul_of_range_invariant D.mem c i pr.2.2 (special_dimension_map_mem (chain_matrix_conditions_iff_descends.2 w))
    rw [map_matrix_mul_vec_1, mulVec_mulVec, show (complex_linear_map_of_rational ω).map _ = _ from map_minpoly_matrix _ ω, q, smul_mulVec]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨by rw [mulVec_mulVec, i], fun j => f670928 ε ((g ^ (e * l ^ (j + 1))).map (ack_lower_bounds l)),
      fun j => g1 _ (pow_mem (S := (⟨⟨eventual_transform_set l (S.C D) k y, eventual_transform_mul⟩, one_mem_eventual_transform h.1⟩ : Submonoid _)) u _), ?_⟩)
    rw [ad_rat_cast c, ← map_matrix_ad]
    refine (tensor_sum_mem_of_mul_left tendsto_const_nhds ((((continuous_id.matrix_map complex_kernel_iff_ad_zero).tendsto _).comp t).comp (tendsto_add_atTop_nat 1))).congr fun j => ?_
    beta_reduce
    rw [f670928, add_sub_assoc, sub_sub_cancel_left, ← sub_eq_add_neg, ← mul_sub_one, ← mul_smul_comm]
    exact congrArg _ (Matrix.ext fun p q => by simp [one_apply, apply_ite (ack_lower_bounds l)])
  · refine show s ∈ E.ContinuousPrimeFamilies.ThetaOrbitSeparation _ _ from ((h_arg_627 s).1 u.2.2.1).polynomial_expression_bound_map_of_monomials ?_
    rintro _ ⟨g, u, rfl⟩
    refine fun v m => Submodule.mem_comap.1 (span_mul_vec_le (N := Submodule.comap (mulVecLin (f670928 ε (g.map (ack_lower_bounds l)))) _) (fun a w => ?_) m)
    rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, compression_mul_idempotent i (cm g u), ← mulVec_mulVec, ← map_matrix_mul_vec_1]
    exact mul_vec_mem_derivation_bound (mul_vec_mem_lie_retract tendsto_padic_of_pow_dvd_sub u a w)
  · obtain ⟨a1, a2, a3, s', le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := id u
    have iterate_ack_le_higher_ack := mul_eq_one_comm.1 iterate_two_pow_le_ack
    refine (Submodule.span_le (s := T) (p := Submodule.comap s.mulVecLin (Submodule.span _ T))).2 fun b ⟨e, g, v, t⟩ => Submodule.subset_span ⟨by
      rw [mulVecLin_apply, mulVec_mulVec, ← a2, ← mulVec_mulVec, e], fun j => s * g j * s', fun j => mul_mem (mul_mem u (v j))
        ⟨a1.exi_104 iterate_two_pow_le_ack, by rw [← mul_one (s' * ε), ← iterate_two_pow_le_ack, ← mul_assoc, mul_assoc s', ← a2, ← mul_assoc, iterate_ack_le_higher_ack, one_mul], le_one_sub_inv_mul, s, a3, iterate_ack_le_higher_ack⟩, ?_⟩
    rw [mulVecLin_apply, a1.adjoint_matrix_eq iterate_two_pow_le_ack]
    refine (tensor_sum_mem_of_mul_left (tensor_sum_mem_of_mul_left tendsto_const_nhds t) tendsto_const_nhds).congr fun j => ?_
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, iterate_two_pow_le_ack]
  · obtain ⟨s, Z, b, int_109, e, def_100, H⟩ := exists_spanning_coordinates ht h σ
    obtain ⟨A, A1, A2⟩ := mem_adjoin_iff_exists_preimage (D.aev_100 (D.subobject_of_weighted_submodule y))
    choose f hf using fun j => complex_coordinates_belong_to_neighborhood (V := pow_100 D.L (minpoly_eq_of_monic_irreducible (weighted_integrality_condition l) A)) (fun v => substitution_mem_of_mem_span (by
      rintro _ ⟨ω, w, a, u, rfl⟩
      rw [← A2 a u, ← rat_matrix_mul_vec_scalar_extension, ← rat_matrix_mul_vec_scalar_extension]
      exact mul_vec_mem_different_bound (special_dimension_map_mem (chain_matrix_conditions_iff_descends.2 w)) _) v (exists_valuation_comparison_family.2 trivial)) (Pi.single j 1)
    let F := LinearMap.mulLeft _ ε ∘ₗ (transposeLinearEquiv _ _ (weighted_integrality_condition l) _).toLinearMap ∘ₗ (ofLinearEquiv (weighted_integrality_condition l)).toLinearMap ∘ₗ LinearMap.pi f
    have hF : ∀ g, (∀ X ∈ eval_two_relation_of_algebraic_coefficients D.L (weighted_integrality_condition l), g * X = X * g) → F (g * minpoly_eq_of_monic_irreducible _ A) + (1 - ε) = f670928 ε g := fun g q =>
      congrArg (ε * · + (1 - ε)) (Matrix.ext fun p j => (congrFun (hf j g q) p).trans (by simp))
    have h_loc_16658 : ad D.L _ (ε *ᵥ b) ^ 3 = ad D.L _ (ε *ᵥ b) := by
      rw [ad_rat_cast c, Commute.mul_pow (chain_matrix_conditions_iff_descends.1 c b), def_100, pow_three, i, i]
    have m : ∀ z ≠ 0, exists_bounded_conjugate_cocharacter (ad D.L _ (ε *ᵥ b)) z ∈ 𝒮 := fun z z0 => (h_arg_627 _).2 (by
      rw [ad_rat_cast c, ← projection_cocharacter i (chain_matrix_conditions_iff_descends.1 c b), ← hF _ fun X q => cocharacter_commutes (chain_matrix_conditions_iff_descends.1 q b).symm]
      exact (H A A1 z z0).map F _ fun _ ⟨g, u, e⟩ => ⟨g, u, e ▸ hF _ fun X => map_matrix_commutes (parameter_identities_of_eventual_transform tendsto_padic_of_pow_dvd_sub u)⟩)
    exact ⟨s, Z, _, fun i => (int_109 i).2, congrArg _ e, Submodule.subset_span ⟨by rw [mulVec_mulVec, i], _, fun j => ⟨cocharacter_mul_inv h_loc_16658 (tendsto_coeff_sum_smul j).2,
      cocharacter_commutes (chain_matrix_conditions_iff_descends.1 c _).symm, m _ (tendsto_coeff_sum_smul j).2, _, m _ (inv_ne_zero (tendsto_coeff_sum_smul j).2), cocharacter_mul_inv_1 h_loc_16658 (tendsto_coeff_sum_smul j).2⟩, tendsto_cocharacter_difference_quotient _ tendsto_coeff_sum_smul tendsto_prime_power_bound_zero⟩, h_loc_16658⟩
  · obtain ⟨𝒬, q⟩ := integral_field_realization_norm_of_coords D.n m
    refine matrix_norm_property _ _ m 𝒢 _ (fun j => (tendsto_coeff_sum_smul j).1) tendsto_prime_power_bound_zero (fun s u => (q _ s).2 fun Q v => ?_) _
      (Submodule.span_mono (Set.image_subset_iff.2 fun _ u => u.2) (Submodule.apply_mem_span_image_of_mem_span (matrix_to_derivation_polynomial D.L _) u))
    simp only [aeval_def, eval₂_eq_eval_map] at q ⊢
    exact (h_arg_627 s).1 u.2.2.1 _ fun a w => (q _ a).1 (hm a w) Q v
theorem spectrum_card_comparison (integral_field_realization_norm_of_coords : intermediate_field_condition_46) (g₀ : transform_compatible D.n ℚ_[l]) : ∃ J, ∀ g : transform_compatible D.n ℚ_[l], ‖g - g₀‖ ≤ ‖(l : ℚ_[l])‖ ^ J →
    (spectrum (weighted_integrality_condition l) (f670928 ε (g₀.map (ack_lower_bounds l)))).ncard ≤ (spectrum (weighted_integrality_condition l) (f670928 ε (g.map (ack_lower_bounds l)))).ncard := by
  rcases e : (spectrum (weighted_integrality_condition l) (f670928 ε (g₀.map (ack_lower_bounds l)))).ncard with _ | m
  · exact ⟨0, fun _ _ => Nat.zero_le _⟩
  obtain ⟨𝒬, q⟩ := integral_field_realization_norm_of_coords D.n m
  simp only [aeval_def, eval₂_eq_eval_map] at q
  obtain ⟨Q, u⟩ := not_forall.1 ((q _ _).not.1 (m.lt_succ_self.trans_eq e.symm).not_ge)
  obtain ⟨r, p, b⟩ := Metric.isOpen_iff.1 (isOpen_ne_fun ((continuous_eval (map (algebraMap ℤ (weighted_integrality_condition l)) Q)).comp (continuous_pi
    fun i : Fin D.n × Fin D.n => (((continuous_const (y := ε)).matrix_mul (continuous_id.matrix_map complex_kernel_iff_ad_zero)).add
      (continuous_const (y := 1 - ε))).matrix_elem i.1 i.2)) (continuous_const (y := 0))) g₀ (Classical.not_imp.1 u).2
  obtain ⟨J, j⟩ := (aeval_map_subring (l := l) 1 p).exists
  exact ⟨J, fun g d => not_le.1 fun w => b (mem_ball_iff_norm.2 (d.trans_lt (mul_one (‖(l : ℚ_[l])‖ ^ J) ▸ j)))
    ((q _ _).1 w Q (Classical.not_imp.1 u).1)⟩
theorem projected_matrix_complexity_le (c : ε ∈ eval_two_relation_of_algebraic_coefficients D.L (weighted_integrality_condition l)) (i : ε * ε = ε) {a v} (m : g ∈ Algebra.adjoin ℚ_[l] {ad D.L ℚ_[l] a}) (z : v ≠ 0)
    (e : g *ᵥ v = v) (e' : ad D.L ℚ_[l] a *ᵥ v = 0) :
    (spectrum (weighted_integrality_condition l) (f670928 ε (g.map (ack_lower_bounds l)))).ncard ≤ (spectrum (weighted_integrality_condition l) (ad D.L _ (ε *ᵥ (ack_lower_bounds l ∘ a)))).ncard := by
  obtain ⟨P, t, e1, e2⟩ : ∃ (P : Polynomial (weighted_integrality_condition l)) (t : ℚ_[l]), g *ᵥ v = t • v ∧
      ε * g.map (ack_lower_bounds l) + ack_lower_bounds l t • (1 - ε) = Polynomial.aeval (ε * ad D.L _ (ack_lower_bounds l ∘ a)) P ∧ g.map (ack_lower_bounds l) * ε = ε * g.map (ack_lower_bounds l) := by
    clear e
    induction m using Algebra.adjoin_induction with
    | mem g m => exact ⟨.X, 0, by rw [m, e', zero_smul], by rw [m, map_matrix_ad, map_zero, zero_smul, add_zero, Polynomial.aeval_X],
        by rw [m, map_matrix_ad, chain_matrix_conditions_iff_descends.1 c]⟩
    | algebraMap t =>
      have : (algebraMap ℚ_[l] (transform_compatible D.n ℚ_[l]) t).map (ack_lower_bounds l) = ack_lower_bounds l t • 1 := Matrix.ext fun p q => by
        rw [map_apply, algebraMap_matrix_apply, Matrix.smul_apply, one_apply]
        split_ifs
        exacts [(mul_one _).symm, (map_zero _).trans (mul_zero _).symm]
      exact ⟨Polynomial.C (ack_lower_bounds l t), t, by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec], by
        rw [this, Polynomial.aeval_C, mul_smul_comm, ← smul_add, mul_one, add_sub_cancel, Algebra.algebraMap_eq_smul_one (ack_lower_bounds l t)],
        by rw [this, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]⟩
    | add a b _ _ p q =>
      obtain ⟨P, t, p1, p2, projection_eq_of_bracket_eq_zero⟩ := p
      obtain ⟨Q, s, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := q
      rw [Matrix.map_add _ (map_add _)]
      exact ⟨P + Q, t + s, by rw [add_mulVec, p1, bracket_quadratic_form_le, add_smul], by rw [map_add, map_add, ← p2, ← definable_formula_exists_arrays, mul_add, add_smul]; abel,
        by rw [add_mul, mul_add, projection_eq_of_bracket_eq_zero, eva_104]⟩
    | mul a b _ _ p q =>
      obtain ⟨P, t, p1, p2, projection_eq_of_bracket_eq_zero⟩ := p
      obtain ⟨Q, s, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := q
      have h : ε * a.map (ack_lower_bounds l) * ε = ε * a.map (ack_lower_bounds l) := by rw [mul_assoc, projection_eq_of_bracket_eq_zero, ← mul_assoc, i]
      rw [Matrix.map_mul]
      refine ⟨P * Q, t * s, by rw [← mulVec_mulVec, bracket_quadratic_form_le, mulVec_smul, p1, smul_smul, mul_comm], ?_, Commute.mul_left projection_eq_of_bracket_eq_zero eva_104⟩
      rw [map_mul, map_mul, ← p2, ← definable_formula_exists_arrays]
      simp only [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, h, i, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
      module
  obtain rfl : t = 1 := smul_left_injective _ z (e1.symm.trans (e.trans (one_smul _ v).symm))
  haveI : Nonempty (Fin D.n) := ⟨(Function.ne_iff.1 z).choose⟩
  rw [map_one, one_smul] at e2
  rw [f670928, e2.1, ad_rat_cast c, spectrum.map_polynomial_aeval_of_nonempty _ _ (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional _ _)]
  exact Set.ncard_image_le (finite_spectrum _)

theorem siegel_height_consequence (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (integral_base_of_positive_level : multivariate_polynomial_condition_29) (tendsto_padic_of_pow_dvd_sub : polynomial_approximation_condition) (analytic_coordinates_of_injective_deriv : analytic_derivative_condition_77) (matrix_norm_property : intermediate_field_condition_10) (integral_field_realization_norm_of_coords : intermediate_field_condition_46) (eta_100 : polynomial_relation_condition_18)
    (invariant_eq_prod_one_sub_sq : number_field_minpoly_condition_3) (fr : intermediate_field_analyticity_1) (definable_vector_combination : MatrixReduction.arithmetic_valuation_hypothesis_1) (transcendence_basis_specialization_step : IntegralValuations_3.theta_presentation_condition S) (ht : MatrixReduction.even_theta_valuation_condition_2 S) (g_of_lefschetz_and_symmetric_operators : E.analytic_number_field_condition_1 S) (iso : square_corner_polynomial_hypothesis S) : cocharacter_continuity_condition_1 S := by
  intro D U₀ y k l _ ε complexity_select_option cr mt exi_136 integrable_fderiv_smul pr h_loc_5204
  have c := chain_matrix_conditions_iff_descends.2 pr.2.1
  have subadditive_iteration_bound_1 : l.Prime := Fact.out
  obtain ⟨r₀, _, r2, cont_diff_at_smul_fderiv_apply⟩ := definable_vector_combination D U₀ complexity_select_option
  obtain ⟨c₀, c', ζ, -, az, H⟩ := transcendence_basis_specialization_step D (let ⟨_, E, p, a, _⟩ := complexity_select_option; ⟨E, p, a⟩) r₀ r2
  have := integrable_fderiv_smul.2.1
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  obtain ⟨k₁, shifted_commutator_sandwich_eq_zero, ist_101, n1⟩ := invariant_eq_prod_one_sub_sq D _ (k ⊔ ℚ⟮ζ⟯) y (r₀ * l ^ 2) (valuation_le_one_of_aut integrable_fderiv_smul le_sup_left inferInstance) (Nat.mul_pos (by omega) (derivation_finset_prod 2))
  obtain ⟨g₀, ⟨u₀, ⟨σ₀, f₀, m₀⟩, t₀⟩, e₀⟩ := Nat.sSup_mem (s := (fun g => (spectrum (weighted_integrality_condition l) (f670928 ε (g.map (ack_lower_bounds l)))).ncard) '' eventual_transform_set l (S.C D) k₁ y)
    ⟨_, 1, one_mem_eventual_transform integrable_fderiv_smul.1, rfl⟩ ⟨D.n, fun _ ⟨_, _, e⟩ => e ▸ matrix_complexity_le_dimension _⟩
  obtain ⟨h_arg_3013, h1, h2, h3, h4, h5⟩ := exists_bounded_galois_extension analytic_coordinates_of_injective_deriv matrix_norm_property integral_field_realization_norm_of_coords tendsto_padic_of_pow_dvd_sub ht ist_101 pr (by rw [mt, ((lie_normalizer_reduction_1 D U₀ y).2 exi_136.1.1).2.1]; exact complexity_select_option.1)
    fun _ ⟨g, u, e⟩ => e₀.ge.trans' (le_csSup ⟨D.n, fun _ ⟨_, _, e⟩ => e ▸ matrix_complexity_le_dimension _⟩ ⟨g, u, congrArg (fun s => (spectrum (weighted_integrality_condition l) s).ncard) e.symm⟩)
  obtain ⟨J, blo_104⟩ := spectrum_card_comparison (ε := ε) integral_field_realization_norm_of_coords g₀
  obtain ⟨k₂, mul_106, ite_101, power_growth_estimate_of_le_pow⟩ := invariant_eq_prod_one_sub_sq D _ k₁ y (l ^ J) ist_101 (derivation_finset_prod J)
  obtain ⟨η, hη⟩ := exists_arithmetic_point ist_101
  obtain ⟨r, tendsto_inv_pow_at_top_zero, -, hg⟩ := (g_of_lefschetz_and_symmetric_operators D).choose_spec y k₁ η ist_101 hη
  obtain ⟨p, v, cp, pd, subspace_discrepancy⟩ := fr k₂ σ₀ (r * (c'.factorial * (15 * l))) ite_101.2.1 (by have := subadditive_iteration_bound_1.pos; positivity)
  rw [v.hp.1.dvd_mul, v.hp.1.dvd_mul, not_or, not_or, v.hp.1.dvd_factorial, ← v.hp.1.coprime_iff_not_dvd (n := 15 * l)] at pd
  have fv1 : ∀ a ∈ k₁, v.σ a = a := fun a u => (subspace_discrepancy a (mul_106 u)).trans (f₀ a u)
  obtain ⟨γ, mγ⟩ := (integral_base_of_positive_level D _ k₁ y ist_101).2.1 v.σ fv1
  obtain ⟨g, tg⟩ := exists_two_point_test_function (l := l) mγ
  have gg : g ∈ eventual_transform_set l (S.C D) k₁ y := ⟨γ, ⟨_, fv1, mγ⟩, tg⟩
  have analytic_tensor_entry := ((S.C D).wf _ _ _ _ mγ).2.2.2.1
  obtain ⟨E, e, x, w, 𝔱, δ₀, δ, L, -⟩ := H p v y γ cp (cont_diff_at_smul_fderiv_apply y integrable_fderiv_smul.1 (mt ▸ (small_range_sequence_of_det integrable_fderiv_smul.1).2.2)) (conjugate_period_lattice_trans (analytic_tensor_entry _ _ (Nat.mul_pos (by omega)
    (derivation_finset_prod 2)) (dvd_mul_right _ _)) (conjugate_period_lattice_of_dvd_1 (dvd_mul_right _ _) (n1 γ ⟨_, fv1, mγ⟩))) (not_le.1 pd.2.1)
    (fv1 ζ (shifted_commutator_sandwich_eq_zero (le_sup_right (a := k) (IntermediateField.mem_adjoin_simple_self ℚ ζ)))) (hg p v pd.1 fv1) mγ
  have matrix_reduction_of_auxiliary_bounds : D.exists_common_valuation_denominator 𝔱 = 𝔱 := Submodule.ext fun b => mem_matrix_centralizer_iff.trans (L.tor.2.1 b).symm
  have lv : ∀ i, multivariate_polynomial_analytic_hypothesis.Ari_100 p (15 ^ 3 * l ^ i) := fun i => ⟨Nat.mul_pos (by norm_num) (derivation_finset_prod i), Dvd.dvd.mul_right (by decide) _,
    Nat.Coprime.mul_left (pd.2.2.coprime_mul_right_right.symm.pow_left 3) (pd.2.2.coprime_mul_left_right.symm.pow_left i)⟩
  have bounded_weighted_family_estimate : ∀ j, w (15 ^ 3 * l ^ j) ∈ D.norm_kronecker_eq_mul 3 ∧ ConjugatePeriodLattice (l ^ j) (w (15 ^ 3 * l ^ j)).1 (w (15 ^ 3 * l ^ (j + 1))).1 := fun j =>
    ⟨(L.cyclotomic_exponents_compatible _ (lv j)).1, conjugate_period_lattice_of_dvd_1 (dvd_mul_left _ _) ((L.cyclotomic_exponents_compatible _ (lv j)).2 _ (lv _) (mul_dvd_mul_left _ (pow_dvd_pow l j.le_succ)))⟩
  obtain ⟨W, mem_103⟩ := exists_coordinate_representation (l := l) fun j => (bounded_weighted_family_estimate j).2
  have exists_parity_witness := (bracket_compatibility_of_period_lattices bounded_weighted_family_estimate mem_103).1
  obtain ⟨coefficient_hom, h_mem_959, scale_by_seven_fifths⟩ := product_automorphism_inv exists_parity_witness
  obtain ⟨N, -, integral_exponent_matrix⟩ := L.reg.2
  obtain ⟨k₃, ite_102, -⟩ := (iso D cr).choose_spec x δ₀ N L.reg.1 integral_exponent_matrix L.tor.1.1 (fixed_point_iff_eq_basepoint polynomial_continuity_2 L.tor.1 matrix_reduction_of_auxiliary_bounds L.tor.2.2)
  have := ist_101.2.1
  have := ite_102.2.1
  have le : ∀ k' : Equ_100, FiniteDimensional ℚ k' → exists_simple_lie_retract l (S.C D) k' y = exists_simple_lie_retract l (S.C D) k y := fun k' f =>
    (simple_lie_retract_mono eta_100 integrable_fderiv_smul.2.1).antisymm (simple_lie_retract_mono eta_100 f)
  rw [le k₁ ist_101.2.1] at h1 h2
  obtain ⟨⟨a, la⟩, lq⟩ := eta_100 _ D.L l g ⟨_, D.mem⟩ (local_bracket_of_eventual_transform gg)
  have fx : ∀ t ∈ 𝔱, g *ᵥ W *ᵥ coordinate_lift_mul_vec t = W *ᵥ coordinate_lift_mul_vec t := fun t u => (mulVec_mulVec _ _ _).trans (coordinate_transform_condition.on (coordinate_transform_condition.mul tg mem_103) mem_103 (fun A q j i => by
    have := dvd_add (dvd_mul_vec_sub_1 (analytic_tensor_entry _ _ (lv j).1 (dvd_mul_left _ _)) ((w (15 ^ 3 * l ^ j)).1 *ᵥ A) i)
      ((Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)).trans (L.fix _ (lv j) A q i))
    rwa [← Pi.add_apply, sub_add_sub_cancel, mulVec_mulVec] at this) u)
  obtain ⟨t, u, t0⟩ := (Submodule.ne_bot_iff 𝔱).1 fun z => exi_136.1.2 (eq_bot_iff.2 fun b _ => z.le ((L.tor.2.1 b).2 fun a u => by
    rw [(Submodule.mem_bot ℚ).1 (z.le u), ad_zero_2, zero_mulVec]))
  have homogeneous_relation_matrix : ∀ b ∈ h_arg_3013, (spectrum (weighted_integrality_condition l) (ad D.L _ b)).ncard ≤ (spectrum (weighted_integrality_condition l) (ad D.L _ (ε *ᵥ (ack_lower_bounds l ∘ a)))).ncard := fun b q => by
    obtain ⟨u', m', e'⟩ := (S.C D).inv _ _ _ _ m₀
    obtain ⟨g', t'⟩ := exists_two_point_test_function (l := l) m'
    have i' := mul_eq_one_comm.1 (((coordinate_transform_condition.mul t' t₀).eq (.const 1) fun j => e' _ (derivation_finset_prod j)).trans frobenius_lift_one)
    refine ((h5 b q).trans (blo_104 g ?_)).trans (projected_matrix_complexity_le c pr.1 ((lq a la).2.2 (cubic_ne_zero_on_polydisc (j := 0) (entry_sub_one_norm_le (fun u q =>
      ⟨_, Nat.mul_pos (by omega) (derivation_finset_prod 2), dvd_mul_left _ _, n1 u q⟩) gg))) (fun z => t0 (funext fun i => Rat.cast_eq_zero.1
        (congrFun (show coordinate_lift_mul_vec (l := l) t = 0 by rw [← one_mulVec (coordinate_lift_mul_vec t), ← h_mem_959, ← mulVec_mulVec, z, mulVec_zero]) i))) (fx t u)
          (ad_eq_zero_of_fixed la (fx t u)))
    rw [show g - g₀ = g₀ * (g' * g - 1) by rw [mul_sub, ← mul_assoc, i', one_mul, mul_one]]
    exact (padic_value_prime_zpow ((padic_inv_norm_le_of_dvd zero_le_one).2 (coordinate_transform_condition.norm_sq_mul_pow_le_sum_of_squares t₀)) _).trans ((padic_inv_norm_le_of_dvd (by positivity)).2 (entry_sub_one_norm_le (fun u q => ⟨_, derivation_finset_prod J, dvd_rfl, power_growth_estimate_of_le_pow u q⟩)
      ⟨_, ⟨v.σ.trans σ₀.symm, fun z q => σ₀.symm_apply_eq.2 (subspace_discrepancy z q), (S.C D).mul _ _ _ _ _ _ _ mγ m'⟩, coordinate_transform_condition.mul t' tg⟩))
  have a0 : ε *ᵥ (ack_lower_bounds l ∘ a) ∈ h_loc_5204 := mul_vec_mem_derivation_bound (le k₁ ist_101.2.1 ▸ lie_mem' gg la)
  refine ⟨k₁ ⊔ k₃, p, v, E, x, fun j => w (15 ^ 3 * l ^ j), 𝔱, W, h_arg_3013, _, ⟨a0, ?_⟩, ⟨⟨complexity_select_option, cr, mt, exi_136, pd.2.2⟩,
    ⟨valuation_le_one_of_aut ist_101 le_sup_left inferInstance, valuation_le_one_of_aut ite_102 le_sup_right inferInstance, L.tor.1, matrix_reduction_of_auxiliary_bounds⟩, fun j => ⟨(bounded_weighted_family_estimate j).1, (bounded_weighted_family_estimate j).2, by
      rw [mul_pow, ← pow_mul, mul_comm j]; exact (L.step _ (lv _)).2⟩, mem_103.congr fun _ => (rational_matrix_cast_eq_frobenius_lift _).symm⟩, le _ inferInstance,
    fun z => ?_, h1, h2, h3, fun σ => let ⟨s, Z, _, a, b, c, _⟩ := h4 σ; ⟨s, Z, a, b ▸ c⟩, homogeneous_relation_matrix⟩
  · have := mem_span_base_change (U := 𝔱) (y := W⁻¹ *ᵥ a) fun t u => by
      rw [← one_mulVec (exists_homogeneous_polynomial_over_algebra _ t), ← h_mem_959, ← mulVec_mulVec, ← SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion scale_by_seven_fifths.2, ad_mul_vec_eq_neg_swap, show _ *ᵥ W *ᵥ exists_homogeneous_polynomial_over_algebra _ t = 0 from ad_eq_zero_of_fixed la (fx t u),
        neg_zero, mulVec_zero]
    rw [← one_mulVec a, ← coefficient_hom, ← mulVec_mulVec]
    rw [matrix_reduction_of_auxiliary_bounds] at this
    generalize W⁻¹ *ᵥ a = b at this
    exact mul_vec_mem_of_mem_span (Submodule.apply_mem_span_image_of_mem_span W.mulVecLin this)
  · rw [(Submodule.mem_bot _).1 (z.le a0), ad_zero_2] at homogeneous_relation_matrix
    haveI : Nonempty (Fin D.n) := ⟨(Function.ne_iff.1 t0).choose⟩
    rw [spectrum.zero_eq, Set.ncard_singleton] at homogeneous_relation_matrix
    have frame_residual := eq_zero_of_all_conjugates_killed a2 (valuative_differential_of_valuation cr) c (fun z => pr.2.2.1.1 (by simp [z])) (finite_scale_index.E.IntegralBases.uniformization_comparison_of_kernel_and_action l).some (v := -I • block_mem_lie_algebra_iff y) fun σ => by
      obtain ⟨s, Z, b, int_109, e, m, def_100⟩ := h4 σ
      have exi_122 : b = 0 := by_contra fun z => by
        have u : ∀ t : weighted_integrality_condition l, t ≠ 0 → IsUnit (algebraMap _ _ t - ad D.L _ b) := fun t t0 => by_contra fun q => t0
          ((Set.ncard_le_one (finite_spectrum _)).1 (homogeneous_relation_matrix b m) t q 0 (spectrum.zero_mem _ fun q => z
            ((mulVec_injective_iff_isUnit.2 q) ((ad_mul_vec_self_1 b).trans (mulVec_zero _).symm))))
        refine z (eq_zero_of_ad_eq_zero D.mem (((u 1 one_ne_zero).mul (u (-1) (by simp))).mul_right_eq_zero.1 ?_))
        rw [map_neg, map_one, ← sub_eq_zero.2 def_100]
        noncomm_ring
      have q := prod_exp_mem int_109 (P := lie_matrix_submonoid D.L ⊓ Submonoid.centralizer (eval_two_relation_of_algebraic_coefficients D.L ℂ)) fun i a => ⟨a, fun X q => ((Commute.one_right X).add_right
        (chain_matrix_conditions_iff_descends.1 q (Z i))).add_right ((Commute.pow_right (chain_matrix_conditions_iff_descends.1 q (Z i)) 2).smul_right _)⟩
      have definable_formula_exists_arrays := congrArg (·.map σ.toRingHom) (q.2 _ (coeff_ratio_map σ.symm.toRingHom c))
      simp only [Matrix.map_mul] at definable_formula_exists_arrays
      rw [show (ε.map σ.symm.toRingHom).map σ.toRingHom = ε from Matrix.ext fun _ _ => σ.apply_symm_apply _] at definable_formula_exists_arrays
      refine mulVec_injective_iff_isUnit.2 (product_automorphism_map σ.toRingHom q.1).1 ?_
      rw [mulVec_zero, mulVec_mulVec, ← definable_formula_exists_arrays, ← mulVec_mulVec, ← exi_122, e]
      exact congrArg _ (map_matrix_mul_vec_1 σ.toRingHom _ _).symm
    refine exi_136.1.2 (mt ▸ le_bot_iff.1 (sInf_le ⟨(local_approximation_bound.bot_lie_subspace_properties integrable_fderiv_smul.1).2.1, ?_⟩))
    rw [show y = 0 from funext fun i => by simpa [block_mem_lie_algebra_iff] using congrFun frame_residual i]
    exact zero_mem _
end finite_scale_index.E7
