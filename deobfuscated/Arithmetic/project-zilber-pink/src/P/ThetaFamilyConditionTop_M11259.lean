import P.FieldRangeLeOfRatiosGenerate_M97992
import P.TorsionFreeOfInjective_M15436
import P.ExistsIntertwiningCongruenceElement_M34576

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.IntegralValuations.P
open finite_scale_index.valuation_polynomial_data_1 Matrix
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext
open integral_matrix_polynomial_bound (WeightedPullbackData Eqv Gal_100 pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses)
variable {Fs : ℕ → ℕ} {OrthogonalMatrixSplitting : DerivationEmbeddingInvariance}

theorem theta_family_condition_top {D : IsHypersurfacePresentation} {𝔱 : RootCorootAxioms D.n} {C : D.LevelIndexedCoordinateFamily} {M : ℕ} {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} (h_ne_79 : One D 𝔱) (hM : 0 < M)
    (h3 : 3 ∣ M) (hIs : Is o 1 C M m) : m.theta_family_condition ⊤ := by
  classical
  have hns : ∀ i, ∃ (N : ℕ) (b : (m.κ →₀ ℕ) → MvPolynomial m.κ Alg_100), MvPolynomial.X i ^ N -
      ∑ c ∈ m.χ, b c * MvPolynomial.monomial c 1 ∈ RingHom.ker (MvPolynomial.aeval m.z : MvPolynomial m.κ Alg_100 →ₐ[Alg_100] T.R) := by
    intro i
    refine monomial_vanishing_of_relations _ m.χ (fun w hw h_monic_17 => ?_) i
    by_contra hw0
    obtain ⟨c, hc, h_loc_8932⟩ := theta_relations_of_nonzero_point h_ne_79 hM h3 hIs w hw0 fun P hP => hw P hP
    have := h_monic_17 c hc
    rw [MvPolynomial.aeval_monomial, map_one, one_mul] at this
    exact (Finsupp.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (h_loc_8932 i hi)) this
  choose N b hb using hns
  have h_iff_13 : ∀ i, ∀ c ∈ m.χ, MvPolynomial.aeval m.z (b i c) ∈ m.A ⊤ ⊤ := by
    intro i c hc
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine sum_mem fun μ hμ => mul_mem ?_ (prod_mem fun j _ =>
      pow_mem (show m.z j ∈ m.A ⊤ ⊤ from Subring.subset_closure (Or.inr ⟨j, rfl⟩)) _)
    refine (show _ ∈ m.A ⊤ ⊤ from Subring.subset_closure (Or.inl ?_))
    refine Subring.mem_map.2 ⟨(b i c).coeff μ, ?_, rfl⟩
    exact ⟨trivial, by simp⟩
  intro i
  refine ⟨N i, fun c => if hc : c ∈ m.χ then (⟨MvPolynomial.aeval m.z (b i c), h_iff_13 i c hc⟩ : m.A ⊤ ⊤) else 0, ?_⟩
  have h1 := hb i
  rw [RingHom.mem_ker, map_sub, map_pow, MvPolynomial.aeval_X, map_sum, sub_eq_zero] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun c hc => ?_
  dsimp only
  rw [dif_pos hc, map_mul, MvPolynomial.aeval_monomial, map_one, one_mul]
  rfl
theorem norm_estimate_of_orthogonal_splitting (transfer_invariant_valuation_predicate : PolynomialMethods.GradedFractionGenerators Fs) (eventually_mem_span_over_subring : PolynomialMethods.M.local_coordinate_bound_of_large_subset Fs) : PolynomialMethods.M.ultrafilter_weight_splitting_principle (PolynomialMethods.mem_succ_of_bounded_iteration Fs) OrthogonalMatrixSplitting := fun _ _ _ _ _ T _ m valuation_filtration_piece derivation_residue_set z =>
  PolynomialMethods.M.absolute_bound_mono ((eventually_mem_span_over_subring T m valuation_filtration_piece z.lie_comparison_of_root_relations.1).2.2 (theta_family_condition_top derivation_residue_set.1 z.padic_complex_valuation_partial_deriv.1 z.padic_complex_valuation_partial_deriv.2.1 z.is)) (transfer_invariant_valuation_predicate.homogeneous_relation_matrix 1)

theorem orthogonal_splitting_of_differential_bounds (transfer_invariant_valuation_predicate : PolynomialMethods.GradedFractionGenerators Fs) (zero_free_polydisc_iff_ring_bifiltration : sized_presentation_condition) (first_factor_relation_of_product : analytic_derivative_condition_23) (ta : number_field_absolute_value_condition_6) (sp : PolynomialMethods.M.intermediate_field_valuation_condition_14 Fs) (it : PolynomialMethods.M.field_valuation_bound Fs) (de : PolynomialMethods.M.scale_intermediate_field_valuation_condition Fs OrthogonalMatrixSplitting)
    (galois_compatibility_of_surjective_hom : PolynomialMethods.M.differential_integrality_condition_3 Fs OrthogonalMatrixSplitting) (eventually_mem_span_over_subring : PolynomialMethods.M.local_coordinate_bound_of_large_subset Fs) (nb : PolynomialMethods.M.mul_pair_matrix_eq_mul_single Fs) : PolynomialMethods.M.exists_small_kernel_vector_3 (PolynomialMethods.mem_succ_of_bounded_iteration Fs) OrthogonalMatrixSplitting := by
  classical
  intro D 𝔱 ρ C M T o m valuation_filtration_piece derivation_residue_set z
  have ch := transfer_invariant_valuation_predicate.exi_103 z.sd.1
  obtain ⟨M0, lie_word_functional_list, is, -⟩ := z.padic_complex_valuation_partial_deriv
  have on := derivation_residue_set.1
  have m0 := z.lie_comparison_of_root_relations.1
  obtain ⟨π, s, d, F, dl, -, sp⟩ := sp T m valuation_filtration_piece z.lie_comparison_of_root_relations
  have d2 := transfer_invariant_valuation_predicate.mul (Fs valuation_filtration_piece) (a := 2) (c := Fs valuation_filtration_piece)
  obtain ⟨x, x1, xs, de⟩ := de D M T o m (Fs (Fs valuation_filtration_piece)) z.split_frame_polynomial_bound.up 𝔱 ρ derivation_residue_set.up
  have deformed_anticommutator := xs.exists_intermediate_field_with_indep_generators
  obtain ⟨v, v1, ta⟩ := ta D 𝔱 ρ C M T o m on M0 lie_word_functional_list is x x1
  have al : ∀ f, T.ev x f ∈ Alg_100 := fun f => mem_algebraicClosure_iff.2 (((m.is_integral_over_top f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict Alg_100 fun a => m.generated_subring_le (S := Alg_100.toSubring.comap (T.ev x : T.R →+* ℂ))
      (fun c _ => show T.ev x _ ∈ Alg_100 by rw [AlgHom.commutes]; exact c.2) deformed_anticommutator a.2) (T.ev x : T.R →+* ℂ) rfl).isAlgebraic.restrictScalars ℚ)
  obtain ⟨S, hS⟩ : ∃ S : Set T.X, S = {y | ∃ g, PolynomialMethods.IteratedIdealBounds (Fs (Fs (Fs valuation_filtration_piece))) (o.mat g) ∧ Commute (o.mat g) (pairing_condition_of_abs_det_le ρ.ω) ∧ g • x = y} := ⟨_, rfl⟩
  have prime_level_subgroup_1 : ∀ y ∈ S, PolynomialMethods.M.sequence_index_bound m (Fs (Fs (Fs (Fs (Fs valuation_filtration_piece))))) y := fun y a => by
    obtain ⟨g, u, -, rfl⟩ := hS.le a
    exact ((eventually_mem_span_over_subring T m (Fs (Fs (Fs (Fs valuation_filtration_piece)))) m0.up).1 m g m0.up ((galois_compatibility_of_surjective_hom (Fs (Fs (Fs valuation_filtration_piece))) T D D o 1 M m z.split_frame_polynomial_bound.up).1 D 1 M m g _ z.split_frame_polynomial_bound.up u
      (by rw [mul_one, one_mul]))).2.2.1 x xs.up
  have it' := it T m (Fs (Fs (Fs (Fs (Fs valuation_filtration_piece))))) m0.up (d + 2) (by omega) S prime_level_subgroup_1 fun f a k u =>
    de (d + 2) (by omega) f a k fun g b c => u _ (hS.ge ⟨g, b, c, rfl⟩)
  obtain ⟨K1, sp⟩ := sp (Fs (Fs (Fs (Fs (Fs valuation_filtration_piece))))) (by omega)
  have e1 : ∀ g, PolynomialMethods.IteratedIdealBounds (Fs (Fs (Fs valuation_filtration_piece))) (o.mat g) → WeightedPullbackData D D (Fs (Fs (Fs (Fs valuation_filtration_piece)))).factorial (o.mat g) := fun g a =>
    PolynomialMethods.M.entry_bound_and_exists_pullback transfer_invariant_valuation_predicate (PolynomialMethods.M.height_growth_bounds_mono_1 z.sd) a ((o.inj.2 _).1 ⟨g, rfl⟩).choose_spec
  have e0 := (Fs (Fs (Fs (Fs valuation_filtration_piece)))).factorial_pos
  have el := transfer_invariant_valuation_predicate.factorial_mem_prime_of_log_norm_bound (Fs (Fs (Fs (Fs valuation_filtration_piece)))) (a := (Fs (Fs (Fs (Fs valuation_filtration_piece)))))
  generalize (Fs (Fs (Fs (Fs valuation_filtration_piece)))).factorial = e at e0 e1 el
  have e2 : WeightedPullbackData D D e (o.mat 1) := by
    have := weighted_pullback_mul (exists_intertwining_congruence_element (one_mem (D.norm_kronecker_eq_mul M))) e0
    rwa [one_mul, show pairing_condition_of_abs_det_le (1 : matrix_transformation_group D.n).1 = o.mat 1 from (Matrix.map_one _ Int.cast_zero Int.cast_one).trans (map_one _).symm] at this
  have spe_100 := transfer_invariant_valuation_predicate.pow (Fs (Fs (Fs (Fs (Fs valuation_filtration_piece))))) (a := e) (c := 2)
  refine ⟨e ^ 2, x, by omega, pow_pos e0 2, x1, xs.up, fun p hp n V h => ?_⟩
  obtain ⟨g_of_lefschetz_and_symmetric_operators, co⟩ := sp p hp (by omega) V h
  have cp := (eventually_mem_span_over_subring T m valuation_filtration_piece m0).2.2 (theta_family_condition_top on M0 lie_word_functional_list is) p hp (by omega) V h
  have ist_101 := it' p hp (by omega) V h
  have ite_101 := fun y a => (prime_level_subgroup_1 y a).field_range_le_of_ratios_generate p hp (by omega) V h
  have pt := xs.field_range_le_of_ratios_generate p hp (by omega) V h
  have nb := nb D 𝔱 ρ M valuation_filtration_piece z.sd derivation_residue_set z.arithmetic_function_family_of_intertwining p hp (by omega) V h
  have G : PairedRepresentationBounds m V p := ⟨hp, _, π, s, K1, g_of_lefschetz_and_symmetric_operators⟩
  have h_loc_15512 := fun σ => (nb σ).1 T.G o.mat m.Γ (fun g => by simpa only [one_mul, mul_one] using is.norm_kronecker_eq_mul g)
    fun γ a => (o.inj.2 _).2 ⟨1, exists_intertwining_congruence_element a⟩
  refine ⟨G, cp, pt, h_loc_15512, fun hK h κ _ r δ R tor => ?_⟩
  have mem : ∀ j g, WeightedPullbackData D D e (o.mat g) → Commute (o.mat g) (pairing_condition_of_abs_det_le ρ.ω) → g * δ j * g⁻¹ ∈ o.mat ⁻¹' ρ.H V p M (ρ.J (j.cast o.can.2)) :=
    fun j g a b => by
      rw [Set.mem_preimage, map_mul, map_mul]
      exact (nb _).2 h e _ _ _ (Nat.coprime_of_lt_prime e0.ne' (by omega) hp).symm a (by
        rw [← map_mul, mul_inv_cancel, map_one]) b (tor j)
  have m1 := fun j => mem j 1 e2 (by simp)
  simp only [one_mul, inv_one, mul_one] at m1
  choose t l l1 exists_square_decomposition_of_quartic exi_119 exists_affine_fourth_power_repr count_le_succ_height_mul_pi using fun j => ta (δ j) (tor j).2.1
  have lv : ∀ j i, V.valuation (l j (ρ.J i)) = if i = j.cast o.can.2 then V.valuation p else 1 := fun j i => by
    have := (tor j).2.2.2 _ (if i = j.cast o.can.2 then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by
      rw [ρ.wt]; simp [eq_comm]) (l1 j _)
    split_ifs at this ⊢ <;> simpa using this
  have T1 := fun j => first_factor_relation_of_product T m m V p κ κ r r G G R R o.can.1 cp _ (h_loc_15512 _) _ (m1 j) (t j) x (by
      obtain ⟨i, z⟩ := exists_coordinate_valuation_one_1 pt
      have q := eval_smul_coordinate (t j) (δ j • x) i
      rw [exi_119, ← inv_inv (δ j), ← eval_action] at q
      rw [eq_div_of_mul_eq (right_ne_zero_of_mul (q ▸ (is_unit_at_iff_valuation_eq_one.1 z).1)) q.symm]
      exact div_mem (al _) (al _))
    (by simpa [lv] using congrArg V.valuation (exists_square_decomposition_of_quartic j)) ⟨pt, (exi_119 j).symm ▸ pt⟩
  choose Φ φ pf using fun j => (T1 j).1
  have fa : Inv_100 p r x t δ Φ φ := ⟨pf, ⟨pt, fun j => ⟨exi_119 j, fun i => count_le_succ_height_mul_pi i _ (tor j).2.1⟩⟩, v, fun j i => l j (ρ.J (i.cast o.can.2)), v1,
    fun j i => ⟨exists_affine_fourth_power_repr j _ (pf j).pb i, (lv j _).trans (if_congr (Fin.cast_inj _) rfl rfl)⟩⟩
  obtain ⟨F', -, constraint_indicator_product, joint_observable_filtration⟩ := co κ r R
  refine ⟨t, Φ, φ, fa, zero_free_polydisc_iff_ring_bifiltration T m m V p κ κ r r G G R R o.can.1 cp x t δ Φ φ fa d F' S constraint_indicator_product (joint_observable_filtration 1) ist_101 fun y a =>
    ⟨ite_101 y a, fun i => hK _ ((prime_level_subgroup_1 y a).analytic_growth_bound_of_local_estimates (by omega) i) ((ite_101 y a).1 i), fun j => ?_⟩⟩
  obtain ⟨g, symmetric_shear_conjugation, g1, rfl⟩ := hS.le a
  obtain ⟨γ, b, c⟩ := (T1 j).2 m.Γ le_rfl (by simp) (by simpa using hp.ne_one) _ (m1 j) _ (mem j _ (e1 g symmetric_shear_conjugation) g1)
  refine ⟨_, c, γ⁻¹, inv_mem b, ?_⟩
  simp [mul_smul, ← T.adjoint_commutator_estimate, (T.adjoint_commutator_estimate _ _ _).trans (exi_119 j)]
end finite_scale_index.IntegralValuations.P
