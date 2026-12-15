import P.HomogeneousQuotientSpanEqIff_M98873
import P.TransferDefinableIffFromDistinguishedM_M04895
import P.OneMatrixAction_M12715
import P.HomIntertwinesAd_M13423

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.descends_to_subfield
open Matrix Module finite_scale_index.L finite_scale_index.IsHypersurfacePresentation
open SiegelGeometry (HomogeneousEliminationData)

variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ}

theorem iso_pow {α : transform_compatible D.n ℚ} (h : D.OrderedFamilyIso D α) (m : ℕ) : D.OrderedFamilyIso D (α ^ m) := by
  have u : IsUnit α := mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (h.1.trans (finrank_fin_fun ℚ).symm)))
  refine ⟨(rank_of_isUnit _ (u.pow m)).trans (Fintype.card_fin _), rfl, ?_⟩
  induction m with
  | zero => exact ⟨fun x => by simp, fun x hx => by
      rw [pow_zero, show (1 : transform_compatible D.n ℚ).map _ = 1 from trace_ratio_one, one_mulVec]; exact hx⟩
  | succ m ih =>
    rw [pow_succ']
    refine ⟨SurjectiveParabolicLieEndomorphism.mul h.2.2.1 ih.1, fun x hx => ?_⟩
    rw [show (α * α ^ m).map _ = _ from matrix_transform_mul_1 α _, ← mulVec_mulVec]
    exact h.2.2.2 _ (ih.2 x hx)

theorem fixed_ideal_epsilon_pow {α : transform_compatible D.n ℚ} (h : exists_positive_trace_ratio α *ᵥ y = y) (m : ℕ) : exists_positive_trace_ratio (α ^ m) *ᵥ y = y := by
  induction m with
  | zero => rw [pow_zero, trace_ratio_one, one_mulVec]
  | succ m ih => rw [pow_succ', matrix_transform_mul_1, ← mulVec_mulVec, ih, h]

theorem siegel_uniformization_pow {T : CompatibleLevelSystem D} {σ u} {α β : transform_compatible D.n ℚ} (h : siegel_uniformization_1 T T σ u u α β) (m : ℕ) : siegel_uniformization_1 T T σ u u (α ^ m) (β ^ m) := by
  induction m with
  | zero => exact fun M a => ⟨M, a, fun x x' b => by rwa [pow_zero, pow_zero, trace_ratio_one, one_mulVec, one_mulVec]⟩
  | succ m ih =>
    intro M a
    obtain ⟨M', b, c⟩ := h M a
    obtain ⟨M'', d, e⟩ := ih M' b
    refine ⟨M'', d, fun x x' f => ?_⟩
    rw [pow_succ', pow_succ', matrix_transform_mul_1, matrix_transform_mul_1, ← mulVec_mulVec, ← mulVec_mulVec]
    exact c _ _ (e x x' f)

open Complex in
theorem complex_pairing_eq_half_imaginary (y : complex_coordinate_condition D.n ℝ) (a : complex_coordinate_condition D.n ℚ) :
    ((ad D.L ℚ a).map (Rat.cast : ℚ → ℂ) * D.pm y).trace = 2⁻¹ * (I * (killing_pairing_ne_zero D y (cartier_operator_of_perfect_field a) : ℝ)) := by
  have e1 : (ad D.L ℚ a).map (Rat.cast : ℚ → ℂ) = ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a)) := Matrix.ext fun i j => by
    simp [ad, block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, Matrix.sum_apply]
  have e2 : ((killing_pairing_ne_zero D y (cartier_operator_of_perfect_field a) : ℝ) : ℂ) = (ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a)) * D.complex_structure_intertwine y).trace := by
    rw [complex_structure_intertwine, trace_mul_comm, ← dot_killing_mul_vec_eq_trace_2]
    simp [killing_pairing_ne_zero, block_mem_lie_algebra_iff, scaled_mul_mem_filtration, mulVec, dotProduct]
  have spe_100 : (ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a)) * D.complex_structure_intertwine y ^ 2).trace = 0 := by
    obtain ⟨K', k⟩ : ∃ K', scaled_mul_mem_filtration D.L ℂ * K' = 1 := ⟨_, mul_nonsing_inv _ (killing_det_ne_zero (R := ℂ) D.mem).isUnit⟩
    have a1 := transpose_ad_mul_eq_neg_mul_ad (L := D.L) (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a))
    have a2 := transpose_ad_mul_eq_neg_mul_ad (L := D.L) (block_mem_lie_algebra_iff y)
    rw [complex_structure_intertwine, sq]
    generalize ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a)) = A, ad D.L ℂ (block_mem_lie_algebra_iff y) = Y, scaled_mul_mem_filtration D.L ℂ = K at *
    have : (A * (Y * Y))ᵀ = -(K * (Y * Y * A) * K') := by
      rw [← mul_one _ᵀ, ← k, transpose_mul, transpose_mul, mul_assoc, ← mul_assoc Aᵀ, a1, mul_assoc, neg_mul, mul_neg,
        mul_assoc K, ← mul_assoc Yᵀ K, a2, neg_mul, neg_neg, mul_assoc K, ← mul_assoc Yᵀ K, a2]
      simp only [neg_mul, mul_assoc]
    refine self_eq_neg.1 ((trace_transpose _).symm.trans ?_)
    rw [this, trace_neg, trace_mul_comm, ← mul_assoc, mul_eq_one_comm.1 k, one_mul, trace_mul_comm]
  rw [e1, e2, pm, mul_smul_comm, mul_sub, mul_smul_comm, trace_smul, trace_sub, trace_smul, spe_100, sub_zero]
  rfl

theorem invariant_form_family_bound (m0 : integer_exponent_data) (transcendence_basis_specialization_step : multivariate_polynomial_analytic_hypothesis) (pc : joint_weight_filtration) (hk : siegel_uniformization_of_galois_compatibility) (el : number_field_elimination_condition) (ta : dedekind_arithmetic_condition_68) : even_theta_relations_condition_1 := by
  intro D C σ y y' u a a' m h l
  obtain ⟨u', w, -⟩ := (m0 D (graded_matrix_ring C) σ y y' u m).1
  obtain ⟨α, Q, a1, a2, -, le_one_sub_inv_mul⟩ := el D y (C.wf _ _ _ _ m).1 a h
  obtain ⟨β, evr_100, blm_100, def_100, par_102⟩ := hk D D _ _ σ α y y' y' u u (pc D D C C) a1 m (a2.symm ▸ m)
  obtain ⟨a'', c1, c2⟩ := (transcendence_basis_specialization_step D u u' w).2.2.1 a _ (le_one_sub_inv_mul ▸ (transcendence_basis_specialization_step D u u' w).2.2.2 α β Q blm_100)
  obtain rfl := (((transcendence_basis_specialization_step D u u' w).1 _ _ l).2.2.1 _ _ c1).2.2.2 rfl
  have key : ∀ Q : Polynomial ℚ, σ ((Polynomial.aeval α Q).map (Rat.cast : ℚ → ℂ) * D.pm y).trace =
      ((Polynomial.aeval β Q).map (Rat.cast : ℚ → ℂ) * D.pm y').trace := fun Q => by
    have ad : ∀ A B : transform_compatible D.n ℚ, (A + B).map (Rat.cast : ℚ → ℂ) = A.map Rat.cast + B.map Rat.cast := fun A B =>
      Matrix.ext fun i j => Rat.cast_add _ _
    have cont_diff_at_smul_fderiv_apply : ∀ (c : ℚ) (A : transform_compatible D.n ℚ), (c • A).map (Rat.cast : ℚ → ℂ) = (c : ℂ) • A.map Rat.cast := fun c A =>
      Matrix.ext fun i j => Rat.cast_mul _ _
    induction Q using Polynomial.induction_on' with
    | add P Q p q => simp only [map_add, ad, add_mul, trace_add, p, q]
    | monomial k c =>
      simp only [Polynomial.aeval_monomial, ← Algebra.smul_def, cont_diff_at_smul_fderiv_apply, smul_mul_assoc, trace_smul, smul_eq_mul, map_mul,
        map_ratCast]
      rw [ta D C σ _ _ y y' u (iso_pow a1 k) (iso_pow evr_100 k) (fixed_ideal_epsilon_pow a2 k) (fixed_ideal_epsilon_pow def_100.symm k) m (siegel_uniformization_pow par_102 k)]
  have := key Q
  rwa [← le_one_sub_inv_mul, c2, complex_pairing_eq_half_imaginary, complex_pairing_eq_half_imaginary, map_mul, map_inv₀, map_ofNat, mul_right_inj' (inv_ne_zero two_ne_zero)] at this

theorem finite_prefix_permutation_of_conjugate {u v : ℕ → transform_compatible D.n ℤ} {U U' : RootCorootAxioms D.n} (c : FinitePrefixPermutation u U U') (h : ∀ N, 0 < N → ∃ γ : matrix_transformation_group D.n,
    U'.map (inv_height_bound_iff_mul_mem γ).mulVecLin ≤ U' ∧ ConjugatePeriodLattice N (v N) (γ.1 * u N)) : FinitePrefixPermutation v U U' := fun N hN a ha => by
  obtain ⟨γ, e1, e2⟩ := h N hN
  obtain ⟨b, hb, spe_100⟩ := c N hN a ha
  refine ⟨γ.1 *ᵥ b, e1 ⟨_, hb, (local_approximation_bound.int_mul_vec_cast_rat _ _).symm⟩, fun i => ?_⟩
  rw [show v N *ᵥ a - γ.1 *ᵥ b = (v N - γ.1 * u N) *ᵥ a + γ.1 *ᵥ (u N *ᵥ a - b) by
    rw [sub_mulVec, mulVec_sub, mulVec_mulVec, sub_add_sub_cancel]]
  refine dvd_add ?_ ?_ <;> rw [mulVec, dotProduct]
  · exact Finset.dvd_sum fun j _ => (e2 i j).mul_right _
  · exact Finset.dvd_sum fun j _ => (spe_100 j).mul_left _

theorem polynomial_reduction_criterion : unlikely_intersection_height_reduction := by
  intro count_le_succ_height_mul_pi polynomial_continuity_2 lie_normalizer_reduction_1 polynomial_matrix_data_5 polynomial_continuity_condition_holds_1 c2 m0 k c1 matrix_reduction_of_auxiliary_bounds polynomial_elimination_of_local_criteria S D
  generalize S.C D = C
  have key : ∀ σ y y' u, C.GaloisLevelCompatibility σ y y' u → finrank ℚ (D.subobject_of_weighted_submodule y') ≤ finrank ℚ (D.subobject_of_weighted_submodule y) ∧ D.sd y' ≤ D.sd y ∧
      (finrank ℚ (D.subobject_of_weighted_submodule y) ≤ finrank ℚ (D.subobject_of_weighted_submodule y') → FinitePrefixPermutation u (D.subobject_of_weighted_submodule y) (D.subobject_of_weighted_submodule y')) := fun σ y y' u m => by
    have A := small_range_sequence_of_det (C.wf _ _ _ _ m).1
    obtain ⟨U, le, inu_100, e⟩ := (lie_normalizer_reduction_1 D _ y).1 (lie_compatible_of_small_range A)
    obtain ⟨x, hx, cm⟩ := closure_nonempty_iff.1 ⟨y, (polynomial_continuity_condition_holds_1 D).2.2 _ y A⟩
    have x1 : D.subobject_of_weighted_submodule x ≤ D.subobject_of_weighted_submodule y := sInf_le (((polynomial_matrix_data_5 D _ y).1 A).1 x hx).2
    rw [← e] at hx
    obtain ⟨U', h_loc_21372, a1, a2, a3, le_one_sub_inv_mul⟩ := matrix_reduction_of_auxiliary_bounds D (graded_matrix_ring C) σ y y' u U (c1 D C) m inu_100
    obtain ⟨x', hx', v, mv, iterate_two_pow_le_ack⟩ := le_one_sub_inv_mul x hx
    obtain ⟨v', w, h_mem_2556, -⟩ := (m0 D (graded_matrix_ring C) σ x x' v mv).1
    obtain ⟨valuation_le_of_map_le, evr_100⟩ := polynomial_elimination_of_local_criteria D C σ x x' v mv cm
    have blm_100 := (polynomial_elimination_of_local_criteria D C _ x' x v' h_mem_2556 valuation_le_of_map_le).2
    have def_100 : FinitePrefixPermutation v U U' := finite_prefix_permutation_of_conjugate a1 fun N hN => (iterate_two_pow_le_ack N hN).imp fun γ h => ⟨(c2 D U' y' γ h.1 h_loc_21372 h.2.1).1.le, h.2.2⟩
    have up : ∀ {U y x}, D.lie_subspace_compatible U y → x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y → y ∈ D.analytic_sequence_of_auxiliary_hypotheses (U ⊔ D.subobject_of_weighted_submodule x) x := fun n h =>
      ⟨n.1, derivation_residue_set_le_iff.2 le_sup_left (sub_mem_comm_iff.1 h.2)⟩
    have e1 : D.subobject_of_weighted_submodule y = U ⊔ D.subobject_of_weighted_submodule x := le_antisymm (sInf_le (((polynomial_matrix_data_5 D _ x).1 ((polynomial_matrix_data_5 D U x).2 ((polynomial_continuity_2 D U y inu_100.1).1 x hx).1).1).1 y
      (up inu_100.1 hx)).2) (sup_le le x1)
    obtain ⟨n', d1⟩ := (polynomial_continuity_2 D U' y' h_loc_21372.1).1 x' hx'
    obtain ⟨V, d2⟩ := (polynomial_matrix_data_5 D U' x').2 n'
    have V' := ((polynomial_matrix_data_5 D _ x').1 V).1 y' (up h_loc_21372.1 hx')
    have l' : D.subobject_of_weighted_submodule y' ≤ U' ⊔ D.subobject_of_weighted_submodule x' := sInf_le V'.2
    have r := (k D v' v (lie_congruences_symm w) _ _ ((k D v' v (lie_congruences_symm w) _ _ ((k D v v' w _ _ def_100).2.2.2.2 a2.le).1).2.1 _ _ blm_100).2).1
    have par_102 := ((k D v v' w _ _ def_100).2.1 _ _ evr_100).2
    rw [← e1] at r par_102
    refine ⟨(Submodule.finrank_mono l').trans r, ?_, fun h => ?_⟩
    · have d3 := ((polynomial_matrix_data_5 D _ y').1 V').2.1
      have analytic_complexity_bound := ((polynomial_continuity_2 D _ x' (lie_compatible_of_small_range V)).1 y' (up h_loc_21372.1 hx')).2
      have valuation_bound_of_zero_free_polydisc := ((polynomial_continuity_condition_holds_1 D).2.1 x' hx'.1).1 valuation_le_of_map_le
      have derivation_six_eq_zero : D.dyadic_quadratic_valuation_bound U y ≤ D.sd y := ((polynomial_continuity_2 D U y inu_100.1).2.1 _ (lie_compatible_of_small_range A) e.le).1
      omega
    · have e2 := Submodule.eq_of_le_of_finrank_le l' (r.trans h)
      rw [← e2] at par_102
      refine finite_prefix_permutation_of_conjugate par_102 fun N hN => ?_
      obtain ⟨γ, g1, g2, lift_compatibility_of_intertwining⟩ := iterate_two_pow_le_ack N hN
      obtain ⟨z, hz, level_subgroup_of_matrix_and_polynomial⟩ := g2.ge (local_approximation_bound.mem_analytic_sequence_of_transform V'.1)
      have polynomial_bound_of_joint_filtration := (group_module_condition_2 D D _ _ y' ((canonical_heights D 3).2 _ (((canonical_heights D 3).1 _).1 (inv_mem g1)).1) h_loc_21372.1).2.2.2.1
      rw [local_approximation_bound.action_matrix_mul_vec, show arithmeticAction_1 γ⁻¹ y' = z by rw [← level_subgroup_of_matrix_and_polynomial, ← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel, local_approximation_bound.one_matrix_action]] at polynomial_bound_of_joint_filtration
      refine ⟨γ⁻¹, polynomial_bound_of_joint_filtration.ge.trans (sInf_le ⟨(small_range_sequence_of_det V'.1).2.1, ?_⟩), fun i j => ?_⟩
      · exact sub_add_cancel z y' ▸ add_mem (derivation_residue_set_le_iff.2 (le_sup_left.trans e2.ge) hz.2) (small_range_sequence_of_det V'.1).2.2
      · have := congruent_mul_left γ⁻¹.1 lift_compatibility_of_intertwining i j
        rw [← mul_assoc, Units.inv_mul, one_mul] at this
        exact dvd_sub_comm.1 this
  intro σ y y' u m
  obtain ⟨u', -, m', -⟩ := (m0 D (graded_matrix_ring C) σ y y' u m).1
  obtain ⟨-, a2, a3⟩ := key σ y y' u m
  obtain ⟨evr_100, blm_100, -⟩ := key _ y' y u' m'
  exact ⟨a2.antisymm blm_100, a3 evr_100, fun U t => matrix_reduction_of_auxiliary_bounds D (graded_matrix_ring C) σ y y' u U (c1 D C) m t⟩

theorem mem_algebraic_numbers_iff_1 {x : ℂ} : x ∈ SiegelGeometry.F.Alg_100 ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff
theorem algebraic_of_etale_generators {F E : Type} [Field F] [Field E] [Algebra F E] {x : E} (h : IsAlgebraic (algebraicClosure F E) x) :
    IsAlgebraic F x := h.restrictScalars F
theorem algebraic_number_map_is_algebraic {x : ℂ} (h : IsAlgebraic SiegelGeometry.F.Alg_100 x) : x ∈ SiegelGeometry.F.Alg_100 := mem_algebraic_numbers_iff_1.2 (algebraic_of_etale_generators h)
theorem algebraic_numbers_countable_3 : Countable SiegelGeometry.F.Alg_100 := ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraic_numbers_iff_1.1).to_subtype

theorem algebraic_polynomial_of_lie_height : even_theta_relations_of_bounds := by
  intro weighted_projectors_mul_inverse ad_mul_vec_eq_inclusion_mul_ad_mul_projection lv polynomial_matrix_data_5 lie_compatible_arithmetic_action polynomial_continuity_condition_holds_1 fd t0 ho re al exists_alg_equiv_of_fixed_values S D
  replace exists_alg_equiv_of_fixed_values := exists_alg_equiv_of_fixed_values S D
  generalize S.C D = C at exists_alg_equiv_of_fixed_values ⊢
  obtain ⟨B, hζ⟩ := C.base 3 three_pos dvd_rfl
  replace t0 := t0 D 3 _ _ _ three_pos dvd_rfl B rfl
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have h_loc_13500 : ∀ U y, mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses U y) ⊆ D.X := by
    rintro U y _ ⟨γ, a, x, b, rfl⟩
    exact local_approximation_bound.aeval_mem_valuation_subring_2 (((lv D 3).1 γ).1 a).1 b.1
  have exists_independent_descent : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ 3) = C.ζ 3 → ∀ p ∈ D.X, ∃ p', SiegelGeometry.F.FilteredMatrixExpansion D.X (C.θ 3) σ p p' ∧ D.sd p' = D.sd p :=
    fun σ h p hp => by
      obtain ⟨p', u, m, c⟩ := (C.ex 3 σ three_pos dvd_rfl h).1 p hp
      exact ⟨p', (C.ex 3 σ three_pos dvd_rfl h).2 p p' u m c, (exists_alg_equiv_of_fixed_values σ p p' u m).1⟩
  refine ⟨(t0.1 _).2 ⟨⊤, D.y₀, ⟨x0, fun _ _ _ _ => trivial, mem_derivation_residue_set_top⟩, Set.Subset.antisymm
    (fun x h => local_approximation_bound.subset_group_saturation _ _ ⟨h, mem_derivation_residue_set_top⟩) (h_loc_13500 _ _)⟩, fun W h => ?_, fun p h => (t0.2 p h).1,
    fun σ h p hp => (exists_independent_descent σ h p hp).imp fun p' e => ⟨e.1, by rw [(t0.2 p' e.1.2.1).2.1, (t0.2 p hp).2.1, e.2]⟩, fun N => ?_⟩
  · obtain ⟨U, y, a, rfl⟩ := (t0.1 W).1 h
    refine ⟨(al D 3 _ _ _ three_pos dvd_rfl B U y (lie_compatible_of_small_range a)).1, (ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ _ D.X (C.θ 3)).2 SiegelGeometry.F.Alg_100 _ {x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y | D.complex_matrix_function_condition x}
      (fun x h => local_approximation_bound.subset_group_saturation _ _ h.1) (fun x h => ⟨B.model.ne x h.1.1, fun i j => algebraic_number_map_is_algebraic ((weighted_projectors_mul_inverse _ algebraic_numbers_countable_3).2.1 _
        (((polynomial_continuity_condition_holds_1 D).1.image fun z => C.θ 3 z j / C.θ 3 z i).mono ?_))⟩) fun f hf z => ?_⟩
    · rintro _ ⟨σ, s, rfl⟩
      obtain ⟨x', c, e⟩ := exists_independent_descent σ (s _ (mem_algebraic_numbers_iff_1.2 hζ)) x h.1.1
      exact ⟨x', ((polynomial_continuity_condition_holds_1 D).2.1 x' c.2.1).2 (e.trans (((polynomial_continuity_condition_holds_1 D).2.1 x h.1.1).1 h.2)),
        (ratio_eq_of_homogeneous_elimination_1 c.2.2 j i).trans (map_div₀ σ _ _).symm⟩
    · have c : ContinuousOn f (D.analytic_sequence_of_auxiliary_hypotheses U y) := by
        obtain ⟨_, P, -, -, rfl⟩ := hf
        exact (MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 fun i =>
          ((ho D).2.1 _ (B.integral_of_derivation_valuation_bounds i).1).1.mono fun x h => h.1)
      have z' : Set.EqOn f (fun _ => 0) (D.analytic_sequence_of_auxiliary_hypotheses U y) := Set.EqOn.of_subset_closure z c continuousOn_const (fun x h => h.1)
        fun x h => local_approximation_bound.chart_fiber_eq h.2 ▸ (polynomial_continuity_condition_holds_1 D).2.2 U x (((polynomial_matrix_data_5 D U y).1 a).1 x h)
      intro p hp
      have hX := h_loc_13500 U y hp
      obtain ⟨γ, g, x, b, e⟩ := hp
      exact (finite_family_element.mem_of_closed_of_elimination (D := D) ⟨{f}, Set.singleton_subset_iff.2 hf, rfl⟩ ⟨b.1, fun _ e => e ▸ z' b⟩ hX
        ((B.sep x b.1 p hX).2 ⟨γ, g, e⟩)).2 f rfl
  · obtain ⟨c, PP, c0, re⟩ := re D
    refine ((PP.finite_toSet.biUnion fun P _ => fd D P c N c0).image fun U => mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses U 0)).subset ?_
    rintro _ ⟨-, U, y, a, d, rfl⟩
    obtain ⟨γ, g, P, hP, r⟩ := re y a.1
    have u := (((lv D 3).1 γ).1 g).1
    obtain ⟨n, e, -⟩ := local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action u (lie_compatible_of_small_range a)
    refine ⟨_, Set.mem_biUnion hP ⟨local_approximation_bound.matrix_condition_map u d, _, r, n⟩, ?_⟩
    rw [local_approximation_bound.chart_fiber_eq (x := arithmeticAction_1 γ y) (y := 0) (by rw [sub_zero]; exact local_approximation_bound.mem_residue_set_map a.2.2)] at e
    simp only [← e]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨δ, h, _, ⟨x, b, rfl⟩, rfl⟩
      exact ⟨δ * γ, mul_mem h g, x, b, (local_approximation_bound.matrix_mul_action_eq_comp_apply _ _ _).symm⟩
    · rintro _ ⟨δ, h, x, b, rfl⟩
      exact ⟨δ * γ⁻¹, mul_mem h (inv_mem g), _, ⟨x, b, rfl⟩, by rw [← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel_right]⟩

end finite_scale_index.fib_100.descends_to_subfield
