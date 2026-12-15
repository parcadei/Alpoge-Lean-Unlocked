import P.PrimeAnalyticEstimate_M46803
import P.SemilinearDegreeTransfer_M63646

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.Q
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.K finite_scale_index.L Filter Topology finite_scale_index.fib_100 finite_scale_index.fib_100.int_102
open multivariate_polynomial_analytic_hypothesis (CommonFormallyEtaleHypersurfaceChart sum_sq_norm_inner_matrix_mul_vec_eq Ari_100 pairing_condition_of_abs_det_le)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ}

section
variable {s : HomogeneousMonomialCircuit} {E E' : DifferentialGeneratingSystem s D} {q : transform_compatible s.s.N ℂ} {Z : complex_coordinate_condition s.s.N ℂ} {y : complex_coordinate_condition D.n ℝ}
theorem automorphism_and_bifiltration_1 (a : ZeroFreePolydisc s E 0 y) (b : ZeroFreePolydisc s (q * E) 0 y) : Lie.ProductFieldAutomorphism s.H.L q ∧ RingBifiltration s.H s.μ q := by
  obtain ⟨q', c, d, e⟩ := exists_filtered_automorphism a b
  obtain ⟨-, ⟨S, h⟩, -⟩ := zero_free_polydisc_zero_iff.1 a
  obtain rfl : q = q' := ext_iff_mulVec.2 fun z => by
    rw [← h.eval_sum_smul_basis z, mulVec_mulVec (S *ᵥ z), mulVec_mulVec (S *ᵥ z)]; exact congrArg (· *ᵥ _) e
  exact ⟨c, d⟩
theorem polydisc_transport {d α} (a : ZeroFreePolydisc s E Z y) (k : WeightedPullbackData D D d α) (e : E' * intermediate_field_of_polynomial_hypotheses α = E) : ZeroFreePolydisc s E' Z (trdeg_of_independent_coordinate_polynomials α y) :=
  zero_free_translate_iff.1 (zero_free_polydisc_of_transform (zero_free_translate_iff.2 a) k ((Matrix.mul_assoc _ _ _).trans (congrArg _ e)))
theorem zero_free_polydisc_left_mul (a : ZeroFreePolydisc s E Z y) (b : Lie.ProductFieldAutomorphism s.H.L q) (f : RingBifiltration s.H s.μ q) : ZeroFreePolydisc s (q * E) (q *ᵥ Z) y := by
  have := zero_free_polydisc_of_bifiltration (zero_free_translate_iff.2 a) b f
  rwa [← Matrix.mul_assoc, show q * ex s.H (-Z) = ex s.H (q *ᵥ -Z) * q by
    simp only [ex, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, b.2, (SemiconjBy.pow_right (b.2 (-Z)) 2).eq, mul_one,
      one_mul], mulVec_neg, Matrix.mul_assoc, zero_free_translate_iff] at this
end

theorem polynomial_relations_transfer (pd : matrix_function_bound) (transfer_invariant_valuation_predicate : even_theta_number_field_differential_condition) (lp : analytic_polynomial_condition_17) (affine_lie_morphism_of_torsion_fixed : matrix_extension_hypothesis) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) {d M α x x'} (b : WeightedPullbackData D D d α) (m : 0 < M) (h3 : 3 ∣ M)
    (homogeneous_relation_matrix : x ∈ D.X) (h_loc_10280 : x' ∈ D.X) (h : ∀ j (P : MvPolynomial (Fin (C.r M) × Fin (C.r M)) ℂ), P.IsHomogeneous j →
      (∀ z ∈ D.X, MvPolynomial.eval (fun a => C.θ M z a.1 * C.θ M (trdeg_of_independent_coordinate_polynomials α z) a.2) P = 0) →
      MvPolynomial.eval (fun a => C.θ M x a.1 * C.θ M x' a.2) P = 0) :
    ∃ γ ∈ D.norm_kronecker_eq_mul M, ∃ γ' ∈ D.norm_kronecker_eq_mul M, x' = arithmeticAction_1 γ' (trdeg_of_independent_coordinate_polynomials α (arithmeticAction_1 γ x)) := by
  obtain ⟨D₂, ι, integral_realization⟩ := pd D D
  obtain ⟨V, -, v1, v2⟩ := (lie_normalizer_reduction_1 D ⊤ x).1 ⟨homogeneous_relation_matrix, fun _ _ _ _ => trivial, fun _ _ => RankedValueSpace.mem_derivation_residue_set_top _⟩
  obtain ⟨G, hG⟩ := (transfer_invariant_valuation_predicate D D D₂ ι integral_realization).1 V α
  have exists_congruent_lift_of_small_coordinates := ((transfer_invariant_valuation_predicate D D D₂ ι integral_realization).2.2 V α G hG).2.1
  obtain ⟨T, t1, t2⟩ := (affine_lie_morphism_of_torsion_fixed D D D₂ ι integral_realization C C M V α G x (exists_positive_trace_ratio α *ᵥ x) m h3 ⟨v1, b.2.1.2 x homogeneous_relation_matrix, fun a _ => ⟨fun a' _ =>
    (adjoint_equivariant b.2.1 a a').symm, by rw [← lifted_matrix_mul_vec]; exact (SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (hom_intertwines_ad b.2.1) _ _).symm⟩⟩ hG).1.1
  have sg : ∀ x x', exists_generators_with_coordinate_ratios ι (C.θ M) (C.θ M) (thi_100 ι x x') = fun a => C.θ M x a.1 * C.θ M x' a.2 := fun x x' =>
    funext fun a => by simp only [exists_generators_with_coordinate_ratios, frame_matrix_inl, frame_right_apply]
  obtain ⟨γ, g1, z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := t2.ge (show thi_100 ι x x' ∈ _ from ⟨(integral_realization.2.1 x x').2 ⟨homogeneous_relation_matrix, h_loc_10280⟩, fun _ u => by
    obtain ⟨j, P, derivation_coordinate_eq_sum, -, rfl⟩ := t1 u
    simp only [sg]
    refine h j P derivation_coordinate_eq_sum fun z c => ?_
    rw [← sg]
    exact (t2.le ⟨1, one_mem _, _, ⟨(integral_realization.2.1 _ _).2 ⟨c, b.2.1.2 _ c⟩, by
      rw [gluing_exception_measure, exists_congruent_lift_of_small_coordinates]; exact ⟨(v2.ge ⟨c, RankedValueSpace.mem_derivation_residue_set_top _⟩).2, (mulVec_sub _ _ _).symm⟩⟩, (analytic_on_complex_ball.P.one_matrix_action _).symm⟩).2 _ u⟩)
  obtain ⟨γ₁, a1, γ₂, a2, a3⟩ := ((lp D D D₂ ι integral_realization).1 M γ h3).1 g1
  obtain ⟨z₁, z₂, rfl⟩ := exists_frame_coordinates (e := ι) z
  rw [arithmeticAction_1, a3, map_block_diagonal_adjoint _ Int.cast_zero, block_diagonal_mul_vec_1, frame_precomposition_injective] at determinant_product_equations_of_fintype
  have unit_equation_ratio_height_le := map_zeta_ratio_inv_action.2
  rw [gluing_exception_measure, exists_congruent_lift_of_small_coordinates, mulVec_sub, sub_left_inj] at unit_equation_ratio_height_le
  refine ⟨_, inv_mem a1, γ₂, a2, determinant_product_equations_of_fintype.2.trans (congrArg (arithmeticAction_1 γ₂) ?_)⟩
  rw [show x = arithmeticAction_1 γ₁ z₁ from determinant_product_equations_of_fintype.1, ← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, inv_mul_cancel, analytic_on_complex_ball.P.one_matrix_action]
  exact unit_equation_ratio_height_le.2
theorem analytic_bound_of_normalizer_reduction (pd : matrix_function_bound) (transfer_invariant_valuation_predicate : even_theta_number_field_differential_condition) (lp : analytic_polynomial_condition_17) (affine_lie_morphism_of_torsion_fixed : matrix_extension_hypothesis) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) : analytic_polynomial_hypothesis_15 := fun ln galois_valuation_estimate witt_period_evaluation pos li D C g complexity_select_option => by
  obtain ⟨c₁, h, pos⟩ := pos D C g complexity_select_option
  obtain ⟨c₂, -, li⟩ := li D C g complexity_select_option
  refine ⟨c₁ + c₂, by omega, fun p _ e o c M k k' U U' Q Q' h h' y E y' E' d α Z x F x' F' m l l' a a' b e1 e2 s s' t t' r r' => ?_⟩
  obtain ⟨-, -, p2⟩ := pos p e o (by omega)
  replace li := li p e o (by omega) M
  have homogeneous_relation_matrix := ((p2 _ _ (((p2 U h l).2 _ (eventually_le_of_submodule_le (j := 1) s)).2 Q t).1).1 M _ _ _ r).1
  have h_loc_10280 := ((p2 _ _ (((p2 U' h' l').2 _ (eventually_le_of_submodule_le (j := 1) s')).2 Q' t').1).1 M _ _ _ r').1
  obtain ⟨Z, s₀, rfl⟩ := exists_rescaled_weighted_bound (j := 1) s
  obtain ⟨Z', s', z⟩ := exists_rescaled_weighted_bound (j := 1) s'
  rw [mulVec_smul] at z t'
  obtain rfl := smul_right_injective _ (pow_ne_zero 1 (Nat.cast_ne_zero.2 prod_vars_is_homogeneous.ne_zero)) z
  subst e1
  have zero_free_polydisc_iff_ring_bifiltration := (p2 U h l).1 M k y E a
  have spe_100 : h⁻¹ * E' * intermediate_field_of_polynomial_hypotheses α = h⁻¹ * E := (Matrix.mul_assoc _ _ _).trans (congrArg _ e2)
  have finite_prime_condition_of_max_valuation_diff : h'⁻¹ * h * (h⁻¹ * E') = h'⁻¹ * E' := by
    rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 l.1)]
  have q := automorphism_and_bifiltration_1 (q := h'⁻¹ * h) (zero_free_polydisc_of_transform zero_free_polydisc_iff_ring_bifiltration b spe_100) (by rw [finite_prime_condition_of_max_valuation_diff]; exact (p2 U' h' l').1 M k' _ E' a')
  obtain ⟨w, n⟩ := exists_branched_fiber_of_cube_zero ln zero_free_polydisc_iff_ring_bifiltration s₀.1
  obtain ⟨i, -, hS⟩ := li k U h y E Z w m l a s₀ n
  have n' : BranchedFiberData e.toHomogeneousMonomialCircuit (h'⁻¹ * E') ((h'⁻¹ * h) *ᵥ Z) fun z => trdeg_of_independent_coordinate_polynomials α (w z) := ⟨s'.1, n.2.mono fun z u =>
    (congrArg₂ (ZeroFreePolydisc e.toHomogeneousMonomialCircuit · · (trdeg_of_independent_coordinate_polynomials α (w z))) finite_prime_condition_of_max_valuation_diff (mulVec_smul _ z Z)).mp (zero_free_polydisc_left_mul (polydisc_transport u b spe_100) q.1 q.2)⟩
  obtain ⟨i', -, hS'⟩ := li k' U' h' _ E' _ _ m l' a' s' n'
  obtain ⟨k₀, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨κ, f, pair_eq_code_of_equality, f1⟩ := (galois_valuation_estimate D C p e.v k₀ M wt m.1 m.2.1).2.1 x homogeneous_relation_matrix
  obtain ⟨κ', f', h_loc_4499, h_le_5460⟩ := (galois_valuation_estimate D C p e.v k₀ M wt m.1 m.2.1).2.1 x' h_loc_10280
  choose S s1 s2 using fun a => hS κ _ (f1 a)
  choose S' s1' s2' using fun a => hS' κ' _ (h_le_5460 a)
  obtain ⟨v, wed_100⟩ := exists_power_series_eval_prime_pow witt_period_evaluation e.toLoc 0
  replace s2 := fun a => s2 a v Q x F (by rwa [wed_100]) r
  replace s2' := fun a => s2' a v Q' x' F' (by rwa [wed_100]) r'
  refine polynomial_relations_transfer (C := C) pd transfer_invariant_valuation_predicate lp affine_lie_morphism_of_torsion_fixed lie_normalizer_reduction_1 b m.1 m.2.1 homogeneous_relation_matrix h_loc_10280 fun j P derivation_coordinate_eq_sum u => ?_
  have sc : ∀ x x', MvPolynomial.eval (fun a : _ × _ => f x * C.θ M x a.1 / C.θ 3 x i ^ κ *
      (f' x' * C.θ M x' a.2 / C.θ 3 x' i' ^ κ')) P = (f x / C.θ 3 x i ^ κ * (f' x' / C.θ 3 x' i' ^ κ')) ^ j *
        MvPolynomial.eval (fun a => C.θ M x a.1 * C.θ M x' a.2) P := fun x x' => by
    rw [← homogeneous_eval_embedding_comparison derivation_coordinate_eq_sum]
    exact congrArg (MvPolynomial.eval · P) (funext fun a => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  have := rel v (f := fun a z => f (w z) * C.θ M (w z) a.1 / C.θ 3 (w z) i ^ κ * (f' (trdeg_of_independent_coordinate_polynomials α (w z)) * C.θ M (trdeg_of_independent_coordinate_polynomials α (w z)) a.2 /
    C.θ 3 (trdeg_of_independent_coordinate_polynomials α (w z)) i' ^ κ')) (S := fun a => S a.1 * S' a.2) (fun a => by
      rw [map_mul]; exact taylor_map_mul (s1 a.1) (s1' a.2)) P (n.2.mono fun z c => by rw [sc, u _ c.1, mul_zero])
  simp only [map_mul, MulMemClass.coe_mul, ← fun a => (s2 a).2, ← fun a => (s2' a).2, sc] at this
  obtain ⟨a, -⟩ := Function.ne_iff.1 ((C.base M m.1 m.2.1).1.model.ne x homogeneous_relation_matrix)
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (mul_ne_zero (div_ne_zero pair_eq_code_of_equality (pow_ne_zero _ (s2 a).1.2.1))
    (div_ne_zero h_loc_4499 (pow_ne_zero _ (s2' a).1.2.1))))

theorem trace_span_of_paired_scalars (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (c2 : F.card_common_zeros_le_of_not_dvd) {U y} (o : D.lie_subspace_compatible U y) {γ} (g : γ ∈ D.norm_kronecker_eq_mul 3)
    (e : arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U y = D.analytic_sequence_of_auxiliary_hypotheses U y) : (∀ z ∈ D.exists_common_valuation_denominator U, inv_height_bound_iff_mul_mem γ *ᵥ z = z) ∧ ∀ a ∈ U, inv_height_bound_iff_mul_mem γ *ᵥ a ∈ U := by
  obtain ⟨V, l, t, w⟩ := (lie_normalizer_reduction_1 D U y).1 o
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := c2 D V y γ g t (w.symm ▸ e)
  refine ⟨fun z m => mul_106 z (mem_matrix_centralizer_iff.2 fun x a => mem_matrix_centralizer_iff.1 m x (l a)), fun z k => ?_⟩
  have q : derivation_residue_set V ⊓ D.pp y = derivation_residue_set U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (derivation_residue_set_le_iff.2 l)) (by
    rw [finrank_residue_inf_plane o, finrank_residue_inf_plane t.1]; exact Nat.mul_le_mul_left 2 ((polynomial_continuity_2 D U y o).2.1 V t.1 w.ge).1)
  obtain ⟨b, evr_100, blm_100⟩ := exists_orthogonal_projection_1 V (fun _ a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (pairing_radical_eq_zero t.1 _ (rational_cast_mem_real_span a) (real_pairing_zero_of_rat_pairing_zero k)) j)) z
  have c := sub_mem k (l evr_100)
  rw [← add_sub_cancel b z, mulVec_add]
  generalize z - b = u at blm_100 c
  have n : ∀ x, (∀ r ∈ derivation_residue_set V, ad D.L ℝ x *ᵥ r ∈ derivation_residue_set V) → ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field u ∈ derivation_residue_set U ⊓ D.pp y → ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field u = 0 :=
    fun x a m => pairing_radical_eq_zero t.1 _ (q.ge m).1 fun r d => by rw [ad_skew_adjoint, real_pairing_zero_of_rat_pairing_zero blm_100 _ (a r d), neg_zero]
  have h := n y (ad_mem_of_mem_derivation_residue t.1.2.2) ⟨o.2.2 _ c, _, rfl⟩
  rw [mul_106 u (mem_matrix_centralizer_iff.2 fun x a => (ad_mul_vec_eq_neg_swap _ _).trans (neg_eq_zero.2 (t.2 ((⊥ : RootCorootAxioms D.n).comap (ad D.L ℚ u).mulVecLin)
    (fun a (m : _ = 0) b (m' : _ = 0) => (exists_section_derivative_matrix u a b).trans (by
      rw [show ad D.L ℚ u *ᵥ a = 0 from m, show ad D.L ℚ u *ᵥ b = 0 from m', ad_zero_2]; simp)) (fun x ⟨a, v, e⟩ =>
        mem_residue_set_comap.2 (by
          rw [← ad_rat_cast_2, ad_mul_vec_eq_neg_swap, n x (lie_sub_of_sub t.1.2.1 x a) ⟨lie_sub_of_sub o.2.1 x (derivation_residue_set_le_iff.2 l a) _ (rational_cast_mem_real_span c), ad D.L ℝ v *ᵥ cartier_operator_of_perfect_field u, by
            rw [← e, mulVecLin_apply, mulVecLin_apply, exists_section_derivative_matrix, h, mulVec_zero, add_zero]⟩, neg_zero]
          exact zero_mem _)) a)))]
  exact add_mem (l (shifted_commutator_sandwich_eq_zero.le ⟨b, evr_100, rfl⟩)) c
theorem exists_bounded_coeffs_of_mem_span {α : Type} {T : Set α} (f : T.Finite) (R : ℕ → α → Prop) (h3 : Ari_100 p 3) (h : ∀ M, Ari_100 p M → ∃ a ∈ T, R M a) :
    ∃ a, ∀ M, Ari_100 p M → ∃ M', Ari_100 p M' ∧ M ∣ M' ∧ R M' a := by
  by_contra! c
  choose M m k using c
  have l : Ari_100 p (3 * ∏ a ∈ f.toFinset, M a) := ⟨mul_pos three_pos (Finset.prod_pos fun a _ => (m a).1), dvd_mul_right _ _,
    h3.2.2.mul_left (Nat.Coprime.prod_left fun a _ => (m a).2.2)⟩
  obtain ⟨a, t, r⟩ := h _ l
  exact k a _ l ((Finset.dvd_prod_of_mem _ (f.mem_toFinset.2 t)).mul_left _) r
theorem finite_place_sum_le_height_add_error {j M M' : ℕ} {k : transform_compatible D.n (EventuallyRingHom p)} (h : M ∣ M') : finite_place_sum D j M' k ⊆ finite_place_sum D j M k := fun _ a =>
  ⟨a.1, valuation_condition_iff_cartier_1.2 fun q => (valuation_condition_iff_cartier_1.1 a.2 q).mono (padic_norm_le_of_dvd q h)⟩
theorem prime_condition_of_elimination (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (c2 : F.card_common_zeros_le_of_not_dvd) (coordinate_bound_of_growth : F.mv_polynomial_elimination_property) : finite_place_action_factorization := by
  intro D p _ U t y j z k hk h3 G h
  have o := lie_compatible_of_small_range G.1
  have exi_119 : Ari_100 p 3 := ⟨three_pos, dvd_rfl, curve_point_vanishing_of_fiber_hypotheses h3⟩
  obtain ⟨T, hT⟩ := (analytic_polynomial_bound_holds D (p ^ j) 3 three_pos).1
  obtain ⟨⟨β, Y⟩, r⟩ := exists_bounded_coeffs_of_mem_span ((T.finite_toSet.sep fun β => trdeg_of_independent_coordinate_polynomials β z ∈ D.X).biUnion fun β b => ((coordinate_bound_of_growth D U y o).1 {trdeg_of_independent_coordinate_polynomials β z}
    (Set.singleton_subset_iff.2 b.2) isCompact_singleton).image (Prod.mk β)) (fun M a => ∃ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, ∃ β ∈ finite_place_sum D j M k,
      z = trdeg_of_independent_coordinate_polynomials β x ∧ ∃ δ ∈ D.norm_kronecker_eq_mul 3, β * (inv_height_bound_iff_mul_mem δ * a.1) = 1 ∧ arithmeticAction_1 δ⁻¹ '' D.analytic_sequence_of_auxiliary_hypotheses U y = a.2) exi_119 fun M m => by
    obtain ⟨x, a, β, b, rfl⟩ := h M m
    obtain ⟨β', b', δ, d, e⟩ := hT _ (exists_left_inverse_pullback b.1)
    have u : arithmeticAction_1 δ⁻¹ x = trdeg_of_independent_coordinate_polynomials β' (trdeg_of_independent_coordinate_polynomials β x) := by
      rw [← analytic_on_complex_ball.P.one_matrix_action (trdeg_of_independent_coordinate_polynomials β' _), ← inv_mul_cancel δ, analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, ← matrix_action_eq_arithmetic_action δ, ← action_iff_mul_action, ← e, ← action_iff_mul_action, inv_mul_of_weighted_pullback b.1, trace_one_ne_zero_of_finite_extension]
    have i := (mem_congruence_image_iff.1 (inv_mem d)).1
    exact ⟨(β', _), Set.mem_biUnion (x := β') ⟨b', u ▸ analytic_on_complex_ball.P.matrix_action_mem_of_maps_le i a.1⟩ ⟨_, ⟨⟨_, i, rfl⟩, _, ⟨x, a, u⟩, rfl⟩, rfl⟩,
      x, a, β, b, rfl, δ, d, e ▸ mul_inv_eq_one_of_weighted_pullback b.1, rfl⟩
  obtain ⟨M₀, -, m0, x, a, β₀, b, e, δ₀, d, u, v⟩ := r 3 exi_119
  have : ∀ M : ℕ, 0 < M → M.Coprime p → ∃ w ∈ D.norm_kronecker_eq_mul 3, arithmeticAction_1 w '' D.analytic_sequence_of_auxiliary_hypotheses U y = D.analytic_sequence_of_auxiliary_hypotheses U y ∧ ∃ β ∈ finite_place_sum D j M k, β * inv_height_bound_iff_mul_mem w = β₀ :=
    fun M m c => by
      obtain ⟨M', -, m', -, -, β₁, b', -, δ, d', u', v'⟩ := r (3 * M) ⟨by omega, dvd_mul_right _ _, exi_119.2.2.mul_left c⟩
      refine ⟨δ * δ₀⁻¹, mul_mem d' (inv_mem d), ?_, β₁, finite_place_sum_le_height_add_error ((dvd_mul_left _ _).trans m') b',
        (IsUnit.of_mul_eq_one_right _ u).mul_right_cancel ?_⟩
      · simpa only [Set.image_image, ← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, mul_inv_cancel, analytic_on_complex_ball.P.one_matrix_action, Set.image_id'] using
          congrArg (arithmeticAction_1 δ '' ·) (v.trans v'.symm)
      · rw [u, mul_assoc, ← mul_assoc (inv_height_bound_iff_mul_mem _), ← matrix_cast_mul_1, inv_mul_cancel_right, u']
  choose! w tez_100 twm_100 β₁ analytic_tensor_entry invariant_period_coefficient using this
  refine ⟨x, a, w, β₀, finite_place_sum_le_height_add_error m0 b, e, fun M m c => valuation_condition_iff_cartier_1.2 fun q => ?_, fun M m => ?_⟩
  · have := ((cartier_sub_self (norm_nonneg _)).coeff_mul_sub_extremes_mem (valuation_condition_iff_cartier_1.1 (analytic_tensor_entry M m c).2 q).symm (norm_nonneg _) (K.cartier_operator_and_inv (inv_mem_matrix_set h3 hk))
      (cartier_of_prime_power_pullback prod_vars_is_homogeneous (analytic_tensor_entry M m c).1)).mul (cartier_operator_of_transform (w M)) (norm_nonneg _) one_pos.le
    rwa [mul_one, inv_mul_of_mem_fiber h3 hk.1, sub_mul, one_mul, mul_assoc, ← local_matrix_map_mul, invariant_period_coefficient M m c] at this
  obtain ⟨s1, s2⟩ := trace_span_of_paired_scalars polynomial_continuity_2 lie_normalizer_reduction_1 c2 o (tez_100 M m.1 m.2.2) (twm_100 M m.1 m.2.2)
  exact ⟨⟨tez_100 M m.1 m.2.2, funext fun i => Int.cast_injective (α := ℚ) (((Int.castRingHom ℚ).map_mulVec _ t i).trans
    (congrFun (s1 (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) (mem_matrix_centralizer_iff.2 fun a b => by rw [ad_mul_vec_eq_neg_swap, G.2.2.1 a b, neg_zero])) i)), s2⟩, _, analytic_tensor_entry M m.1 m.2.2, by
      rw [← matrix_action_eq_arithmetic_action, ← action_iff_mul_action, invariant_period_coefficient M m.1 m.2.2, e]⟩

end finite_scale_index.PadicLieComparison.Q
