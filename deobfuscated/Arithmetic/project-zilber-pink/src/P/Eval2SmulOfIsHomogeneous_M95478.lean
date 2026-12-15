import P.EmbeddingWeightHypotheses_M35156
import P.CommutingSpanInvolutionBound_M45567
import P.ExistsAlgEquivOfFixedValues_M93760

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.coordinate_neighborhood
open Matrix Complex Sym_100.B finite_scale_index.RationalBoxApproximation Filter Topology Metric
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal FiniteRelationWitnesses GermExpressionBound PlaceSpecialization exi_130 complex_of_rooted_direction_system den number_field_evaluation_estimate exists_rational_intertwiner_of_weight_vanishing trace_span_of_paired_scalars HomogeneousEliminationData)
open SiegelGeometry.scaled_corrections_mem_valuation_subring (pow_100 congruent_iff_eq_add_smul congruent_of_dvd val_mul_inv_val)
theorem canonical_height_reduction_1 (a2 : SiegelGeometry.binary_lie_comparison_property) (st : SiegelGeometry.polynomial_degree_condition_73) (lc : SiegelGeometry.signed_level_compact_cover_criterion) (deriv_eq_sub_base_value : SiegelGeometry.holds_for_admissible_forms.mutual_dependence_and_separation_1) (com_124 : SiegelGeometry.holds_for_admissible_forms.analytic_independence_condition_2) (exists_valuation_comparison_family : Sym_100.dehomogenization_coeff_spec_1) (fr : weighted_irreducibility_automorphism_condition) (lv : F.CanonicalHeights_1) {g N D ρ π 𝒯}
    (s : hypersurface_coordinate_condition D ρ π) (ad_cube_apply_eq_ad_apply : 3 ∣ N) (height_one_prime_weight : SiegelGeometry.Sig_100 g N 𝒯) : ∃ (Λ : _) (k r : ℕ) (H : _ → ℂ) (t : _ → WittCoordinateLift g), (∀ τ ∈ exi_130 g, t (π τ) = τ) ∧
      (∀ y ∈ D.X, H y ≠ 0) ∧ ThetaLevelConditions D N Λ k fun y (I : Fin r → FiniteRelationWitnesses g N) => H y * ∏ l, number_field_evaluation_estimate N (t y) (I l) := by
  classical
  obtain ⟨b, rfl, h⟩ := exists_differential_span_certificate_1 s
  have l1 := SiegelGeometry.coefficient_norm_estimate
  have exists_square_decomposition_of_quartic := SiegelGeometry.nondegenerate_matrix_conditions_hold
  obtain ⟨s1, -, s2, n0, -⟩ := a2 g N 𝒯 height_one_prime_weight
  obtain ⟨e, e0, -, mul_vec_eq_zero_of_det_ne_zero⟩ := st g N 𝒯 height_one_prime_weight
  replace lc := lc g N 𝒯 height_one_prime_weight
  obtain ⟨is_compatible_lie_extension, -, _, c', _, -, -, -, -, -, B⟩ := height_one_prime_weight
  obtain ⟨t, ht⟩ : ∃ t : complex_coordinate_condition D.n ℝ → WittCoordinateLift g, ∀ τ ∈ exi_130 g, t (π τ) = τ := ⟨_, h.bij.2.1.leftInvOn_invFunOn⟩
  have ind : ∀ {P : complex_coordinate_condition D.n ℝ → Prop}, (∀ τ ∈ exi_130 g, P (π τ)) → ∀ y ∈ D.X, P y := fun a y m =>
    let ⟨τ, u, q⟩ := h.bij.2.2 m; q ▸ a τ u
  obtain ⟨im, H, h1, p, q, p0, q0, h2⟩ := h.wt ht fr exists_valuation_comparison_family
  obtain ⟨r, hr⟩ : ∃ r, r + 1 = 2 * e * q := ⟨_, Nat.succ_pred_eq_of_pos (by positivity)⟩
  obtain ⟨Φ, f1, f2⟩ : ∃ Φ : GermExpressionBound g →* matrix_transformation_group D.n, (∀ β, real_matrix_condition D.L D.y₀ (Φ β)) ∧ ∀ β, CompatibleLevelOperators b β.1 (Φ β).1 := by
    choose Φ f1 f2 using h.exists_derivative_preimage_of_closed exists_square_decomposition_of_quartic
    exact ⟨.mk' Φ fun β δ => Units.ext ((f2 _).lift_unique_of_jacobian h.inj (val_mul_inv_val _) ((f2 β).mul (f2 δ))), f1, f2⟩
  have le : (trace_span_of_paired_scalars g N).map Φ ≤ D.norm_kronecker_eq_mul N := by
    rintro _ ⟨β, u, rfl⟩
    refine ((lv D N).1 _).2 ⟨f1 β, congruent_iff_reduction_eq.2 (((f2 β).dist_le_of_rare_residue_error N).lift_unique_of_jacobian (w' := pow_100 N β⁻¹.1) (h.modular_map_injective_of_pos is_compatible_lie_extension)
      (by rw [← map_mul, val_mul_inv_val, map_one]) fun x => ?_)⟩
    rcases B.symplectic_phase_eq β u with a | a <;> rw [congruent_iff_eq_add_smul.1 (congruent_of_dvd (dvd_mul_left N 2) a)] <;> simp
  have nm : ∀ i, (fun y => number_field_evaluation_estimate N (t y) i) ∈ RationalBoxApproximation.dyadic_quadratic_valuation_bound D := fun i => h.dyadic_quadratic_valuation_bound ht fr exists_valuation_comparison_family (f := fun τ => number_field_evaluation_estimate N τ i) (B.integral_of_derivation_valuation_bounds i)
    (differential_continuity_condition.rational_box_matrix_norm_bound.witt_coordinate_norm_bound deriv_eq_sub_base_value com_124 _)
  have H0 : ∀ y ∈ D.X, H y ^ (p * e) ≠ 0 ∧ t y ∈ exi_130 g := ind fun τ m => ⟨pow_ne_zero _ (h2 τ m).1, (ht τ m).symm ▸ m⟩
  refine ⟨(trace_span_of_paired_scalars g N).map Φ, p * e, r + 1, fun y => H y ^ (p * e), t, ht, fun y m => (H0 y m).1,
    ⟨mul_pos p0 e0, is_compatible_lie_extension, ad_cube_apply_eq_ad_apply, ⟨le, ⟨fun z => ?_⟩⟩, fun I => ⟨mul_mem (pow_mem h1 _) (mul_prod_mem_lie_word_functional fun l _ => nm (I l)), ?_⟩⟩,
      ind fun τ m => ind fun τ' m' ⟨z, z0, a⟩ => ?_, fun y a z w => ?_, ind fun τ m => ?_⟩
  · refine (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map Φ (trace_span_of_paired_scalars g N))).index_ne_zero ?_
    rw [Subgroup.index_comap]
    refine Subgroup.relIndex_eq_zero_of_le_right (fun γ u => ?_) z
    obtain ⟨β, a⟩ := h.quadratic_form_le_of_weight_bound exists_square_decomposition_of_quartic l1 (algebraic_adjoin_of_dimension_gap lv u)
    exact ⟨β, Units.ext ((f2 β).lift_unique_of_jacobian h.inj (val_mul_inv_val _) a)⟩
  · rintro _ ⟨β, u, rfl⟩
    refine ind fun τ m => ?_
    obtain ⟨z, -, a⟩ := (s1 β).1 u τ m
    obtain ⟨c, c1, -⟩ := homogeneous_relation_matrix (n0 τ m)
    have w := (mul_vec_eq_zero_of_det_ne_zero 1 _ (MvPolynomial.isHomogeneous_X ℂ c)).inv β u τ m
    simp only [MvPolynomial.eval_X, a, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at w
    beta_reduce
    rw [← h.arithmeticAction_1 exists_square_decomposition_of_quartic (f2 β) m, ht τ m, ht _ (SiegelGeometry.scaled_corrections_mem_valuation_subring.matrix_action_mem_of_maps_le exists_square_decomposition_of_quartic β m), a]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const]
    rw [show z ^ (r + 1) = ((den β.1 τ).det ^ q) ^ e by
      rw [hr, pow_mul, mul_right_cancel₀ (pow_ne_zero _ c1) w, pow_right_comm], pow_mul, ← mul_assoc, ← mul_pow, (h2 τ m).2 β _ (f2 β)]
    ring
  · obtain ⟨c, c1, -⟩ := homogeneous_relation_matrix (n0 τ m)
    have a' : ∀ i, number_field_evaluation_estimate N τ' i * (H (π τ') ^ (p * e) * number_field_evaluation_estimate N τ' c ^ r) = number_field_evaluation_estimate N τ i * (z * (H (π τ) ^ (p * e) * number_field_evaluation_estimate N τ c ^ r)) :=
      fun i => by
        have := congrFun a (Fin.cons i fun _ => c)
        simp only [Pi.smul_apply, smul_eq_mul, commuting_span_involution_bound, ht τ m, ht τ' m'] at this
        rw [this, mul_left_comm]
    have symmetric_shear_conjugation := mul_ne_zero z0 (mul_ne_zero (pow_ne_zero (p * e) (h2 τ m).1) (pow_ne_zero r c1))
    obtain ⟨β, u, rfl⟩ := B.sep τ m τ' m' (exists_bounded_integral_realization symmetric_shear_conjugation (right_ne_zero_of_mul ((a' c).trans_ne (mul_ne_zero c1 symmetric_shear_conjugation))) a')
    exact ⟨_, le ⟨β, u, rfl⟩, _, rfl, h.arithmeticAction_1 exists_square_decomposition_of_quartic (f2 β) m⟩
  · have o := H0 _ (a.2.1 0 (mem_ball_self one_pos))
    obtain ⟨c, c1, -⟩ := homogeneous_relation_matrix (n0 _ o.2)
    exact im y a (scaled_evaluation_entry B (x := fun r => t (y r)) (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      differentiable_at_model_comp a (h.exists_uniform_residue_bound ht fr exists_valuation_comparison_family i j).1) (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (H0 _ (a.2.1 r u)).2)
      (valuation_eval_degree_bound (f := fun r => number_field_evaluation_estimate N (t (y r))) (fun x => H (y x) ^ (p * e) * number_field_evaluation_estimate N (t (y x)) c ^ r) (fun i => differentiable_at_model_comp a (nm i).1)
        (((differentiable_at_model_comp a h1.1).pow _).mul ((differentiable_at_model_comp a (nm c).1).pow r)) (mul_ne_zero o.1 (pow_ne_zero r c1))
        fun i => by simpa only [commuting_span_involution_bound] using w (Fin.cons i fun _ => c)))
  · obtain ⟨S, u, a⟩ := B.exists_bounded_eliminant_of_invariant_family τ m
    have ev : ∀ y, MvPolynomial.eval (fun I : Fin (r + 1) → FiniteRelationWitnesses g N => H y ^ (p * e) * ∏ l, number_field_evaluation_estimate N (t y) (I l))
        (∏ i ∈ S, MvPolynomial.X fun _ => i) = (H y ^ (p * e)) ^ 4 ^ g * SiegelGeometry.exists_bounded_eliminant_of_invariant_family N S (t y) ^ (r + 1) := fun y => by
      simp only [map_prod, MvPolynomial.eval_X, Fin.prod_const]
      rw [Finset.prod_mul_distrib, Finset.prod_const, B.card S u, Finset.prod_pow, SiegelGeometry.exists_bounded_eliminant_of_invariant_family]
    obtain ⟨l, hl⟩ := (commute_or_bounded_common_multiple ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.common_multiple_map_injective)
    have pc : ContinuousOn π (exi_130 g) := ((l.continuous_of_finiteDimensional.comp_continuousOn (l1 g).2.2.1).const_smul
      (2 : ℝ)⁻¹).congr fun x v => by
        change _ = (2 : ℝ)⁻¹ • l (complex_of_rooted_direction_system x)
        rw [h.complex_of_rooted_direction_system x v, map_smul, inv_smul_smul₀ two_ne_zero]
        exact (LinearMap.congr_fun hl _).symm
    refine ⟨4 ^ g, ∏ i ∈ S, MvPolynomial.X fun _ => i, by positivity, ?_, (ev _).trans_ne (mul_ne_zero
      (pow_ne_zero _ (pow_ne_zero _ (h2 τ m).1)) (pow_ne_zero _ (by rw [ht τ m]; exact a))), fun ε ε0 => ?_⟩
    · rw [← B.card S u, Finset.card_eq_sum_ones]
      exact .prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X _ _
    obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := lc _ (lt_min ε0 one_pos)
    refine ⟨π '' K, Set.forall_mem_image.2 fun x v => h.bij.1 (shifted_commutator_sandwich_eq_zero v), mul_106.image_of_continuousOn (pc.mono shifted_commutator_sandwich_eq_zero), ind fun x v w _ => ?_⟩
    obtain ⟨β, o, x', v', rfl⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection S u x v (definable_coordinate_bounds r.succ_ne_zero ε0 (by positivity) (norm_nonneg _) (by
      obtain ⟨c, -, c1⟩ := homogeneous_relation_matrix (n0 x v)
      have := norm_le_pi_norm (fun I : Fin (r + 1) → FiniteRelationWitnesses g N => H (π x) ^ (p * e) * ∏ l, number_field_evaluation_estimate N x (I l)) fun _ => c
      rw [Fin.prod_const, norm_mul, norm_pow (number_field_evaluation_estimate N x c)] at this
      rw [ev, ht x v, norm_mul, norm_pow (_ ^ _), norm_pow (SiegelGeometry.exists_bounded_eliminant_of_invariant_family N S x)] at w
      refine le_of_mul_le_mul_left (le_trans ?_ w) (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (h2 x v).1)) _)
      rw [mul_left_comm, pow_right_comm ‖number_field_evaluation_estimate N x‖, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) c1 _) (norm_nonneg _)).trans this) _) ε0.le))
    exact ⟨_, ⟨β, o, rfl⟩, _, ⟨x', v', rfl⟩, h.arithmeticAction_1 exists_square_decomposition_of_quartic (f2 β) (shifted_commutator_sandwich_eq_zero v')⟩
end finite_scale_index.fib_100.coordinate_neighborhood
namespace ArithmeticMatrix.valued_number_field_extension_property
open finite_scale_index MvPolynomial Finset
theorem eval2_smul_of_is_homogeneous {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (fun i => s * x i) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, mul_sum]
  exact sum_congr rfl fun m u => by
    simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
    rw [← h (mem_support_iff.1 u), mul_left_comm, Finsupp.weight_apply]; simp [Finsupp.sum]
theorem homogeneous_prod_of_constant_degree {κ : Type} {n d : ℕ} {f : Fin n → MvPolynomial κ ℂ} (h : ∀ i, (f i).IsHomogeneous d) : (∏ i, f i).IsHomogeneous (n * d) := by
  simpa using IsHomogeneous.prod univ f (fun _ => d) fun i _ => h i
theorem arithmetic_analytic_comparison (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (wp : fib_100.theta_level_product_condition) (wz : fib_100.symplectic_action_integral_basis_condition) (st : SiegelGeometry.polynomial_degree_condition_73) (deriv_eq_sub_base_value : SiegelGeometry.holds_for_admissible_forms.mutual_dependence_and_separation_1) (com_124 : SiegelGeometry.holds_for_admissible_forms.analytic_independence_condition_2) (exists_valuation_comparison_family : Sym_100.dehomogenization_coeff_spec_1) :
    period_subspace_preimage_closed := fun g => (a.b.analytic_number_field_condition g).imp fun _ h => ⟨h.1, fun M m0 l r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B κ _ θ 𝒯 b W c => by
  classical
  obtain ⟨_, _, G⟩ := h.2 M m0 l
  obtain ⟨Λ, k, n, H, t, ht, H0, w⟩ := fib_100.coordinate_neighborhood.canonical_height_reduction_1 a.G.f.binary_map_property_1 st a.G.f.differential_condition_5 deriv_eq_sub_base_value com_124 exists_valuation_comparison_family x.canonical_height_criterion x.lv B.real_bound_of_theta_relations ad_cube_apply_eq_ad_apply G.field_tower_polynomial_criterion
  obtain ⟨k', w'⟩ := fib_100.PolynomialDifferential_1.exists_theta_level x.loc b m0 ad_cube_apply_eq_ad_apply
  obtain ⟨_, w⟩ := wp _ _ _ _ B.prod_map_permuted_ratio _ _ _ _ _ _ _ _ _ w w'
  obtain ⟨T, s, e⟩ := wz _ _ _ _ _ _ w W ⟨c.1, Set.Subset.antisymm (fun _ ⟨γ, u, v⟩ => c.2.le ⟨γ, ((x.lv _ 3).1 γ).2 ((((x.lv _ M).1 γ).1 u).imp_right
    fun o i j => (Int.natCast_dvd_natCast.2 ad_cube_apply_eq_ad_apply).trans (o i j)), v⟩)
    fun z u => ⟨1, one_mem _, z, u, by simp [arithmeticAction_1]⟩⟩
  have X : ∀ q ∈ B.X r, B.π (is_admissible_matrix.local_component_lifting q.1) ∈ B.LieDirectSumDecomposition.X := fun q u => B.real_bound_of_theta_relations.2.2.2.2.1.1 u.1.2
  refine ⟨{f ∈ _ | ∀ q ∈ B.X r, B.image_kernel_factorizations q ∈ W → f q = 0}, Set.sep_subset _ _, Set.ext fun p => and_congr_right fun u =>
    ⟨fun v f o => o.2 p u v, fun v => e.ge ⟨(B.prod_map_permuted_ratio.2.1 _ _).2 ⟨X p u, u.2⟩, fun f o => ?_⟩⟩⟩
  obtain ⟨d, P, hP, -, rfl⟩ := s o
  obtain ⟨γ, m, symmetric_shear_conjugation, g1⟩ := 𝒟.gen p.1 u.1 (univ.image fun c => Finsupp.single (none, c) 1) (by
    simp [is_admissible_matrix.monomial_compatibility, is_admissible_matrix.exi_110])
  choose j hj using fun c => g1 _ (mem_image_of_mem _ (mem_univ c))
  obtain ⟨i₀, i0⟩ := Function.ne_iff.1 (b.model.ne _ u.2)
  obtain ⟨a₀, a0⟩ := Function.ne_iff.1 (𝒟.model.ne _ u.1)
  have shifted_commutator_sandwich_eq_zero : ∀ q ∈ B.X r, ∀ c, ∏ l, 𝒟.θ q.1 (j c l) = SiegelGeometry.number_field_evaluation_estimate M (is_admissible_matrix.local_component_lifting q.1) c * γ.prod fun k e => is_admissible_matrix.co M q.1 k ^ e := fun q u c => by
    rw [← (((a.b.hB1 g r).1 _ u.1).2.2.2 M (none, c)).2]
    exact (Finsupp.prod_finsetSum_index (fun _ => pow_zero _) fun _ => pow_add _).trans (by
      rw [← hj, Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _]; simp)
  have mul_106 : ∀ q ∈ B.X r, (H (B.π (is_admissible_matrix.local_component_lifting q.1)) ^ k') ^ d * eval (PeriodDomainRepresentation.exists_generators_with_coordinate_ratios 𝒟.θ θ q) (aeval (fun I : (Fin k' → Fin n → _) × (Fin k → κ) =>
      ((∏ i, ∏ l, ∏ o, .X (j (I.1 i l) o, i₀)) * ∏ i, .X (a₀, I.2 i) : MvPolynomial _ ℂ)) P) =
      ((((γ.prod fun k e => is_admissible_matrix.co M q.1 k ^ e) * θ q.2 i₀ ^ m) ^ n) ^ k' * 𝒟.θ q.1 a₀ ^ k) ^ d * eval (fib_100.exists_generators_with_coordinate_ratios B.e (fun x (I : Fin k' → Fin n → _) =>
        ∏ i, H x * ∏ l : Fin n, SiegelGeometry.number_field_evaluation_estimate M (t x) (I i l)) (fun x (I : Fin k → κ) => ∏ i, θ x (I i)) (B.image_kernel_factorizations q)) P := fun q u => by
    rw [show ∀ x G, eval x (aeval G P) = eval (fun I => eval x (G I)) P from fun _ _ => eval₂Hom_bind₁ _ _ _ _, ← eval2_smul_of_is_homogeneous hP, ← eval2_smul_of_is_homogeneous hP]
    refine congrArg (eval · P) (funext fun I => ?_)
    simp [PeriodDomainRepresentation.exists_generators_with_coordinate_ratios, fib_100.exists_generators_with_coordinate_ratios, PeriodDomainRepresentation.image_kernel_factorizations, fib_100.thi_100, prod_mul_distrib, shifted_commutator_sandwich_eq_zero q u, show (t fun i => B.π (is_admissible_matrix.local_component_lifting q.1) i) = is_admissible_matrix.local_component_lifting q.1 from ht _ u.1.2]
    ring
  generalize hQ : (aeval _ P : MvPolynomial (Fin 𝒟.n × κ) ℂ) = Q at mul_106
  have q0 : eval (PeriodDomainRepresentation.exists_generators_with_coordinate_ratios 𝒟.θ θ p) Q = 0 := v (fun q => eval (PeriodDomainRepresentation.exists_generators_with_coordinate_ratios 𝒟.θ θ q) Q) ⟨⟨_, Q, hQ ▸ hP.aeval _ fun I => (homogeneous_prod_of_constant_degree fun _ => homogeneous_prod_of_constant_degree fun _ =>
    homogeneous_prod_of_constant_degree fun _ => isHomogeneous_X _ _).mul (homogeneous_prod_of_constant_degree fun _ => isHomogeneous_X _ _), fun _ => trivial, rfl⟩, fun q u z => (mul_eq_zero.1
      ((mul_106 q u).trans (mul_eq_zero_of_right _ ((e.le z).2 _ o)))).resolve_left (pow_ne_zero _ (pow_ne_zero _ (H0 _ (X q u))))⟩
  exact (mul_eq_zero.1 ((mul_106 p u).symm.trans (mul_eq_zero_of_right _ q0))).resolve_left (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _
    (pow_ne_zero _ (mul_ne_zero (prod_ne_zero_iff.2 fun k v => pow_ne_zero _ (symmetric_shear_conjugation k v)) (pow_ne_zero _ i0)))) (pow_ne_zero _ a0)))⟩
theorem integral_specialization_of_prime_condition (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (y : FiberAnalyticHypotheses) (st : SiegelGeometry.polynomial_degree_condition_73) (deriv_eq_sub_base_value : SiegelGeometry.holds_for_admissible_forms.mutual_dependence_and_separation_1) (com_124 : SiegelGeometry.holds_for_admissible_forms.analytic_independence_condition_2) (exists_valuation_comparison_family : Sym_100.dehomogenization_coeff_spec_1) : period_subspace_preimage_closed :=
  arithmetic_analytic_comparison a x y.wp y.wz st deriv_eq_sub_base_value com_124 exists_valuation_comparison_family
end ArithmeticMatrix.valued_number_field_extension_property
