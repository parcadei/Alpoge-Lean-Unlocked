import P.DyadicQuadraticValuationBound_M95512
import P.ThetaLevelConditions_M27714
import P.CurvePointVanishingOfFiberHypotheses_M68198
import P.EventuallyAndOfFieldExtensions_M17692

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.coordinate_neighborhood
open Matrix Complex Sym_100.B finite_scale_index.RationalBoxApproximation Filter Topology Metric
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal FiniteRelationWitnesses GermExpressionBound PlaceSpecialization exi_130 complex_of_rooted_direction_system den number_field_evaluation_estimate exists_rational_intertwiner_of_weight_vanishing trace_span_of_paired_scalars HomogeneousEliminationData)
open SiegelGeometry.scaled_corrections_mem_valuation_subring (pow_100 congruent_iff_eq_add_smul congruent_of_dvd val_mul_inv_val)
variable {g : ℕ} {κ : Type}

theorem homogeneous_relation_matrix [Fintype κ] {x : κ → ℂ} (h : x ≠ 0) : ∃ c, x c ≠ 0 ∧ ‖x‖ ≤ ‖x c‖ := by
  have : Nonempty κ := (Function.ne_iff.1 h).nonempty
  obtain ⟨c, a⟩ := Finite.exists_max fun i => ‖x i‖
  have b := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 a
  exact ⟨c, norm_pos_iff.1 ((norm_pos_iff.2 h).trans_le b), b⟩
theorem definable_coordinate_bounds {ε a b : ℝ} {e : ℕ} (e0 : e ≠ 0) (ε0 : 0 < ε) (a0 : 0 ≤ a) (exi_122 : 0 ≤ b) (h : ε * a ^ e ≤ b ^ e) :
    min ε 1 * a ≤ b := le_of_pow_le_pow_left₀ e0 exi_122 (by
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right ((pow_le_of_le_one (lt_min ε0 one_pos).le (min_le_right _ _) e0).trans
    (min_le_left _ _)) (by positivity)).trans h)
theorem exists_bounded_integral_realization {x y : κ → ℂ} {a a' : ℂ} (a0 : a ≠ 0) (a1 : a' ≠ 0) (h : ∀ i, y i * a' = x i * a) : HomogeneousEliminationData x y :=
  ⟨a / a', div_ne_zero a0 a1, funext fun i => show y i = a / a' * x i by rw [div_mul_eq_mul_div, eq_div_iff a1, h, mul_comm]⟩
theorem valuation_eval_degree_bound {f : ℂ → κ → ℂ} (G : ℂ → ℂ) (hf : ∀ i, DifferentiableAt ℂ (fun t => f t i) 0) (hg : DifferentiableAt ℂ G 0)
    (symmetric_shear_conjugation : G 0 ≠ 0) {s : ℂ} (h : ∀ i, deriv (fun t => f t i * G t) 0 = s * (f 0 i * G 0)) (i : κ) :
    deriv (fun t => f t i) 0 = (s - deriv G 0 / G 0) * f 0 i := by
  have : deriv (fun t => f t i) 0 * G 0 + f 0 i * deriv G 0 = s * (f 0 i * G 0) :=
    ((hf i).hasDerivAt.mul hg.hasDerivAt).deriv.symm.trans (h i)
  refine mul_right_cancel₀ symmetric_shear_conjugation ?_
  linear_combination this + f 0 i * div_mul_cancel₀ (deriv G 0) symmetric_shear_conjugation
theorem differentiable_at_model_comp {D : IsHypersurfacePresentation} {y f} (a : D.PowerSeriesIntegralModel y) (h : D.DifferentiablePointGerm f) : DifferentiableAt ℂ (fun t => f (y t)) 0 :=
  let ⟨_, p, q⟩ := h
  ((p.comp (differentiableOn_pi.2 a.1) fun t u => ⟨_, a.2.1 t u, rfl⟩).congr fun t u =>
    q _ (a.2.1 t u)).differentiableAt (ball_mem_nhds 0 one_pos)
theorem commuting_span_involution_bound {e : ℕ} (a : ℂ) (x : κ → ℂ) (i c : κ) :
    a * ∏ l, x ((Fin.cons i fun _ => c : Fin (e + 1) → κ) l) = x i * (a * x c ^ e) := by
  simp [Fin.prod_univ_succ, mul_left_comm]

theorem compare_compatible_matrix_images (t0 : SiegelGeometry.mv_polynomial_growth_condition_1) (u : ℕ → upper_half_plane_relation g ℤ) {M : ℕ} (hM : 0 < M) : ∃ (ρ : FiniteRelationWitnesses g M → FiniteRelationWitnesses g M) (ζ : FiniteRelationWitnesses g M → ℂ), ∀ σ x x',
    SiegelGeometry.conjugate_orbit_condition σ u (2 * M ^ 2) x x' → ∃ k : ℂ, k ≠ 0 ∧ ∀ c, σ (number_field_evaluation_estimate M x c) = k * (ζ c * number_field_evaluation_estimate M x' (ρ c)) := by
  have red : ∀ w : power_series_order_ideal g → ℤ, ∃ (c : FiniteRelationWitnesses g M) (ζ : ℂ), ∀ τ : WittCoordinateLift g, (exists_rational_intertwiner_of_weight_vanishing τ fun i => (w i : ℚ) / M) = ζ * number_field_evaluation_estimate M τ c := by
    intro w
    have a : ∀ i, 0 ≤ w i % M := fun i => Int.emod_nonneg _ (by omega)
    have b : ∀ i, w i % M < M := fun i => Int.emod_lt_of_pos _ (by omega)
    refine ⟨fun i => ⟨(w i % M).toNat, by have := a i; have := b i; omega⟩, _, fun τ =>
      Eq.trans ?_ ((t0 g).1 τ _ fun i => w i / M)⟩
    congr 1; funext i
    have m0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    have e := congrArg (Int.cast : ℤ → ℚ) (Int.emod_add_mul_ediv (w i) M)
    rw [← Int.cast_natCast (w i % M).toNat, Int.toNat_of_nonneg (a i), ← e]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp
  choose ρ ζ hρ using fun c : FiniteRelationWitnesses g M => red (u (2 * M ^ 2) *ᵥ fun i => ((c i : ℕ) : ℤ))
  refine ⟨ρ, ζ, fun σ x x' ⟨v, mv, commuting_span_involution_bound⟩ => mv.val.imp fun k a => ⟨a.1, fun c => ?_⟩⟩
  have := a.2 M _ (by positivity) dvd_rfl fun i => ((c i : ℕ) : ℤ)
  simp only [Int.cast_natCast] at this
  rw [← hρ, ← SiegelGeometry.scaled_corrections_mem_valuation_subring.rational_shift_invariance t0 x' hM (w' := v (2 * M ^ 2) *ᵥ fun i => ((c i : ℕ) : ℤ)) fun i => ?_]
  · exact this
  · rw [← Pi.sub_apply, ← Matrix.sub_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (commuting_span_involution_bound i j).mul_right _
theorem scaled_evaluation_entry {M c 𝒯} (B : SiegelGeometry.Base g M c 𝒯) {x : ℂ → Fin g → Fin g → ℂ} (d : DifferentiableAt ℂ x 0)
    (m : ∀ᶠ r in 𝓝 (0 : ℂ), of (x r) ∈ exi_130 g) {s : ℂ}
    (h : ∀ i, deriv (fun r => number_field_evaluation_estimate M (of (x r)) i) 0 = s * number_field_evaluation_estimate M (of (x 0)) i) : HasDerivAt x 0 0 := by
  have d1 := d.hasDerivAt
  generalize deriv x 0 = Δ at d1
  have m0 := m.self_of_nhds
  have en := fun i j => hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) j
  have auxiliary_polynomial_substitution_1 : ∀ i j, Δ j i = Δ i j := fun i j =>
    ((en j i).congr_of_eventuallyEq (m.mono fun r u => u.1.apply j i)).unique (en i j)
  have l : HasDerivAt (fun r : ℂ => x 0 + r • Δ) Δ 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const Δ).const_add (x 0)
  have analytic_at_of_local_condition : x 0 = x 0 + (0 : ℂ) • Δ := by rw [zero_smul, add_zero]
  have e : ∀ r : ℂ, differential_continuity_condition.ClosedProjectiveEmbedding.auxiliary_polynomial_substitution_1 (x 0 + r • Δ) = of (x 0 + r • Δ) := fun r => Matrix.ext fun i j => by
    have : x 0 j i = x 0 i j := m0.1.apply i j
    simp only [differential_continuity_condition.ClosedProjectiveEmbedding.auxiliary_polynomial_substitution_1, of_apply, Pi.add_apply, Pi.smul_apply, this, auxiliary_polynomial_substitution_1 i j]
    ring
  have ev : ∀ᶠ r : ℂ in 𝓝 0, of (x 0 + r • Δ) ∈ exi_130 g :=
    (l.continuousAt.eventually (differential_continuity_condition.ClosedProjectiveEmbedding.aeval_orthogonal_splitting (by rw [e, ← analytic_at_of_local_condition]; exact m0))).mono fun r u => e r ▸ u
  obtain rfl : Δ = 0 := B.scalar_eq_zero_of_tangent_relation _ m0 (of Δ) s (Matrix.ext auxiliary_polynomial_substitution_1) fun i =>
    have f := (B.integral_of_derivation_valuation_bounds i _ m0).hasFDerivWithinAt
    (f.comp_hasDerivAt_of_eq 0 l ev analytic_at_of_local_condition).deriv.trans ((f.comp_hasDerivAt 0 d1 m).deriv.symm.trans (h i))
  exact d1

theorem siegel_geometry_criterion (field_tower_polynomial_criterion : SiegelGeometry.smoothness_condition) (a2 : SiegelGeometry.binary_lie_comparison_property) (st : SiegelGeometry.polynomial_degree_condition_73) (lc : SiegelGeometry.signed_level_compact_cover_criterion) (t0 : SiegelGeometry.mv_polynomial_growth_condition_1) (c0 : SiegelGeometry.uniformized_torsion_subgroup) (polynomial_bound_of_joint_filtration : SiegelGeometry.polynomial_growth_condition_1) (deriv_eq_sub_base_value : SiegelGeometry.holds_for_admissible_forms.mutual_dependence_and_separation_1)
    (com_124 : SiegelGeometry.holds_for_admissible_forms.analytic_independence_condition_2) (exists_valuation_comparison_family : Sym_100.dehomogenization_coeff_spec_1) (fr : weighted_irreducibility_automorphism_condition) (lv : F.CanonicalHeights_1) : exists_theta_family_with_projective_transform := fun g D _ π s T is M m0 ad_cube_apply_eq_ad_apply => by
  classical
  obtain ⟨b, rfl, h⟩ := exists_differential_span_certificate_1 s
  have l1 := SiegelGeometry.coefficient_norm_estimate
  have exists_square_decomposition_of_quartic := SiegelGeometry.nondegenerate_matrix_conditions_hold
  replace is := galois_compatibility_iff_weighted_bounds.1 is
  obtain ⟨N, 𝒯, index_mem, height_one_prime_weight⟩ : ∃ N 𝒯, M ∣ N ∧ SiegelGeometry.Sig_100 g N 𝒯 :=
    let ⟨M₀, a, q⟩ := field_tower_polynomial_criterion g; let ⟨𝒯, r⟩ := q (M₀ * M) (mul_pos a m0) (Dvd.intro _ rfl); ⟨_, 𝒯, Dvd.intro_left _ rfl, r⟩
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
  have le : (trace_span_of_paired_scalars g N).map Φ ≤ D.norm_kronecker_eq_mul M := by
    rintro _ ⟨β, u, rfl⟩
    refine ((lv D M).1 _).2 ⟨f1 β, congruent_iff_reduction_eq.2 (((f2 β).dist_le_of_rare_residue_error M).lift_unique_of_jacobian (w' := pow_100 M β⁻¹.1) (h.modular_map_injective_of_pos m0)
      (by rw [← map_mul, val_mul_inv_val, map_one]) fun x => ?_)⟩
    rcases B.symplectic_phase_eq β u with a | a <;> rw [congruent_iff_eq_add_smul.1 (congruent_of_dvd (index_mem.mul_left 2) a)] <;> simp
  have nm : ∀ i, (fun y => number_field_evaluation_estimate N (t y) i) ∈ RationalBoxApproximation.dyadic_quadratic_valuation_bound D := fun i => h.dyadic_quadratic_valuation_bound ht fr exists_valuation_comparison_family (f := fun τ => number_field_evaluation_estimate N τ i) (B.integral_of_derivation_valuation_bounds i)
    (differential_continuity_condition.rational_box_matrix_norm_bound.witt_coordinate_norm_bound deriv_eq_sub_base_value com_124 _)
  have H0 : ∀ y ∈ D.X, H y ^ (p * e) ≠ 0 ∧ t y ∈ exi_130 g := ind fun τ m => ⟨pow_ne_zero _ (h2 τ m).1, (ht τ m).symm ▸ m⟩
  refine ⟨(trace_span_of_paired_scalars g N).map Φ, p * e, Fin (r + 1) → FiniteRelationWitnesses g N, inferInstance, fun y I => H y ^ (p * e) * ∏ l, number_field_evaluation_estimate N (t y) (I l),
    ⟨⟨mul_pos p0 e0, m0, ad_cube_apply_eq_ad_apply, ⟨le, ⟨fun z => ?_⟩⟩, fun I => ⟨mul_mem (pow_mem h1 _) (mul_prod_mem_lie_word_functional fun l _ => nm (I l)), ?_⟩⟩,
      ind fun τ m => ind fun τ' m' ⟨z, z0, a⟩ => ?_, fun y a z w => ?_, ind fun τ m => ?_⟩, fun σ y y' u mk => ?_⟩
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
  · obtain ⟨curve_point_vanishing_of_fiber_hypotheses, τ, _, w, ⟨τ₁, v, β, m, -, weighted_idempotent_presentation⟩, -, -, a⟩ := (is σ y y' u).1 mk
    obtain ⟨ρ, ζ, a1⟩ := compare_compatible_matrix_images t0 v is_compatible_lie_extension
    obtain ⟨ρ', ζ', -, -, a2⟩ := B.mono β⁻¹
    obtain ⟨v', m', exists_uniform_adjoint_residual_bound⟩ := (c0 g _ _ _ _ m).1
    have o : 0 < 2 * N ^ 2 := by positivity
    refine ⟨of fun I I' => if (fun l => ρ'.symm (ρ (I l))) = I' then ∏ l, ζ (I l) * ζ' (ρ'.symm (ρ (I l))) else 0, ind fun x' z' => ?_⟩
    obtain ⟨x, bifiltration_and_deriv_compatibility_of_over⟩ := polynomial_bound_of_joint_filtration g _ _ _ _ m' _ o _ (SiegelGeometry.scaled_corrections_mem_valuation_subring.matrix_action_mem_of_maps_le exists_square_decomposition_of_quartic β⁻¹ z')
    replace bifiltration_and_deriv_compatibility_of_over := ((exists_uniform_adjoint_residual_bound _ o).2.2 _ _).2 bifiltration_and_deriv_compatibility_of_over
    obtain ⟨k, com_109, a1⟩ := a1 σ _ _ bifiltration_and_deriv_compatibility_of_over
    obtain ⟨z, z0, a2⟩ := a2 x' z'
    replace z0 : z ≠ 0 := fun y => pow_ne_zero _ (((exists_square_decomposition_of_quartic g).2.1 β⁻¹).2 x' z').1 (by rw [← z0, y, zero_pow (by positivity)])
    obtain ⟨v₁, m₁, c₁⟩ := bifiltration_and_deriv_compatibility_of_over
    have e₁ : AffineLieEmbedding σ x x' fun K => β.1 * v₁ K := ⟨_, v₁, β, m₁, (SiegelGeometry.scaled_corrections_mem_valuation_subring.inverse_action_action exists_square_decomposition_of_quartic β z').symm, fun _ _ => rfl⟩
    obtain ⟨u₁, a₁⟩ := e₁.symplectic_matrix_identity exists_square_decomposition_of_quartic c0 polynomial_bound_of_joint_filtration h.toIntegralLieBracketBasis
    have shifted_commutator_sandwich_eq_zero : ∀ K, K ∣ M → projective_line_zero_count K (u₁ K) = projective_line_zero_count K (u K) := fun K d => by
      have K0 := Nat.pos_of_dvd_of_pos d m0
      have d' : K ∣ 2 * N ^ 2 := (((d.trans index_mem).trans (dvd_pow_self N two_ne_zero))).mul_left 2
      obtain ⟨_, i⟩ := e₁.exists_adjoin_coeffs_of_valuation_cover exists_square_decomposition_of_quartic c0 polynomial_bound_of_joint_filtration K0
      refine (a₁ K K0).lift_unique_of_jacobian (h.modular_map_injective_of_pos K0) i ?_
      rw [map_mul, congruent_iff_eq_add_smul.1 (m₁.cyclotomic_exponents_compatible K _ o d'), congruent_iff_eq_add_smul.1 (congruent_of_dvd d' c₁), ← congruent_iff_eq_add_smul.1 (m.cyclotomic_exponents_compatible K _ o d'), ← map_mul, ← weighted_idempotent_presentation K K0]
      exact a K K0
    refine ⟨π x, ⟨u₁, (is _ _ _ _).2 ⟨congruent_iff_reduction_eq.2 ((shifted_commutator_sandwich_eq_zero 3 ad_cube_apply_eq_ad_apply).trans (congruent_iff_reduction_eq.1 curve_point_vanishing_of_fiber_hypotheses)), _, _, _, e₁, rfl, rfl, a₁⟩, congruent_iff_reduction_eq.2 (shifted_commutator_sandwich_eq_zero M dvd_rfl)⟩,
      exists_bounded_integral_realization (pow_ne_zero (p * e) (h2 x' z').1) (mul_ne_zero ((map_ne_zero σ).2 (pow_ne_zero (p * e) (h2 x m₁.src).1))
        (pow_ne_zero (r + 1) (mul_ne_zero com_109 z0))) fun I => ?_⟩
    have a3 : ∀ c, σ (number_field_evaluation_estimate N x c) = k * z * (ζ c * ζ' (ρ'.symm (ρ c)) * number_field_evaluation_estimate N x' (ρ'.symm (ρ c))) := fun c => by
      rw [a1, ← ρ'.apply_symm_apply (ρ c), a2, ρ'.apply_symm_apply]
      ring
    simp only [mulVec, dotProduct, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, map_mul, map_prod,
      ht x' z', ht x m₁.src, a3]
    simp only [Finset.prod_mul_distrib, Fin.prod_const]
    ring

end finite_scale_index.fib_100.coordinate_neighborhood
