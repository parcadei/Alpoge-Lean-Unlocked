import P.ContainsSpecialLinear_M76984
import P.PolynomialBoundOfFiniteBounds_M71788
import P.MonotoneChainCompleteOfValuation_M63009
import P.TranscendenceUnderAlgebraicExtension_M86479

set_option autoImplicit false
noncomputable section

open MvPolynomial NumberField SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1 ProjectiveVarieties_1.E ProjectiveVarieties_1.B ProjectiveVarieties_1.C
open Filter hiding map

namespace ProjectiveVarieties_1.K.GeneralPosition_1

def weighted_norm_bound (D : ModularDivisibilityData) (k E : ℕ) : Prop := 0 < D.a ∧ D.n + 1 ≤ D.N → (∀ j, (D.G j).IsHomogeneous D.d) →
  (∀ e ≤ k, bounded_polynomial_map_family (D.N - (D.n + 1)) D.d e D.G) → is_prime_on_bounded_degree_products k D.G → polynomial_family_degree_condition D.n D.d D.a D.e D.G →
  polynomial_map_bound (exists_uniform_residue_bound D.y) (D.N - (D.n + 1)) D.e D.G → ∃ p ≤ k, ∃ τ : Fin p → ℂ, bounded_parameter_condition E k D.y τ ∧ polynomial_family_value_condition D.n k D.G D.y τ

theorem all : SharpConductorHypotheses → valuation_unit_test_condition → dedekind_field_bound_4 → primality_iff_polynomial_family_condition → special_linear_absolute_valuation_condition → eventually_bounded_parameters_uniformly → dedekind_extension_bound_2 → arithmetic_divisor_condition → E.MonotoneChainCompleteness weighted_norm_bound := by
  rintro o fb integral_and_residue_independent ii aeval_mem_span_of_quotient_span trace_mul_nilpotent_eq_zero bi partial_derivative_relations ⟨s, N, n, d, a, b, e, T, G, y, g⟩
  by_cases h1 : ∀ k, bounded_polynomial_map_family (N - (n + 1)) d k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h1
    exact ⟨k, fun _ _ _ h => (hk (h k le_rfl)).elim⟩
  by_cases h2 : ∀ k, is_prime_on_bounded_degree_products k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h2
    exact ⟨k, fun _ _ _ _ h => (hk h).elim⟩
  by_cases h3 : (0 < a ∧ n + 1 ≤ N) ∧ (∀ j, (G j).IsHomogeneous d) ∧ polynomial_family_degree_condition n d a e G ∧ polynomial_map_bound (exists_uniform_residue_bound y) (N - (n + 1)) e G
  swap
  · exact ⟨0, fun _ p q _ _ r t => (h3 ⟨p, q, r, t⟩).elim⟩
  obtain ⟨⟨a0, hN⟩, hG, gt, rc⟩ := h3
  have cont_diff_at_smul_fderiv_apply := (o.is_smooth_iff N d ℂ _ G hG _).2 h1
  have pr := (ii N d ℂ _ G hG _ cont_diff_at_smul_fderiv_apply).2 h2
  have fa : polynomial_family_bounds n d 0 0 G := ⟨hG, cont_diff_at_smul_fderiv_apply, 0, (o.intermediate_valuation_condition_42 N d ℂ _ G hG n 0 0 0 hN cont_diff_at_smul_fderiv_apply).1 ⟨fun _ _ => 1,
    fun _ _ => by simpa using isHomogeneous_one (Fin N) ℂ, fun x _ => ⟨⟨⟨n, hN⟩, Fin.elim0, by simp⟩,
      fun _ _ _ _ _ _ => by simp⟩⟩⟩
  obtain ⟨K, _, _, _, z, rfl, top⟩ := SmoothHypersurfaces_1.EffectiveForm_1.curve_critical_locus_bound.gen y
  have sub : ∀ O : Set K, 0 ∈ O → (∀ i, z i ∈ O) → exists_uniform_residue_bound (algebraMap K ℂ ∘ z) ⊆ algebraMap K ℂ '' O := fun O analytic_at_of_local_condition l => by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨0, analytic_at_of_local_condition, map_zero _⟩, ⟨z i, l i, rfl⟩]
  obtain ⟨G₀, rfl, hG₀⟩ := continuous_derivative_condition_5.exists_prime_le_of_derivative_det_not_mem (algebraMap K ℂ) G
    (fun j α => Set.image_subset_range _ _ (sub Set.univ trivial (fun _ => trivial) ((rc.1 j).2 α))) hG
  obtain ⟨φ, hφ⟩ := continuous_derivative_condition_5.lift (K := K)
  have f₀ := continuous_derivative_condition_5.pro_100 o.equivariant_descent _ G₀ hG₀ fa
  obtain ⟨R, _, _, x, g₀, t₀, ge⟩ := o.finite_prime_condition_9 N n d K _ G₀ f₀ (continuous_derivative_condition_5.thi_100 o.field o.gen φ _ (by rwa [continuous_derivative_condition_5.map_polynomial_family_comp, hφ]))
  obtain ⟨pt, -, -, ex⟩ := o.finite_field_condition_10 N d K R _ G₀ x hG₀ g₀
  obtain ⟨R₁, _, _, j₁, l₁⟩ := (ex _ (algebraMap K (AlgebraicClosure K))).1
  obtain ⟨R₂, _, _, j₂, l₂⟩ := (ex ℂ (algebraMap K ℂ)).1
  obtain ⟨g₂, -, q₂⟩ := (ex ℂ _).2 R₂ j₂ ge l₂
  obtain ⟨w, hw⟩ := continuous_derivative_condition_5.transcendence_under_algebraic_extension (l₂.2.2.trans t₀)
  obtain ⟨D, hD⟩ := (o.exists_homogeneous_of_bounded_polynomial ℂ R₂ (o.finite_field_condition_10 N d ℂ R₂ _ _ _ hG g₂).2.1 (Fin n) w hw).1.exists
  obtain ⟨p, m, τ, π, ist_101, ite_101, ite_102, fou_104⟩ := fb N n d K R R₁ _ _ z G₀ x j₁ top f₀ pt t₀ ge
    (q₂.1 (integral_and_residue_independent N n d ℂ R₂ _ _ _ w D fa g₂ hD a e a0 gt)) l₁
  obtain ⟨M, f, pair_eq_code_of_equality, fr⟩ := aeval_mem_span_of_quotient_span K p m {Set.range z} τ π (IntermediateField.fg_def.2 ⟨_, Set.finite_range z, top⟩)
    (Set.finite_singleton _) (fun T q => by rw [q]; exact ⟨Set.finite_range z, top⟩) ist_101 ite_101 fun O hO => by
      have h := fou_104 O hO
      rw [show {u | (∀ i, z i ∈ O) ∧ polynomial_family_valuation_bound_1 (N - (n + 1)) O G₀ → O.valuation u = 1} =
        {u | (∀ i, z i ∈ O) → O.valuation u = 1} from Set.ext fun u => ⟨fun k l => k ⟨l,
          (partial_derivative_relations.1 N _ e K ℂ _ _ G₀).2 O _ (sub O O.zero_mem l) rc⟩, fun k l => k l.1⟩] at h
      simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using h
  have c1 := trace_mul_nilpotent_eq_zero _ K p M z τ f top ist_101 pair_eq_code_of_equality fun O q => by
    simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O q
  have c2 := bi N n d p _ K R₁ _ φ z τ (eval_eq_zero_of_aeval_eq_zero_of_indep _ G₀) _ top (fun j => (hG₀ j).map _) ((ex _ _).2 R₁ j₁ ge l₁).1 (l₁.2.2.trans t₀) ite_102
  rw [continuous_derivative_condition_5.map_polynomial_family_comp, ← Function.comp_assoc, ← Function.comp_assoc, ← RingHom.coe_comp, hφ] at c2
  obtain ⟨k, ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := ((c1.and c2).and (eventually_ge_atTop p)).exists
  exact ⟨k, fun E _ _ _ _ _ _ => ⟨p, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, _, ((o.transfer _ K ℂ _ E k p z).2 _).2 ⟨τ, rfl, shifted_commutator_sandwich_eq_zero E⟩, mul_106⟩⟩


theorem exists_iterate_stable_prime_subset : SharpConductorHypotheses → polynomial_family_degree_of_variable_powers → primality_iff_polynomial_family_condition → primitive_recursive_relation_height_bound → dedekind_prime_bound → arithmetic_divisor_condition → has_primitive_code weighted_norm_bound → dedekind_ideal_bound_2 := by
  rintro o ⟨cm, pm, hm⟩ ir ⟨E, pE, ch, normalized_coordinate_ratio, hh⟩ ⟨valuation_det_le_of_span, pb, hb⟩ ⟨r1, ce, valuation_bound_polynomial_eval, r2⟩ definable_of_prime_presentations
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((o.primitive_recursive _ _).2 a b).1
  obtain ⟨cf, pf, hf⟩ := definable_of_prime_presentations (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  obtain ⟨g, function_subring_on, scaled_observable_preserves_invariant_tensors, eta_100⟩ := o.computability_condition_14 (fun u => (2 * u) ^ ch u)
    ((o.primitive_recursive _ _).2 ((o.primitive_recursive _ _).2 (Computable.const 2) Computable.id).2.1 normalized_coordinate_ratio).2.2.1
  obtain ⟨e₀, p0, e0⟩ : ∃ e₀ : ℕ → ℕ, Computable e₀ ∧ ∀ σ, e₀ σ = ce (σ + σ + 1) :=
    ⟨_, valuation_bound_polynomial_eval.comp (ad (ad .id .id) (.const 1)), fun _ => rfl⟩
  obtain ⟨s₁, p1, e1⟩ : ∃ s₁ : ℕ → ℕ, Computable s₁ ∧ ∀ σ, s₁ σ = σ + σ + cm σ + e₀ σ + e₀ σ :=
    ⟨_, ad (ad (ad (ad .id .id) pm) p0) p0, fun _ => rfl⟩
  obtain ⟨s₂, p2, e2⟩ : ∃ s₂ : ℕ → ℕ, Computable s₂ ∧ ∀ σ, s₂ σ = s₁ σ + cf (s₁ σ) + cf (s₁ σ) :=
    ⟨_, ad (ad p1 (pf.comp p1)) (pf.comp p1), fun _ => rfl⟩
  refine ⟨fun σ => valuation_det_le_of_span (s₂ σ) * (g (s₂ σ) + 1), ((o.primitive_recursive _ _).2 (pb.comp p2) (ad (function_subring_on.comp p2) (.const 1))).2.1, ?_⟩
  intro σ N n d s M K _ _ G hσ M0 local_congruence_of_intertwining gt go
  have nN := ((o.exists_bihomogeneous_coordinates N n K _).2 ((o.exists_bihomogeneous_coordinates N n K _).1 d 0 0 local_congruence_of_intertwining).1).2.2 inferInstance
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨e, le, y, rc, self_adjoint_lie_projection_option⟩ := r2 (σ + σ + 1) N _ d (s + 1) M K G (by omega) M0 gt.1.1 go
  have valuation_exponent_laws := (r1 N _ e K ℂ _ φ G).1 _ rc
  rw [exists_uniform_residue_bound, Set.image_insert_eq, map_zero, ← Set.range_comp] at valuation_exponent_laws
  have fa := ((o.gen N K _ G).2.2.2 ℂ φ).2.2.2 n d 0 0 gt.1
  have exists_projective_image_data := ((o.sat N K _).2.2.2.2.2.2 ℂ φ).2.2.2.2 n d 0 0 local_congruence_of_intertwining
  rw [is_locally_admissible.map_lattice_span o] at exists_projective_image_data
  have pr : (exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G))).IsPrime := by
    obtain ⟨P, a, b, -⟩ := local_congruence_of_intertwining.integral ℂ φ
    rwa [← is_locally_admissible.map_lattice_span o, ← show P = exists_nsmul_mem_lattice_span _ from Ideal.ext b]
  have ga : polynomial_family_degree_condition n d (cm σ) e (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) := by
    obtain ⟨pair_eq_code_of_equality, R, _, _, x, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := gt
    obtain ⟨⟨R', _, _, j, euler_derivation_extension⟩, up⟩ := (o.finite_field_condition_10 N d K R _ G x pair_eq_code_of_equality.1 g1).2.2.2 ℂ φ
    obtain ⟨a, -, b⟩ := up R' j lift_compatibility_of_intertwining euler_derivation_extension
    obtain ⟨z, hz⟩ := is_locally_admissible.transcendence_under_algebraic_extension (euler_derivation_extension.2.2.trans g2)
    have := charZero_of_injective_algebraMap (algebraMap ℂ R').injective
    obtain ⟨D, hD⟩ := (o.smooth_hypersurface_condition_1 ℂ R').2.1 n z hz.1
    refine (hm σ).2 N n d ℂ R' _ _ _ z D fa a ⟨(o.finite_field_condition_10 N d ℂ R' _ _ _ fa.1 a).2.1, hz, hD⟩ (by omega) exists_projective_image_data (b.2 level_subgroup_of_matrix_and_polynomial) e fun l => ?_
    obtain ⟨q, -, u⟩ := valuation_exponent_laws.2 l
    exact Ideal.mem_span_range_iff_exists_fun.2 ⟨q, u.symm⟩
  have a0 := e0 σ
  have a1 := e1 σ
  have a2 := e2 σ
  obtain ⟨k, transcendence_basis_specialization_step, h⟩ := hf (s₁ σ) ⟨s, N, n, d, cm σ, 0, e, ce (σ + σ + 1), eval_eq_zero_of_aeval_eq_zero_of_indep φ G, φ ∘ y, 1⟩ ⟨show s + N + n + d + cm σ + 0 + e + ce (σ + σ + 1) ≤ s₁ σ by omega,
    fun j => (fa.1 j).totalDegree_le.trans (show d ≤ s₁ σ by omega)⟩
  obtain ⟨p, lp, τ, c1, c2⟩ := h ⟨(hm σ).1, nN⟩ fa.1 (fun e _ => (o.is_smooth_iff N d ℂ _ _ fa.1 _).1 fa.2.1 e)
    ((ir N d ℂ _ _ fa.1 _ fa.2.1).1 pr k) ga valuation_exponent_laws
  obtain ⟨τ, rfl, curve_point_vanishing_of_fiber_hypotheses⟩ := ((o.transfer _ K ℂ φ _ k p y).2 τ).1 c1
  have l1 : (1 : ℝ) ≤ 1 + Real.log M + Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    linarith [Real.log_natCast_nonneg M, Real.log_intCast_nonneg (discr K)]
  have hτ := fun a => (hh (s₁ σ + k + k) k p M _ K y τ (by omega) lp M0 curve_point_vanishing_of_fiber_hypotheses self_adjoint_lie_projection_option a).trans (mul_le_mul_of_nonneg_right
    (show ((2 * Module.finrank ℚ K : ℝ)) ^ ch (s₁ σ + k + k) ≤ ((2 * (s₁ σ + k + k)) ^ ch (s₁ σ + k + k) : ℕ) by
      exact_mod_cast Nat.pow_le_pow_left (by omega) _) (zero_le_one.trans l1))
  beta_reduce
  generalize 1 + Real.log M + Real.log |(discr K : ℝ)| = B at l1 hτ ⊢
  refine is_locally_admissible.up (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (le_of_eq (by rw [Nat.cast_mul, mul_assoc]))
    (hb (s₂ σ) N n d k _ p K _ φ G y τ ((g (s₂ σ) + 1 : ℕ) * B) (by omega)
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.succ_pos _)) l1) gt c2 fun a => (hτ a).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((eta_100 (s₁ σ + k + k)).trans (scaled_observable_preserves_invariant_tensors (show s₁ σ + k + k ≤ s₂ σ by omega))).trans (Nat.le_succ _))) (zero_le_one.trans l1)))


section
open estimate_le_of_index_le estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSubstitution_20
attribute [local irreducible] bounded_polynomial_map_family is_prime_on_bounded_degree_products polynomial_family_degree_condition bounded_parameter_condition polynomial_family_value_condition point_lies_in_open GeneratedFunctionAlgebra exists_character_of_lie_compatibility exists_uniform_residue_bound complex_coordinate_families_condition estimate_le_of_index_le.ConvexCoordinateChart.IsTerm DefinableFormula IsHypersurfacePresentation SelfAdjointLieProjection DifferentialLieComparison

theorem definable_of_prime_presentations : PolynomialExtensionAxioms → multivariate_polynomial_condition_100 → polynomial_relation_condition_70 → modular_divisibility_predicate_condition weighted_norm_bound := by
  intro o gt bi Γ D k hs hN hn hd ha hb he hT hk hG hy hg E hE
  have K : NormalLevelSubgroup := o.toEffectiveLevelHypotheses.toNormalLevelSubgroup
  have y := analytic_relation_fraction K hN
  have s1 : GeometricallyPrimeLinearPresentation Γ fun z => (D z).s + 1 := prime_linear_presentation_add K hs (algebraic_relation_of_cofinite_specializations 1)
  have n1 : GeometricallyPrimeLinearPresentation Γ fun z => (D z).n + 1 := prime_linear_presentation_add K hn (algebraic_relation_of_cofinite_specializations 1)
  have hc : GeometricallyPrimeLinearPresentation Γ fun z => (D z).N - ((D z).n + 1) := prime_linear_presentation_sub K hN n1
  have symplectic_pairing_from_rows := analytic_relation_fraction K s1
  have aeval_sum_eq_zero_iff := analytic_relation_fraction K hT
  have a1 := ana_103 K (padic_inv_norm_le_of_dvd K (algebraic_relation_of_cofinite_specializations 1) ha) (padic_inv_norm_le_of_dvd K n1 hN)
  have sz := (o.auxiliary_polynomial_condition_5.1 Γ _ aeval_sum_eq_zero_iff).1 (fun z => (D z).y) hy
  have m := eq_of_pairing_eq_on_submodule K Γ fun z => Fin ((D z).s + 1)
  have q := fun Z b int_109 hb => (o.auxiliary_polynomial_condition_5.1 (Γ.reindex_sigma_of_admissible fun z => Fin ((D z).s + 1)) _ (self_adjoint_lie_projection_reindex K m y)).2 Z (fun z => (D z.1).G z.2) b int_109 hG hb
  have a2 := definable_forall_sigma K symplectic_pairing_from_rows (q (fun _ => Set.univ) (fun z => (D z.1).d) (analytic_polynomial_hypothesis_1.rational_box_approximation_univ_1 K _) (mul_le_small_rpow K m hd :)).2.2.1
  have a3 := analytic_mv_polynomial_condition_2.definable_bounded_forall K hk (Φ := fun z e => bounded_polynomial_map_family ((D z).N - ((D z).n + 1)) (D z).d e (D z).G) fun Δ σ c e lie_bracket_eq_zero_of_ne =>
    (o.multivariate_polynomial_condition_23 Δ _ (self_adjoint_lie_projection_reindex K c symplectic_pairing_from_rows) (fun b => (D (σ b)).N) (fun b => (D (σ b)).G) (mul_le_small_rpow K c hN :) (analytic_polynomial_hypothesis_1.coordinate_field_condition_reindex K c (G := fun z => (D z).G) hG :)
      (fun b => (D (σ b)).N - ((D (σ b)).n + 1)) (fun b => (D (σ b)).d) e (mul_le_small_rpow K c hc :) (mul_le_small_rpow K c hd :) lie_bracket_eq_zero_of_ne).1
  have g := gt Γ _ symplectic_pairing_from_rows (fun z => (D z).N) (fun z => (D z).G) hN hG (fun z => (D z).n) (fun z => (D z).d) fun z => (D z).a
  have le_one_sub_inv_mul := (g k hn hd ha hk).1
  have iterate_two_pow_le_ack := (g (fun z => (D z).e) hn hd ha he).2
  have iterate_ack_le_higher_ack := definable_forall_sigma K symplectic_pairing_from_rows (q (fun z => exists_uniform_residue_bound (D z.1).y) (fun z => (D z.1).e)
    (pS K m (S := fun z => {u : Unit → ℂ | u () ∈ exists_uniform_residue_bound (D z).y}) sz :) (mul_le_small_rpow K m he :)).2.1
  have sg := (o.polynomial_family_condition_6.2 Γ _ symplectic_pairing_from_rows (fun z => (D z).N) (fun z => (D z).G) hN hG).2 _ hc
  have residue_parameter_endomorphism := self_adjoint_lie_projection_sum K symplectic_pairing_from_rows (pri_110 K (projection_option_family K symplectic_pairing_from_rows hc) (projection_option_family K y hc))
  have a7 := definable_formula_forall_of_reindex K y (Φ := fun z l => point_lies_in_open (exists_uniform_residue_bound (D z).y) (D z).e (exists_character_of_lie_compatibility ((D z).N - ((D z).n + 1)) (D z).G) (X l ^ (D z).e)) fun Δ σ c l hl => by
    have p := o.polynomial_family_condition_6.1 Δ _ (self_adjoint_lie_projection_reindex K c y)
    have x := p.1 l hl
    exact o.auxiliary_polynomial_condition_5.2.1 Δ _ (self_adjoint_lie_projection_reindex K c residue_parameter_endomorphism) (fun b => (D (σ b)).N) (fun b => exists_character_of_lie_compatibility ((D (σ b)).N - ((D (σ b)).n + 1)) (D (σ b)).G) (mul_le_small_rpow K c hN :)
      (analytic_polynomial_hypothesis_1.coordinate_field_condition_reindex K c (G := fun z => exists_character_of_lie_compatibility ((D z).N - ((D z).n + 1)) (D z).G) sg :) (fun b => exists_uniform_residue_bound (D (σ b)).y) (fun b => (D (σ b)).e)
      (fun b => X (l b) ^ (D (σ b)).e) (pS K c (S := fun z => {u : Unit → ℂ | u () ∈ exists_uniform_residue_bound (D z).y}) sz :) (mul_le_small_rpow K c he :)
      ((p.2.2.1 _ _ x x).2.2.2.1 (fun b => (D (σ b)).e) (mul_le_small_rpow K c he :))
  have iterate_ack_six_le_ack_eight := definable_bounded_exists K hk (Φ := fun z p => ∃ τ : Fin p → ℂ, bounded_parameter_condition (E z) (k z) (D z).y τ ∧ polynomial_family_value_condition (D z).n (k z) (D z).G (D z).y τ)
    fun Δ σ c p hp => definable_exists_coordinates K (analytic_relation_fraction K hp) (Φ := fun b τ => bounded_parameter_condition (E (σ b)) (k (σ b)) (D (σ b)).y τ ∧
      polynomial_family_value_condition (D (σ b)).n (k (σ b)) (D (σ b)).G (D (σ b)).y τ) fun Θ ρ c' τ hτ => by
      have u := exists_computable_bound K c c'
      have v := coordinate_condition_comp K u (x := fun z => (D z).y) hy
      have p' := mul_le_small_rpow K c' hp
      exact ana_103 K (o.nat_identity Θ _ (self_adjoint_lie_projection_reindex K u aeval_sum_eq_zero_iff) (fun b => E (σ (ρ b))) (fun b => k (σ (ρ b))) (fun b => p (ρ b)) (fun b => (D (σ (ρ b))).y) τ (mul_le_small_rpow K u hE :)
        (mul_le_small_rpow K u hk :) p' v hτ) (bi Θ (fun b => D (σ (ρ b))) (fun b => k (σ (ρ b))) (mul_le_small_rpow K u hs :) (mul_le_small_rpow K u hN :) (mul_le_small_rpow K u hn :) (mul_le_small_rpow K u hd :)
        (mul_le_small_rpow K u ha :) (mul_le_small_rpow K u hb :) (mul_le_small_rpow K u he :) (mul_le_small_rpow K u hT :) (mul_le_small_rpow K u hk :) (analytic_polynomial_hypothesis_1.coordinate_field_condition_reindex K u (G := fun z => (D z).G) hG :) v
        (coordinate_condition_comp K u (x := fun z (w : Fin (D z).N × Fin (D z).N) => (D z).g w.1 w.2) hg :) (fun b => p (ρ b)) τ p' hτ)
  exact symplectic_similitude_restriction (res_100 K a1 (res_100 K a2 (res_100 K a3 (res_100 K le_one_sub_inv_mul (res_100 K iterate_two_pow_le_ack (res_100 K (ana_103 K iterate_ack_le_higher_ack a7) iterate_ack_six_le_ack_eight)))))) fun _ => Iff.rfl

end

theorem polynomial_system_of_valuation_bounds (o : SharpConductorHypotheses) (f : PolynomialExtensionAxioms) (q : WeightedGaugeConstruction) (matrix_transform_bound_mono_1 : E.polynomial_degree_condition) (fb : valuation_unit_test_condition) (aeval_mem_span_of_quotient_span : special_linear_absolute_valuation_condition) (trace_mul_nilpotent_eq_zero : eventually_bounded_parameters_uniformly)
    (ch : primitive_recursive_relation_height_bound) : point_set_with_small_value_inclusion.residue_model_polynomial_vector_condition :=
  have ga := q.gauge o
  have sz := q.ideal_of_log_and_height_one o (exists_iterate_stable_prime_subset o (q.dedekind_of_filtration_and_valuation o ga (q.genus_bound_4 o)) (q.prime_of_polynomial_data o) ch (q.finite_number_field_data o) (q.valuation_of_polynomial_data_1 o)
    (matrix_transform_bound_mono_1 _ (definable_of_prime_presentations f (q.polynomial_criterion f) (q.finite_index_criterion_5 f)) (all o fb (q.dedekind_of_filtration o ga) (q.prime_of_polynomial_data o) aeval_mem_span_of_quotient_span trace_mul_nilpotent_eq_zero (q.finite_field_criterion_5 o) (q.valuation_of_polynomial_data_1 o))))
    (q.height_one_criterion_2 o)
  q.effective o sz (q.finite_ideal_family o sz) (q.ideal_index_condition o) (q.intermediate_field_condition_82 o) (q.intermediate_valuation_criterion_3 o)

end ProjectiveVarieties_1.K.GeneralPosition_1
