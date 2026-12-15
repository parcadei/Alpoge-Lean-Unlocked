import P.PolynomialEliminationCondition_M33731
import P.ExistsFiniteFiberOffExceptionalSet_M59628
import P.LevelLeOfParameterSubset_M04030

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.J
open finite_scale_index ArithmeticMatrix.L PeriodDomainRepresentation SiegelGeometry.F Matrix Metric MvPolynomial
open SiegelGeometry (HomogeneousEliminationData complex_family_growth)
open is_admissible_matrix (bounded_doubled_coordinates laurent_series_compatible)
open is_admissible_matrix.N (closed_subset mem_of_closed_of_elimination polarization_symm)
open PolynomialMatrix_4 (CommonFormallyEtaleHypersurfaceChart)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} {κ κ' S : Type}
def complex_evaluation_subring (d : ℕ) (p : B.P r) : Prop := differentiable_function_integral_estimate.witt_coordinate_lift_condition p.1 ∧ PolynomialMethods.ReductionCompatible B.D d p.2
theorem complex_evaluation_subring.pow_mul_mem_of_span_mul_le {d} {p : B.P r} (h : complex_evaluation_subring d p) : p ∈ B.X r := ⟨h.1.1, h.2.elim fun _ u => u.2.1⟩
def ExtendedAuxiliaryPolynomialBounds (Θ : B.P r → κ → ℂ) (𝔲 : is_admissible_matrix.Sub r) (Q : S → ℕ → B.P r → Prop) (d C : ℕ) : Prop :=
  ∀ (e : ℕ) (β : Type) (f : β → MvPolynomial κ ℂ), 0 < e → e ≤ d → (∀ i, CommonFormallyEtaleHypersurfaceChart Set.univ d (f i)) → ∀ s (k N : ℕ) (F : Finset (B.P r)), 1 ≤ N →
    (∀ p ∈ F, complex_evaluation_subring d p ∧ (∀ i, eval (Θ p) (f i) = 0) ∧ dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 p) p = k ∧ Q s N p) → C * (N : ℝ) ^ (1 / (e : ℝ)) < F.card →
    ∃ x : ℂ → B.P r, PowerSeriesIntegralModel x ∧ x 0 ∈ F ∧ (∀ t ∈ ball (0 : ℂ) 1, ∀ i, eval (Θ (x t)) (f i) = 0) ∧
      ∀ l, lie_subspace_compatible l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ analytic_sequence_of_auxiliary_hypotheses l (x 0)) → complex_family_growth (1 + dyadic_quadratic_valuation_bound (l ⊓ witt_lie_lift 𝔲 (x 0)) (x 0)) fun t => smooth_transition_chain_rule (x t)
theorem exists_finite_level_representatives {N c e : ℕ} {Y : ℝ} (e0 : 0 < e) (AnalyticPolynomials_1 : 1 ≤ Y) (h_loc_9198 : N ≤ Y) :
    (((N + 2) ^ (c + 1) : ℕ) : ℝ) ^ (1 / (((c + 1) * e : ℕ) : ℝ)) ≤ 3 * Y ^ (1 / (e : ℝ)) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_mul (c + 1), one_div, mul_inv,
    mul_inv_cancel_left₀ (by positivity), one_div]
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (show _ ≤ 3 * Y by push_cast; linarith) (by positivity)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by linarith)]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 e0))).trans_eq (Real.rpow_one _)) (Real.rpow_nonneg (by linarith) _)
variable (a : EmbeddingWeightHypotheses) (x₀ : LieHeightHypotheses) (height_bound_of_valuation_bounds : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) {Φ : ℕ → ℕ} {𝒮 : DerivationEmbeddingInvariance} {𝒟 : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲} {d : ℕ}
include a l1
theorem eventually_small_range_sequence (h : ArithmeticAlgebra.intermediate_field_condition_18 Φ 𝒮) (lv : differentiable_function_integral_estimate.Ari_100 6 g M) (φ : IsQuasiperiodicLift 𝒮 ⟨r, 𝔲, 𝒟, B⟩) (exists_common_period_mod_ideal : ArithmeticAlgebra.rep_top_eq_smul ⟨r, 𝔲, 𝒟, B⟩ d) : ExtendedAuxiliaryPolynomialBounds (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((𝒮.C B.D).θ M)) 𝔲
    (fun (_ : Unit) N p => ∃ l, SmallRangeSequence l p ∧ PolynomialExpressionBound l N ∧ analytic_sequence_of_auxiliary_hypotheses l p ⊆ analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 p) p) d (Φ d) := fun e β f e0 exists_valuation_witnesses hf _ k N F n1 hF hc => by
  have auxiliary_polynomial_substitution_1 : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲 := 𝒟.symm
  choose! l evr_100 blm_100 def_100 using fun p m => (hF p m).2.2.2
  obtain ⟨_, m, p', m', x, u1, rfl, u, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := h g M lv _ φ d exists_common_period_mod_ideal e β N F l f e0 exists_valuation_witnesses n1 hf
    (fun p m => ⟨(hF p m).1.1, (hF p m).1.2, evr_100 p m, blm_100 p m, (hF p m).2.1⟩) hc
  change ℂ → B.P r at x
  change B.P r at p'
  change x 0 ∈ analytic_sequence_of_auxiliary_hypotheses (l p') p' at u
  have L := (l1 g r B).2
  obtain ⟨power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, -⟩ := ((L _ _).2 ((L _ _).1 (evr_100 p' m')).1).2.2.1 _ u
  refine ⟨x, u1, m, mem_subfield_of_algebraic_sequence, fun k v w => tendsto_minor_invariant (triple_sub_one_mul_eq_zero k v w) (Nat.add_le_add_left ?_ 1)⟩
  obtain ⟨⟨v1, v2⟩, v3, le_mul_pow_succ_of_div_le⟩ := And.intro (analytic_set_eq_inter a v power_growth_estimate_of_le_pow) (analytic_set_eq_inter a v ((L _ _).1 ((l1 g r B).1 𝔲 auxiliary_polynomial_substitution_1 _ (hF _ m).1.pow_mul_mem_of_span_mul_le).1).1)
  refine valuation_bound_antitone l1 v1 v3 ?_
  rw [v2, le_mul_pow_succ_of_div_le, polynomial_bound_by_sixth_power, ← sta_101 a l1 auxiliary_polynomial_substitution_1 (hF _ m').1.pow_mul_mem_of_span_mul_le (def_100 p' m' u) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  exact Set.inter_subset_inter_right _ (def_100 p' m')
theorem period_domain_doubling (y₀ : FiberAnalyticHypotheses) (two : filtration_integrability_condition_1) (h : ArithmeticAlgebra.polynomial_extension_condition_19 Φ 𝒮) (lv : differentiable_function_integral_estimate.Ari_100 6 g M) (φ : IsQuasiperiodicLift 𝒮 ⟨r, 𝔲, 𝒟, B⟩) (exists_common_period_mod_ideal : ArithmeticAlgebra.rep_top_eq_smul ⟨r, 𝔲, 𝒟, B⟩ d)
    {B₂ : PeriodDomainRepresentation (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : fib_100.analytic_polynomial_principle e) (uniform_bound_self_adjoint_integral_matrix : ArithmeticAlgebra.valuative_approximation B₂ d) : ExtendedAuxiliaryPolynomialBounds (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((𝒮.C B.D).θ M)) 𝔲
      (fun s : {s : B.P r // complex_evaluation_subring d s} => period_block_condition e 𝔲 s.1) d (Φ d) := fun n β f e0 exists_valuation_witnesses hf ⟨s, hs⟩ _ N F exists_symplectic_action_with_shift hF hc => by
  have auxiliary_polynomial_substitution_1 : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲 := 𝒟.symm
  obtain ⟨E₂, e₂, q₂⟩ := y₀.pd B.E B.E
  obtain ⟨exists_ring_maps_with_nilpotent_images, -⟩ := two g r B B B₂ e E₂ e₂ q q₂
  choose! l evr_100 blm_100 def_100 using fun p m => (hF p m).2.2.2
  obtain ⟨_, m, p', m', x, x1, rfl, u, deformed_anticommutator, triple_sub_one_mul_eq_zero⟩ := h g M lv _ φ d exists_common_period_mod_ideal B₂ e s q uniform_bound_self_adjoint_integral_matrix hs.1 hs.2 n β N F l f e0 exists_valuation_witnesses exists_symplectic_action_with_shift hf
    (fun p m => ⟨(hF p m).1.1, (hF p m).1.2, evr_100 p m, blm_100 p m, (hF p m).2.1⟩) hc
  change ℂ → B.P r at x
  change B.P r at p'
  change sec_103 e s (x 0) ∈ analytic_sequence_of_auxiliary_hypotheses (l p') (sec_103 e s p') at u
  refine ⟨x, x1, m, deformed_anticommutator, fun k v w => ?_⟩
  have L := (l1 _ (r + r) B₂).2
  have ad := (((L _ _).1 (evr_100 p' m')).2 _).1 u
  obtain ⟨power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := (L _ _).1 ad
  obtain ⟨v3, le_mul_pow_succ_of_div_le⟩ := analytic_set_eq_inter a v (((l1 g r B).2 _ _).1 ((l1 g r B).1 𝔲 auxiliary_polynomial_substitution_1 _ (hF _ m).1.pow_mul_mem_of_span_mul_le).1).1
  obtain ⟨⟨k₂, shifted_commutator_sandwich_eq_zero, mul_106, -⟩, k₃, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison⟩ := And.intro (exists_ring_maps_with_nilpotent_images s hs.pow_mul_mem_of_span_mul_le k _ v) (exists_ring_maps_with_nilpotent_images s hs.pow_mul_mem_of_span_mul_le _ _ v3)
  obtain ⟨v1, v2⟩ := analytic_set_eq_inter a shifted_commutator_sandwich_eq_zero power_growth_estimate_of_le_pow
  refine tendsto_minor_invariant (triple_sub_one_mul_eq_zero k₂ shifted_commutator_sandwich_eq_zero fun t o => mul_106.ge ⟨_, w t o, rfl⟩) (Nat.add_le_add_left ((valuation_bound_antitone l1 v1 ad_mul_vec_eq_inclusion_mul_ad_mul_projection ?_).trans connected_invariant_open_comparison.le) 1)
  rw [v2, mul_106, scaled_product_le_scaled_sq, le_mul_pow_succ_of_div_le, ← sta_101 a l1 auxiliary_polynomial_substitution_1 (hF _ m').1.pow_mul_mem_of_span_mul_le (def_100 p' m' _ (hF _ m).1.pow_mul_mem_of_span_mul_le ad) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  rintro _ ⟨⟨o, def_101, rfl⟩, ist_100⟩
  exact ⟨o, ⟨def_101, def_100 p' m' o ((((l1 g r B).2 _ _).2 v).2.1 def_101) ((polynomial_bound_by_sixth_power _).1 ist_100)⟩, rfl⟩
include x₀ height_bound_of_valuation_bounds
theorem uniform_weight_cutout_bound (h3 : 3 ∣ M) {c₀ 𝒯} (hg : is_admissible_matrix.Num_100 g M c₀ 𝒯) (D : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) (M0 : 0 < M) {η : B.P r → κ → ℂ} {Θ : B.P r → κ' → ℂ}
    (local_congruence_of_intertwining : ∀ x ∈ B.X r, ∀ z ∈ B.X r, HomogeneousEliminationData (Θ x) (Θ z) ↔ z ∈ mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲, ⊥) x))
    (derivative_transformed_section : ∀ p ∈ B.X r, dim (B.X r) (exists_valuation_comparison_family Θ) (map_aeval_eq_zero_of_ker_le M 𝔲 p) + Module.finrank ℚ 𝔲 = dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 p) p)
    (co : ∀ γ, laurent_series_compatible γ → ∀ δ ∈ B.D.norm_kronecker_eq_mul 3, SubspaceCorrespondence (B.X r) (exists_valuation_comparison_family Θ) fun x z => x ∈ B.X r ∧ z = aeval_preserves_congruence γ δ x)
    (ju : ∀ V (Z : is_admissible_matrix.FilteredRationalSection g r M 𝔲) (x : ℂ → B.P r), Closed_1 (B.X r) (exists_valuation_comparison_family Θ) V → PowerSeriesIntegralModel x → (x 0).1 ∈ Z.Pol_101 →
      (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) → (∀ l, lie_subspace_compatible l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ analytic_sequence_of_auxiliary_hypotheses l (x 0)) →
        complex_family_growth (1 + dyadic_quadratic_valuation_bound (l ⊓ witt_lie_lift 𝔲 (x 0)) (x 0)) fun t => smooth_transition_chain_rule (x t)) → theta_locus_at (B.X r) Θ (map_aeval_eq_zero_of_ker_le M 𝔲) V (x 0))
    (red : ∀ z ∈ B.X r, ∃ γ, laurent_series_compatible γ ∧ ∃ δ ∈ B.D.norm_kronecker_eq_mul 3, complex_evaluation_subring d (aeval_preserves_congruence γ δ z)) {Γ : Finset (SiegelGeometry.GermExpressionBound (g + r))}
    (hΓ : ∀ γ, laurent_series_compatible γ → ∃ γ' ∈ Γ, laurent_series_compatible γ' ∧ γ'⁻¹ * γ ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M) {T : Finset (matrix_transformation_group B.D.n)}
    (t2 : ∀ δ ∈ B.D.norm_kronecker_eq_mul 3, ∃ δ' ∈ T, δ' ∈ B.D.norm_kronecker_eq_mul 3 ∧ δ'⁻¹ * δ ∈ B.D.norm_kronecker_eq_mul M) {C ω : ℕ}
    (nu : Γ.card * T.card * Fintype.card (is_admissible_matrix.analytic_index_space r → SiegelGeometry.FiniteRelationWitnesses g M) * C * 3 ≤ ω) {V} (hV : Closed_1 (B.X r) (exists_valuation_comparison_family Θ) V)
    (theta_valuation_criterion : ∀ γ, laurent_series_compatible γ → ∀ δ ∈ B.D.norm_kronecker_eq_mul 3, ∀ Z : is_admissible_matrix.FilteredRationalSection g r M 𝔲, (∀ i, (Z.β' i).degree = 4 * M) → ∃ (β : Type) (f : β → MvPolynomial κ ℂ),
      (∀ k, CommonFormallyEtaleHypersurfaceChart Set.univ d (f k)) ∧ ∀ z ∈ B.X r, (∀ k, eval (η z) (f k) = 0) ↔ z ∈ aeval_preserves_congruence γ δ '' V ∧ z.1 ∈ Z.Z)
    {Q : S → ℕ → B.P r → Prop} (hC : ExtendedAuxiliaryPolynomialBounds η 𝔲 Q d C) (e : ℕ) {n : ℕ} (n0 : 0 < n) (nd : (e + 1) * n ≤ d) (s) (k N : ℕ) (Y : ℝ)
    (F : Finset (B.P r)) (AnalyticPolynomials_1 : 1 ≤ Y) (h_loc_9198 : N ≤ Y) (h1 : ∀ p ∈ F, p ∈ V ∧ dim (B.X r) (exists_valuation_comparison_family Θ) (map_aeval_eq_zero_of_ker_le M 𝔲 p) = k ∧
      ∀ z ∈ analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲, ⊥) p, ∀ γ, laurent_series_compatible γ → ∀ δ ∈ B.D.norm_kronecker_eq_mul 3, Q s ((N + 2) ^ (e + 1)) (aeval_preserves_congruence γ δ z))
    (h2 : ∀ p ∈ F, ∀ q ∈ F, HomogeneousEliminationData (Θ p) (Θ q) → p = q) (h4 : ω * Y ^ (1 / (n : ℝ)) < F.card) : ∃ p ∈ F, theta_locus_at (B.X r) Θ (map_aeval_eq_zero_of_ker_le M 𝔲) V p := by
  classical
  have combine_algebra_blocks := a.b.adm_100 g r M c₀ 𝒯 hg
  have tr : ∀ γ, laurent_series_compatible γ → ∀ δ ∈ B.D.norm_kronecker_eq_mul 3, ∀ W, Closed_1 (B.X r) (exists_valuation_comparison_family Θ) W → Closed_1 (B.X r) (exists_valuation_comparison_family Θ) (aeval_preserves_congruence γ δ '' W) ∧
      (matrix_domain_condition (B.X r) (exists_valuation_comparison_family Θ) W → matrix_domain_condition (B.X r) (exists_valuation_comparison_family Θ) (aeval_preserves_congruence γ δ '' W)) ∧
        dim (B.X r) (exists_valuation_comparison_family Θ) (aeval_preserves_congruence γ δ '' W) = dim (B.X r) (exists_valuation_comparison_family Θ) W := fun γ i δ d W hW => by
    obtain ⟨a1, -, -, a2, a3⟩ := (a.G.f.finite_count_bound_1 _ _ _ _ (co γ i δ d)).2 W hW
    rw [show prime_degree_bounds_map_cast_int_matrix (fun x z => x ∈ B.X r ∧ z = aeval_preserves_congruence γ δ x) W = aeval_preserves_congruence γ δ '' W from Set.ext fun T' => exists_congr
      fun T => and_congr_right fun h => (and_iff_right (closed_subset hW h)).trans eq_comm] at a1 a2 a3
    exact ⟨a1, a2, congrArg sSup a3⟩
  have mm := fun γ i δ d x h => congruence_preserves_membership (γ := γ) (δ := δ) (x := x) (B := B) height_bound_of_valuation_bounds l1 D.symm i d h
  have s2 := (a.b.matrix_admissibility g r M c₀ 𝒯 hg 𝔲 D).2
  choose Z₀ mixed_anticommutator_eq_scaled_delta y2 using is_admissible_matrix.C.mem_polynomial_atlas_of_nonzero (g := g) (M := M) D.symm
  choose Z h_le_4472 int_109 using fun (γ : Γ.filter laurent_series_compatible) (o : is_admissible_matrix.analytic_index_space r → SiegelGeometry.FiniteRelationWitnesses g M) => is_admissible_matrix.MultivariatePolynomialRelations.filtered_section_laurent_action a.G a.l (is_admissible_matrix.MultivariatePolynomialRelations.exists_block_matrix_of_scale_conditions a.G a.l a.b) M0
    (dvd_trans ⟨2, rfl⟩ hg.field_tower_polynomial_criterion.2.1) combine_algebra_blocks (Z₀ o) (Finset.mem_filter.1 γ.2).2
  obtain ⟨⟨⟨γ₀, δ₀⟩, h_loc_18639⟩, F', u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := is_admissible_matrix.N.exists_fiber_sum_ge_div (β := (Γ.filter laurent_series_compatible × T.filter (· ∈ B.D.norm_kronecker_eq_mul 3)) × (is_admissible_matrix.analytic_index_space r → SiegelGeometry.FiniteRelationWitnesses g M))
    (y := (((N + 2) ^ (e + 1) : ℕ) : ℝ) ^ (1 / (((e + 1) * n : ℕ) : ℝ))) (fun _ => (C : ℝ)) (fun i p => ∃ q ∈ B.X r,
      HomogeneousEliminationData (Θ p) (Θ q) ∧ dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 q) q = dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 p) p ∧ (aeval_preserves_congruence i.1.1.1 i.1.2.1 q).1 ∈ (Z i.1.1 i.2).Pol_101 ∩ (Z i.1.1 i.2).Z ∧
        complex_evaluation_subring d (aeval_preserves_congruence i.1.1.1 i.1.2.1 q) ∧ Q s ((N + 2) ^ (e + 1)) (aeval_preserves_congruence i.1.1.1 i.1.2.1 q)) (fun p hp => by
    obtain ⟨a1, -, a3⟩ := h1 p hp
    have m := closed_subset hV a1
    choose o ho using (combine_algebra_blocks.off _ m.1).2
    obtain ⟨def_100, -, -, _, -, par_102⟩ := s2 _ _ (y2 o _ m.1 ho)
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ : ∃ z ∈ analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲, ⊥) p, z.1 ∈ (Z₀ o).Z := ⟨(_, p.2), ⟨(((a.l.module_condition_1 g r).2.2 _ m.1).2.2.2.2.2 𝔲 D.symm).2.2.2.ge
      ⟨_, (par_102.self_of_nhdsWithin m.1).1, rfl⟩, Set.mem_of_eq_of_mem (congrArg (fun τ => fib_100.thi_100 B.e (B.π τ) p.2)
        (by ext i j; simp [is_admissible_matrix.local_component_lifting, is_admissible_matrix.idempotent_glue_mul])) (local_approximation_bound.mem_analytic_sequence_of_transform (image_mem_iff_of_transform m))⟩, (par_102.self_of_nhdsWithin m.1).2⟩
    obtain ⟨unit_equation_ratio_height_le, -, four_tuple_coordinates⟩ := galois_compatibility_prime_tower a l1 D.symm m map_zeta_ratio_inv_action
    obtain ⟨γ, g1, δ, g2, lift_compatibility_of_intertwining⟩ := red z unit_equation_ratio_height_le
    obtain ⟨⟨γ', level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups⟩, δ', continuous_polynomial_of_lie_reduction, matrix_bound_of_auxiliary_estimates, local_valuation_bound_holds_2⟩ := And.intro (hΓ γ g1) (t2 δ g2)
    obtain ⟨bracket_quadratic_form_le, -, definable_formula_exists_arrays⟩ := mm _ (is_admissible_matrix.germ_computable_of_mem a.l determinant_bounds_of_local_subgroups) _ (generated_le_of_subset x₀.lv _ h3 local_valuation_bound_holds_2) z unit_equation_ratio_height_le
    have eva_104 := int_109 ⟨γ', Finset.mem_filter.2 ⟨level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩⟩ o _ determinant_bounds_of_local_subgroups _ ⟨def_100 map_zeta_ratio_inv_action.1, determinant_product_equations_of_fintype⟩
    refine ⟨((⟨γ', Finset.mem_filter.2 ⟨level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩⟩, ⟨δ', Finset.mem_filter.2 ⟨continuous_polynomial_of_lie_reduction, matrix_bound_of_auxiliary_estimates⟩⟩), o), _, bracket_quadratic_form_le, (local_congruence_of_intertwining p m _ bracket_quadratic_form_le).2 ⟨_, determinant_bounds_of_local_subgroups, _, local_valuation_bound_holds_2, z, map_zeta_ratio_inv_action, rfl⟩, definable_formula_exists_arrays.trans four_tuple_coordinates, ?_⟩
    rw [← paired_matrix_action_mul a (is_admissible_matrix.germ_computable_of_mem a.l determinant_bounds_of_local_subgroups) polynomial_bound_of_joint_filtration _ _ unit_equation_ratio_height_le]
    refine ⟨eva_104, ?_⟩
    rw [mul_inv_cancel_left, mul_inv_cancel_left]
    exact ⟨lift_compatibility_of_intertwining, a3 z map_zeta_ratio_inv_action γ g1 δ g2⟩) (lt_of_le_of_lt (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.cast_mul]
      refine (mul_le_mul_of_nonneg_left (exists_finite_level_representatives n0 AnalyticPolynomials_1 h_loc_9198) (Nat.cast_nonneg _)).trans ?_
      rw [← mul_assoc, show (3 : ℝ) = (3 : ℕ) by norm_num, ← Nat.cast_mul, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Nat.mul_le_mul_right 3 (Nat.mul_le_mul_right C (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Finset.card_filter_le _ _) (Finset.card_filter_le _ _))))).trans nu)) (Real.rpow_nonneg (by linarith) _)) h4)
  choose! q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 definable_exists_finite_coefficient_data normal_level_polynomial_bound definable_determinant_product_equations using mem_subfield_of_algebraic_sequence
  obtain ⟨ist_101, ite_101⟩ := And.intro (Finset.mem_filter.1 γ₀.2).2 (Finset.mem_filter.1 δ₀.2).2
  have complex_coordinate_components := fun p m => h1 p (u1 m)
  obtain ⟨β, f, f1, f2⟩ := theta_valuation_criterion _ ist_101 _ ite_101 (Z γ₀ h_loc_18639) fun i => (h_le_4472 _ _ i).trans (by rw [mixed_anticommutator_eq_scaled_delta, mul_one])
  obtain ⟨x, v1, v2, v3, le_mul_pow_succ_of_div_le⟩ := hC _ β f (Nat.mul_pos e.succ_pos n0) nd f1 s (k + Module.finrank ℚ 𝔲) _
    (F'.image fun p => aeval_preserves_congruence γ₀.1 δ₀.1 (q p)) (Nat.one_le_pow _ _ (by omega)) (Finset.forall_mem_image.2 fun p m => ⟨normal_level_polynomial_bound p m,
      (f2 _ (normal_level_polynomial_bound p m).pow_mul_mem_of_span_mul_le).2 ⟨⟨_, mem_of_closed_of_elimination hV (complex_coordinate_components p m).1 (bracket_quadratic_form_le p m) (definable_formula_exists_arrays p m), rfl⟩, (definable_exists_finite_coefficient_data p m).2⟩,
      by rw [(mm _ ist_101 _ ite_101 _ (bracket_quadratic_form_le p m)).2.2, eva_104 p m, ← derivative_transformed_section p (closed_subset hV (complex_coordinate_components p m).1), (complex_coordinate_components p m).2.1], definable_determinant_product_equations p m⟩) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (u1 hp) p' (u1 hp') (by
        obtain ⟨b, exi_122, evr_100⟩ := definable_formula_exists_arrays p hp
        obtain ⟨b', blm_100, def_100⟩ := polarization_symm (definable_formula_exists_arrays p' hp')
        rw [← exists_monomial_phase_transform a ist_101 δ₀.1 (bracket_quadratic_form_le p' hp'), ← show _ = aeval_preserves_congruence _ _ (q p') from e, exists_monomial_phase_transform a ist_101 _ (bracket_quadratic_form_le p hp), evr_100, smul_smul] at def_100
        exact ⟨_, mul_ne_zero blm_100 exi_122, def_100⟩)])
  obtain ⟨p, m, e0⟩ := Finset.mem_image.1 v2
  have c1 := (tr _ ist_101 _ ite_101 V hV).1
  obtain ⟨W, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient, h_le_6298⟩ := ju _ (Z γ₀ h_loc_18639) x c1 v1 (e0 ▸ (definable_exists_finite_coefficient_data p m).1) (fun t o => (f2 _ (modular_coordinate_mem v1 t o)).1 (v3 t o)) le_mul_pow_succ_of_div_le
  obtain ⟨-, evr_100, blm_100⟩ := tr _ (is_admissible_matrix.admissible_inv a.l ist_101) _ (inv_mem ite_101) W tez_100.1
  have pm := closed_subset hV (complex_coordinate_components p m).1
  refine ⟨p, u1 m, _, evr_100 tez_100, mem_of_closed_of_elimination (evr_100 tez_100).1 ⟨_, twm_100, e0 ▸ exists_monomial_phase_transform a ist_101 _ (bracket_quadratic_form_le p m)⟩ pm (polarization_symm (definable_formula_exists_arrays p m)),
    Set.image_subset_iff.2 fun z o => (analytic_tensor_entry o).elim fun z' h => ?_, invariant_period_coefficient.trans blm_100.ge, Set.forall_mem_image.2 fun z o => ?_⟩
  · rw [Set.mem_preimage, ← h.2, exists_monomial_phase_transform a ist_101 _ (closed_subset hV h.1)]
    exact h.1
  · obtain ⟨def_100, -, par_102⟩ := mm _ (is_admissible_matrix.admissible_inv a.l ist_101) _ (inv_mem ite_101) z (closed_subset tez_100.1 o)
    have auxiliary_height_bound := (mm _ ist_101 _ ite_101 _ (bracket_quadratic_form_le p m)).2.2
    rw [e0] at auxiliary_height_bound
    have := And.intro (And.intro (derivative_transformed_section _ def_100) (derivative_transformed_section z (closed_subset tez_100.1 o))) (And.intro (And.intro (derivative_transformed_section p pm) (derivative_transformed_section _ (closed_subset tez_100.1 twm_100)))
      (And.intro (h_le_6298 z o) (eva_104 p m)))
    omega
end ArithmeticMatrix.J
