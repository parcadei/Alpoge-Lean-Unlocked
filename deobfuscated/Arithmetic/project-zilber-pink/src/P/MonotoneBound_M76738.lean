import P.IntermediateFieldOfPolynomialHypothese_M66530
import P.RelationWitnessCompatible_M79764
import P.ExistsValuationComparisonFamily_M76325
import P.LargeDegreePowerBounds_M60430
import P.ExistsChartForParameterFiber_M99017
import P.FieldTowerPolynomialCriterion_M77839
import P.ExistsIntegralCommutatorExpansion_M92669

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.PolynomialGrowth
open finite_scale_index Matrix MvPolynomial PolynomialMethods.B NumberFieldPolynomials_5
open SiegelGeometry (WittCoordinateLift trace_span_of_paired_scalars congruent_at_prime HomogeneousEliminationData number_field_evaluation_estimate FiniteRelationWitnesses)
open PolynomialMatrix_4 (E)
open is_adjoint_weight_basis.PolynomialRelations_8 (filtered_section_one_iff)
attribute [local irreducible] PolynomialMethods.A PolynomialMatrix_4.E
theorem monotone_bound (j : ℕ) : Monotone (A j) := by unfold A; exact (ack_mono_right 6).iterate j
theorem iterate_le_growth_bound {R a j k x : ℕ} (definable_vector_combination : ContainsSpecialLinear_1 R) (h : a ≤ E j x) (u : x ≤ A k R) (l : j ≤ 999 := by decide) : a ≤ A (3 + k) R :=
  (lie_preservation_equations (exi_138 definable_vector_combination) (h.trans (PolynomialMatrix_4.bound_mono_right j u)) l).trans_eq iterate_bound_add
theorem signed_level_set_realization_1 {D : IsHypersurfacePresentation} {Λ s} (l : Λ ≤ D.norm_kronecker_eq_mul 3) (h : sta_100 D.L D.y₀ Λ s) : polynomial_differentiation_condition_1.Sig_100 D Λ s := by
  obtain ⟨-, T, t1, t2⟩ := h
  choose f f1 f2 using fun q : D.norm_kronecker_eq_mul 3 ⧸ Λ.subgroupOf (D.norm_kronecker_eq_mul 3) => t2 _ (is_adjoint_weight_basis.PolynomialRelations_8.algebraic_adjoin_of_dimension_gap q.out.2)
  have i : Function.Injective fun q => (⟨f q, f1 q⟩ : T) := fun q q' e => by
    have := mul_mem (inv_mem (f2 q)) (f2 q')
    rw [show f q = f q' from congrArg Subtype.val e, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    exact q.out_eq.symm.trans ((QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 this)).trans q'.out_eq)
  have := Finite.of_injective _ i
  exact ⟨l, Nat.card_pos, (Nat.card_le_card_of_injective _ i).trans (by simpa using t1)⟩
theorem exists_homogeneous_veronese_lift {κ : Type} {n : ℕ} (n0 : 0 < n) {a a' : κ → ℂ} {t : ℂ} (t0 : t ≠ 0) (h : a ≠ 0)
    (e : ∀ I : Fin n → κ, ∏ l, a' (I l) = t * ∏ l, a (I l)) : HomogeneousEliminationData a a' := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 n0
  obtain ⟨o, (u : a o ≠ 0)⟩ := Function.ne_iff.1 h
  have k := fun i => e (Fin.cons i fun _ => o)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_fin] at k
  have v : a' o ^ n ≠ 0 := right_ne_zero_of_mul ((k o).trans_ne (mul_ne_zero t0 (mul_ne_zero u (pow_ne_zero _ u))))
  exact ⟨t * a o ^ n / a' o ^ n, div_ne_zero (mul_ne_zero t0 (pow_ne_zero _ u)) v, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff v, k]; ring⟩
theorem block_projection_scale {g p : ℕ} {D : IsHypersurfacePresentation} {τ : _ → WittCoordinateLift g} {𝒥} (h : polynomial_differentiation_condition_1.EvenAutomorphicFunctionConditions D 1 τ p 1 𝒥) (b : ℕ) : polynomial_differentiation_condition_1.EvenAutomorphicFunctionConditions D 1 τ (p * b) b (𝒥 ^ b) :=
  ⟨⟨(RationalBoxApproximation.integral_of_derivation_valuation_bounds D).pow_mem h.integral_of_derivation_valuation_bounds.1 b, h.integral_of_derivation_valuation_bounds.2⟩, let ⟨C, c, e⟩ := h.isi_100; ⟨C ^ b, pow_pos c b, fun y u => by
    rw [← mul_pow, ← pow_one (Matrix.det _), ← e y u, Pi.pow_apply, norm_pow]; ring⟩, fun γ a δ c d e y u => by
      have := congrArg (· ^ b) (h.eqv γ a δ c d e y u)
      simpa only [mul_pow, pow_one, ← pow_mul, Pi.pow_apply] using this⟩

theorem field_matrix_of_symplectic_data (on : Sym_100.local_automorphism_compatibility_criterion) : intermediate_field_matrix_property_1 := by
  rintro uniform_bounds_of_certificates bal maps_ball_of_dense_sphere eval_eq_zero_of_mapped_theta_vanishing eval_extension_eq_map mul polynomial_growth_of_matrix_bounds growth_field_condition_of_matrix_groups height_axioms_of_dependence_1 growth_matrix_of_analytic_polynomial sep val F pol_113 D R₀ s cont_diff_at_smul_fderiv_apply ⟨g₀, a1, m₀, a2, c₀, h1, h2, -⟩ B l M exists_uniform_length_of_degree_growth
  replace s := height_growth_bounds_mono_1 s l
  have b₀ := s.1
  have ht : ∀ {q : ℚ}, is_dependent_over_set R₀ q → HeightAxioms (A 1 B) q := fun h =>
    ⟨polynomial_sum_range_bound ((Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (exists_bounded_annihilator_rat h).2)).trans l), polynomial_sum_range_bound ((exists_bounded_annihilator_rat h).1.trans l)⟩
  have n0 : SquareCornerBounds D (A 1 B) := ⟨exi_138 b₀, (height_growth_bounds_mono_1 s (polynomial_sum_range_bound le_rfl)).2.1, _, analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients, fun i => by
    have := (K.box_parametrization_principle.arithmetic_valuation_condition_holds B _ (K.ValuedSubfields_1.dependent_map Complex.ofRealHom (s.2.2 (i, ())))).1
    exact ((Complex.norm_real _).ge.trans this).trans (by exact_mod_cast NumberFieldPolynomials_5.ad b₀ (j := 0) (polynomial_sum_range_bound le_rfl) (algebraic_relation_of_cofinite_specializations b₀ (a := 1) (by decide)))⟩
  obtain ⟨g, m, c, q, q0, bracket_quadratic_form_le, cs, block_diagonal_adjoint⟩ := bal D g₀ m₀ c₀ _ n0 ⟨polynomial_sum_range_bound (a1.trans l), polynomial_sum_range_bound (a2.trans l), fun _ _ _ => ht (h1 _ _ _),
    fun _ _ _ => ht (h2 _ _ _)⟩
  obtain ⟨y, u, tr, -⟩ := uniform_bounds_of_certificates D _ n0
  choose! τ affine_lie_morphism_of_torsion_fixed using on g _ m _ _ c D.mem
  have r1 : E 8 (A 1 B) ≤ A 4 B := iterate_le_growth_bound b₀ le_rfl le_rfl
  have eta_100 : PolynomialMatrix_4.norm_kronecker_eq_mul g ≤ A 7 B := trace_mul_nilpotent_eq_zero b₀ ((ack_le_ack (Nat.le_succ 5) (NumberFieldPolynomials_5.ad b₀ (cs.1.trans r1) (algebraic_relation_of_cofinite_specializations b₀ (by decide)))).trans_eq iterate_bound_succ.symm)
  have symmetric_shear_conjugation := (polynomial_growth_of_matrix_bounds g _ (Nat.factorial_pos _) dvd_rfl).1
  have exists_finite_level_representatives : (0 : ℝ) < 1 / SiegelGeometry.N.dist_le_of_rare_residue_error g := one_div_pos.2 (by exact_mod_cast SiegelGeometry.N.residue_error_bound_pos g)
  have pow_100 : ∀ k, exists_uniform_period_matrix_reduction g (A k (A 10 B)) := fun k => ⟨_, exists_finite_level_representatives, by rw [one_div, inv_inv]; exact_mod_cast polynomial_sum_range_bound (iterate_le_growth_bound b₀ symmetric_shear_conjugation.red.2.2 eta_100),
    fun σ h => (symmetric_shear_conjugation.red.1 σ h).imp fun _ => symmetric_shear_conjugation.red.2.1 _⟩
  have n1 := n0.mono (up le_rfl : _ ≤ A 10 B)
  have c1 := family_radius_monotone cs (up r1 : _ ≤ A 10 B)
  replace bracket_quadratic_form_le : q ≤ A 10 B := up (bracket_quadratic_form_le.trans r1)
  replace eta_100 : PolynomialMatrix_4.norm_kronecker_eq_mul g ≤ A 10 B := up eta_100
  have mem_theta_addition_law_iff : M ≤ A 10 B := polynomial_sum_range_bound exists_uniform_length_of_degree_growth.2.2
  have ex : ∀ {a B'}, B ≤ B' → a ≤ A 99 (A 10 B') → a ≤ mem_succ_of_bounded_iteration F B' := fun _ h => differential_elimination_bound pol_113 (i := 0) (h.trans_eq iterate_bound_add)
  have local_congruence_of_intertwining : ∀ {B'}, B ≤ B' → A 10 B ≤ A 10 B' := fun h => monotone_bound 10 h
  replace ex := And.intro (fun a => ex (a := a) le_rfl) fun B' (h : B ≤ B') => And.intro (local_congruence_of_intertwining h) fun a => ex (a := a) h
  clear local_congruence_of_intertwining r1 cs n0
  generalize A 10 B = R at *
  have definable_vector_combination : ContainsSpecialLinear_1 R := n1.1
  obtain ⟨B', evr_100, commuting_span_involution_bound⟩ := maps_ball_of_dense_sphere D g m c R n1 c1 q τ q0 block_diagonal_adjoint affine_lie_morphism_of_torsion_fixed
  obtain ⟨N, is_compatible_lie_extension, exists_symplectic_action_with_shift, sp⟩ := sep D g m c _ (n1.mono (polynomial_sum_range_bound le_rfl)) (family_radius_monotone c1 (polynomial_sum_range_bound le_rfl)) (pow_100 0) τ affine_lie_morphism_of_torsion_fixed
  replace exists_symplectic_action_with_shift := iterate_le_growth_bound definable_vector_combination exists_symplectic_action_with_shift le_rfl
  replace evr_100 := lie_preservation_equations definable_vector_combination evr_100
  obtain ⟨M', hM⟩ : ∃ M', M' = N * M * PolynomialMatrix_4.norm_kronecker_eq_mul g := ⟨_, rfl⟩
  have M0 : 0 < M' := (Nat.mul_pos (Nat.mul_pos is_compatible_lie_extension exists_uniform_length_of_degree_growth.1) (Nat.factorial_pos _)).trans_eq hM.symm
  have FreeGradedGenerators : M' ≤ A 5 R := hM.trans_le (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  have exists_monic_division_degree_bound : ((N * M : ℕ) : ℤ) ∣ (2 * M' : ℕ) := Int.natCast_dvd_natCast.2 (by rw [hM]; exact (dvd_mul_right _ _).mul_left 2)
  have matrix_submodule_bound_combined : 3 ∣ M' := by rw [hM]; exact (exists_uniform_length_of_degree_growth.2.1.mul_left N).mul_right _
  obtain ⟨g_of_lefschetz_and_symmetric_operators, hT⟩ := polynomial_growth_of_matrix_bounds g M' M0 (by rw [hM]; exact dvd_mul_left _ _)
  clear hM
  obtain ⟨e, e1, extension_field⟩ := growth_field_condition_of_matrix_groups g M' _ g_of_lefschetz_and_symmetric_operators hT
  replace e1 : e ≤ A 38 R := e1.trans ((monotone_bound 30 (iterate_le_growth_bound definable_vector_combination le_rfl FreeGradedGenerators)).trans_eq iterate_bound_add)
  obtain ⟨combine_algebra_blocks, cg⟩ := mul g M' _ g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion
  obtain ⟨𝒥, exists_rational_intertwiner_of_weight_vanishing⟩ := eval_extension_eq_map D g _ τ B' q y u commuting_span_involution_bound tr
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (matrix_transformation_group D.n), ∀ γ, γ ∈ Λ ↔ ∃ δ ∈ trace_span_of_paired_scalars g M', ComplexPeriodPresentation τ γ δ :=
    ⟨(polynomial_differentiation_condition_1.R.IntegralFieldRealization commuting_span_involution_bound 1 ⊓ (trace_span_of_paired_scalars g M').comap (MonoidHom.snd _ _)).map (MonoidHom.fst _ _), fun γ =>
      ⟨by rintro ⟨a, ⟨m, m'⟩, rfl⟩; exact ⟨a.2, m', m.1, fun x hx => m.2.2.2 x (eventual_integrality_after_extension hx)⟩, fun ⟨δ, m', m⟩ =>
        ⟨(γ, δ), ⟨⟨m.1, fun _ _ => one_dvd _, (mul_one _).trans (one_mul _).symm, fun x hx => m.2 x hx.1⟩, m'⟩, rfl⟩⟩⟩
  have directional_data_of_sequence := c1.1
  have nR := n1.2.1.1
  have ist_101 := polynomial_differentiation_condition_1.U.signed_level_realization_mul (signed_level_set_realization_1 (fun γ h => ((hΛ γ).1 h).elim fun _ k => k.2.1) (exists_common_coordinate_indexing (eval_eq_zero_of_mapped_theta_vanishing D g _ τ B' q (2 * M' ^ 2) (A 7 R) Λ
    (n1.mono (polynomial_sum_range_bound le_rfl)) commuting_span_involution_bound (pow_100 7) (polynomial_sum_range_bound directional_data_of_sequence) (up evr_100) (polynomial_sum_range_bound bracket_quadratic_form_le) (by positivity) (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
    (fun γ h => ((hΛ γ).1 h).elim fun _ k => polynomial_differentiation_condition_1.R.algebraic_adjoin_of_dimension_gap k.2.1) fun γ δ k t => (hΛ γ).2 ⟨δ, cg δ k, t⟩) (iterate_le_growth_bound definable_vector_combination le_rfl le_rfl)))
    (is_adjoint_weight_basis.PolynomialRelations_8.field_tower_polynomial_criterion exists_uniform_length_of_degree_growth.1 exists_uniform_length_of_degree_growth.2.1)
  have cd : Fintype.card (FiniteRelationWitnesses g M') ≤ A 6 R := by
    rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination
  have exi_122 : 0 < 8 * M' ^ 2 * (Fintype.card (FiniteRelationWitnesses g M')).factorial := by positivity
  have blm_100 : 8 * M' ^ 2 * (Fintype.card (FiniteRelationWitnesses g M')).factorial ≤ A 9 R := by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination
  have ev : Even (8 * M' ^ 2 * (Fintype.card (FiniteRelationWitnesses g M')).factorial) := ((show Even 8 by decide).mul_right _).mul_right _
  generalize 8 * M' ^ 2 * (Fintype.card (FiniteRelationWitnesses g M')).factorial = β at combine_algebra_blocks exi_122 blm_100 ev
  have sg := fun y u => (affine_lie_morphism_of_torsion_fixed y u).1.1
  obtain ⟨_, -, eventually_eq_of_equal_invariants⟩ := exists_norm_sq_det_identity exists_rational_intertwiner_of_weight_vanishing sg
  replace eventually_eq_of_equal_invariants := fun y u => pow_ne_zero β (eventually_eq_of_equal_invariants y u).1
  obtain ⟨st, -, -, nz, -⟩ := SiegelGeometry.binary_map_spec g M' _ g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion
  obtain ⟨r, r1, ⟨ε⟩⟩ : ∃ r ≤ A 12 R, Nonempty (Fin r ≃ (Fin (2 * β) → FiniteRelationWitnesses g M')) := ⟨_, by
    rw [Fintype.card_fun, Fintype.card_fin]; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, ⟨(Fintype.equivFin _).symm⟩⟩
  have cn : ∀ y i, 𝒥 y ^ β * ∏ l, number_field_evaluation_estimate M' (τ y) (ε (ε.symm fun _ => i) l) = polynomial_differentiation_condition_1.valuation_bound_weighted_family D τ M' β (𝒥 ^ β) y i := fun y i => by
    rw [ε.apply_symm_apply, Finset.prod_const, Finset.card_fin]; rfl
  have : A (3 + 7) R ≤ A 10 R := le_rfl
  refine ⟨Λ ⊓ D.norm_kronecker_eq_mul M, inf_le_right, 2 * q * β, r, fun y i => 𝒥 y ^ β * ∏ l, number_field_evaluation_estimate M' (τ y) (ε i l), ⟨⟨ist_101.1, ist_101.2.1, ex.1 _ (ist_101.2.2.trans
    (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination))⟩, ex.1 _ (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination), fun B₁ l₁ y cm => ?_⟩, ⟨fun i => filtered_section_one_iff.2 ⟨?_, fun γ v y u => ?_⟩, by positivity, fun j f h => ?_⟩,
    fun x hx x' hx' ⟨t, t0, p⟩ => ?_⟩
  · obtain ⟨l₂, ex⟩ := ex.2 B₁ l₁
    replace cm : AdjointGeneratingTriple.FilteredCoefficientConditions D (A 10 B₁) y := ⟨cm.1, weight_condition_mono cm.2 (polynomial_sum_range_bound le_rfl)⟩
    generalize A 10 B₁ = R' at l₂ ex cm
    replace definable_vector_combination : ContainsSpecialLinear_1 R' := definable_vector_combination.trans l₂
    obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106, -, t, t0, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := extension_field _ _ (val D g m c _ (n1.mono l₂) (family_radius_monotone c1 l₂) τ affine_lie_morphism_of_torsion_fixed y cm)
    replace e1 := e1.trans (monotone_bound _ l₂)
    replace blm_100 := blm_100.trans (monotone_bound _ l₂)
    have : A 30 R' ≤ A 30 R' := le_rfl
    have w : (A 30 R' + 2) ^ e ≤ A 40 R' := by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination
    obtain ⟨o, (v : _ ≠ (0 : ℂ))⟩ := Function.ne_iff.1 (nz _ (sg y cm.1.1))
    refine ⟨Function.ne_iff.2 ⟨ε.symm fun _ => o, (cn y o).trans_ne (mul_ne_zero (eventually_eq_of_equal_invariants y cm.1.1) (pow_ne_zero _ v))⟩, t ^ (2 * β) / 𝒥 y ^ β,
      div_ne_zero (pow_ne_zero _ t0) (eventually_eq_of_equal_invariants y cm.1.1), fun i => ?_⟩
    have := AckermannBounds_1.dependent_finset_prod_1 (s := .univ) (R := A 43 R') ((Finset.card_fin (2 * β)).trans_le (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)) fun l _ =>
      iterate_bound_add (j := 3) (k := 40) ▸ height_axioms_of_dependence_1 _ k _ (exi_138 definable_vector_combination) shifted_commutator_sandwich_eq_zero.2.1 (mul_106.trans w) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection (ε i l)).1 (W.IntegralLinearIndependence.mono (ad_mul_vec_eq_inclusion_mul_ad_mul_projection _).2 (by exact_mod_cast w))
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin] at this
    rw [← mul_assoc, div_mul_cancel₀ _ (eventually_eq_of_equal_invariants y cm.1.1)]
    exact AckermannBounds_1.is_dependent_over_set_mono_1 this (ex _ (up ((AckermannBounds_1.special_linear_small_rank (exi_138 definable_vector_combination)).trans_eq iterate_bound_add)))
  · have := polynomial_differentiation_condition_1.U.exists_uniform_congruence_of_span commuting_span_involution_bound (block_projection_scale exists_rational_intertwiner_of_weight_vanishing β) g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion (P := ∏ l, X (ε i l)) (by
      simpa using IsHomogeneous.prod .univ _ (fun _ => 1) fun l _ => isHomogeneous_X ℂ (ε i l))
    simp only [map_prod, eval_X] at this
    exact this
  · obtain ⟨δ, w, t⟩ := (hΛ γ).1 v.1
    obtain ⟨s, -, e⟩ := (st δ).1 w _ (sg y u)
    have e2 := evaluation_estimate_of_even_weight exists_rational_intertwiner_of_weight_vanishing sg g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion matrix_submodule_bound_combined ev combine_algebra_blocks w t u e
    simp only [t.2 y u, e, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    linear_combination (∏ l, number_field_evaluation_estimate M' (τ y) (ε i l)) * e2
  · obtain ⟨C, k⟩ := growth_matrix_of_analytic_polynomial g M' _ g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion D _ τ B' q _ β _ cont_diff_at_smul_fderiv_apply commuting_span_involution_bound (block_projection_scale exists_rational_intertwiner_of_weight_vanishing β) (D.norm_kronecker_eq_mul 3) 1 j f ⟨le_rfl, by simp⟩ (filtered_section_one_iff.2 h)
    exact ⟨|C|, fun y u => (k y u).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg
      (norm_nonneg _)).2 fun i => (congrArg _ (cn y i)).ge.trans (norm_le_pi_norm (fun i => 𝒥 y ^ β * ∏ l, number_field_evaluation_estimate M' (τ y) (ε i l)) _)) j)
      (by positivity) (abs_nonneg C))⟩
  obtain ⟨δ, d, e⟩ := g_of_lefschetz_and_symmetric_operators.base.sep _ (sg x hx) _ (sg x' hx') (exists_homogeneous_veronese_lift (n := 2 * β) (by positivity) (div_ne_zero (mul_ne_zero t0 (eventually_eq_of_equal_invariants x hx))
    (eventually_eq_of_equal_invariants x' hx')) (nz _ (sg x hx)) (ε.surjective.forall.2 fun i => by
      rw [div_mul_eq_mul_div, eq_div_iff (eventually_eq_of_equal_invariants x' hx'), mul_comm, mul_assoc]; exact congrFun p i))
  obtain ⟨γ, v, t⟩ : ∃ γ ∈ D.norm_kronecker_eq_mul M, ComplexPeriodPresentation τ γ δ := by
    obtain k | k := g_of_lefschetz_and_symmetric_operators.base.symplectic_phase_eq δ d
    · exact sp M exists_uniform_length_of_degree_growth.1 exists_uniform_length_of_degree_growth.2.1 δ (fun i j => exists_monic_division_degree_bound.trans (k i j)) x hx x' hx' e
    have polynomial_family_relation_of_det_bound := fun x hx => differential_continuity_condition.Top.arithmetic_action_neg SiegelGeometry.nondegenerate_matrix_conditions_hold δ (sg x hx)
    obtain ⟨γ, v, t⟩ := sp M exists_uniform_length_of_degree_growth.1 exists_uniform_length_of_degree_growth.2.1 ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => exists_monic_division_degree_bound.trans (by
      rw [← dvd_neg, ← Matrix.neg_apply, neg_sub', neg_neg]; exact k i j)) x hx x' hx' (e.trans (polynomial_family_relation_of_det_bound x hx).symm)
    exact ⟨γ, v, t.1, fun x hx => (t.2 x hx).trans (polynomial_family_relation_of_det_bound x hx)⟩
  exact ⟨γ, ⟨(hΛ γ).2 ⟨δ, d, t⟩, v⟩, Sym_100.B.mul_vec_injective c ((affine_lie_morphism_of_torsion_fixed x' hx').2.symm.trans ((congrArg _ (e.trans (t.2 x hx).symm)).trans
    (affine_lie_morphism_of_torsion_fixed _ ((is_adjoint_weight_basis.PolynomialRelations_8.algebraic_adjoin_of_dimension_gap t.1).2.le ⟨x, hx, rfl⟩)).2))⟩
end PolynomialMethods.PolynomialGrowth
