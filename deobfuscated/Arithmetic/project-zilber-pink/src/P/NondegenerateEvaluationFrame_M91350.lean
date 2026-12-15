import P.LieFactorIsomorphism_M84930
import P.IsUnitOfSpecializedBlockMatrix_M05837
import P.MixedAnticommutatorEqScaledDelta_M45254

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.PolynomialPresentation.MatrixSubspaceBounds
open finite_scale_index PolynomialMethods.K MvPolynomial finite_scale_index.analytic_on_complex_ball.P finite_scale_index.polynomial_differential_condition_15.K Function PolynomialSpan_4 PolynomialSpan_4.polynomial_map_differential_condition
open PolynomialSpan_4.FiniteSpan (slash_action_transform transform_mul_left_invariant)
open IntegralExtensionTheory (PeriodGrowthBounds)
open RationalBoxApproximation (AdicLiftingConditions)
open analytic_on_complex_ball (local_parameter height_estimate_of_quartic_duplication smooth_continuity_condition_2 analytic_matrix_hypothesis)
open holds_after_finite_extension.NaturalScalarFamilyCondition (admissible_of_mem_level)
variable {D : IsHypersurfacePresentation} {M w N m b : ℕ} {Γ : Subgroup (matrix_transformation_group D.n)} {u : complex_coordinate_condition D.n ℝ → Fin N → Fin m → ℂ} {o : Fin N}

theorem adic_lifting_of_orbit_coordinate (h : IterateGrowthBounds D M w u Γ o) (i) : (u · o i) ∈ D.affine_pullback_mem ∧ AdicLiftingConditions D Γ w (u · o i) :=
  ⟨h.1.1 o i, fun γ g y hy => congrFun ((h.2.2.2.1 γ (h.2.2.1 g)).1 g y hy) i⟩
theorem generating_families_comparison {η η' : complex_coordinate_condition D.n ℝ → Fin m → ℂ} (h : AdjointGeneratingTriple.LieStructureConstants D η ∧ (∀ i, (η · i) ∈ D.affine_pullback_mem ∧ AdicLiftingConditions D Γ w (η · i)) ∧
    ∀ φ, φ ∈ D.affine_pullback_mem ∧ AdicLiftingConditions D Γ w φ → ∃ c : Fin m → ℂ, ∀ y ∈ D.X, φ y = ∑ i, c i * η y i) (l : AdjointGeneratingTriple.LieStructureConstants D η')
    (f : ∀ i, (η' · i) ∈ D.affine_pullback_mem ∧ AdicLiftingConditions D Γ w (η' · i)) : GaloisRigidEquations D Γ w η' := by
  have k (φ) (p : φ ∈ D.affine_pullback_mem ∧ AdicLiftingConditions D Γ w φ) : (fun y : D.X => φ y) ∈ Submodule.span ℂ (Set.range fun i (y : D.X) => η y i) :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).2 ((h.2.2 φ p).imp fun c e => funext fun y => by simp [e y y.2])
  haveI := FiniteDimensional.span_of_finite ℂ (Set.finite_range fun i (y : D.X) => η y i)
  have e := Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => k _ (f i)))
    ((finrank_span_eq_card h.1).trans (finrank_span_eq_card l).symm).le
  refine ⟨l, f, fun φ p q => ((Submodule.mem_span_range_iff_exists_fun ℂ).1 (e.ge (k φ ⟨p, q⟩))).imp fun c e y hy => ?_⟩
  exact (congrFun e ⟨y, hy⟩).symm.trans (by simp [dotProduct])
theorem bilinear_mem_span {A : Type} (Y : Set A) (S : (A → ℂ) → Prop) (d : ℕ)
    (h : ∀ n (f : A → Fin n → ℂ), (∀ i, S (f · i)) → (LinearIndependent ℂ fun i (y : Y) => f y i) → n ≤ d) :
    ∃ m ≤ d, ∃ f : A → Fin m → ℂ, (∀ i, S (f · i)) ∧ (LinearIndependent ℂ fun i (y : Y) => f y i) ∧
      ∀ φ, S φ → ∃ c : Fin m → ℂ, ∀ y ∈ Y, φ y = ∑ i, c i * f y i := by
  classical
  let T : ℕ → Prop := fun n => ∃ f : A → Fin n → ℂ, (∀ i, S (f · i)) ∧ LinearIndependent ℂ fun i (y : Y) => f y i
  obtain ⟨f, a, b⟩ : T (Nat.findGreatest T d) := Nat.findGreatest_spec d.zero_le ⟨fun _ => Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
  refine ⟨_, Nat.findGreatest_le d, f, a, b, fun φ p => ?_⟩
  have m : (fun y : Y => φ y) ∈ Submodule.span ℂ (Set.range fun i (y : Y) => f y i) := by
    by_contra n
    have t : T (Nat.findGreatest T d + 1) := ⟨fun y => Fin.cons (φ y) (f y), fun i => Fin.cases p a i, by
      convert linearIndependent_finCons.2 ⟨b, n⟩ using 1
      funext i
      refine Fin.cases rfl (fun _ => rfl) i⟩
    obtain ⟨f', a', b'⟩ := id t
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (h _ f' a' b') t
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 m
  exact ⟨c, fun y hy => (congrFun e ⟨y, hy⟩).symm.trans (by simp)⟩

theorem monomial_product_adds_weights (cn : smooth_continuity_condition_2) (uniform_bound_self_adjoint_integral_matrix : analytic_matrix_hypothesis) (lv : F.CanonicalHeights_1) : exists_iterate_bounds_and_galois_rigid_equations := fun D M w d Γ le _ reindex_sigma_of_admissible dim sep => by
  have weighted_projectors_mul_inverse : ∀ g : D.norm_kronecker_eq_mul M, real_matrix_condition D.L D.y₀ g.1 := fun g => (((lv D M).1 g.1).1 g.2).1
  obtain ⟨m, dyadic_quadratic_valuation_bound, f, a, li, b⟩ := bilinear_mem_span D.X (fun φ => φ ∈ D.affine_pullback_mem ∧ AdicLiftingConditions D Γ w φ) d fun n f a b => dim n f (fun i =>
    let ⟨⟨p, B, c, q⟩, l⟩ := a i
    ⟨⟨p, B, c, fun y hy => q y hy.1⟩, fun γ hγ _ y hy => l γ hγ y hy.1⟩) b
  let H := Γ.subgroupOf (D.norm_kronecker_eq_mul M)
  let φ : D.norm_kronecker_eq_mul M ⧸ H ≃ Fin (Γ.relIndex (D.norm_kronecker_eq_mul M)) := Nat.equivFinOfCardPos reindex_sigma_of_admissible
  let U : D.norm_kronecker_eq_mul M → complex_coordinate_condition D.n ℝ → Fin m → ℂ := fun g y i => height_estimate_of_quartic_duplication D g⁻¹.1 w (f · i) y
  have u1 : ∀ g g' : D.norm_kronecker_eq_mul M, ∀ y ∈ D.X, U g y = U g' y ↔ (g : D.norm_kronecker_eq_mul M ⧸ H) = g' := fun g g' y hy => by
    rw [QuotientGroup.eq]
    refine ⟨fun e => by_contra fun n => ?_, fun e => funext fun i => ?_⟩
    · obtain ⟨ψ, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := sep _ (matrix_action_mem_of_maps_le (weighted_projectors_mul_inverse g'⁻¹) hy)
      obtain ⟨c, q⟩ := b ψ ⟨p1, p2⟩
      have s : ∀ x : D.norm_kronecker_eq_mul M, height_estimate_of_quartic_duplication D x⁻¹.1 w ψ y = ∑ i, c i * U x y i := fun x => by
        simp only [U, height_estimate_of_quartic_duplication, q _ (matrix_action_mem_of_maps_le (weighted_projectors_mul_inverse x⁻¹) hy), Finset.sum_div, mul_div_assoc]
      have z := transpose_mul_form_eq_form_mul _ (g⁻¹ * g').2 n
      rw [← matrix_mul_action_eq_comp_apply, ← Subgroup.coe_mul, mul_inv_cancel_right] at z
      have r := s g
      rw [e, ← s g', height_estimate_of_quartic_duplication, z, zero_div] at r
      exact div_ne_zero projection_eq_of_bracket_eq_zero (pow_ne_zero _ (valuation_subring_coordinate_criterion cn (weighted_projectors_mul_inverse g'⁻¹) hy).1) r.symm
    · have := transform_mul_left_invariant cn (a i).2 (δ := (g⁻¹ * g').1) e (weighted_projectors_mul_inverse _) (weighted_projectors_mul_inverse g'⁻¹) hy
      rwa [← Subgroup.coe_mul, mul_inv_cancel_right] at this
  let u : complex_coordinate_condition D.n ℝ → Fin (Γ.relIndex (D.norm_kronecker_eq_mul M)) → Fin m → ℂ := fun y q => U (φ.symm q).out y
  have inj : ∀ y ∈ D.X, Function.Injective (u y) := fun y hy q q' e => φ.symm.injective (by
    have := (u1 _ _ y hy).1 e
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this)
  have mv : ∀ (γ : D.norm_kronecker_eq_mul M) q, orbit_approximation D w u γ.1 q (φ (γ⁻¹ • φ.symm q)) := fun γ q y hy => by
    have e : U (γ⁻¹ * (φ.symm q).out) y = u y (φ (γ⁻¹ • φ.symm q)) := (u1 _ _ y hy).2 (by
      rw [QuotientGroup.out_eq', Equiv.symm_apply_apply]
      exact MulAction.Quotient.mk_smul_out H γ⁻¹ _)
    rw [← e]
    funext i
    have := slash_action_transform cn (w := w) (f := (f · i)) (δ := (φ.symm q).out⁻¹.1) (weighted_projectors_mul_inverse γ) hy
    rw [← Subgroup.coe_mul, show (φ.symm q).out⁻¹ * γ = (γ⁻¹ * (φ.symm q).out)⁻¹ by rw [mul_inv_rev, inv_inv]] at this
    exact this
  have local_congruence_of_intertwining : ∀ γ : D.norm_kronecker_eq_mul M, orbit_approximation D w u γ.1 (φ (1 : D.norm_kronecker_eq_mul M)) (φ (γ⁻¹ : D.norm_kronecker_eq_mul M)) := fun γ => by
    have := mv γ (φ (1 : D.norm_kronecker_eq_mul M))
    rwa [Equiv.symm_apply_apply, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at this
  have u0 : ∀ y ∈ D.X, u y (φ (1 : D.norm_kronecker_eq_mul M)) = f y := fun y hy => ((u1 _ 1 y hy).2 (by
    rw [QuotientGroup.out_eq', Equiv.symm_apply_apply])).trans (funext fun i => by
      show height_estimate_of_quartic_duplication D (1 : D.norm_kronecker_eq_mul M)⁻¹.1 w (f · i) y = _
      rw [inv_one, OneMemClass.coe_one, height_estimate_of_quartic_duplication, one_matrix_action, show local_parameter D 1 = 1 from L.matrix_lift_one, automorphy_factor_one cn hy, one_pow, div_one])
  suffices commuting_span_involution_bound : IterateGrowthBounds D M w u Γ (φ (1 : D.norm_kronecker_eq_mul M)) from ⟨m, dyadic_quadratic_valuation_bound, u, _, commuting_span_involution_bound, generating_families_comparison ⟨li, a, b⟩ (by
    rw [AdjointGeneratingTriple.LieStructureConstants, show (fun i (y : D.X) => u y (φ (1 : D.norm_kronecker_eq_mul M)) i) = fun i (y : D.X) => f y i from
      funext fun i => funext fun y => congrFun (u0 y y.2) i]; exact li) (adic_lifting_of_orbit_coordinate commuting_span_involution_bound)⟩
  refine ⟨⟨fun q i => ((uniform_bound_self_adjoint_integral_matrix D).2.2 _ w _ (weighted_projectors_mul_inverse _)).1 (a i).1, fun γ hγ =>
    ⟨(φ.symm.trans (MulAction.toPerm (⟨γ, hγ⟩ : D.norm_kronecker_eq_mul M)⁻¹)).trans φ, mv ⟨γ, hγ⟩⟩⟩, inj, le, fun γ hγ => ⟨fun p => ?_, fun p => ?_⟩,
    fun q => ⟨_, (φ.symm q).out⁻¹.2, ?_⟩⟩
  · have := local_congruence_of_intertwining ⟨γ, hγ⟩
    rwa [show (((⟨γ, hγ⟩ : D.norm_kronecker_eq_mul M)⁻¹ : D.norm_kronecker_eq_mul M) : D.norm_kronecker_eq_mul M ⧸ H) = (1 : D.norm_kronecker_eq_mul M) from QuotientGroup.eq.2 (by rw [inv_inv, mul_one]; exact p)] at this
  · have e := smul_right_injective _ (pow_ne_zero w (valuation_subring_coordinate_criterion cn (weighted_projectors_mul_inverse ⟨γ, hγ⟩) exists_bounded_polynomial_coefficients).1) ((local_congruence_of_intertwining ⟨γ, hγ⟩ _ exists_bounded_polynomial_coefficients).symm.trans (p _ exists_bounded_polynomial_coefficients))
    have := QuotientGroup.eq.1 (φ.injective (inj _ exists_bounded_polynomial_coefficients e))
    rwa [inv_inv, mul_one] at this
  · have := local_congruence_of_intertwining (φ.symm q).out⁻¹
    rwa [inv_inv, QuotientGroup.out_eq', Equiv.apply_symm_apply] at this

section
variable {κ μ : Type} [Fintype μ] [Fintype κ] [DecidableEq κ] [DecidableEq μ] {d : ℕ}
def Non_101 (Y : (κ → ℂ) → Prop) (c : MonomialPhaseOperator (κ ⊕ Option μ) d → ℂ) : Prop :=
  ∀ T : Option μ → ℂ, T none = 0 → (∀ x, Y x → eval (Sum.elim x T) (valuation_bound_polynomial_eval c) = 0) → ∀ a, T (some a) = 0
theorem transport_nondegenerate_evaluation_frame (s : Sc) [ProductCoordinateModel period_point_functional s] [ScaleDominates s (Fintype.card κ) 2] [ScaleDominates s d 2] {Y : (κ → ℂ) → Prop} (h : bounded_automorphy_condition (s.arithmetic_function_family_of_intertwining 0) Y) [ScaleDominates s (Fintype.card μ) 3] :
    bounded_automorphy_condition (s.arithmetic_function_family_of_intertwining 50) (Non_101 (μ := μ) (d := d) Y) := by
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := s) h).comp
  unfold Non_101
  exact quotient_mem_of_not_exceptional s 50
end
theorem monomial_phase_family_bound (exists_ratio_generators : prime_distribution_condition_2) {r m j n c : ℕ} {Y : (Fin r → ℂ) → Prop} (definable_vector_combination : ContainsSpecialLinear_1 b) (l : n + r + j + N + m ≤ b) (t1 : c ≤ (2 * b + 1) ^ (n * n))
    (bounded_polynomial_projection : bounded_automorphy_condition b Y) (h : ∀ a : Fin (N.factorial ^ c + 1) → MonomialPhaseOperator (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ, (∀ i, phase_coefficient_condition Y j N (a i)) →
      ∃ i l, i ≠ l ∧ phase_pair_condition Y j N (a i, a l)) {a : MonomialPhaseOperator (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ} (g : phase_coefficient_condition Y j N a ∧ Non_101 Y a) :
    ∃ a', (phase_coefficient_condition Y j N a' ∧ Non_101 Y a') ∧ ZeroFreePolydisc (A 20 b) (valuation_bound_polynomial_eval a') ∧ (phase_pair_condition Y j N (a, a') ∨ phase_pair_condition Y j N (a', a)) := by
  have e0 : (det_102 definable_vector_combination).arithmetic_function_family_of_intertwining 0 = b := rfl
  have nn : ∀ a i, a ≤ b → ScaleDominates (det_102 definable_vector_combination) a i := fun a i h => ⟨(h.trans e0.ge).trans (det_102 definable_vector_combination).up⟩
  have := nn n 0 (by omega)
  have := nn r 2 (by omega)
  have := nn m 2 (by omega)
  have : ScaleDominates (det_102 definable_vector_combination) (N * (j + 1)) 2 := have := nn j 0 (by omega); have := nn N 0 (by omega); ⟨o097893 _ _ _⟩
  have := nn j 2 (by omega)
  have := nn N 2 (by omega)
  have : ScaleDominates (det_102 definable_vector_combination) c 9 := ⟨t1.trans (o097893 _ _ _)⟩
  have l1 : Fintype.card (MonomialPhaseOperator (Fin r ⊕ Option (Fin m)) (N * (j + 1))) ≤ A 1 b := bound_of_contains_special_linear definable_vector_combination _
  have exists_square_decomposition_of_quartic : N.factorial ^ c ≤ A 1 b := bound_of_contains_special_linear definable_vector_combination _
  have exi_119 : Fintype.card (Fin r ⊕ Option (Fin m)) * (N * (j + 1)) ≤ A 1 b := bound_of_contains_special_linear definable_vector_combination _
  have d0 : bounded_automorphy_condition ((det_102 definable_vector_combination).arithmetic_function_family_of_intertwining 0) Y := P.expression_bound_condition_mono bounded_polynomial_projection e0.ge
  have d2 := P.expression_bound_condition_mono (bounded_automorphy_phase_pair (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (det_102 definable_vector_combination) d0) (special_linear_bound_aux definable_vector_combination 60)
  have := nn (Fintype.card (Fin m)) 3 ((Fintype.card_fin m).trans_le (by omega))
  have d1 := P.expression_bound_condition_mono (phase_automorphy_bound (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (det_102 definable_vector_combination) d0) (special_linear_bound_aux definable_vector_combination 50)
  have d3 := P.expression_bound_condition_mono (transport_nondegenerate_evaluation_frame (μ := Fin m) (d := N * (j + 1)) (det_102 definable_vector_combination) d0) (special_linear_bound_aux definable_vector_combination 50)
  obtain ⟨a', p, q, e⟩ := exists_ratio_generators _ (A 1 b) _ (fun a => phase_coefficient_condition Y j N a ∧ Non_101 Y a) (phase_pair_condition Y j N) (definable_vector_combination.trans (P.le_expanded_bound_of_level_le 1 b)) l1 exists_square_decomposition_of_quartic
    (fun _ _ _ _ e => .imp (d1 _ _ _ _ e) (d3 _ _ _ _ e)) d2 (fun a p => h a fun i => (p i).1) a g
  exact ⟨a', p, zero_free_polydisc_of_coeff_bounds (fun i => AckermannBounds_1.is_dependent_over_set_mono_1 (q (i, ())) ((AdjointGeneratingTriple.scale_add 9 1 b).trans_le (AdjointGeneratingTriple.stage_bound_mono_1 (by omega) b))) (exi_119.trans (AdjointGeneratingTriple.stage_bound_mono_1 (by omega) b)), e⟩
variable {r j d : ℕ} {θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {c : MonomialPhaseOperator (Fin r ⊕ Option (Fin m)) d → ℂ} (p : ∀ y ∈ D.X, bilinear_indexed_matrix (valuation_bound_polynomial_eval c) j (θ y) (u y))
include p
theorem lie_structure_constants_of_evaluation_frame (n : Non_101 (· ∈ PeriodGrowthBounds D.X θ) c) : AdjointGeneratingTriple.LieStructureConstants D (u · o) := Fintype.linearIndependent_iff.2 fun g e => n (fun a => a.elim 0 g) rfl (by
  rintro _ ⟨y, hy, s, s0, rfl⟩
  refine (p y hy s s0 0 g).trans (Finset.prod_eq_zero (Finset.mem_univ o) ?_)
  rw [Pi.smul_apply, dotProduct_smul, show g ⬝ᵥ u y o = 0 by simpa [dotProduct] using congrFun e ⟨y, hy⟩, smul_zero, sub_zero])
theorem evaluation_frame_of_lie_structure_constants (exists_integral_commutator_expansion : polynomial_differential_condition_15.unit_valuation_locus_realization) (commuting_span_involution_bound : IterateGrowthBounds D M w u Γ o) (l : AdjointGeneratingTriple.LieStructureConstants D (u · o)) : Non_101 (· ∈ PeriodGrowthBounds D.X θ) c := fun T z h => by
  obtain ⟨β, hβ⟩ := (exists_integral_commutator_expansion D).1
  obtain ⟨cd, ch⟩ := polynomial_differential_condition_15.K.ex exists_integral_commutator_expansion hβ
  obtain ⟨y₀, m₀, eq_of_power_products_eq⟩ := ch.eq_of_power_products_eq (fun q : Fin N => ∑ a, T (some a) • (u · q a)) fun q =>
    (period_comparison_family D).sum_mem fun a _ => (period_comparison_family D).smul_mem (commuting_span_involution_bound.1.1 q a).1 _
  obtain ⟨q, -, e⟩ := Finset.prod_eq_zero_iff.1 ((integral_realization_of_bilinear (p y₀ m₀) 0 fun a => T (some a)).symm.trans (Eq.trans
    (congrArg (fun z => eval (Sum.elim (θ y₀) z) (valuation_bound_polynomial_eval c)) (funext fun a => a.casesOn z.symm fun _ => rfl)) (h _ (mixed_anticommutator_eq_scaled_delta m₀))))
  obtain ⟨γ, g, v⟩ := commuting_span_involution_bound.2.2.2.2 q
  refine Fintype.linearIndependent_iff.1 l (fun a => T (some a)) (funext fun y => ?_)
  have m := matrix_action_mem_of_maps_le (admissible_of_mem_level (inv_mem g)) y.2
  have t := v _ m
  rw [← matrix_mul_action_eq_comp_apply, mul_inv_cancel, one_matrix_action] at t
  have := eq_of_power_products_eq q (by simpa [dotProduct] using e) _ m
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, t, mul_left_comm _ (_ ^ w), ← Finset.mul_sum] at this ⊢
  rw [this, mul_zero]
omit p
attribute [local irreducible] valuation_bound_polynomial_eval A
theorem polynomial_estimate_of_nonneg (cn : smooth_continuity_condition_2) (analytic_simple_root_family : polynomial_valuation_test_1) (exists_integral_commutator_expansion : polynomial_differential_condition_15.unit_valuation_locus_realization) (sym : substitution_intermediate_valuation_condition) (aev_100 : coordinate_ratio_analyticity_and_matrix_ode) (exists_ratio_generators : prime_distribution_condition_2) : bounded_affine_lie_morphism_for_even_theta := by
  intro D M k r θ _ _ _ B W j N m u Γ o b definable_vector_combination l ge bounded_polynomial_projection commuting_span_involution_bound bounded_aeval_int
  have pm : ∀ {ν : Type} [Fintype ν] {Φ : MvPolynomial (Fin r ⊕ Option ν) ℂ} {x} {u : Fin N → ν → ℂ}, IntegralFieldRealization Φ x u → Injective u →
    ∀ u', IntegralFieldRealization Φ x u' ↔ ∃ e : Equiv.Perm (Fin N), u' = u ∘ e := fun h i => ((aev_100 _ _ _ _ _ _ h).2.1 i).2
  obtain ⟨c₀, g₀, p₀⟩ := exists_polynomial_circuit_coefficients W sym commuting_span_involution_bound.1 commuting_span_involution_bound.2.1
  obtain ⟨T, t1, t2⟩ := AnalyticCoordinates.exists_bounded_orbit_finset D.n b
  have function_subring_on := exists_fiber_sum_ge_div (j := j) (ν := Fin m) cn W analytic_simple_root_family B.model.ne @pm sym ge t2
  obtain ⟨c, gc, al, e⟩ := monomial_phase_family_bound (Y := (· ∈ PeriodGrowthBounds D.X θ)) exists_ratio_generators definable_vector_combination l t1 bounded_polynomial_projection function_subring_on ⟨g₀, evaluation_frame_of_lie_structure_constants p₀ exists_integral_commutator_expansion commuting_span_involution_bound bounded_aeval_int.1⟩
  obtain ⟨u', o', h, v⟩ := iterate_growth_of_polynomial_relation cn W analytic_simple_root_family B.model.ne @pm exists_integral_commutator_expansion commuting_span_involution_bound p₀ gc.1 e
  exact ⟨valuation_bound_polynomial_eval c, u', o', al, h, v, generating_families_comparison ⟨bounded_aeval_int.1, bounded_aeval_int.2.1, fun φ q => bounded_aeval_int.2.2 φ q.1 q.2⟩ (lie_structure_constants_of_evaluation_frame v.1 gc.2) (adic_lifting_of_orbit_coordinate h)⟩

end PolynomialMethods.PolynomialPresentation.MatrixSubspaceBounds
