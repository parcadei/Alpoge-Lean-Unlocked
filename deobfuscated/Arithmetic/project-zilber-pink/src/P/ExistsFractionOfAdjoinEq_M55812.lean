import P.CompatibleLevelOperators_M31397
import P.MatrixBoundsOfEntrywiseApprox_M93594

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.Y
open Matrix K A MvPowerSeries IsLocalRing
open BoundedLieFiltration (map_aeval_matrix eval_fixed_of_mem analytic_at_det_of_entries siegel_arithmetic_action_mul one_action_witt_lift induced_homology_map exists_leibniz_correction exists_nonzero_product_inv_mem map_weighted_eval_sum_iff map_canonical_polynomial)
open MonotoneOrbitBounds hiding adjoin_eq_top_of_cover
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses AnalyticLocalSection)
abbrev matrix_algebra_property {Q : ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime], RationalMatrixAlgebraConditions D C p → ℕ → Prop} (_ : uniform_matrix_algebra_condition Q) {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ}
  [Fact p.Prime] (e : RationalMatrixAlgebraConditions D C p) : Prop := Q e 0
abbrev local_basis_condition {Q : ∀ (_ : ℕ) {n l : ℕ}, multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l → (Fin l → ℤ) → growth_subalgebra.IntegralLieBracketBasis l → ℕ → Prop} (_ : uniform_paired_coordinate_condition Q) {p : ℕ} (e : Loc p) : Prop :=
  ∀ Λ, Q p e.H e.μ Λ 0
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p N N' m : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {P Q : WittCoordinateLift e} {Λ : growth_subalgebra.IntegralLieBracketBasis e.l} {h h' h₃ b : transform_compatible e.s.N e.K}
  {r : BoundedProductRing e.toLoc} {G G' Γ k k' : transform_compatible e.s.N (BasePointFreeForms m e.W)} {G₀ γ : transform_compatible e.s.N e.W} {ε : BasePointFreeForms m e.W →+* e.w.V} {φ : BasePointFreeForms m e.W →+* BasePointFreeForms m e.W}
theorem eq_of_weighted_matrix_eq : Function.Injective (bounded_weighted_family_estimate e) := Matrix.map_injective Subtype.val_injective
theorem is_unit_det_of_mem_group (u : h ∈ growth_subalgebra.G e.H Λ ⊤) : IsUnit h.det := (isUnit_iff_isUnit_det _).1 (inv_mem_and_lie_automorphism e.hH.1 u).2.1
theorem transform_relation_symm (x : e.transform_relation h h') : e.transform_relation h' h := let ⟨k, a, b⟩ := x
  ⟨k⁻¹, (inv_mem_and_lie_automorphism e.hH.1 a).1, by rw [b, mul_nonsing_inv_cancel_right _ _ (is_unit_det_of_mem_group (adjoin_range_comp_eq_top a))]⟩
theorem transform_relation_trans (x : e.transform_relation h h') (y : e.transform_relation h' h₃) : e.transform_relation h h₃ :=
  let ⟨k, a, b⟩ := x; let ⟨k', a', b'⟩ := y; ⟨k * k', mul_mem a a', by rw [b', b, Matrix.mul_assoc]⟩
theorem transform_relation_twisted_iterate (x : e.transform_relation h h') : e.transform_relation (e.twisted_mul_iterate b N h) (e.twisted_mul_iterate b N h') := by
  induction N with
  | zero => exact x
  | succ N ih => exact let ⟨k, a, q⟩ := ih; ⟨_, map_mem_growth_subalgebra_1 (.inr rfl) a, by rw [Loc.twisted_mul_iterate, Loc.twisted_mul_iterate, q, Matrix.map_mul, Matrix.mul_assoc]⟩
theorem mem_group_of_core (x : e.SiegelGeometryCoreHypotheses Λ e.μ b h) : b ∈ growth_subalgebra.G e.H Λ ⊤ := by
  obtain ⟨a, k, c, k', c', d⟩ := x
  have t : ∀ {k}, k ∈ growth_subalgebra.G e.H Λ e.W.toSubring → k ∈ growth_subalgebra.G e.H Λ ⊤ := fun c =>
    kernel_quotient_map two_ne_zero.isUnit (.id _) (fun _ _ => trivial) le_rfl c
  have s := map_mem_growth_subalgebra_1 (.inl rfl) a
  have := mul_mem (mul_mem a (d ▸ mul_mem (mul_mem (t c) (growth_subalgebra.mem_group_of_mem_torus (growth_subalgebra.unit_image_mem e.μ (u := e.ϖ) trivial trivial))) (t c'))) (inv_mem_and_lie_automorphism e.hH.1 s).1
  rwa [Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ (is_unit_det_of_mem_group s), mul_nonsing_inv_cancel_left _ _ (is_unit_det_of_mem_group a)] at this
theorem twisted_iterate_lie_congruences (u : b ∈ growth_subalgebra.G e.H Λ ⊤) (w : e.CompatibleLieCongruences Λ b h G₀) : e.CompatibleLieCongruences Λ b (e.twisted_mul_iterate b N h) (G₀.map (e.valuation_ring_endomorphism ^ N : _ →+* _)) := by
  induction N with
  | zero => exact w
  | succ N ih =>
    have := map_congruences ih
    rw [pow_succ']
    exact ⟨mul_mem u this.1, this.2.1, by
      rw [Loc.twisted_mul_iterate, Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_smul]; exact congrArg (b * ·) this.2.2⟩
theorem compatible_congruences_top (w : e.CompatibleLieCongruences Λ b h G₀) : e.CompatibleLieCongruences ⊤ b h G₀ := ⟨adjoin_range_comp_eq_top w.1, continuity_implies_filtration w.2.1, w.2.2⟩
theorem prime_ideal_condition_top {G G' Γ} (o : lifted_matrix_congruence e.toLoc r Λ N b h h' G G' Γ) : lifted_matrix_congruence e.toLoc r ⊤ N b h h' G G' Γ :=
  let ⟨G₀, G₀', γ, w, w', q, s, ⟨g₀, α, α', β, β', a1, a2, a3⟩, n⟩ := o
  ⟨G₀, G₀', γ, compatible_congruences_top w, compatible_congruences_top w', q, ⟨⟨continuity_implies_filtration s.wn.1, continuity_implies_filtration s.wn.2⟩, padic_subfield_top s.up, s.adjoint_commutator_estimate⟩,
    ⟨g₀, α, α', β, β', a1, fun k m => ⟨adjoin_eq_top_of_cover (a2 k m).1, (a2 k m).2⟩, a3⟩, n⟩
variable (ε) in
def variables_mem_maximal_ideal_and_extension : Prop := (∀ i, ε (X i) ∈ maximalIdeal e.w.V) ∧ ∃ s : e.K →+* ℂ, s.comp e.W.subtype = e.w.V.subtype.comp (ε.comp C)
variable (Λ N G) in
def CoordinateComplexityBounds : Prop := ∀ ε, variables_mem_maximal_ideal_and_extension ε → ∃ g ∈ growth_subalgebra.G e.H Λ (⊤ : Subring ℂ), commuting_span_involution_bound e (G.map ε) = (p : ℂ) ^ N • g
theorem CoordinateComplexityBounds.mul (a : CoordinateComplexityBounds N Λ G) (b : CoordinateComplexityBounds N' Λ G') : CoordinateComplexityBounds (N + N') Λ (G * G') := fun ε c =>
  let ⟨_, u, v⟩ := a ε c; let ⟨_, u', v'⟩ := b ε c
  ⟨_, mul_mem u u', by rw [Matrix.map_mul, map_mul, v, v', smul_mul_smul_comm, pow_add]⟩
theorem CoordinateComplexityBounds.exists_fraction_of_adjoin_eq (w : is_frobenius_lift p e.valuation_ring_endomorphism φ) (a : CoordinateComplexityBounds N Λ G) : CoordinateComplexityBounds N Λ (G.map φ) := fun ε ⟨c, s, t⟩ => a (ε.comp φ)
  ⟨fun i => by rw [RingHom.comp_apply, w.2.2.1, map_pow]; exact Ideal.pow_mem_of_mem _ (c i) _ (prod_vars_is_homogeneous (p := p)).pos,
    s.comp e.σ.toRingHom, RingHom.ext fun x => (RingHom.congr_fun t (e.valuation_ring_endomorphism x)).trans (congrArg (fun z => (ε z : ℂ)) (w.2.2.2 x).symm)⟩
theorem coordinate_bounds_constant_map (u : h ∈ growth_subalgebra.G e.H Λ ⊤) (q : bounded_weighted_family_estimate e γ = (p : e.K) ^ N • h) : CoordinateComplexityBounds N Λ (γ.map (C : _ →+* BasePointFreeForms m e.W)) := fun ε ⟨_, s, t⟩ =>
  ⟨_, kernel_quotient_map two_ne_zero.isUnit s (fun _ _ => trivial) le_rfl u, by
    rw [← map_natCast s, ← map_pow, ← matrix_map_smul, ← q]; exact Matrix.ext fun i j => (RingHom.congr_fun t _).symm⟩
theorem CoordinateComplexityBounds.coordinate_bounds_double_dim (w : is_frobenius_lift p e.valuation_ring_endomorphism φ) (a : CoordinateComplexityBounds 1 Λ G) (b : CoordinateComplexityBounds N Λ Γ) : CoordinateComplexityBounds (2 * N) Λ (coordinate_bounds_double_dim φ G Γ N) := by
  have u : ∀ n : ℕ, CoordinateComplexityBounds N Λ (Γ.map (φ ^ n : _ →+* _)) ∧ CoordinateComplexityBounds n Λ (twisted_matrix_product φ G n) := fun n => by
    induction n with
    | zero => exact ⟨b, fun ε _ => ⟨1, one_mem _, by rw [twisted_matrix_product, supported_monomial_degree_bound, map_one, pow_zero, one_smul]⟩⟩
    | succ n ih => exact ⟨by rw [pow_succ']; exact (ih.1.exists_fraction_of_adjoin_eq w :), (ih.2.exists_fraction_of_adjoin_eq w).mul a⟩
  exact two_mul N ▸ (u N).1.mul (u N).2
variable (E : AdicFiberLiftingHypotheses e) (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5)
include E
theorem has_lift : Lift p e.valuation_ring_endomorphism := (E.exists_bounded_degree_coefficients.2 p e.toLoc).2.2.2.1
theorem involution_mem_growth_group {Y : transform_compatible e.s.N e.w.V} (a : valuation_transform_condition e.H Λ Y) (c : growth_subalgebra.coordinate_integrality_condition_1 (maximalIdeal _) Y 1) : commuting_span_involution_bound e Y ∈ growth_subalgebra.G e.H Λ ⊤ :=
  let ⟨_, bounded_analytic_chart_of_prime, valuation_ideal_data_of_condition⟩ := E.G; (E.algebraic_adjoin_of_dimension_gap e.ι (bounded_analytic_chart_of_prime.mab_100 (map_natCast e.ι _ ▸ valuation_ideal_data_of_condition.map e.ι) a c)).2.2 _
theorem hom_100 {G G' Γ h₁ h₂} (o : lifted_matrix_congruence e.toLoc r Λ N b h h' G G' Γ) (x : e.transform_relation h₁ h) (y : e.transform_relation h' h₂) : e.PolynomialExpressionBound N (h₁⁻¹ * h₂) := by
  obtain ⟨_, _, γ, w, -, q, s, -⟩ := o
  obtain ⟨γ', t⟩ := s.up.2.1
  obtain ⟨_, x, rfl⟩ := x
  obtain ⟨_, y, rfl⟩ := y
  obtain ⟨j, -, rfl⟩ := E.exists_simultaneous_valuation_decomposition.1 x
  obtain ⟨j', -, rfl⟩ := E.exists_simultaneous_valuation_decomposition.1 y
  have u : (p : e.K) ^ N • h' = h₁ * bounded_weighted_family_estimate e j * bounded_weighted_family_estimate e γ' := BoundedLieFiltration.smul_cancel_of_regular (is_regular_prime_cast.pow N) (by
    rw [← Matrix.smul_mul, ← q, Matrix.mul_assoc, smul_smul, ← pow_add, ← two_mul]
    exact (by rw [t, matrix_map_smul, supported_monomial_degree_bound, map_pow, map_natCast, Matrix.mul_smul, Matrix.mul_one] : _ = h' * (γ * γ').map e.W.subtype).trans
      (congrArg (h' * ·) Matrix.map_mul))
  have v : (p : e.K) ^ N • (h₁⁻¹ * (h' * bounded_weighted_family_estimate e j')) = bounded_weighted_family_estimate e (j * γ' * j') := by
    rw [← Matrix.mul_smul, ← Matrix.smul_mul, u, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _
      (isUnit_of_mul_isUnit_left (det_mul h₁ _ ▸ is_unit_det_of_mem_group w.1)), map_mul, map_mul, Matrix.mul_assoc]
  exact fun a b => (congrArg (· a b ∈ e.W) v).mpr ((j * γ' * j') a b).2
theorem valuation_endomorphism_is_frobenius_lift (Δ : PowerSeriesFrobeniusLift Λ P) : is_frobenius_lift p e.valuation_ring_endomorphism Δ.a.φ := ⟨E.coordinate_weight, has_lift E, fun i => (Δ.ok.2.1 i).2, Δ.ok.2.2⟩
theorem inverse_transform_compatible {derivation_triple : ideal_condition_6} (nb : local_basis_condition derivation_triple e.toLoc) (Δ : PowerSeriesFrobeniusLift Λ P) (φ i) : differential_transform_compatible e.H Δ.a (e.exi_103 Δ.c φ) (Δ.a.d i) (.id _) Δ.F Δ.k⁻¹ := by
  obtain ⟨f1, -, φ, G, f, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := Δ.iso
  obtain ⟨-, _, -, u⟩ := Δ.frobenius_constant_coeff_compatibility
  have o := Δ.ok.1
  exact nb Λ _ _ _ o _ _ _ _ ⊤ _ e.valuation_ring_endomorphism Δ.a.φ (.id _) Δ.F Δ.a.G G _ (affine_relations_of_lift e u.1 f) (valuation_endomorphism_is_frobenius_lift E Δ)
    ⟨1, (E.K Λ).tendsto_of_flat_valuation_transfer o (exists_adic_divided_powers prod_vars_is_homogeneous E.binary_cubic_covariant_holds o.pad.1) Δ.a.φ, (one_mul _).symm⟩ map_ring_bifiltration_exp_mul_exp (relation_inv lie_bracket_matrix_intertwine ((isUnit_iff_isUnit_det _).1 f1.1)) _
    (exists_binomial_sum_coefficients (has_lift E) (E.exists_bounded_degree_coefficients.2 p e.toLoc).2.2.2.2.1.2 o.pad.1 _ C)
theorem eval_constant_and_variable_bound {t : e.w.V} (l : e.v.ν t < 1) (d : t ∣ p) (c : dist_le_of_observable_family_close (Ideal.span {t}) (e.ι.comp constantCoeff) ε) :
    (∀ x, ε (C x) = e.ι x) ∧ ∀ i, e.v.ν (ε (X i)).1 ≤ e.v.ν t :=
  ⟨RingHom.congr_fun (neg_iterated_integral_identity (x := e.ι) (x' := ε.comp C) prod_vars_is_homogeneous (has_lift E) (E.exists_bounded_degree_coefficients.2 p e.toLoc).2.2.2.2.1.2 (fun z h => eq_zero_of_forall_pow_dvd (tendsto_of_completion_fixed E.v l d) fun k =>
    Ideal.span_singleton_pow t k ▸ Ideal.mem_span_singleton.2 (h k)) d fun f => c (C f)),
    fun i => eval_eq_zero_iff_dvd.1 (by simpa using Ideal.mem_span_singleton.1 (c (X i)))⟩
include zero_free_polydisc_iff_ring_bifiltration
theorem theta_auxiliary_polynomial_bound (a : valuation_transform_condition e.H Λ k) (u : bounded_weighted_family_estimate e (k.map constantCoeff) ∈ growth_subalgebra.G e.H Λ ⊤) : CoordinateComplexityBounds 0 Λ k := fun ε c => by
  obtain ⟨g, g1, g2⟩ := coordinate_bounds_constant_map (m := m) (N := 0) u (by rw [pow_zero, one_smul]) ε c
  have a' := map_aeval_matrix (map_aeval_matrix (map_aeval_matrix a constantCoeff) C) ε
  have n := mab_100 zero_free_polydisc_iff_ring_bifiltration prod_vars_is_homogeneous E.coordinate_weight (has_lift E) (u := (ε.comp C).comp constantCoeff) (v := ε) rfl (fun i => by simp) c.1
  refine ⟨_, mul_mem (involution_mem_growth_group E (siegel_arithmetic_action_mul (map_aeval_matrix a ε) (eval_fixed_of_mem a')) fun i j => ?_) g1, ?_⟩
  · rw [← auxiliary_quartic_bounds a', ← Matrix.sub_mul, mul_apply]
    exact sum_mem fun l _ => Ideal.mul_mem_right _ _ (n (k i l))
  · rw [← Matrix.mul_smul, ← g2, ← map_mul, nonsing_inv_mul_cancel_right _ _ (analytic_at_det_of_entries a')]
theorem coordinate_bounds_of_congruences (u : b ∈ growth_subalgebra.G e.H Λ ⊤) (a : differential_family_bound p e.H e.μ Λ G) (w : e.CompatibleLieCongruences Λ b h (G.map constantCoeff)) : CoordinateComplexityBounds 1 Λ G := by
  have s := mul_mem u (map_mem_growth_subalgebra_1 (.inl rfl) w.1)
  have := coordinate_bounds_constant_map (m := m) (N := 1) (mul_mem (inv_mem_and_lie_automorphism e.hH.1 s).1 w.1) (by
    rw [pow_one, ← Matrix.mul_smul, ← w.2.2, nonsing_inv_mul_cancel_left _ _ (is_unit_det_of_mem_group s)]; rfl : bounded_weighted_family_estimate e (G.map constantCoeff) = _)
  obtain ⟨g, a, rfl⟩ := a
  have a' := map_aeval_matrix (map_aeval_matrix a constantCoeff) (C : _ →+* BasePointFreeForms m e.W)
  have := this.mul (theta_auxiliary_polynomial_bound E zero_free_polydisc_iff_ring_bifiltration (siegel_arithmetic_action_mul (eval_fixed_of_mem a') a) (by
    rw [Matrix.map_mul, map_weighted_eval_sum_iff (analytic_at_det_of_entries a')]
    exact (congrArg (bounded_weighted_family_estimate e) (exists_bounded_projective_scaling (map_aeval_matrix a constantCoeff))).symm ▸ (map_one (bounded_weighted_family_estimate e)).symm ▸ one_mem _))
  rwa [Matrix.map_mul, Matrix.map_mul, map_canonical_polynomial, map_canonical_polynomial, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries a')] at this
theorem frobenius_constant_coeff_compatibility (auxiliary_polynomial_substitution_1 : ∀ P Q : WittCoordinateLift e, rational_matrix_point_condition P Q → rational_matrix_point_condition Q P) (Δ : PowerSeriesFrobeniusLift Λ P) (m : CompatibleLevelCorrespondences P h b) : Δ.k.map constantCoeff ∈ growth_subalgebra.G e.H ⊤ ⊤ ∧
    e.transform_relation h Δ.h ∧ e.CompatibleLieCongruences Λ b Δ.h (Δ.a.G.map constantCoeff) := by
  obtain ⟨f1, -, φ, G, f, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := Δ.iso
  obtain ⟨i, P₀, n, u⟩ := Δ.frobenius_constant_coeff_compatibility
  have q := block_mem_lie_algebra_iff zero_free_polydisc_iff_ring_bifiltration prod_vars_is_homogeneous (valuation_endomorphism_is_frobenius_lift E Δ)
  have a := map_aeval_matrix (⟨f1, fun _ _ _ => trivial⟩ : valuation_transform_condition e.H ⊤ Δ.k) constantCoeff
  obtain ⟨c, G₁, x, m⟩ := E.monodromy_sup m
  obtain ⟨_, _, v, mem_succ_of_bounded_iteration⟩ := exists_independent_etale_solution E.binary_cubic_covariant_holds u (auxiliary_polynomial_substitution_1 _ _ n).1 m.2.1
  obtain ⟨x', j, G', rfl, derivation_coordinate_eq_sum, m'⟩ := E.multilinear_product_transform m one_mem_eventual_transform_1 ((congrArg (EtaleSolution · Δ.c _ _) (val_151 P)).mpr v)
  rw [val_151] at m'
  obtain ⟨Y, y, -⟩ := ((E.K ⊤).ty _ _ _ (projective_chart_valuation_estimate u.1) _ _ _ _ _ E.deriv_eval_eq_sum_linear_coeff_mul_deriv (E.is_integral_quotient_of_prime_tests mem_succ_of_bounded_iteration)).1
  have z : Δ.h * bounded_weighted_family_estimate e (Δ.k.map constantCoeff) = h * bounded_weighted_family_estimate e j * bounded_weighted_family_estimate e Y :=
    matrix_base_change_injective ((map_mul _ _ _).trans ((E.etale_multiplicity_eq_mul (auxiliary_polynomial_substitution_1 _ _ n) u m'.2.1 (E.t y)).trans (map_mul (arithmetic_analytic_parametrization_base_change e) _ _).symm))
  have mixed_anticommutator_eq_scaled_delta := E.mab_100 u.1 y
  have shifted_commutator_sandwich_eq_zero := E.bounded_generated_family_transfer a ((E.algebraic_adjoin_of_dimension_gap e.W.subtype (by
    rw [← nonsing_inv_mul_cancel_left _ (bounded_weighted_family_estimate e _) (is_unit_det_of_mem_group i), z]
    exact mul_mem (adjoin_range_comp_eq_top (inv_mem_and_lie_automorphism e.hH.1 i).1) (mul_mem m'.1 ((E.algebraic_adjoin_of_dimension_gap (.id _) mixed_anticommutator_eq_scaled_delta).2.2 _)))).2.2 _)
  have z' : h * bounded_weighted_family_estimate e j * bounded_weighted_family_estimate e Y * bounded_weighted_family_estimate e (Δ.k.map constantCoeff)⁻¹ = Δ.h := by
    rw [← z, Matrix.mul_assoc, ← map_mul, auxiliary_quartic_bounds a, map_one, Matrix.mul_one]
  refine ⟨shifted_commutator_sandwich_eq_zero, ⟨_, E.exists_simultaneous_valuation_decomposition.2 ⟨_, mul_mem (mul_mem derivation_coordinate_eq_sum mixed_anticommutator_eq_scaled_delta) (E.algebraic_adjoin_of_dimension_gap (.id _) shifted_commutator_sandwich_eq_zero).2.1, rfl⟩, by
    rw [← z', map_mul, map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]⟩, i, eventually_comap_eq Δ.ok.1.wn _, ?_⟩
  have := homogeneous_relations_change_basis (homogeneous_relations_change_basis m'.2.2.2 (((E.fb 3 _ u.1 _).2 _ ((E.algebraic_independent_of_adjoin_eq_top u.1 f).1 (controlled_fiber_map_base_change map_ring_bifiltration_exp_mul_exp _ q))).2 _ _ _ m'.2.2.1 y)) (relation_inv (map_of_intertwining lie_bracket_matrix_intertwine _ q) (analytic_at_det_of_entries a))
  rwa [z'] at this
theorem witt_constant_coeff_1 : IsReduced (e.W ⧸ Ideal.span {(p : e.W)}) :=
  have : (Ideal.span {(p : e.W)}).IsPrime := E.homogeneous_relation_matrix ▸ (maximalIdeal.isMaximal e.W).isPrime
  inferInstance
theorem differential_bound_of_local_basis {ideal_bound_of_congruent_lifts : matrix_ideal_hypothesis} (abs_sum_le_of_forall_le : local_basis_condition ideal_bound_of_congruent_lifts e.toLoc) (Δ : PowerSeriesFrobeniusLift Λ P) (tez_100 : e.CompatibleLieCongruences Λ b Δ.h (Δ.a.G.map constantCoeff)) (sl : e.transform_relation h₃ Δ.h)
    {G : transform_compatible e.s.N (BasePointFreeForms 1 e.W)} (wn : differential_family_bound p e.H e.μ Λ G) (w : e.CompatibleLieCongruences Λ b h₃ (G.map constantCoeff)) :
    ∃ ξ κ Y, Inv_100 p e.H e.μ Λ Δ.a r.φ₁ G ξ κ ∧ SelfAdjointLieProjection e.H Δ.a (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) Y ∧ CoordinateComplexityBounds 0 Λ κ ∧
      κ.map constantCoeff * Y ∈ growth_subalgebra.G e.H ⊤ ⊤ ∧ Δ.h = h₃ * bounded_weighted_family_estimate e (κ.map constantCoeff * Y) := by
  obtain ⟨_, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := sl
  obtain ⟨j, derivation_coordinate_eq_sum, rfl⟩ := E.exists_simultaneous_valuation_decomposition.1 s2
  have o := Δ.ok.1
  have deriv_eq_sub_base_value : bounded_weighted_family_estimate e j ∈ growth_subalgebra.G e.H Λ ⊤ := by
    rw [← nonsing_inv_mul_cancel_left _ (bounded_weighted_family_estimate e j) (is_unit_det_of_mem_group w.1), ← mul_vec_eq_zero_of_det_ne_zero]; exact mul_mem (inv_mem_and_lie_automorphism e.hH.1 w.1).1 tez_100.1
  have cm : com_120 e.valuation_ring_endomorphism (Δ.a.G.map constantCoeff) (G.map constantCoeff) j := eq_of_weighted_matrix_eq ((E.analytic_growth_of_local_bounds (adjoin_range_comp_eq_top w.1) w.2.2).1.mul_left_cancel (by
    have := tez_100.2.2
    rw [mul_vec_eq_zero_of_det_ne_zero, Matrix.map_mul, ← Matrix.smul_mul, ← w.2.2] at this
    simp only [map_mul, Matrix.mul_assoc] at this ⊢
    exact this.symm))
  have fb : ControlledFiberMap p e.H Δ.a e.valuation_ring_endomorphism constantCoeff (Δ.a.G.map constantCoeff) :=
    ⟨1, by rw [block_mem_lie_algebra_iff zero_free_polydisc_iff_ring_bifiltration prod_vars_is_homogeneous (valuation_endomorphism_is_frobenius_lift E Δ)]; exact (E.K Λ).tendsto_of_flat_valuation_transfer o E.deriv_eval_eq_sum_linear_coeff_mul_deriv _, (one_mul _).symm⟩
  obtain ⟨z, ⟨a1, a2, a3, Y, y, rfl⟩, -⟩ := abs_sum_le_of_forall_le Λ _ _ _ o _ _ _ r.φ₁ constantCoeff _ G j r.exists_uniform_valuation_bound_of_is_algebraic.1 (witt_constant_coeff_1 E zero_free_polydisc_iff_ring_bifiltration) fb wn
    ⟨(E.algebraic_adjoin_of_dimension_gap (.id _) derivation_coordinate_eq_sum).1.1, fun a b c => germ_bound_of_growth_group deriv_eq_sub_base_value a b fun d => c (Subtype.ext d)⟩ cm
  obtain ⟨y2, h_le_4472, -⟩ := ((E.K Λ).ty _ _ _ o _ _ _ _ _ E.deriv_eval_eq_sum_linear_coeff_mul_deriv y.1).2 Y y
  obtain ⟨_, bounded_analytic_chart_of_prime, valuation_ideal_data_of_condition⟩ := E.G
  refine ⟨z.1, z.2, Y, ⟨a1, a2, a3⟩, y, theta_auxiliary_polynomial_bound E zero_free_polydisc_iff_ring_bifiltration a1 ?_, derivation_coordinate_eq_sum, mul_vec_eq_zero_of_det_ne_zero⟩
  rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (analytic_at_det_of_entries y2), map_mul]
  exact mul_mem deriv_eq_sub_base_value ((E.algebraic_adjoin_of_dimension_gap (.id _) (bounded_analytic_chart_of_prime.aut valuation_ideal_data_of_condition (bounded_analytic_chart_of_prime.mab_100 valuation_ideal_data_of_condition y2 (E.homogeneous_relation_matrix ▸ h_le_4472))).2).2.2 _)
theorem transport_level_correspondence {derivation_triple : ideal_condition_6} (nb : local_basis_condition derivation_triple e.toLoc) {ideal_bound_of_congruent_lifts : matrix_ideal_hypothesis} (abs_sum_le_of_forall_le : local_basis_condition ideal_bound_of_congruent_lifts e.toLoc) (auxiliary_polynomial_substitution_1 : ∀ P Q : WittCoordinateLift e, rational_matrix_point_condition P Q → rational_matrix_point_condition Q P) (Δ : PowerSeriesFrobeniusLift Λ P)
    (m : CompatibleLevelCorrespondences P h b) (sl : e.transform_relation h h₃) {G : transform_compatible e.s.N (BasePointFreeForms 1 e.W)} (wn : differential_family_bound p e.H e.μ Λ G) (w : e.CompatibleLieCongruences Λ b h₃ (G.map constantCoeff)) :
    ∃ (ξ : BasePointFreeForms Δ.m e.W →+* BasePointFreeForms 1 e.W) (κ : transform_compatible e.s.N (BasePointFreeForms 1 e.W)) (P' : WittCoordinateLift e), valuation_transform_condition e.H Λ κ ∧ RingBifiltration e.H e.μ κ ∧ CoordinateComplexityBounds 0 Λ κ ∧
      dist_le_of_observable_family_close (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) ∧ rational_matrix_point_condition P P' ∧ P'.a ∈ exists_subgroup_matrix_decomposition D p 3 ∧ DifferentialGeneratingSystem P' h₃ b ∧
      witt_matrix_compatibility Δ.c r P' h₃ G (ξ.comp Δ.F) (κ * Δ.k.map ξ) := by
  obtain ⟨shifted_commutator_sandwich_eq_zero, s1, tez_100⟩ := frobenius_constant_coeff_compatibility E zero_free_polydisc_iff_ring_bifiltration auxiliary_polynomial_substitution_1 Δ m
  obtain ⟨ξ, κ, Y, fa, y, h_arg_7976, derivation_coordinate_eq_sum, mul_vec_eq_zero_of_det_ne_zero⟩ := differential_bound_of_local_basis (r := r) E zero_free_polydisc_iff_ring_bifiltration abs_sum_le_of_forall_le Δ tez_100 (transform_relation_trans (transform_relation_symm sl) s1) wn w
  obtain ⟨f1, f2, φ, F, f, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := Δ.iso
  obtain ⟨-, P₀, n, u⟩ := Δ.frobenius_constant_coeff_compatibility
  have o := Δ.ok.1
  have K := E.K Λ
  have ack_lower_bounds : valuation_transform_condition e.H ⊤ Δ.k := ⟨f1, fun _ _ _ => trivial⟩
  have z := zero_free_polydisc_iff_ring_bifiltration p 1 _ _ prod_vars_is_homogeneous E.coordinate_weight (has_lift E)
  have q := block_mem_lie_algebra_iff zero_free_polydisc_iff_ring_bifiltration prod_vars_is_homogeneous r.exists_uniform_valuation_bound_of_is_algebraic.1
  have pro_100 := invariant_siegel_family_comp K o (E.K ⊤) (affine_relations_of_lift e u.1 f) ack_lower_bounds (inverse_transform_compatible E nb Δ φ) f2 map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine le_top z.2.2.1 (z.2.1 _ r.exists_uniform_valuation_bound_of_is_algebraic.1) fa
  obtain ⟨Y', hY, ty⟩ : ∃ Y', (Δ.k.map (constantCoeff.comp ξ))⁻¹ * Y * Δ.k.map constantCoeff = Y' ∧ SelfAdjointLieProjection e.H (exi_103 Δ.c)
      (Ideal.span {(p : e.W)}) (constantCoeff.comp Δ.F) (constantCoeff.comp (ξ.comp Δ.F)) Y' :=
    ⟨_, rfl, self_adjoint_projection_replace (pull K o (E.K ⊤) (affine_relations_of_lift e u.1 f) ack_lower_bounds (inverse_transform_compatible E nb Δ φ) E.deriv_eval_eq_sum_linear_coeff_mul_deriv y.1 y) (exi_103 Δ.c).φ (exi_103 Δ.c).G⟩
  have mixed_anticommutator_eq_scaled_delta := E.mab_100 u.1 ty
  have t := E.t ty
  have e1 : (κ * Δ.k.map ξ).map constantCoeff * Y' = κ.map constantCoeff * Y * Δ.k.map constantCoeff := by
    rw [← hY, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc _ Y, Matrix.mul_assoc _ Y]
    exact congrArg _ (mul_nonsing_inv_cancel_left (Δ.k.map (constantCoeff.comp ξ)) _ (analytic_at_det_of_entries (map_aeval_matrix ack_lower_bounds _)))
  obtain ⟨P', r', v⟩ := exists_compatible_etale_solution_1 E.binary_cubic_covariant_holds u (valuation_sub_lt_one_iff.1 t.weight_lt_of_boundary_bound) (arithmetic_analytic_parametrization_base_change e (h₃ * bounded_weighted_family_estimate e ((κ * Δ.k.map ξ).map constantCoeff)))
  have n' : rational_matrix_point_condition P P' := E.trans n (rational_matrix_condition_of_etale_solutions r' (by
    rw [show commuting_span_involution_bound e (Y'.map e.ι) = arithmetic_analytic_parametrization_base_change e (bounded_weighted_family_estimate e Y') from rfl, ← map_mul (arithmetic_analytic_parametrization_base_change e), Matrix.mul_assoc, ← map_mul (bounded_weighted_family_estimate e), e1, map_mul (bounded_weighted_family_estimate e) (_ * _),
      ← Matrix.mul_assoc, ← mul_vec_eq_zero_of_det_ne_zero, map_mul (arithmetic_analytic_parametrization_base_change e)]
    exact u) v t)
  obtain ⟨y', a', E', s, mem_level_three_of_related, on⟩ := exists_data_of_etale_solution v
  have mul_106 : (κ * Δ.k.map ξ).map constantCoeff ∈ growth_subalgebra.G e.H ⊤ ⊤ := by
    rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (analytic_at_det_of_entries (E.algebraic_adjoin_of_dimension_gap (.id _) mixed_anticommutator_eq_scaled_delta).1), e1]
    exact mul_mem (mul_mem derivation_coordinate_eq_sum shifted_commutator_sandwich_eq_zero) (E.algebraic_adjoin_of_dimension_gap (.id _) mixed_anticommutator_eq_scaled_delta).2.1
  refine ⟨ξ, κ, _, fa.1, fa.2.1, h_arg_7976, y.1, rational_point_congr n' s, mem_level_three_of_related, ?_, ⟨φ, f, pro_100⟩, E', on, rfl⟩
  obtain ⟨-, blm_100, F', def_100, par_102⟩ := pro_100
  exact ⟨_, E.exists_simultaneous_valuation_decomposition.2 ⟨_, mul_106, rfl⟩, induced_homology_map (induced_homology_map blm_100 _) _, mul_mem (adjoin_range_comp_eq_top w.1) ((E.algebraic_adjoin_of_dimension_gap (.id _) mul_106).2.2 _), Δ.c, _, etale_solution_reindex_iff v s, φ, _, f,
    controlled_fiber_map_base_change def_100 _ q, homogeneous_relations_change_basis w.2.2 (map_of_intertwining par_102 _ q)⟩

end finite_scale_index.RankedValueSpace.Y
