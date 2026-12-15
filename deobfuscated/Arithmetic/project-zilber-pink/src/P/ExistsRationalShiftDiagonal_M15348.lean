import P.ValuationComparisonOfConjugation_M40914
import P.ValuationPowDegreeLeOfTotalDegreeLe_M11062

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.analytic_index_list_1
open Matrix finite_scale_index.L finite_scale_index.valuation_polynomial_data_1 finite_scale_index.IntegralValuations.P finite_scale_index.ValuationLinearAlgebra finite_scale_index.ValuationLinearAlgebra.Q finite_scale_index.integral_matrix_polynomial_bound.AbsoluteValueExtension
open finite_scale_index.fib_100 hiding k
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv ContainsSpecialLinear_1 trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open LT.A (block_map_injective coordinates_ad_mul_vec bracket_eq_ad_mul_vec_1)
variable {D : IsHypersurfacePresentation} {c : complex_coordinate_condition D.n ℝ} {𝔱 : RootCorootAxioms D.n} {δ : transform_compatible D.n ℚ}

theorem fixed_of_frobenius_valuation {a : ℂ} (h : IsAlgebraic ℚ a) : EventuallyRingHom fun p v => a ∈ v.V ∧ ∀ σ : ℂ ≃+* ℂ, (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) →
    v.V.valuation (a ^ p - a) < 1 → σ a = a := by
  obtain ⟨P, P0, e⟩ := id h
  refine eventually_ring_hom_mono_1 (valuation_condition_and (eventually_mem_of_is_algebraic h) (eventually_ring_hom_forall fun b : P.rootSet ℂ => eventually_mem_of_is_algebraic (IsAlgebraic.sub
    ⟨P, P0, Polynomial.aeval_eq_zero_of_mem_rootSet b.2⟩ h).inv)) fun p v hp ⟨r, k⟩ => ⟨r, fun σ s l => ?_⟩
  have := Fact.mk hp
  have := submodule_bound_of_compatible_valuations hp v.lt
  obtain ⟨n, q⟩ := (mem_bot_iff_intCast p (IsLocalRing.ResidueField v.V)).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2
    (show IsLocalRing.residue v.V ⟨a, r⟩ ^ p = _ from sub_eq_zero.1 (by rw [← map_pow, ← map_sub]; exact (period_map_eq_of_normalized _).2 l)))
  have q : v.V.valuation (a - n) < 1 := (period_map_eq_of_normalized ((⟨a, r⟩ : v.V) - (n : v.V))).1 (by rw [map_sub, map_intCast, q, sub_self])
  have q' : v.V.valuation (σ (a - n)) < 1 := norm_lt_one_iff_mem_of_fraction.2 ((norm_lt_one_iff_mem_of_fraction.1 q).imp (fun z => by rw [z, map_zero]) fun z t =>
    z ((s _ (h.sub (isAlgebraic_int n)).inv).1 (map_inv₀ σ _ ▸ t)))
  have := v.V.valuation.map_sub_lt q' q
  rw [map_sub σ, map_intCast, sub_sub_sub_cancel_right] at this
  exact sub_eq_zero.1 ((norm_lt_one_iff_mem_of_fraction.1 this).resolve_right fun z => z (k ⟨σ a, (Polynomial.mem_rootSet_of_ne P0).2
    ((Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom a P).trans (by rw [e, map_zero]))⟩))
theorem eventually_fixes_filtration (K : BoundedLieFiltration) [FiniteDimensional ℚ K] : holds_after_finite_extension fun _ v => ∀ σ : ℂ ≃+* ℂ, (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) →
    ∀ a ∈ K, σ a = a := holds_after_finite_extension_mono (analytic_parametrization_and (weight_splitting_after_extension K) (analytic_parametrization_of_finite_data (eventually_ring_hom_forall fun i => fixed_of_frobenius_valuation
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (Module.finBasis ℚ K i)).algHom K.val)))) fun _ _ _ ⟨s, h⟩ σ k a r =>
  LinearMap.congr_fun ((Module.finBasis ℚ K).ext (f₁ := (σ.toRingHom.toRatAlgHom.comp K.val).toLinearMap) (f₂ := K.val.toLinearMap)
    fun i => (h i).2 σ k (s _ (Module.finBasis ℚ K i).2 (h i).1)) ⟨a, r⟩
theorem exists_rational_shift_diagonal (b : ContainsSpecialLinear_1 D c 𝔱) {A A' : transform_compatible D.n ℚ} (h : ∀ a ∈ 𝔱, A *ᵥ a = 0 ∧ A * ad D.L ℚ a = ad D.L ℚ a * A)
    (h' : ∀ a ∈ 𝔱, A' *ᵥ a = 0 ∧ A' * ad D.L ℚ a = ad D.L ℚ a * A') : A * A' = A' * A := by
  obtain ⟨I, _, β, χ, e, s⟩ := MinimalPolynomialReduction.exists_diagonalizing_matrix b.1 b.2.1
  have k : ∀ A : transform_compatible D.n ℚ, (∀ a ∈ 𝔱, A *ᵥ a = 0 ∧ A * ad D.L ℚ a = ad D.L ℚ a * A) → ∀ j, ∃ r : ℂ, r • β j = intermediate_field_of_polynomial_hypotheses A *ᵥ β j := fun A h j =>
    (s j).elim (fun z => ⟨0, (zero_smul _ _).trans (.symm ((linear_map_mem_of_span (V := LinearMap.ker (intermediate_field_of_polynomial_hypotheses A).mulVecLin)).2 (fun u d => funext fun i =>
      (RingHom.map_mulVec (Rat.castHom ℂ) A u i).symm.trans (by simp [(h u d).1])) z))⟩) fun z => Submodule.mem_span_singleton.1
    (LT.normalized_relation_descent β fun l d => by_contra fun q => (z l fun o => q (o ▸ Submodule.mem_span_singleton_self _)).elim fun t g =>
      g (MinimalPolynomialReduction.coefficient_eq_mul_exp β (e t) (by
        rw [← mulVec_smul, ← e, bracket_eq_ad_mul_vec_1, bracket_eq_ad_mul_vec_1, mulVec_mulVec, mulVec_mulVec]
        exact congrArg (· *ᵥ β j) ((linear_map_mem_of_span (V := LinearMap.eqLocus (LinearMap.mulRight ℂ (intermediate_field_of_polynomial_hypotheses A) ∘ₗ matrix_to_derivation_polynomial D.L ℂ)
          (LinearMap.mulLeft ℂ (intermediate_field_of_polynomial_hypotheses A) ∘ₗ matrix_to_derivation_polynomial D.L ℂ))).2 (fun u d => show ad D.L ℂ _ * intermediate_field_of_polynomial_hypotheses A = intermediate_field_of_polynomial_hypotheses A * ad D.L ℂ _ by
            rw [show ad D.L ℂ (LT.A.intermediate_field_of_polynomial_hypotheses u) = intermediate_field_of_polynomial_hypotheses (ad D.L ℚ u) from (map_ad_integral_lie_bracket D.L (Rat.castHom ℂ) u).symm, ← matrix_lift_mul_2, ← matrix_lift_mul_2, (h u d).2]) t.2)) d).symm)
  refine Matrix.map_injective (Rat.cast_injective (α := ℂ)) (toLin'.injective (β.ext fun j => ?_))
  obtain ⟨r, q⟩ := k A h j
  obtain ⟨r', q'⟩ := k A' h' j
  simp only [toLin'_apply, matrix_lift_mul_2, ← mulVec_mulVec, ← q, ← q', mulVec_smul, smul_comm r r']
theorem rational_matrix_commute (first_factor_relation_of_product : polynomial_family_property_1) (b : ContainsSpecialLinear_1 D c 𝔱) {C : D.LevelIndexedCoordinateFamily} {σ u} (n : C.GaloisLevelCompatibility σ c c u) (h : D.Hom D δ) (k : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    rational_matrix_bound_base u * map_mod_principal δ = map_mod_principal δ * rational_matrix_bound_base u := by
  obtain ⟨u', w, -⟩ := (local_matrix_mul_vec_mem D (graded_matrix_ring C) σ _ _ u n).1
  have f : ∀ a ∈ 𝔱, rational_matrix_bound_base u *ᵥ skew_adjoint_of_hermitian_contraction a = skew_adjoint_of_hermitian_contraction a := fun a r => (mul_vec_skew_adjoint_eq w.c).1 (by
    obtain ⟨d, A, -, p, e, -⟩ := exists_common_denominator_pair a a
    refine ⟨d, A, A, p, e, e, fun N l i => first_factor_relation_of_product D C σ c u n A (block_map_injective ((coordinates_ad_mul_vec _ _).trans ((MinimalPolynomialReduction.bilinear_form_eq_zero_on_subspace b.2.1 (finite_scale_index.LT.A.root_coordinate_mem.2 b.1.2.2)
      (mem_image_subspace_iff.2 (e ▸ 𝔱.smul_mem _ r))).trans (funext fun _ => rfl)))) N i l⟩)
  have analytic_at_of_local_condition : ∀ (φ : period_map_absolute_value_bound →ₗ[ℚ] ℚ) (x : period_map_absolute_value_bound) (q : ℚ), φ (x * algebraMap ℚ period_map_absolute_value_bound q) = φ x * q := fun φ x q => by
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have l : ∀ (φ : period_map_absolute_value_bound →ₗ[ℚ] ℚ) (g : transform_compatible D.n period_map_absolute_value_bound) (A : transform_compatible D.n ℚ), (g * map_mod_principal A).map φ = g.map φ * A ∧ (map_mod_principal A * g).map φ = A * g.map φ :=
    fun φ g A => ⟨Matrix.ext fun i j => by simp [mul_apply, map_mod_principal, analytic_at_of_local_condition],
      Matrix.ext fun i j => by simp [mul_apply, map_mod_principal, ← Algebra.smul_def]⟩
  suffices (rational_matrix_bound_base u - 1) * map_mod_principal (δ - 1) = map_mod_principal (δ - 1) * (rational_matrix_bound_base u - 1) by
    rw [map_sub, map_rat_matrix_one] at this
    exact sub_eq_zero.1 (.trans (by noncomm_ring) (sub_eq_zero.2 this))
  refine Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => (map_sub φ _ _).trans (sub_eq_zero.2
    (congrFun₂ ((l φ _ _).1.trans ((exists_rational_shift_diagonal b (fun a r => ⟨funext fun i => ?_, ?_⟩) fun a r => ⟨?_, ?_⟩).trans (l φ _ _).2.symm)) i j)))
  · have := congrArg φ (congrFun (show (rational_matrix_bound_base u - 1) *ᵥ skew_adjoint_of_hermitian_contraction a = 0 by rw [sub_mulVec, f a r, one_mulVec, sub_self]) i)
    simpa [mulVec, dotProduct, skew_adjoint_of_hermitian_contraction, analytic_at_of_local_condition, -Matrix.sub_apply] using this
  · rw [← (l φ _ _).1, ← (l φ _ _).2, sub_mul, mul_sub, ← adjoint_reduction_eq, w.h, f a r, one_mul, mul_one]
  · rw [sub_mulVec, k a r, one_mulVec, sub_self]
  · rw [sub_mul, mul_sub, h.1, k a r, one_mul, mul_one]
theorem iterated_ratio_analytic_criterion : matrix_submodule_index_bound := by
  intro _ _ fn first_factor_relation_of_product cn _ trace_mul_nilpotent_eq_zero partial_derivative_relations _ D C c 𝔱 exi_138
  obtain ⟨K, _, fx⟩ := trace_mul_nilpotent_eq_zero D C c 3 (partial_derivative_relations D c 𝔱 exi_138).1 three_pos dvd_rfl
  refine holds_after_finite_extension_mono (analytic_parametrization_and (cn D c 𝔱 3 exi_138 three_pos dvd_rfl) (eventually_fixes_filtration K)) ?_
  rintro p v hp ⟨cn, coordinate_bound_of_growth⟩ δ ty _ ⟨γ, a, γ', a', rfl⟩
  have h := (cn δ ty).1
  have b := (period_comparison_mul_mem (period_comparison_mul_mem h a).2 a').1
  refine ⟨(pow_one p).symm ▸ b.1, b.2.1, fun σ β y y' y'' u u'' s n n'' li => ?_⟩
  obtain ⟨u₀, n₀⟩ := (fx σ (coordinate_bound_of_growth σ s)).2.1
  obtain ⟨u₁, w, n₁, -⟩ := (local_matrix_mul_vec_mem D (graded_matrix_ring C) σ _ _ u₀ n₀).1
  obtain ⟨u', w', -⟩ := (local_matrix_mul_vec_mem D (graded_matrix_ring C) σ _ _ u n).1
  have m₁ := galois_compatibility_action n a
  have m₂ := galois_compatibility_action n'' (inv_mem a')
  rw [← matrix_action_eq_arithmetic_action, ← action_iff_mul_action, ← mul_assoc, (inverse_factor_mul_eq_one γ').1, one_mul, action_iff_mul_action, matrix_action_eq_arithmetic_action, inv_inv] at m₂
  obtain ⟨y₂, t, n₂, e⟩ := (graded_matrix_ring C).tot _ σ _ _ u₀ (Nat.mul_pos three_pos (pow_pos hp.pos 2)) (Dvd.intro _ rfl) n₀ _ (C.wf _ _ _ _ m₁).1
  obtain ⟨r, n₃, l, -⟩ := finite_scale_index.admissible_weight.aeval_preserves_congruence fn h.1 h.1 three_pos dvd_rfl w.c w.symm.c w.i (rational_matrix_commute first_factor_relation_of_product exi_138 n₀ h.1.2.1 ty.2.1) n₂ m₂ e
    (by simpa using conjugate_period_lattice_mul (C.wf _ _ _ _ m₂).2.2.1 (C.wf _ _ _ _ n₁).2.2.1)
  obtain ⟨γ₁, g₁, -, e₁⟩ := exists_action_and_conjugate_lattices m₁ n₂
  obtain ⟨γ₂, g₂, -, e₂⟩ := exists_action_and_conjugate_lattices n₃ m₂
  replace e₁ := map_ad_mul_transform e₁
  replace e₂ := map_ad_mul_transform e₂
  rw [scaled_compatibility_iff_intertwines (cyclotomic_exponents_compatible n₂) (cyclotomic_exponents_compatible n₃)] at l
  rw [scaled_compatibility_iff_intertwines (cyclotomic_exponents_compatible n) (cyclotomic_exponents_compatible n'')] at li
  simp only [surjective_intertwiner_comp_automorphism, parabolic_lie_automorphism_transform] at e₁ e₂
  refine ⟨γ₁, g₁, γ₂, g₂, rational_matrix_cast_injective ?_⟩
  rw [← mul_one (map_mod_principal β), ← w'.i, ← mul_assoc, ← li, map_mod_principal_mul, map_mod_principal_mul, map_mod_principal_mul, map_mod_principal_mul, ← mul_assoc (rational_matrix_bound_base u''), e₂, mul_assoc, mul_assoc,
    mul_assoc, ← mul_assoc (rational_matrix_bound_base r), l, e₁, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (map_mod_principal (pairing_condition_of_abs_det_le γ⁻¹.1)), ← map_mod_principal_mul, (inverse_factor_mul_eq_one γ).1, map_rat_matrix_one,
    one_mul, w'.i, mul_one]

end finite_scale_index.analytic_index_list_1
