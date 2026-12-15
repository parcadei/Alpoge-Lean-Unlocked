import P.EtaleSolution_M53493
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ValuedPolynomialHypothesis_M93128
import P.IdealRepresentationCondition_M79009
import P.PrimeIntegralCondition_M23623
import P.BoundedCoeffFamilyTransfer_M09274
import P.IdealConditionHolds_M07310
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.PrimeIdealDerivations
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A RankedValueSpace.BoundedLieFiltration IsHypersurfacePresentation IsLocalRing
open Ideal (mem_span_singleton)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Lie (ProductFieldAutomorphism)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
theorem weighted_basis_bound_1 : weighted_basis_bound_spec (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun p _ _ H _ _ _ => ∀ (A : Type) [CommRing A], comm_ring_condition p A → growth_subalgebra.PairedRepresentationBounds H A := fun _ _ H s =>
  ⟨(scaled_mul_mem_filtration H.L ℤ).det.natAbs + 3, by omega, fun _ p _ hp c _ A _ P => s.g_of_lefschetz_and_symmetric_operators le_rfl (by
    obtain ⟨u, v, e⟩ : IsCoprime (p : A) _ := Nat.Coprime.cast (hp.coprime_iff_not_dvd.2 fun d => (hp.dvd_factorial.1 d).not_gt c)
    exact isUnit_of_mul_isUnit_right (is_unit_of_congruent P.2 isUnit_one (b := v * _) ⟨-u, by linear_combination e⟩))⟩
section
variable {n l : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {A W : Type} [CommRing A] [CommRing W] {σ : W →+* W} {g g' : transform_compatible n W}
variable (γ : growth_subalgebra.PairedRepresentationBounds H W) (h : g ∈ satisfies_polynomial_system H μ σ)
include γ h
end
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] (e : RationalMatrixAlgebraConditions D 𝒞 p)
def uniform_prime_condition_1 {h_arg_7954 : ℕ} {h_arg_7919 : PolynomialMethods.Y.BoundedCoefficientFamily} {Q : ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime], RationalMatrixAlgebraConditions D C p → ℕ → Prop} (_ : uniform_prime_matrix_condition_1 (h_arg_2719 := h_arg_7954) (Sₜ := h_arg_7919) Q) : Prop := ∃ c, Q e c
structure BasisEvaluationLaws : Prop where
  exists_bounded_degree_coefficients : automorphic_norm_condition_1
  eval_sum_smul_basis : analytic_polynomial_family_condition_2
  sum_range_double_even_odd : translation_integral_polynomial_condition
  el : polynomial_integrality_principle
  eps : mv_polynomial_integrality_condition_1
  ring_criterion_of_congruent_lifts : prime_integrality_condition_2
  exists_filtered_evaluation : ideal_representation_condition
  nb : valuation_polynomial_hypothesis_2
  span : exists_compatible_power_series_amalgamation
structure PrimeRepresentationBounds (𝔥 : BasisEvaluationLaws) : Prop where
  h3 : 3 < p
  g_of_lefschetz_and_symmetric_operators : growth_subalgebra.PairedRepresentationBounds e.H e.W
  fb : uniform_prime_condition_1 e (local_ideal_estimate (weighted_basis_reduction finite_scale_index.SelfAdjointLieProjection.ideal_condition_holds))
  ring_criterion_of_congruent_lifts : uniform_prime_condition_1 e 𝔥.ring_criterion_of_congruent_lifts
  exists_filtered_evaluation : uniform_prime_condition_1 e (local_ideal_estimate (weighted_basis_reduction 𝔥.exists_filtered_evaluation))
  nb : uniform_prime_condition_1 e 𝔥.nb
  span : uniform_prime_condition_1 e 𝔥.span
theorem eventual_prime_determinant_bound (𝔥 : BasisEvaluationLaws) : uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 8)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e _ => PrimeRepresentationBounds e 𝔥 := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up (
  bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction weighted_basis_bound_1)) <| bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction finite_scale_index.SelfAdjointLieProjection.ideal_condition_holds)) <| bounded_coeff_family_transfer 𝔥.ring_criterion_of_congruent_lifts <| bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction 𝔥.exists_filtered_evaluation)) <| bounded_coeff_family_transfer 𝔥.nb <| bounded_coeff_family_transfer 𝔥.span <|
    prime_reduction_of_matrix_case fun _ _ p _ e _ h3 _ a _ b _ c _ d _ f _ g => ⟨h3, g _ (𝔥.exists_bounded_degree_coefficients.2 p e.toLoc).2.1, ⟨0, f⟩, ⟨0, d⟩, ⟨0, c⟩, ⟨0, b⟩, ⟨0, a⟩⟩)
variable {e} {k : ℕ} {J J' : PrimeToLevelData e k} {z : J.U.S →+* e.W} {z' : J'.U.S →+* e.W} {α β : transform_compatible D.n ℚ} {y : complex_coordinate_condition D.n ℝ} {E E' E₀ : OrthogonalTripotentDecomposition e}
  {g g' c h s : valuation_polynomial_data_1 e} {𝔥 : BasisEvaluationLaws}
namespace PrimeRepresentationBounds
open finite_scale_index.period_coordinate_list.PrimeIdealDerivations.PrimeAdicLiftingHypotheses
variable (κ : PrimeRepresentationBounds e 𝔥) {A : Type} [CommRing A] {φ : A →+* A}
include κ
theorem coordinate_weight : FourierJacobiConditions p e.W := exists_nonarchimedean_approximation 𝔥.exists_bounded_degree_coefficients e.toLoc
theorem affine_lie_morphism_of_torsion_fixed : Lift p e.valuation_ring_endomorphism := (𝔥.exists_bounded_degree_coefficients.2 p e.toLoc).2.2.2.1
theorem ana_101 : p ≠ 2 := by have := κ.h3; omega
theorem projective_chart_valuation_estimate (J : PrimeToLevelData e k) : (e.exi_103 J.a J.φ).AffineRelationSystem p e.H e.μ ⊤ := let ⟨_, h⟩ := κ.ring_criterion_of_congruent_lifts; ((h _ _ J.ha).2 _ J.affine_lie_morphism_of_torsion_fixed).1
variable (P : comm_ring_condition p A) (l : Lift p φ)
include P l
theorem ex {R : Type} [CommRing R] {a : ScaledLaurentMonomialData e.s.N e.s.m R} (o : a.AffineRelationSystem p e.H e.μ ⊤) (x : R →+* A) :
    (∃ G, ControlledFiberMap p e.H a φ x G) ∧ ∀ G, ControlledFiberMap p e.H a φ x G → differential_family_bound p e.H e.μ ⊤ G :=
  let ⟨_, h⟩ := κ.fb
  (h _ _ a o A φ x P l).imp (·.exists) fun h G b => (h G b).1
variable {v : J.U.S →+* A} {G G' ε : transform_compatible e.s.N A} (b : ControlledFiberMap p e.H (e.exi_103 J.a J.φ) φ (v.comp J.I.x) G) (u : IsUnit ε) (f : RingBifiltration e.H e.μ ε)
  (t : WeightFiltrationSplitting p e.H e.μ k G') (o : com_120 φ G G' ε)
include b u f t o
theorem adjoint_commutator_estimate : com_120 φ G (J.I.c.G.map v) (J.I.e.map v) :=
  let ⟨_, h⟩ := κ.exists_filtered_evaluation
  compatible_matrix_locus_map κ.coordinate_weight.1 P κ.ana_101 (κ.projective_chart_valuation_estimate J) J.I b ((((h _ _ _ (κ.projective_chart_valuation_estimate J) _ rfl _ J.U κ.coordinate_weight κ.affine_lie_morphism_of_torsion_fixed).2 k J.I).2 A φ v G P l b).1 (bifiltration_of_compatible u f (bifiltration_of_weight_splitting t) o))
theorem weierstrass_invariants_and_torsion_mem (q : (differential_lie_comparison_reindex p A).IsPrime) : ∃ x : transform_compatible _ (ZMod (p ^ k)), val_166 p k (J.I.e.map v) (finite_type_countable_fibre_relations A x * ε) :=
  (germ_rigidity_of_local_constancy κ.coordinate_weight.1 P l (functional_vanishes_on_subspace e.toHomogeneousMonomialCircuit) q t (weight_splitting_map v J.I.ok.2.2) (exists_leibniz_correction (induced_homology_map J.I.fr.2.1 v) (exists_nonzero_product_inv_mem f (dyadic_weighted_fiber_estimate u)))
    (comparison_trans (relation_inv u o) (κ.adjoint_commutator_estimate P l b u f t o))).imp fun _ h =>
      valuation_endomorphism_trans (valuation_endomorphism_of_eq (nonsing_inv_mul_cancel_right _ _ (dyadic_weighted_fiber_estimate u)).symm) (valuation_condition_mul_right ε h)
omit P l b u f t o
theorem trans (s : z ∈ J.U.FilteredRationalSection) (s' : z' ∈ J'.U.FilteredRationalSection) (hβ : int_102 D p β) (on : J.power_series_evaluation_condition z y E) (finset_condition_4 : J'.power_series_evaluation_condition z' (trdeg_of_independent_coordinate_polynomials β y) E')
    (hc : E' * intermediate_field_of_polynomial_hypotheses β = bounded_weighted_family_estimate e c * E) (hh : val_166 p k (J'.I.e.map z' * c) (h * J.I.e.map z)) (hg : val_166 p k (h * g) g')
    (L : LocalMatrixAlgebraData J.U (compatible_ring_homs J.I E₀ g) z) : LocalMatrixAlgebraData J'.U (compatible_ring_homs J'.I E₀ g') z' := by
  obtain ⟨_, sp⟩ := κ.span
  obtain ⟨_, n⟩ := κ.nb
  obtain ⟨_, arithmetic_analytic_parametrization_base_change⟩ := κ.ring_criterion_of_congruent_lifts
  obtain ⟨_, cn⟩ := κ.exists_filtered_evaluation
  obtain ⟨M, scaled_observable_family, -, b, hb, η, g₁, η', g₂, E₁, T, π, ρ, x, w, ws, o, o', hπ, mollify_support_and_fderiv, h_loc_10028, t1, t2, h_arg_13056, h_arg_3261, rfl, rfl, h_loc_3098⟩ :=
    (sp _ J.scaled_observable_family _ J.ha _ J'.scaled_observable_family _ J'.ha).2 β _ _ _ _ y E E' z s z' s' hβ J.nb J'.nb on finset_condition_4 1 (Nat.coprime_one_left p)
  have nb : ∀ v : T.S →+* e.w.V, v.comp T.j = e.ι → ∃ y E, b.power_series_evaluation_condition (v.comp x) y E := fun v j => b.ex _ _ _ _ h_loc_3098 fun r d => by
    obtain ⟨t, u⟩ := ((n M scaled_observable_family b hb).1 r d).2 T.S T.j x T.pad mollify_support_and_fderiv
    exact (congrArg v u).symm.trans ((DFunLike.congr_fun j t).trans (congrArg e.ι ((DFunLike.congr_fun ws t).symm.trans (congrArg w u))))
  obtain ⟨-, ⟨u1, -⟩, f1, -, c1, -⟩ := (sp M scaled_observable_family b hb _ J.scaled_observable_family _ J.ha).1 η g₁ 1 ⟨T.S, T.j, x ∘ b.t, T.pad, t2⟩ x (intertwining_of_weighted_pullback orbit_approximation_even_scale) o ⟨fun _ => rfl, nb⟩
  obtain ⟨-, ⟨mem_subfield_of_algebraic_sequence, -⟩, f2, -, c2, -⟩ := (sp M scaled_observable_family b hb _ J'.scaled_observable_family _ J'.ha).1 η' g₂ β ⟨T.S, T.j, x ∘ b.t, T.pad, t2⟩ x hβ o' ⟨fun _ => rfl, nb⟩
  obtain ⟨I, -, ist_101, ite_101, -⟩ := ((cn _ _ _ (κ.projective_chart_valuation_estimate J) _ rfl _ J.U κ.coordinate_weight κ.affine_lie_morphism_of_torsion_fixed).2 k J.I).1 T π hπ
  obtain ⟨G, fb, c0⟩ := I.fr.2.2.2
  have affine_lie_morphism_of_torsion_fixed := I.ok.1.pad.2
  obtain ⟨⟨ψ, h_loc_24435⟩, ok⟩ := arithmetic_analytic_parametrization_base_change _ b hb
  obtain ⟨G₁, h_arg_2231⟩ := (κ.ex T.pad affine_lie_morphism_of_torsion_fixed (ok ψ h_loc_24435).1 x).1
  obtain ⟨G₂, h_arg_12057⟩ := (κ.ex T.pad affine_lie_morphism_of_torsion_fixed (κ.projective_chart_valuation_estimate J') (ρ.comp J'.I.x)).1
  replace c1 : com_120 I.c.φ G₁ G (g₁.1.map x) := c1 _ _ (.id _) _ _ T.pad affine_lie_morphism_of_torsion_fixed ⟨ψ, h_loc_24435, h_arg_2231⟩ ⟨_, J.affine_lie_morphism_of_torsion_fixed, by
    rw [ist_101, ← h_arg_13056] at fb; exact fb⟩
  replace c2 : com_120 I.c.φ G₁ G₂ (g₂.1.map x) := c2 _ _ (.id _) _ _ T.pad affine_lie_morphism_of_torsion_fixed ⟨ψ, h_loc_24435, h_arg_2231⟩ ⟨_, J'.affine_lie_morphism_of_torsion_fixed, by
    rw [← h_arg_3261] at h_arg_12057; exact h_arg_12057⟩
  replace mem_subfield_of_algebraic_sequence : IsUnit (g₂.1.map x) := mem_subfield_of_algebraic_sequence
  obtain ⟨m, hm⟩ := κ.weierstrass_invariants_and_torsion_mem T.pad affine_lie_morphism_of_torsion_fixed h_arg_12057 ((I.fr.1.1.1.mul u1).mul (isUnit_nonsing_inv_iff.2 mem_subfield_of_algebraic_sequence))
    (exists_leibniz_correction (exists_leibniz_correction I.fr.2.1 f1) (exists_nonzero_product_inv_mem f2 (dyadic_weighted_fiber_estimate mem_subfield_of_algebraic_sequence))) I.ok.2.2 (comparison_trans (relation_inv mem_subfield_of_algebraic_sequence c2) (comparison_trans c1 c0)) mollify_support_and_fderiv
  have definable_formula_exists_arrays := nonsing_inv_mul_cancel_right _ (g₁.1.map x) (dyadic_weighted_fiber_estimate mem_subfield_of_algebraic_sequence)
  rw [mul_assoc I.e, ite_101] at hm
  generalize g₁.1.map x * (g₂.1.map x)⁻¹ = q at hm definable_formula_exists_arrays
  have ev : ∀ v : T.S →+* e.W, val_166 p k (J'.I.e.map (v.comp ρ)) (finite_type_countable_fibre_relations _ m * (J.I.e.map (v.comp π) * q.map v)) := fun v => by
    have := map_derivation_matrix_eq_sum_1 v hm
    rwa [Matrix.map_mul, Matrix.map_mul, map_integral_matrix] at this
  have pt : ∀ (v : T.S →+* e.W) y E, b.power_series_evaluation_condition ((e.ι.comp v).comp x) y E → ∃ F F', J.power_series_evaluation_condition (v.comp π) y F ∧ J'.power_series_evaluation_condition (v.comp ρ) (trdeg_of_independent_coordinate_polynomials β y) F' ∧
      bounded_weighted_family_estimate e (q.map v) * (F' * intermediate_field_of_polynomial_hypotheses β) = F := fun v y E a => by
    obtain ⟨F, a1, a2⟩ := exists_intertwining_lift κ.h3 (Dvd.intro M rfl) o a
    obtain ⟨F', a3, le_one_sub_inv_mul⟩ := exists_intertwining_lift κ.h3 (Dvd.intro M rfl) o' a
    rw [RingHom.comp_assoc, h_arg_13056, trace_one_ne_zero_of_finite_extension] at a1
    rw [RingHom.comp_assoc, h_arg_3261] at a3
    rw [transform_single_one, Matrix.mul_one] at a2
    refine ⟨F, F', a1, a3, ?_⟩
    rw [a2, le_one_sub_inv_mul, ← Matrix.mul_assoc]
    exact congrArg (· * E) ((action_mul_apply _ ((g₂.1.map x).map v)).symm.trans (by rw [← Matrix.map_mul, definable_formula_exists_arrays]; rfl))
  obtain ⟨F, F', a1, a2, a3⟩ := pt w _ _ h_loc_3098
  rw [power_series_evaluation_unique κ.h3 (Dvd.intro _ rfl) a1 on, power_series_evaluation_unique κ.h3 (Dvd.intro _ rfl) a2 finset_condition_4, hc, ← Matrix.mul_assoc, ← action_mul_apply] at a3
  have m1 : val_166 p k (finite_type_countable_fibre_relations _ m) h := by
    have := valuation_condition_mul_right (J.I.e.map (w.comp π))⁻¹ (valuation_endomorphism_trans (valuation_endomorphism_condition_symm (valuation_condition_mul_right c (ev w))) hh)
    rwa [mul_assoc _ _ c, mul_assoc _ _ c, eq_of_weighted_matrix_eq (mul_right_cancel_of_evaluation on (a3.trans (by rw [weighted_estimate_one, Matrix.one_mul]))), mul_one,
      mul_nonsing_inv_cancel_right _ _ (J.bounded_doubled_coordinates _), mul_nonsing_inv_cancel_right _ _ (J.bounded_doubled_coordinates _)] at this
  refine push κ.coordinate_weight 𝔥.eval_sum_smul_basis 𝔥.sum_range_double_even_odd (V := ⟨T.S, T.j, ρ ∘ J'.U.t, T.pad, t1⟩) ⟨h_loc_10028, fun _ => rfl⟩ mollify_support_and_fderiv ?_ (pull κ.coordinate_weight 𝔥.eval_sum_smul_basis 𝔥.sum_range_double_even_odd hπ L)
  rintro (v : T.S →+* e.W) (s : v.comp T.j = _) ⟨-, β₀, E₂, ε, b₀, h_loc_11235, e₂, c₂⟩
  obtain ⟨y₂, E₃, h_loc_22367⟩ := nb (e.ι.comp v) (by rw [RingHom.comp_assoc, s, RingHom.comp_id])
  obtain ⟨F, F', a1, a2, a3⟩ := pt v _ _ h_loc_22367
  obtain ⟨γ, hγ, rfl, e₄⟩ := ((J.a.fr _ _ _ h_loc_11235).2.2 _ _).1 a1
  refine ⟨(congrArg v.comp h_loc_10028).trans s, β * (inv_height_bound_iff_mul_mem γ * β₀), F', ε * q.map v, projection_mul_vec_2 hβ (projection_mul_vec_2 (intertwining_of_weighted_pullback (exists_intertwining_congruence_element hγ)) b₀), by
    rwa [action_iff_mul_action, action_iff_mul_action, matrix_action_eq_arithmetic_action], ?_, valuation_endomorphism_trans (ev v) (valuation_endomorphism_trans (valuation_condition_mul_right _ m1) (valuation_endomorphism_trans (valuation_condition_mul_left h (valuation_condition_mul_right _ c₂)) ?_))⟩
  · rw [← e₂, ← e₄, ← a3, ← complex_matrix_eq_int_cast, action_mul_apply, matrix_lift_mul_2, matrix_lift_mul_2]
    simp only [Matrix.mul_assoc]
  rw [mul_assoc g, ← mul_assoc h]
  exact valuation_condition_mul_right _ hg
end PrimeRepresentationBounds
end finite_scale_index.period_coordinate_list.PrimeIdealDerivations
