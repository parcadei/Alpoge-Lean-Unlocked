import P.WeightedIrreducibilityBounds_M79516
import P.DistLeOfRareResidueError_M21189
import P.ExistsCongruentLiftOfSmallCoordinates_M63005
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration PowerSeries

namespace projections_preserve_neg_eigenspace
variable {n l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A : Type} [CommRing A] {Z : complex_coordinate_condition n A}
theorem exists_double_option_extension (G : PairedRepresentationBounds H μ A) (t : ad H.L A Z ^ 3 = 0) : ex H (-Z) * ex H Z = 1 := by
  rw [pow_three] at t
  simp only [ex, L.ad_neg_2, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, neg_mul, mul_neg,
    neg_neg, t, mul_zero, smul_zero, neg_zero, add_zero]
  linear_combination (norm := module) G.exists_rescaled_parameter_bounds • (ad H.L A Z * ad H.L A Z)
theorem exists_det_one_parameters (G : PairedRepresentationBounds H μ A) (t : ad H.L A Z ^ 3 = 0) (z : valuation_tuple_equivalent H Λ Z) : valuation_transform_condition H Λ (ex H Z) := by
  have s : GermExpressionBound H Λ (ad H.L A Z) := z.ad
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse (exists_double_option_extension G t)), fun x => ?_⟩,
    ((diagonal_germ_bound (H := H) (S := Λ) Λ.zero_mem _).add s).add (GermExpressionBound.smul (sq (ad H.L A Z) ▸ s.mul s fun _ s _ t => Λ.add_mem s t) _)⟩
  rw [pow_three] at t
  have e := congrArg (fun M => ad H.L A (M *ᵥ x)) t
  simp only [← mulVec_mulVec, L.ad_mul_vec_eq_commutator, zero_mulVec, L.ad_zero_2] at e
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, L.ad_add_3, L.ad_smul_of_comm_ring, L.ad_mul_vec_eq_commutator]
  generalize ad H.L A Z = a at *
  generalize ad H.L A x = b at *
  have t' : ∀ X, a * (a * (a * X)) = 0 := fun X => by rw [← mul_assoc a a X, ← mul_assoc, t, zero_mul]
  simp only [mul_sub, sub_mul, mul_assoc, t, t', mul_zero] at e
  have e1 : a * (b * (a * a)) = a * (a * (b * a)) := smul_cancel_of_regular G.log_height_ratio_le.isRegular (by linear_combination (norm := module) (2 : A) • e)
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, t, t', e1,
    mul_zero, smul_zero, smul_sub, smul_add]
  linear_combination (norm := module) G.exists_rescaled_parameter_bounds • (a * (b * a) - b * (a * a))
end projections_preserve_neg_eigenspace

theorem projections_preserve_neg_eigenspace.map_coordinate_expansion {n l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {μ : Fin l → ℤ} {A B : Type} [CommRing A] [CommRing B] (G : PairedRepresentationBounds H μ A) (τ : A →+* B) (Z : complex_coordinate_condition n A) :
    (ex H Z).map τ = ex H (τ ∘ Z) := by
  have i : τ (Ring.inverse 2) = Ring.inverse 2 := left_inv_eq_right_inv (a := 2)
    (by rw [← map_ofNat τ 2, ← map_mul, G.exists_rescaled_parameter_bounds, map_one]) ((mul_comm _ _).trans (G.map τ).exists_rescaled_parameter_bounds)
  rw [ex, ex, map_matrix_ad, ← i]
  ext
  simp [sq, mul_apply, one_apply, apply_ite τ]

theorem projections_preserve_neg_eigenspace.derivation_eq_on_transcendence_basis {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (δ : Derivation A B B) (p : ℕ) :
    ∃ d : DualDerivationBasis B, (d : B → B) = δ ∧ d p = 0 := ⟨δ.restrictScalars ℤ, rfl, δ.map_natCast p⟩

theorem projections_preserve_neg_eigenspace.adic_descent_of_monomial_circuit (s : HomogeneousMonomialCircuit) {p m : ℕ} {A R : Type} [CommRing A] [IsAddTorsionFree A] [CommRing R] (hp : p.Prime) (projection_eq_of_bracket_eq_zero : 3 < p) (pd : comm_ring_condition p A)
    (g : ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → PairedRepresentationBounds s.H s.μ A) (a : ScaledLaurentMonomialData s.s.N m R) (x : R →+* A)
    (Z : complex_coordinate_condition s.s.N A) (ok : a.AffineRelationSystem p s.H s.μ ⊤) (t : ad s.H.L _ Z ^ 3 = 0) : ∃ ψ : R →+* A⟦X⟧, constantCoeff.comp ψ = x ∧
    (∀ c, (∀ i, a.d i c = 0) → ψ c = C (x c)) ∧ Com_101 s a.t a.A ψ ((p : A) • Z) ∧ ∀ ev : A⟦X⟧ →ₐ[A] A,
      ∃ Y, SelfAdjointLieProjection s.H a (Ideal.span {(p : A)}) x (ev.toRingHom.comp ψ) Y ∧ RingBifiltration s.H s.μ (Y * ex s.H ((ev X * p) • Z)) := by
  have pd' : comm_ring_condition p (PowerSeries A) := analytic_slice_decomposition.generic_point_degree_comparison pd
  have P := SelfAdjointLieProjection.bounded_matrix_comparison_of_odd_prime hp (by omega) pd
  have P' := SelfAdjointLieProjection.bounded_matrix_comparison_of_odd_prime hp (by omega) pd'
  have G := g _ _ pd.2 (Ideal.mem_span_singleton_self _)
  have G' := g _ _ pd'.2 (Ideal.mem_span_singleton_self _)
  have := pd'.2
  have o := SelfAdjointLieProjection.local_condition_of_mem_1 ok
  obtain ⟨ε, hε⟩ := ok.translated_coordinate_estimate
  have t' : ∀ u : PowerSeries A, ad s.H.L _ (u • (C ∘ Z)) ^ 3 = 0 := fun u => by
    rw [L.ad_smul_of_comm_ring, smul_pow, map_matrix_ad, ← RingHom.mapMatrix_apply, ← map_pow, t, map_zero, smul_zero]
  have cubic_parameter_bound := projections_preserve_neg_eigenspace.exists_double_option_extension G' (t' ((p : A⟦X⟧) * X))
  rw [← neg_smul] at cubic_parameter_bound
  obtain ⟨Z', ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩, -⟩ := G'.exists_unique_bifiltration_parameter P'.2.1 (IsAdicComplete.le_jacobson_bot _ P'.2.2.2.2.1) (projections_preserve_neg_eigenspace.exists_det_one_parameters (Λ := ⊤) G' (t' (-((p : A⟦X⟧) * X))) fun _ _ => trivial)
    (SelfAdjointLieProjection.low fun i j => by
      rw [ex, add_assoc, add_sub_cancel_left, L.ad_smul_of_comm_ring, smul_pow, ← mul_neg, sq]
      exact dvd_add ((dvd_mul_right _ _).mul_right _) ((((dvd_mul_right _ _).mul_right _).mul_right _).mul_left _))
  obtain ⟨ψ, ⟨dyadic_quadratic_valuation_bound, Y, mixed_anticommutator_eq_scaled_delta, y2⟩, -⟩ := o.split_frame_matrix_comparison hp P' G' ε hε (C.comp x) Z' map_zeta_ratio_inv_action
  have h_le_4472 : RingBifiltration s.H s.μ (Y * ex s.H (((p : A⟦X⟧) * X) • (C ∘ Z))) := ring_bifiltration_of_mul_right determinant_product_equations_of_fintype (by
    rw [det_mul]
    exact ((isUnit_det_of_right_inverse cubic_parameter_bound).mul (isUnit_det_of_left_inverse (G'.ex_mul_ex_eq_one_of_add_eq_zero (Λ := ⊤)
      (valuation_tuple_equivalent.smul (S := {v | v ⬝ᵥ s.μ = -1 ∧ v ∈ (⊤ : growth_subalgebra.IntegralLieBracketBasis _)}) map_zeta_ratio_inv_action _)))).isRegular) (by
      rwa [mul_assoc, ← mul_assoc (ex _ _), mul_eq_one_comm.1 cubic_parameter_bound, one_mul])
  have eval_eq_zero_of_aeval_eq_zero_of_indep : ∀ f : PowerSeries A →+* A, (∀ u, f (C u) = u) → SelfAdjointLieProjection s.H a (Ideal.span {(p : A)}) x (f.comp ψ) (Y.map f) ∧
      RingBifiltration s.H s.μ (Y.map f * ex s.H ((f X * p) • Z)) := fun f h => by
    have b := SelfAdjointLieProjection.self_adjoint_lie_projection_map_1 f (SelfAdjointLieProjection.witt_lift_of_coordinate_congruence f) mixed_anticommutator_eq_scaled_delta
    have d := induced_homology_map h_le_4472 f
    rw [show f.comp (C.comp x) = x from RingHom.ext fun r => h _] at b
    rw [Matrix.map_mul, projections_preserve_neg_eigenspace.map_coordinate_expansion G', show f ∘ _ = (f X * p) • Z from funext fun i => by simp [h, mul_comm]] at d
    exact ⟨b, d⟩
  have m0 : dist_le_of_observable_family_close (Ideal.span {(p : A)}) x x := fun _ => by rw [sub_self]; exact zero_mem _
  obtain ⟨Y₀, t0, u0⟩ := o.exists_unique_self_adjoint_projection hp P m0
  obtain rfl : Y₀ = 1 := (o.projection_congruent_one hp P m0 t0).1.1.1.mul_left_cancel ((u0 _ (o.lie_projection_comp hp P m0 t0 m0 t0)).trans (mul_one _).symm)
  obtain ⟨evr_100, blm_100⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep constantCoeff constantCoeff_C
  rw [constantCoeff_X, zero_mul, zero_smul] at blm_100
  have e0 : constantCoeff.comp ψ = x := (o.split_frame_matrix_comparison hp P G ε hε x 0 fun _ h => (h rfl).elim).unique ⟨evr_100.1, _, evr_100, by rwa [smul_zero]⟩
    ⟨m0, 1, t0, by rw [smul_zero, one_mul, show ex s.H 0 = 1 by simp [ex, L.ad_zero_2]]; exact complex_eigenspace_factorization.2 (diagonal_germ_bound (zero_mem _) _)⟩
  rw [e0] at evr_100
  obtain ⟨d, hd, d0⟩ := projections_preserve_neg_eigenspace.derivation_eq_on_transcendence_basis (derivative (R := A)) p
  refine ⟨ψ, e0, fun c h => derivative.ext (by
      rw [derivative_C, ← hd, o.value_direct_sum_ge_log_card (x := ψ) (Ideal.mem_span_singleton_self _) d c]; simp [h])
    (DFunLike.congr_fun e0 c), ⟨Y, u0 _ evr_100, ?_, ?_⟩, fun ev => ⟨_, eval_eq_zero_of_aeval_eq_zero_of_indep ev ev.commutes⟩⟩
  · convert h_le_4472 using 3
    funext i
    simp [mul_left_comm, mul_assoc]
  · have := o.differential_compatible_of_preserves_powers hp P' dyadic_quadratic_valuation_bound mixed_anticommutator_eq_scaled_delta (d := d) d0 (SelfAdjointLieProjection.derivation_mem_prime_span_pow d)
    rw [differential_transform_compatible, hd, Finset.sum_eq_zero fun j _ => by rw [RingHom.comp_apply, derivative_C, zero_smul], L.ad_zero_2, mul_zero,
      add_zero] at this
    exact this

theorem ideal_condition_of_automorphic_bound (exists_bounded_degree_coefficients : automorphic_norm_condition_1) : power_series_lift_of_ad_cube_eq_zero := fun s => by
  obtain ⟨c, c0, g⟩ := lie_word_functional_of_index_bounds s.hH.1
  refine ⟨c, c0, ?_⟩
  rintro p e rfl l R _
  obtain ⟨projection_eq_of_bracket_eq_zero, g⟩ := g p e.μ e.v.hp.1 l fun i => by
    have := e.hH.2.2 i
    have := (e.s.w i).2
    rw [abs_le]; omega
  exact projections_preserve_neg_eigenspace.adic_descent_of_monomial_circuit e.toHomogeneousMonomialCircuit e.v.hp.1 projection_eq_of_bracket_eq_zero (exists_bounded_degree_coefficients.2 p e).2.2.1 g
end finite_scale_index.PadicLieComparison
