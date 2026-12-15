import P.FiniteReductionBounds_M98954
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.PrimeIntegralCondition_M23623
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.A
open Matrix IsHypersurfacePresentation K
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses GermExpressionBound admissible_real_coordinates AnalyticLocalSection)
section
variable {n l m : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
end
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p} {P Q P' Q' : WittCoordinateLift e} {y y' : complex_coordinate_condition D.n ℝ}
  {a u η : transform_compatible D.n (EventuallyRingHom p)} {c : AnalyticLocalSection e.w C e.s 3} {h : transform_compatible e.s.N ℂ} {τ τ₂ : ℂ ≃+* ℂ} {τ' τ₂' : e.w.V →+* e.w.V}
variable (h3 : 3 < p) (fn : galois_level_hom_compatibility) (G : PairedRepresentationBounds e τ τ')
include h3 fn G
omit h3 fn G
theorem integral_prime_of_field_condition (grp : integral_prime_condition) (fn : galois_level_hom_compatibility) : level_correspondence_transport_by_sigma_pow := fun D C g complexity_select_option => by
  obtain ⟨c1, -, grp⟩ := grp D C g complexity_select_option
  refine ⟨c1 + 3, by omega, fun p _ e he hc f P => ?_⟩
  obtain ⟨-, G2, assemble_complex_blocks, level_subgroup, -⟩ := grp p e he (by omega)
  have h3 : 3 < p := by omega
  obtain ⟨⟨_, G'⟩, G⟩ := local_pair_derivative_formula h3 fn level_subgroup
  obtain ⟨τ', G⟩ := G f
  have co : ∀ (f : ℕ) a, ((e.σ ^ f : e.K ≃+* e.K) a : ℂ) = (e.v.σ ^ f : ℂ ≃+* ℂ) a := fun f a => by
    induction f with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ f ih => rw [pow_succ', pow_succ']; exact (e.hK.1 _).trans (congrArg e.v.σ ih)
  exact ⟨fun c x h u => (exists_rational_local_matrix_data h3 fn G u).imp fun _ t => t.1, fun P' s => ⟨fun Q Q' s' =>
    ⟨local_matrix_data_unique h3 fn G s s', compatible_valuations_transport h3 fn G s s', rational_matrix_point_transport h3 fn G s s'⟩, fun η g => local_data_congruent_factor h3 fn G (translated_norm_of_decomposition assemble_complex_blocks) s (G2 g),
    local_data_adjoin_fraction s _ (co f), fun P'' s' => by rw [pow_succ']; exact rational_local_data_trans h3 fn G G' s s', fun h b => compatible_level_correspondences_map h3 fn G s _ (co f) fun a =>
      RingEquiv.congr_fun ((pow_succ e.σ f).symm.trans (pow_succ' e.σ f)) a⟩⟩
end finite_scale_index.RankedValueSpace.A
