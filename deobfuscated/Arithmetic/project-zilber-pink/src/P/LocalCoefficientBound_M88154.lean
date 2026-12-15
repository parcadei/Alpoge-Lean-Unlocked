import P.IntertwiningOperatorComparison_M23441
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.FieldPolynomialOfContinuity_M76979
import P.MemGrowthSubalgebraOfGeneratingSystem_M75325
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.X
open Matrix IsHypersurfacePresentation K BoundedLieFiltration IsLocalRing MvPowerSeries
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses AnalyticLocalSection Over)
section
variable {n l p : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {μ : Fin l → ℤ} {A B : Type} [CommRing A] [CommRing B] {X' Y G G₁ k : transform_compatible n A}
end
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p}
theorem local_coefficient_bound (k : local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 4)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) PrimeAdicLiftingHypotheses) (prime_ideal_criterion : prime_ideal_condition_5) (ideal_bound_of_congruent_lifts : ideal_matrix_condition_2) : local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 5)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) AdicRelationLifting := finite_scale_index.RankedValueSpace.X.local_coefficient_condition.up ( (k.eve_100 ((weighted_basis_bound_transfer_1 ideal_bound_of_congruent_lifts).eve_100 (weighted_basis_bound_transfer_1 (ring_condition_of_prime_ideal_1 prime_ideal_criterion)))).mono
  fun _ ⟨κ, ⟨_, v⟩, _, u⟩ => ⟨κ, prime_ideal_criterion, v, fun r N 𝔞 => let ⟨_, _, _, w, w', _, s, t, _⟩ := 𝔞.ok
    let ⟨h1, h2, h3, _⟩ := (u _ _ N _ _ _ κ.ad_mul_vec_decomposition s).2.2 1 _ _ _ _ r.exists_uniform_valuation_bound_of_is_algebraic.1 t; ⟨h1, h2 ▸ w, h3 ▸ w'⟩⟩)
variable {L L' N d : ℕ} {r : BoundedProductRing e.toLoc} {𝔞 : period_map_absolute_value_bound r N} {P P' Q Q' : WittCoordinateLift e}
namespace AdicRelationLifting
variable (κ : AdicRelationLifting e)
include κ
section
variable {a : AnalyticLocalSection e.w 𝒞 e.s L} (ha : a ∈ e.𝒜 L) {G k : transform_compatible e.s.N (BasePointFreeForms 1 e.W)} {f : a.R →+* BasePointFreeForms 1 e.W}
include ha
end
variable {a a' c : AnalyticLocalSection e.w 𝒞 e.s (3 * L)} {x : a.R →+* e.W} {x' : a'.R →+* e.W}
theorem prime_ideal_condition_eq_local (prime_ideal_condition_of_lifting : local_coefficient_scale_condition (rfl : subspace_weight_transfer = local_coefficient_condition (h_arg_2719 := _) (Sₜ := _) _) e) (cp : L.Coprime p) (hc : c ∈ e.𝒜 _) {η g x'' E} (o : Over c a' η g 1)
    (w : c.power_series_evaluation_condition (e.ι.comp x'') Q.y E) (s : 𝔞.SiegelGeneratorStep a a' x (x''.comp η) P Q) : 𝔞.SiegelGeneratorStep a c x x'' P Q := by
  obtain ⟨ha, ha', ad_commutes_with_local_operators, mQ, f, k, f', k', rfl, e', T, ⟨F', W'⟩, z, Y, t, ψ⟩ := s
  have c1 := Nat.coprime_one_left p
  have exi_119 := dvd_mul_right 3 L
  have wn := eventually_comap_eq (κ.exists_primitive_element_over_basis r N 𝔞).1.wn.2 (r.φ₁ ^ N : _ →+* _)
  have fixed_subfield := matrix_endomorphism_map F' constantCoeff (constant_coeff_commutes_with_lift r)
  rw [e'] at fixed_subfield W'
  obtain ⟨⟨f₁, k₁⟩, ⟨F₁, rfl, e₁⟩, -⟩ := κ.intertwining_operator_comparison (r := r) hc wn ((κ.matrix_condition_mul_iff hc κ.ad_mul_vec_decomposition κ.has_lift ha' c1 orbit_approximation_even_scale o).2 fixed_subfield)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((κ.intertwining_operator_comparison ha' wn fixed_subfield).unique (y₁ := (_, _)) (y₂ := (_, _))
    ⟨κ.matrix_condition_comp hc κ.pS (κ.lift_of_bounded_product r) ha' c1 orbit_approximation_even_scale o F₁, rfl, Matrix.map_mul.trans ((congrArg (· * _) e₁).trans
      ((mul_assoc _ _ _).trans ((congrArg _ (map_mul_inv_eq_one _)).trans (mul_one _))))⟩ ⟨F', e', rfl⟩)
  have pd := κ.deriv_eval_eq_sum_linear_coeff_mul_deriv r.matrix_bound_of_embedding_weights.1
  obtain ⟨z, m, rfl⟩ := κ.field_product_uniform_bound hc (x := r.ι.comp f₁) pd ha' o (t (.id _)).1
  obtain ⟨Y₁, t₁⟩ := κ.exists_unique_self_adjoint_projection hc pd m
  obtain rfl := κ.matrix_lift_unique_1 ha' pd (t (.id _)).1 (κ.matrix_lift_change_basis hc pd m ha' o t₁) t
  obtain ⟨_, _, _, -, -, -, -, -, hs, -⟩ := 𝔞.ok
  obtain ⟨G₁, fr, u⟩ := κ.exists_lift_with_unit ha T.1 hs
  refine ⟨ha, hc, ad_commutes_with_local_operators, mQ, f, k, f₁, k₁, rfl, rfl, T, ⟨F₁, e₁ ▸ weierstrass_coordinates_mul_map κ.binary_cubic_covariant_holds exi_119 exi_119 o w W'⟩, z, Y₁, t₁,
    prime_ideal_condition_of_lifting L cp a ha _ _ _ (matrix_bound_of_embedding_weights r) N a' ha' c hc η g _ _ G₁ z _ o fr u (κ.thi_100 hc w pd m) ?_⟩
  convert ψ using 1
  have i := map_inv_mul_eq_one (g := g) (r.ι.comp f₁)
  simp only [Matrix.mul_inv_rev, inv_eq_left_inv (map_mul_inv_eq_one (g := g) f₁), Matrix.map_mul, mul_assoc]
  exact congrArg (fun M => g.1.map z * (Y₁ * M)) ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) i).trans (one_mul _))).symm
end AdicRelationLifting
end finite_scale_index.RankedValueSpace.X
