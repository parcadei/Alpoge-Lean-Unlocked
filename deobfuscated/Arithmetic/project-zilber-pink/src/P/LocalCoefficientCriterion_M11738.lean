import P.ExistsRingMapsWithNilpotentImages_M28900
import P.ExistsBoundedAnnihilatorOfAeval_M86607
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
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le)
open growth_subalgebra.ValuedPolynomialModules (map_mem_of_maps_to_subring)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {L M N N' d : ℕ} {r : BoundedProductRing e.toLoc} {𝔞 : period_map_absolute_value_bound r N}
  {P P' Q Q' : WittCoordinateLift e} {A B : Type} [CommRing A] [CommRing B] {Γ Γ' : transform_compatible e.s.N A}
theorem local_coefficient_criterion (k : local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 4)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) PrimeAdicLiftingHypotheses) (aut : growth_subalgebra.valuative_ideal_condition) : local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 5)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) satisfies_local_ideal_condition := finite_scale_index.RankedValueSpace.X.local_coefficient_condition.up ( (k.eve_100 ((valuation_ideal_reduction aut).eve_100 (valuation_ideal_reduction growth_subalgebra.ring_matrix_property))).mono
  fun e ⟨κ, ⟨c, l, 𝒟, _, u⟩, _, l', v⟩ k a m => by
  let j := e.K.subtype.comp e.W.subtype
  have o := affine_relation_system_of_lt_prime (e := e) κ.exists_bounded_degree_coefficients l (A := ⊤) (.id _) fun _ => trivial
  have t : IsUnit (2 : e.W) := .of_mul_eq_one_right _ (κ.g_of_lefschetz_and_symmetric_operators κ.ad_mul_vec_decomposition).exists_rescaled_parameter_bounds
  have w := u _ o
  have w' := u ℂ (affine_relation_system_of_lt_prime κ.exists_bounded_degree_coefficients l j fun _ => trivial)
  rw [(v _ ⊤ (affine_relation_system_of_lt_prime κ.exists_bounded_degree_coefficients l' (.id e.W) fun _ => trivial)).1] at w
  rw [(v _ ⊤ (affine_relation_system_of_lt_prime κ.exists_bounded_degree_coefficients l' j fun _ => trivial)).1] at w'
  clear u v
  obtain ⟨δ, ⟨h, k₀, m₀, s⟩, -⟩ := (w k).1 a
  obtain ⟨δ', ⟨h', k₁, m₁, s'⟩, -⟩ := (w 1).1 (one_action_witt_lift (Λ := ⊤)).1
  have q : ∀ {δ : transform_compatible e.s.N ℤ} {k k₀ : transform_compatible e.s.N e.W}, (c.factorial : e.W) • k = δ.map Int.cast * k₀ →
      (c.factorial : ℂ) • k.map j = δ.map Int.cast * k₀.map j := fun {δ k k₀} s => by
    have := (congrArg (·.map j) s).trans Matrix.map_mul
    convert this using 2 <;> ext <;> simp
  obtain rfl := ((w' (k.map j)).1 (map_aeval_matrix (Λ := ⊤) ⟨a, fun _ _ _ => trivial⟩ j).1).unique ⟨h, _, map_mem_of_maps_to_subring j t (fun _ _ => trivial) m₀, q s⟩
    ⟨h', _, mul_mem (map_mem_of_maps_to_subring j t (fun _ _ => trivial) m₁) m, by
      rw [← mul_assoc, ← q s', Matrix.map_one _ (map_zero j) (map_one j), smul_mul_assoc, one_mul]; rfl⟩
  obtain ⟨-, -, k₂, m₂, i⟩ := κ.rel _ ⊤ (.id _) (fun _ => trivial) k₁ m₁
  obtain ⟨b, -, o⟩ := o
  rw [← mul_one (δ.map _), ← i, ← mul_assoc, ← s', smul_mul_assoc, smul_mul_assoc, one_mul] at s
  exact smul_cancel_of_regular (IsUnit.of_mul_eq_one_right _ o).isRegular s ▸ mul_mem m₂ m₀)
namespace PrimeAdicLiftingHypotheses
variable (κ : PrimeAdicLiftingHypotheses e)
include κ
variable (prime_ideal_compatibility_holds : rational_matrix_algebra_condition e)
include prime_ideal_compatibility_holds
end PrimeAdicLiftingHypotheses
theorem adic_lifting_of_prime_integrality (κ : PrimeAdicLiftingHypotheses e) (integral_prime_property_1 : local_coefficient_scale_condition (rfl : prime_integrality_condition = local_coefficient_condition (h_arg_2719 := _) (Sₜ := _) _) e) (s : 𝔞.RationalBoxApproximation P Q) {g} (u : g ∈ growth_subalgebra.G e.H ⊤ ⊤) :
    ∃ 𝔟 : period_map_absolute_value_bound r N, 𝔟.b = g * 𝔞.b * (g.map e.σ)⁻¹ ∧ 𝔟.h' = g * 𝔞.h' ∧ 𝔟.RationalBoxApproximation (P.exists_fraction_of_adjoin_eq g) (Q.exists_fraction_of_adjoin_eq g) := by
  have w : ∀ h G, e.CompatibleLieCongruences ⊤ 𝔞.b h G → e.CompatibleLieCongruences ⊤ (g * 𝔞.b * (g.map e.σ)⁻¹) (g * h) G := fun h G w => ⟨mul_mem u w.1, w.2.1,
    (congrArg (· * _) (twisted_iterate_conjugate κ u 1)).trans ((mul_assoc _ _ _).trans ((congrArg (g * ·) w.2.2).trans (mul_smul_comm _ _ _)))⟩
  have f : ∀ P h, DifferentialGeneratingSystem P h 𝔞.b → DifferentialGeneratingSystem (P.exists_fraction_of_adjoin_eq g) (g * h) (g * 𝔞.b * (g.map e.σ)⁻¹) := fun P h ⟨k, m, t, v⟩ =>
    ⟨k, m, t, (mul_assoc g h k).symm ▸ (integral_prime_property_1.2 P _ _ v).2.2.2.1 g u⟩
  obtain ⟨G₀, G₀', γ, h1, h2, h3, h4⟩ := 𝔞.ok
  refine ⟨⟨_, g * 𝔞.h, _, 𝔞.G, 𝔞.G', 𝔞.Γ, G₀, G₀', γ, w _ _ h1, w _ _ h2, by rw [mul_assoc, h3, mul_smul_comm], h4⟩, rfl, rfl,
    f _ _ s.1, (twisted_iterate_conjugate κ u N).symm ▸ f _ _ s.2.1, fun M c => ?_⟩
  obtain ⟨P', Q', a, a', x, x', t, t', g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, z, k, z', k', polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups, T, T', l⟩ := s.2.2 M c
  exact ⟨_, _, a, a', x, x', monic_plane_model_of_generators t g, monic_plane_model_of_generators t' g, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, z, k, z', k', polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups, ⟨T.1, weierstrass_coordinates_mul T.2 g⟩,
    ⟨T'.1, (twisted_iterate_conjugate κ u N).symm ▸ weierstrass_coordinates_mul T'.2 g⟩, l⟩
end finite_scale_index.RankedValueSpace.X
