import P.ExistsMultipleOfEigenvalueMem_M29692
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.BoundedCoeffFamilyTransfer_M09274
import P.EventualPrimeDeterminantBound_M26411
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.N
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration RankedValueSpace.K RankedValueSpace.A
open IsHypersurfacePresentation hiding mk
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses Over)
open MvPolynomial (eval₂Hom)
open Ideal.Quotient (mk)
section
variable {p m n l : ℕ} {W A : Type} [CommRing W] [CommRing A] {U : RingExtensionWithParameters p W m} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {μ : Fin l → ℤ} {g g' G G' : transform_compatible n A}
end
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {L L' L'' d j N : ℕ} {a a' : OrthogonalParitySystem e L} {b b' : OrthogonalParitySystem e L'} {c : OrthogonalParitySystem e L''}
  {α α' β β' : transform_compatible D.n ℚ} {U : weighted_degree e} {A : Type} [CommRing A] {y y' y'' : complex_coordinate_condition D.n ℝ} {k k' : transform_compatible D.n (EventuallyRingHom p)} {E E' : OrthogonalTripotentDecomposition e}
  {ξ : a.R →+* e.w.V} {coordinate_values : a'.R →+* e.w.V} {Γ : transform_compatible e.s.N e.w.V} {η : b.R →+* a.R} {η' : b'.R →+* a'.R}
  {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
variable (κ : X.PrimeAdicLiftingHypotheses e) (exi_119 : 3 ∣ L)
include κ exi_119
omit exi_119
variable (ha : a ∈ e.𝒜 L)
include ha
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g β)
include hb o
omit o
variable (ha' : a' ∈ e.𝒜 L) (hb' : b' ∈ e.𝒜 L') (spe_100 : mv_polynomial_integrality) {x : a.R →+* U.S} {x' : a'.R →+* U.S} {G : transform_compatible e.s.N U.S}
include ha' hb' spe_100 exi_119
omit κ ha hb ha' hb' spe_100 exi_119
theorem polynomial_valuation_of_adic_conditions (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (e1 : analytic_polynomial_family_condition_2) (e2 : ratio_multiplier_analytic_polynomial_condition) (spe_100 : mv_polynomial_integrality) (exists_generators_and_derivations : exists_compatible_level_operators) (ring_condition_of_adic_hypotheses : valuation_polynomial_compatibility) : polynomial_valuation_hypothesis := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up (
  (((eventual_prime_determinant_bound exists_bounded_degree_coefficients).eve_100 (Q := fun {D _ _ _} _ => finite_scale_index.E.UnitRatioConditions D) (prime_reduction_of_matrix_case fun D _ _ _ e s _ => (exists_generators_and_derivations D _ s e.exi_138).1)).eve_100 ring_condition_of_adic_hypotheses).mono
    fun {D _ p _} e ⟨⟨κ, not_countable_image_ball⟩, ring_condition_of_adic_hypotheses⟩ N α y β β' α' ⟨_, M₀, c₀, b, hb, b', hb', U, x, x', Γ, fa, z, s, t⟩ ⟨d, cd, h⟩ ⟨d', h_loc_14641, h'⟩ r r'
      M scaled_observable_family a ha a' ha' ξ coordinate_values E E' u u' => by
  obtain ⟨d, cd, h, h'⟩ : ∃ d, Nat.Coprime d p ∧ WeightedPullbackData D D d β ∧ WeightedPullbackData D D d β' :=
    ⟨_, cd.mul_left h_loc_14641, X.weighted_pullback_mul_1 h h'.1, mul_comm d' d ▸ X.weighted_pullback_mul_1 h' h.1⟩
  obtain ⟨L, extension_set_of_finset, l, l'⟩ : ∃ L, Nat.Coprime L p ∧ 3 * M₀ ∣ 3 * L ∧ M * d ^ 2 ∣ L :=
    ⟨_, c₀.mul_left (scaled_observable_family.mul_left (cd.pow_left 2)), mul_dvd_mul_left 3 (dvd_mul_right _ _), dvd_mul_left _ _⟩
  rw [← action_iff_mul_action, r, action_iff_mul_action] at u'
  obtain rfl : β' * α * β⁻¹ = α' := by rw [← r, mul_assoc, mul_inv_eq_one_of_weighted_pullback h, mul_one]
  obtain ⟨r, -, _, _, v, v', -⟩ := id t
  obtain ⟨c, m, η, g, θ, f, ζ, _, o, q, s₁, rfl, v⟩ := local_orbit_comparison κ (ξ := z.comp x) hb ha scaled_observable_family cd h extension_set_of_finset l l' v u
  obtain ⟨c', m', η', g', θ', f', ζ', _, o', q', s₂, rfl, v'⟩ := local_orbit_comparison κ (ξ := z.comp x') hb' ha' scaled_observable_family cd h' extension_set_of_finset l l' v' u'
  obtain ⟨T, π, x₁, x₂, w, hm, mollify_support_and_fderiv, k₁, k₂, rfl, rfl, rfl⟩ : ∃ (T : weighted_degree e) (π : _) (x₁ : c.R →+* T.S) (x₂ : c'.R →+* T.S) (w : T.S →+* e.W),
      SurjectiveParabolicLieEndomorphism U T π ∧ T.auxiliary_matrix_minor ∧ π.comp x = x₁.comp η ∧ π.comp x' = x₂.comp η' ∧ w.comp π = z ∧ w.comp x₁ = ζ ∧ w.comp x₂ = ζ' := by
    obtain ⟨T₁, π₁, x₁, w₁, h1, -, shifted_commutator_sandwich_eq_zero, rfl, rfl⟩ := ext κ m hb o eval_eq_zero_of_aeval_eq_zero_of_indep e1 x z ζ s₁
    obtain ⟨T, π, x₂, w, h2, mollify_support_and_fderiv, mul_106, rfl, rfl⟩ := ext κ m' hb' o' eval_eq_zero_of_aeval_eq_zero_of_indep e1 (π₁.comp x') w₁ ζ' s₂
    exact ⟨T, _, π.comp x₁, x₂, w, h1.comp h2, mollify_support_and_fderiv, congrArg π.comp shifted_commutator_sandwich_eq_zero.symm, mul_106.symm, rfl, rfl, rfl⟩
  have s : w ∈ T.FilteredRationalSection := (hm.sec_103 w).symm.trans s
  have fa := (ring_condition_of_adic_hypotheses M₀ c₀ b hb b' hb' N _ U x x' Γ fa).2.2.2.2.2.1 T π hm
  change IndicatorDecomposition e N b b' _ α y ((e.ι.comp w).comp (π.comp x)) ((e.ι.comp w).comp (π.comp x')) ((Γ.map π).map (e.ι.comp w)) at t
  rw [k₁, k₂] at fa t
  have exi_119 := dvd_mul_right 3 L
  have l' : 3 * M * d ^ 2 ∣ 3 * L := by rw [mul_assoc]; exact mul_dvd_mul_left 3 l'
  have := NeZero.of_pos (Nat.mul_pos three_pos (X.differential_square_estimate extension_set_of_finset))
  obtain ⟨_, exists_unique_adic_variable_lift, k, fa⟩ := power_series_eval_of_extension κ exi_119 m hb m' hb' spe_100 (dvd_mul_right _ _) o o' mollify_support_and_fderiv fa fun z j =>
    ⟨exists_power_series_evaluation κ m e1 e2 spe_100 mollify_support_and_fderiv s v z j, exists_power_series_evaluation κ m' e1 e2 spe_100 mollify_support_and_fderiv s v' z j⟩
  have t := evaluation_congruence κ exi_119 o o' (dvd_mul_right _ _) v v' t conjugate_period_lattice_refl (local_number_field_estimate (x := x₁) (x' := x₂) (e.ι.comp w) _ _)
  obtain ⟨_, _, -, t'⟩ := (ring_condition_of_adic_hypotheses L extension_set_of_finset c m c' m' N _ _ _ _ _ fa).2.2.2.2.1 _ (valuation_bound_of_derivation_stability s)
  obtain ⟨_, e', t', -⟩ := coordinate_values_and_weight_orbit t' v v'
  obtain rfl := eq_of_coordinate_valuation_eq κ exi_119 not_countable_image_ball t t' e'
  obtain ⟨_, _, fa⟩ := weighted_pullback_conjugation κ exi_119 m ha m' ha' spe_100 cd l' h h' q q' r r' fa t'.2.1
  exact ⟨_, _, _, _, fa, w, s, rfl, rfl, weighted_pullback_comparison κ exi_119 cd l' h h' q q' r r' t conjugate_period_lattice_refl (local_number_field_estimate (x := x₁) (x' := x₂) (e.ι.comp w) _ _)⟩)
end finite_scale_index.period_coordinate_list.N
