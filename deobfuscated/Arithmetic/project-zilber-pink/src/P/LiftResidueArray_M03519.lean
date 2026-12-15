import P.ParameterIdentities_M61594
import P.NaturalScalarFamilyCondition_M65086
import P.EquivariantDomainMap_M96860

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.observable_filtration_of_binary_height_bound
open Matrix finite_scale_index.integral_matrix_polynomial_bound

def local_section_map_property (Q : ∀ (_ : ℕ) {m : ℕ} {R : Type} [CommRing R], (Fin m → Derivation ℤ R R) → Prop) : Prop :=
  ∀ (p m : ℕ) (R : Type) [CommRing R] (t : Fin m → R) (d : Fin m → Derivation ℤ R R), p.Prime → SelfAdjointLieProjection.BoundedProductRing p t →
    (∀ i j, d i (t j) = if i = j then 1 else 0) → Q p d
def split_frame_and_local_map_uniqueness : Prop := local_section_map_property fun p m R _ d => ∀ t : Fin m → R, IsUnit (of fun i j => d i (t j)).det → SelfAdjointLieProjection.SplitInvariantFrame p t ∧
  ∀ (V : Type) [CommRing V] [IsLocalRing V] (x x' : R →+* V), IsHausdorff (Ideal.span {(p : V)}) V →
    (∀ f, ¬ IsUnit (x' f - x f)) → (∀ j, x' (t j) = x (t j)) → x' = x
def etale_jacobian_minor_condition : Prop := local_section_map_property fun p m R _ d => ∀ (r : ℕ) (f : Fin r → R) (h : (R ⧸ Ideal.span {(p : R)})ˣ),
  h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) →
  (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale →
    ∃ J : Fin m → Fin r, ¬ (p : R) ∣ (of fun i j => d i (f (J j))).det
def growth_group_specialization_invariance : Prop := growth_subalgebra.box_parametrization_principle fun H c _ => ∀ (R k k' : Type) [CommRing R] [IsDomain R] [Field k] [Field k'] (x : R →+* k) (x' : R →+* k')
  (g : transform_compatible _ R), IsUnit (c.factorial : R) → Lie.ProductFieldAutomorphism H.L g → g.map x ∈ growth_subalgebra.G H ⊤ ⊤ → g.map x' ∈ growth_subalgebra.G H ⊤ ⊤

def lift_residue_array (D : IsHypersurfacePresentation) (α : transform_compatible D.n ℚ) : Prop := ∀ a, (∀ y ∈ D.X, fib_100.centralizes_rational_vector D y a) → α *ᵥ a = a
def polynomial_elimination_condition_13 : Prop := ∀ (D : IsHypersurfacePresentation) (_ : D.LevelIndexedCoordinateFamily), (∀ γ ∈ D.norm_kronecker_eq_mul 3, lift_residue_array D (pairing_condition_of_abs_det_le γ.1)) ∧ ∀ s y E d d' α β, Frame s y E → WeightedPullbackData D D d α → WeightedPullbackData D D d' β →
  lift_residue_array D α → lift_residue_array D β → E * intermediate_field_of_polynomial_hypotheses α = E * intermediate_field_of_polynomial_hypotheses β → α = β
def differential_generators_action_pullback : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) p (v : PadicComplexValuation p) α, ∀ y ∈ D.X, ∀ γ ∈ D.norm_kronecker_eq_mul 3, integral_matrix_polynomial_bound.DifferentialGeneratingSystem v C α (arithmeticAction_1 γ y) → integral_matrix_polynomial_bound.DifferentialGeneratingSystem v C (α * pairing_condition_of_abs_det_le γ.1) y
def theta_locus_cardinality_criterion : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) p (v : PadicComplexValuation p) r m c 𝔱 δ σ u, p.Prime → 3 < p → MatrixSplittingConditions v C r m c 𝔱 δ → WeightedPullbackData D D p δ → v.theta_ratio_frobenius_congruence σ →
  trdeg_of_independent_coordinate_polynomials δ c = c → C.GaloisLevelCompatibility σ c c u → lift_residue_array D δ ∧ ∀ d α, Nat.Coprime d p → WeightedPullbackData D D d α → ∃ α' β u', WeightedPullbackData D D d α' ∧ C.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials α c) (trdeg_of_independent_coordinate_polynomials α' c) u' ∧
    ScaledFiltrationCompatibility u u' α α' ∧ β * α = α' * δ ∧ β ∈ matrix_coordinate_polynomial.period_comparison_family D p 3 δ ∧ lift_residue_array D β
def filtration_even_theta_condition : Prop := ∀ D c 𝔱, ContainsSpecialLinear_1 D c 𝔱 → ∃ (d : ℕ) (δ₀ : transform_compatible D.n ℚ), WeightedPullbackData D D d δ₀ ∧ trdeg_of_independent_coordinate_polynomials δ₀ c = c ∧ ∀ p (v : PadicComplexValuation p) m δ, p.Prime → ¬ p ∣ d →
  Gal_100 v 𝔱 m (Complex.I • block_mem_lie_algebra_iff c) δ → trdeg_of_independent_coordinate_polynomials δ c = c ∧ ∀ (s : ValuativeRankOneBounds) E (k : transform_compatible s.N v.V), Frame s c E → E * intermediate_field_of_polynomial_hypotheses δ₀ = k.map (↑) * E →
    ∃ g : transform_compatible s.N v.V, (p : ℂ) • (E * intermediate_field_of_polynomial_hypotheses δ) = (diagonal (fun a => (p : v.V) ^ (2 - s.w a : ℕ)) * g).map (↑) * E
def polynomial_specialization_condition_7 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) p (v : PadicComplexValuation p) r m c σ, padic_valuation_condition_1 v → v.theta_ratio_frobenius_congruence σ → σ (C.ζ 3) = C.ζ 3 → point_set_condition v C r m c ⊤ →
  ∀ k h, h.IsHomogeneous k → (∃ y, PeriodIsogenyData v C h y) → ∃ (k' : ℕ) (h' : MvPolynomial _ ℤ), h'.IsHomogeneous k' ∧
    (∃ y, PeriodIsogenyData v C (h'.map (Int.castRingHom _)) y) ∧ ∀ y, PeriodIsogenyData v C (h'.map (Int.castRingHom _)) y → PeriodIsogenyData v C h y
def analytic_differentiability_condition_3 : Prop := ∀ (D : IsHypersurfacePresentation) (s : ValuativeRankOneBounds) l (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) (p j : ℕ) β y E, s.L = H.L → growth_subalgebra.Std H → p.Prime → 3 < p →
  WeightedPullbackData D D (p ^ j) β → Eqv p 3 β 1 → Frame s y E → ∃ g ∈ growth_subalgebra.G H ⊤ (⊤ : Subring ℂ), E * intermediate_field_of_polynomial_hypotheses β = g * E
def polynomial_lifting_condition_3 : Prop := SelfAdjointLieProjection.bounded_product_ring_adic_lifting_condition → SelfAdjointLieProjection.intermediate_field_matrix_condition_4 → SelfAdjointLieProjection.integral_valuation_hypothesis → SelfAdjointLieProjection.small_integral_dedekind_field_condition → SelfAdjointLieProjection.polynomial_atlas_analytic_regularity → IntegralValuations.ratio_data_of_finite_fiber_images → ValuationLinearAlgebra.unit_valuation_locus_realization → split_frame_and_local_map_uniqueness → etale_jacobian_minor_condition → growth_group_specialization_invariance → polynomial_elimination_condition_13 → differential_generators_action_pullback → theta_locus_cardinality_criterion →
  filtration_even_theta_condition → polynomial_specialization_condition_7 → analytic_differentiability_condition_3 → ∀ S, scaled_measure_family.even_theta_relations_compatibility S

end finite_scale_index.observable_filtration_of_binary_height_bound
