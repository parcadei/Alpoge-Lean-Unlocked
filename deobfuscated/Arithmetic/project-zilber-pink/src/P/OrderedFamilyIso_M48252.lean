import P.SubmoduleLimitModel_M85544
import P.RationalBoxApproximation_M61568
import P.EquivariantDomainMap_M96860

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralExtensions
open Matrix MvPolynomial
open multivariate_polynomial_analytic_hypothesis (Pad_200)

def uniform_coordinate_property (Q : ∀ {p : ℕ} [Fact p.Prime], bounded_lattice_pairs_of_mem p → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : bounded_lattice_pairs_of_mem p), Q u
def valuation_specialization_1 {O : Subring ℂ} (s : O →+* ℂ) : Prop := ∀ a : O, IsAlgebraic ℚ a.1 → s a = a
variable {p : ℕ} [Fact p.Prime]
def TupleClosureAxioms (u : bounded_lattice_pairs_of_mem p) (w : integral_matrix_polynomial_bound.PadicComplexValuation p) : Prop := ∀ x, x ∈ w.V ↔ u.v.ν x ≤ 1
def OrderedFamilyIso (u u' : bounded_lattice_pairs_of_mem p) (τ : InvariantTensorStabilizer) : Prop := (∀ a, u'.v.ν (τ a) = u.v.ν a) ∧ ∀ a, τ a ∈ u'.K ↔ a ∈ u.K
def multivariate_polynomial_valuation_condition_1 : Prop := (∀ (p : ℕ) [Fact p.Prime] (e : RankedValueSpace.Loc p), ∃ u : bounded_lattice_pairs_of_mem p, u.v = e.v ∧ u.K = e.K) ∧
  (uniform_coordinate_property fun {p _} u => (∀ τ : InvariantTensorStabilizer, ∃ u', OrderedFamilyIso u' u τ) ∧ ∃ w, TupleClosureAxioms u w ∧ IsAdicComplete (Ideal.span {(p : w.V)}) w.V) ∧
  (∀ s : ℂ →+* ℂ, ∃ τ : InvariantTensorStabilizer, ∀ a, IsAlgebraic ℚ a → τ a = s a) ∧ ∀ V : ValuationSubring ℂ, (∀ q : ℚ, (q : ℂ) ∈ V) →
    ∃ s : V.toSubring →+* ℂ, valuation_specialization_1 s ∧ ∀ a, s a = 0 ↔ V.valuation a.1 < 1
def power_series_specialization_localization : Prop := uniform_coordinate_property fun u => ∃ (e : PowerSeries u.W →+* ℂ) (O : Subring ℂ) (V : ValuationSubring ℂ) (l : O ≤ V.toSubring)
  (s : V.toSubring →+* ℂ), PowerSeriesIntegralModel u e O ∧ valuation_specialization_1 s ∧ (∀ f (a : V.toSubring), a.1 = e f → s a = (PowerSeries.constantCoeff f : u.W).1) ∧
    ∀ a, a ∈ V ↔ ∃ b c : O, s (Subring.inclusion l c) ≠ 0 ∧ a * c = b
def valuation_specialization_principle : Prop := uniform_coordinate_property fun {p _} u => ∀ e (u' u'' : bounded_lattice_pairs_of_mem p) s' s'' (κ : Type) [Fintype κ] (a b : κ → ℂ), valuation_comparison_at_level u e u' s' → valuation_comparison_at_level u e u'' s'' →
  (∀ i, u'.v.ν (a i) ≤ 1 ∧ u''.v.ν (b i) ≤ 1) → (∀ h : MvPolynomial κ ℤ, u'.v.ν (aeval a h) < 1 ↔ u''.v.ν (aeval b h) < 1) →
  ∃ τ, OrderedFamilyIso u' u'' τ ∧ ∀ i, u''.v.ν (τ (a i) - b i) < 1
def valuation_specialization_condition_1 : Prop := uniform_coordinate_property fun {p _} u => ∀ w, TupleClosureAxioms u w → ∀ m (R : Type) [CommRing R] (t : Fin m → R), RankedValueSpace.comm_ring_condition p R →
  IsDomain (R ⧸ Ideal.span {(p : R)}) → (∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
    ∀ i, f (X i) = Ideal.Quotient.mk _ (t i)) →
  (∀ x : R →+* IsLocalRing.ResidueField w.V, ∃ x' : R →+* w.V, (∀ f, (x' f).1 ∈ u.K) ∧ (IsLocalRing.residue w.V).comp x' = x) ∧
  ∀ x : R →+* u.W, ∃ F : R →+* PowerSeries u.W, PowerSeries.constantCoeff.comp F = x ∧
    ∀ f, (p : PowerSeries u.W) ∣ F f → (p : R) ∣ f

variable {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily)
def preserves_hypersurface (D : IsHypersurfacePresentation) {F : Type} [Field F] [CharZero F] (g : transform_compatible D.n F) : Prop := ∀ Q, PositiveTraceInvolution D Q → ∀ (A : Type) [CommRing A] [Algebra ℚ A]
  (f : F →+* A) (x : complex_coordinate_condition D.n A), aeval (g.map f *ᵥ x) Q = aeval x Q
def cartier_image_condition (F : Subfield ℂ) (y : complex_coordinate_condition D.n ℝ) : Prop := y ∈ D.X ∧ C.ζ 3 ∈ F ∧ ∀ i j, C.θ 3 y i / C.θ 3 y j ∈ F
def directional_estimate_principle (Q : ∀ {D : IsHypersurfacePresentation}, D.LevelIndexedCoordinateFamily → ∀ (p : ℕ) [Fact p.Prime], Prop) : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (p : ℕ) [Fact p.Prime], Q C p
def mv_polynomial_relation_condition : Prop := directional_estimate_principle fun {D} C p _ => (∀ σ y y' w, C.GaloisLevelCompatibility σ y y' w → ∃! a : transform_compatible D.n ℤ_[p], CompatibleLevelCorrespondences C σ y y' a) ∧
  (∀ σ y y' (a : transform_compatible D.n ℤ_[p]), CompatibleLevelCorrespondences C σ y y' a → Lie.ProductFieldAutomorphism D.L a) ∧ ∀ F y, cartier_image_condition C F y → ∃ ρ : InvariantTensorStabilizer → transform_compatible D.n ℤ_[p],
    (∀ σ, (∀ z ∈ F, σ z = z) → CompatibleLevelCorrespondences C σ y y (ρ σ)) ∧ LieRepresentationData {σ | ∀ z ∈ F, σ z = z} (fun b => ∀ a ∈ b, IsAlgebraic F a) ρ
def integral_polynomial_condition_5 : Prop := directional_estimate_principle fun {D} C p _ => (∀ γ ∈ D.norm_kronecker_eq_mul 3, preserves_hypersurface D (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1)) ∧ ∀ 𝔱 c, D.SmallRangeSequence 𝔱 c →
  (∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) → (∀ δ, D.OrderedFamilyIso D δ → (∀ a ∈ 𝔱, δ *ᵥ a = a) → preserves_hypersurface D δ) ∧
    ∀ σ w y y' (a : transform_compatible D.n ℤ_[p]), C.GaloisLevelCompatibility σ c c w → CompatibleLevelCorrespondences C σ y y' a → preserves_hypersurface D (matrix_condition_quadratic_update a)
def theta_intermediate_polynomial_condition : Prop := directional_estimate_principle fun {D} C p _ => ∀ (V : ValuationSubring ℂ) (s : V.toSubring →+* ℂ) y y' i (r : Fin (C.r 3) → V.toSubring),
  valuation_specialization_1 s → (∀ q : ℚ, (q : ℂ) ∈ V) → y ∈ D.X → y' ∈ D.X → (∀ j, C.θ 3 y j = r j * C.θ 3 y i ∧ C.θ 3 y' j = s (r j) * C.θ 3 y' i) →
  ∃ g : transform_compatible D.n ℤ_[p], (∀ j, ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∀ k k', (p : ℤ_[p]) ^ j ∣ g k k' - (γ.1 k k' : ℤ_[p])) ∧ ∀ (σ σ' : InvariantTensorStabilizer) a a',
    (∀ z, σ z ∈ V ↔ z ∈ V) → (∀ z z' : V.toSubring, σ z = z' → σ' (s z) = s z') → CompatibleLevelCorrespondences C σ y y a → CompatibleLevelCorrespondences C σ' y' y' a' → a' * g = g * a
def valuative_polynomial_condition_1 : Prop := directional_estimate_principle fun {D} C p _ => ∀ (v : Pad_200 p) y i (η : ℝ), y ∈ D.X → C.θ 3 y i ≠ 0 → 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ y' ∈ D.X,
  (∀ j, v.ν (C.θ 3 y' j / C.θ 3 y' i - C.θ 3 y j / C.θ 3 y i) < ε) → ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∀ (σ : InvariantTensorStabilizer) (a a' : transform_compatible D.n ℤ_[p]),
    (∀ z, v.ν (σ z) = v.ν z) → CompatibleLevelCorrespondences C σ y y a → CompatibleLevelCorrespondences C σ (arithmeticAction_1 γ y') (arithmeticAction_1 γ y') a' → ∀ k k', ‖(a' - a) k k'‖ < η
variable (S : bounded_lattice_pairs_of_mem p → (InvariantTensorStabilizer → transform_compatible D.n ℤ_[p]) → transform_compatible D.n ℂ)
def Val (u : bounded_lattice_pairs_of_mem p) (y : complex_coordinate_condition D.n ℝ) (θ : complex_coordinate_condition D.n ℂ) : Prop := cartier_image_condition C u.K y ∧ ∃ ρ, (∀ σ ∈ u.G ∅, CompatibleLevelCorrespondences C σ y y (ρ σ)) ∧ u.SubmoduleLimitModel ∅ ρ ∧
  S u ρ = ad D.L ℂ θ
def intermediate_field_matrix_condition_2 : Prop := directional_estimate_principle fun {D} C p _ => ∀ S, PadicIntertwinerCompatibility S → (∀ (u : bounded_lattice_pairs_of_mem p) y, cartier_image_condition C u.K y → ∃! θ, Val C S u y θ) ∧ ∀ Q, PositiveTraceInvolution D Q →
  (∀ (u u' : bounded_lattice_pairs_of_mem p) τ y y' θ θ' (a : transform_compatible D.n ℤ_[p]), OrderedFamilyIso u u' τ → CompatibleLevelCorrespondences C τ y y' a → preserves_hypersurface D (matrix_condition_quadratic_update a) → Val C S u y θ → Val C S u' y' θ' →
    aeval θ' Q = τ (aeval θ Q)) ∧
  (∀ (u : bounded_lattice_pairs_of_mem p) j α y θ θ', integral_matrix_polynomial_bound.WeightedPullbackData D D (p ^ j) α → preserves_hypersurface D α → Val C S u y θ → Val C S u (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α y) θ' → aeval θ' Q = aeval θ Q) ∧
  ∀ (u : bounded_lattice_pairs_of_mem p) y θ i (η : ℝ), Val C S u y θ → C.θ 3 y i ≠ 0 → 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ y' θ', Val C S u y' θ' →
    (∀ j, u.v.ν (C.θ 3 y' j / C.θ 3 y' i - C.θ 3 y j / C.θ 3 y i) < ε) → u.v.ν (aeval θ' Q - aeval θ Q) < η
def polynomial_valuation_condition_81 : Prop := galois_level_hom_compatibility → fib_100.integer_exponent_data → mv_polynomial_relation_condition → integral_polynomial_condition_5 → valuative_polynomial_condition_1 → intermediate_field_matrix_condition_2

variable {C} in
def Sub (u : bounded_lattice_pairs_of_mem p) (g : RankedValueSpace.LocalSubgroupData D C) : Prop := (∀ a ∈ g.K₁, a ∈ u.j.range) ∧ ∀ i j, g.P₀ i j ∈ u.j.range
def local_section_endomorphism_condition (Q : ∀ {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) {p : ℕ} [Fact p.Prime] (_ : bounded_lattice_pairs_of_mem p) (w : integral_matrix_polynomial_bound.PadicComplexValuation p) {s : integral_matrix_polynomial_bound.ValuativeRankOneBounds}
    (_ : ∀ M, Set (integral_matrix_polynomial_bound.AnalyticLocalSection w C s M)) (_ : ∀ {M} (a : integral_matrix_polynomial_bound.AnalyticLocalSection w C s M), (a.R →+* a.R) → transform_compatible s.N a.R), Prop) : Prop :=
  ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (g : RankedValueSpace.LocalSubgroupData D C), ∃ c, ∀ (p : ℕ) [Fact p.Prime] (u : bounded_lattice_pairs_of_mem p) w δ 𝒜 Φ, c < p → TupleClosureAxioms u w → Sub u g →
    integral_matrix_polynomial_bound.AdjointReductionConditions w C g.r 3 D.y₀ g.𝔱 δ → integral_matrix_polynomial_bound.CoprimePullbackConditions w C g.s g.H 𝒜 Φ g.𝒢 D.y₀ δ → Q C u w 𝒜 Φ
def polynomial_valuation_at_point (w : integral_matrix_polynomial_bound.PadicComplexValuation p) (h : MvPolynomial (Fin (C.r 3)) ℤ) (y : complex_coordinate_condition D.n ℝ) : Prop := integral_matrix_polynomial_bound.PeriodIsogenyData w C (h.map (Int.castRingHom _)) y
def minimal_prime_count_and_generator_bounds : Prop := local_section_endomorphism_condition fun C p _ _ w _ 𝒜 _ => ∀ a ∈ 𝒜 3, ∀ i f, integral_matrix_polynomial_bound.SmoothCoordinateFrame a i f → ∀ k h, h.IsHomogeneous k →
  ((p : a.R) ∣ aeval f h ↔ ¬ ∃ y, polynomial_valuation_at_point C w h y)
def polynomial_valuation_extension_1 : Prop := local_section_endomorphism_condition fun {D} _ _ _ _ _ _ 𝒜 Φ => ∃ a ∈ 𝒜 3, ∃ φ x E, integral_matrix_polynomial_bound.Lift a φ ∧ integral_matrix_polynomial_bound.RingBifiltration (Φ a φ) ∧ a.power_series_evaluation_condition x D.y₀ E
def PlaneCurveParametrizationData (w : integral_matrix_polynomial_bound.PadicComplexValuation p) (y : complex_coordinate_condition D.n ℝ) : Prop := integral_matrix_polynomial_bound.admissible_real_coordinates w C y ∧ ∀ k h, h.IsHomogeneous k → (∃ y', polynomial_valuation_at_point C w h y') → polynomial_valuation_at_point C w h y
def small_integral_dedekind_field_condition : Prop := local_section_endomorphism_condition fun {D} C _ _ u w _ _ _ => ∀ S, PadicIntertwinerCompatibility S → ∀ Q y y' θ θ', PositiveTraceInvolution D Q → PlaneCurveParametrizationData C w y → integral_matrix_polynomial_bound.GermExpressionBound w C 3 0 y y' →
  Val C S u y θ → Val C S u y' θ' → aeval θ' Q = aeval θ Q ∧ aeval θ Q ∈ u.j.range
def valuation_polynomial_condition_14 : Prop := fib_100.integer_exponent_data → valuation_integrality_condition_4 → valuation_specialization_condition_1 → mv_polynomial_relation_condition → integral_polynomial_condition_5 → intermediate_field_matrix_condition_2 → minimal_prime_count_and_generator_bounds → polynomial_valuation_extension_1 → small_integral_dedekind_field_condition
def approximate_orbit_error_lower_bound : Prop := RankedValueSpace.uniform_matrix_algebra_condition fun {D C p _} e _ => ∃ ε : ℤˣ, ∀ (u : bounded_lattice_pairs_of_mem p), u.v = e.v → u.K = e.K → ∀ σ ∈ u.G ∅, ∀ (z : ℤ_[p]ˣ) (a : transform_compatible D.n ℤ_[p]),
  padic_unit_stabilizer_condition σ z → CompatibleLevelCorrespondences C σ D.y₀ D.y₀ a → (matrix_condition_quadratic_update a).map u.j =
    1 + (u.j z.1.1 ^ ε.1 - 1) • D.exi_101 D.y₀ + (u.j z.1.1 ^ (-ε.1) - 1) • D.pm D.y₀
def theta_valuation_condition_3 (S : DerivationEmbeddingInvariance) : Prop := ∀ D, Top.is_admissible_form D → ∃ (g : RankedValueSpace.LocalSubgroupData D (S.C D)) (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ (p : ℕ) [Fact p.Prime], c < p →
  (∀ v : Pad_200 p, IntegralValuations_3.val_166 v → v.σ ζ = ζ → ∃ e : RankedValueSpace.RationalMatrixAlgebraConditions D (S.C D) p, e.v = v ∧ e.toLocalSubgroupData = g) ∧ ∀ (u : bounded_lattice_pairs_of_mem p) w, TupleClosureAxioms u w → ζ ∈ u.j.range →
    Sub u g ∧ ∃ δ 𝒜 Φ, integral_matrix_polynomial_bound.AdjointReductionConditions w (S.C D) g.r 3 D.y₀ g.𝔱 δ ∧ integral_matrix_polynomial_bound.CoprimePullbackConditions w (S.C D) g.s g.H 𝒜 Φ g.𝒢 D.y₀ δ
def period_tuple_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ D, Top.is_admissible_form D → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ (p : ℕ) [Fact p.Prime] (u : bounded_lattice_pairs_of_mem p) w matrix_transform_bound Q y y' θ θ',
  c < p → IntegralValuations_3.val_166 u.v → ζ ∈ u.j.range → TupleClosureAxioms u w → PadicIntertwinerCompatibility matrix_transform_bound → PositiveTraceInvolution D Q → integral_matrix_polynomial_bound.admissible_real_coordinates w (S.C D) y → integral_matrix_polynomial_bound.admissible_real_coordinates w (S.C D) y' →
    Val (S.C D) matrix_transform_bound u y θ → Val (S.C D) matrix_transform_bound u y' θ' → aeval θ' Q = aeval θ Q
def period_tuple_condition_of_height_data : Prop := fib_100.integer_exponent_data → valuation_integrality_condition_4 → multivariate_polynomial_valuation_condition_1 → power_series_specialization_localization → valuation_specialization_principle → valuation_specialization_condition_1 → mv_polynomial_relation_condition → integral_polynomial_condition_5 → theta_intermediate_polynomial_condition → intermediate_field_matrix_condition_2 → minimal_prime_count_and_generator_bounds → small_integral_dedekind_field_condition → ∀ S, theta_valuation_condition_3 S → period_tuple_condition S
def valuation_polynomial_criterion_1 : Prop := has_prescribed_valuation_exponents.integral_polynomial_condition_9 → has_prescribed_valuation_exponents.analytic_number_field_condition_1 → exists_padic_intertwiner_of_odd_prime → multivariate_polynomial_valuation_condition_1 → mv_polynomial_relation_condition → intermediate_field_matrix_condition_2 → approximate_orbit_error_lower_bound → ∀ S, theta_valuation_condition_3 S → period_tuple_condition S → even_theta_valuation_condition_1 S

end finite_scale_index.IntegralExtensions
