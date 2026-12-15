import P.ZeroFreePolydiscIffRingBifiltration_M29731
import P.DifferentialGeneratingSystem_M30939
import P.ThetaRelationEmbedding_M46223

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list
open Matrix RankedValueSpace IsHypersurfacePresentation
open Lie (ProductFieldAutomorphism)
open integral_matrix_polynomial_bound (AnalyticLocalSection WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses Over permutation_support_condition)

variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] (e : RationalMatrixAlgebraConditions D 𝒞 p)
abbrev weighted_degree := RingExtensionWithParameters p e.W e.s.m
abbrev OrthogonalParitySystem (L : ℕ) := AnalyticLocalSection e.w 𝒞 e.s L
abbrev valuation_polynomial_data_1 := transform_compatible e.s.N e.W
def int_102 (D : IsHypersurfacePresentation) (p : ℕ) (β : transform_compatible D.n ℚ) : Prop := ∃ d, Nat.Coprime d p ∧ WeightedPullbackData D D d β
def bounded_weighted_family_estimate {a b : Type} (g : Matrix a b e.W) : Matrix a b ℂ := g.map fun w => (e.ι w : ℂ)
def measure_coordinate_condition : Set (transform_compatible e.s.N e.W) := {t | t ∈ growth_subalgebra.T e.H ⊤ ∧ t.map e.valuation_ring_endomorphism = t}
def lift_residue_array (N : ℕ) (τ : transform_compatible D.n ℚ) : Prop := ∃ h, integral_matrix_polynomial_bound.Gal_100 e.w e.𝔱 3 h τ ∧ WeightedPullbackData D D (p ^ N) τ ∧
  h ∈ Submodule.span ℂ (block_mem_lie_algebra_iff '' (derivation_residue_set e.𝔱 : Set (complex_coordinate_condition D.n ℝ))) ∧ ∀ x, (∀ y ∈ D.X, D.complex_structure_intertwine y *ᵥ x = 0) → ad D.L ℂ h *ᵥ x = 0
structure SplitInvariantFrame (F : Matrix (Fin e.s.N) (Fin D.n) e.W) : Prop where
  fr : integral_matrix_polynomial_bound.Frame e.s D.y₀ (bounded_weighted_family_estimate e F) ∧ F.map e.valuation_ring_endomorphism = F ∧ ∀ a ∈ e.𝔱, growth_subalgebra.LocalProjectiveCoordinates e.H (bounded_weighted_family_estimate e F *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a))
  sec : ∃ S : Matrix (Fin D.n) (Fin e.s.N) e.W, F * S = 1 ∧ ∀ d α, WeightedPullbackData D D d α → Commute (intermediate_field_of_polynomial_hypotheses α) (bounded_weighted_family_estimate e (S * F))
  split_frame_polynomial_bound : ∀ L, ∀ a ∈ e.𝒜 L, ∀ x y E, a.power_series_evaluation_condition x y E → ∃ g ∈ growth_subalgebra.G e.H ⊤ (⊤ : Subring ℂ), E = g * bounded_weighted_family_estimate e F
  del : WeightedPullbackData D D p e.δ ∧ permutation_support_condition e.w D e.δ
  ty1 : ∀ N τ, lift_residue_array e N τ → permutation_support_condition e.w D τ ∧ ∃ ν, ∃ t ∈ measure_coordinate_condition e, (∀ i, |e.H.wt i ⬝ᵥ ν| ≤ N) ∧
    (p : ℂ) ^ (2 * N) • (bounded_weighted_family_estimate e F * intermediate_field_of_polynomial_hypotheses (τ * e.δ ^ N)) = bounded_weighted_family_estimate e (t * integral_exponent_matrix p e.H e.μ N ν e.W * F)
  ty2 : ∀ (N : ℕ) ν, (∀ i, |e.H.wt i ⬝ᵥ ν| ≤ N) → ∃ τ, ∃ t ∈ measure_coordinate_condition e, lift_residue_array e N τ ∧
    (p : ℂ) ^ (2 * N) • (bounded_weighted_family_estimate e F * intermediate_field_of_polynomial_hypotheses (τ * e.δ ^ N)) = bounded_weighted_family_estimate e (t * integral_exponent_matrix p e.H e.μ N ν e.W * F)
def ArithmeticProjectorData (E₀ : OrthogonalTripotentDecomposition e) : Prop := (∃ F, ∃ t ∈ growth_subalgebra.T e.H (⊤ : Subring ℂ), SplitInvariantFrame e F ∧ E₀ = t * bounded_weighted_family_estimate e F) ∧ ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M),
  ∀ β ξ E, int_102 D p β → a.power_series_evaluation_condition ξ (trdeg_of_independent_coordinate_polynomials β D.y₀) E → ∃ x, ∃ ε : valuation_polynomial_data_1 e, ξ = e.ι.comp x ∧ ProductFieldAutomorphism e.H.L ε ∧ RingBifiltration e.H e.μ ε ∧ bounded_weighted_family_estimate e ε * E * intermediate_field_of_polynomial_hypotheses β = E₀ ∧
    ∀ G, transform_compatible_at e a e.valuation_ring_endomorphism x G → com_120 e.valuation_ring_endomorphism G (bounded_bilinear_relation_complexity p e.H e.μ e.W) ε
def BasePointFreeForms (θ : transform_compatible D.n ℚ) (y : complex_coordinate_condition D.n ℝ) (E : OrthogonalTripotentDecomposition e) (l : Fin e.s.N → e.W) : Prop := int_102 D p θ ∧ trdeg_of_independent_coordinate_polynomials θ y = y ∧ integral_matrix_polynomial_bound.Frame e.s y E ∧
  E * intermediate_field_of_polynomial_hypotheses θ = bounded_weighted_family_estimate e (diagonal l) * E ∧ (∀ i j, e.H.wt i ≠ e.H.wt j → IsUnit (l i - l j)) ∧ (∀ i, e.H.wt i = 0 → l i = 1) ∧
  ∀ i, ∃ j, e.valuation_ring_endomorphism (l i) = l j ∧ e.s.w i = e.s.w j
variable {e} {L L' : ℕ} (a : OrthogonalParitySystem e L) (N : ℕ) (a' : OrthogonalParitySystem e L) (κ : transform_compatible D.n (EventuallyRingHom p)) (U : weighted_degree e)
def ScaleDominates (x : a.R →+* U.S) : Prop := (∀ i, x (a.t i) = U.t i) ∧ ∀ z : U.S →+* e.w.V, z.comp U.j = e.ι → ∃ y E, a.power_series_evaluation_condition (z.comp x) y E
def BoundedLieFiltration {A : Type} [CommRing A] (b : OrthogonalParitySystem e L') (x : a.R →+* A) (x' : b.R →+* A) (Γ : transform_compatible e.s.N A) : Prop :=
  ∀ φ φ' d, differential_transform_compatible e.H (e.exi_103 a φ) (e.exi_103 b φ') d x x' Γ
def FilteredCoefficientConditions {A : Type} [CommRing A] (b : OrthogonalParitySystem e L') (x : a.R →+* A) (x' : b.R →+* A) (Γ : transform_compatible e.s.N A) : Prop :=
  ∀ (B : Type) [CommRing B] φ (z : A →+* B) G G', comm_ring_condition p B → Lift p φ → transform_compatible_at e a φ (z.comp x) G → transform_compatible_at e b φ (z.comp x') G' →
    com_120 φ G G' (Γ.map z)
structure IsQuasiperiodicLift (x : a.R →+* U.S) (x' : a'.R →+* U.S) (Γ : transform_compatible e.s.N U.S) : Prop where
  nb : ScaleDominates a U x ∧ ∀ φ, integral_matrix_polynomial_bound.Lift a φ → IsUnit (exists_open_root_multiplicity_bound e.H e.μ ((e.Φ a φ).map x))
  exi_145 : U.polynomial_ideal_point_set_condition {z | ∃ α y, WeightReflectionOrbit e N α y ∧ IndicatorDecomposition e N a a' κ α y ((e.ι.comp z).comp x) ((e.ι.comp z).comp x') (Γ.map (e.ι.comp z))}
  fl : BoundedLieFiltration a a' x x' Γ
def ThetaTransformationLaw (b : OrthogonalParitySystem e L') (β : transform_compatible D.n ℚ) (x : a.R →+* U.S) (x' : b.R →+* U.S) (c : transform_compatible e.s.N U.S) : Prop := ProductFieldAutomorphism e.H.L c ∧ RingBifiltration e.H e.μ c ∧
  BoundedLieFiltration a b x x' c ∧ FilteredCoefficientConditions a b x x' c ∧ ∀ z : U.S →+* e.w.V, z.comp U.j = e.ι → ∃ y E E', a.power_series_evaluation_condition (z.comp x) y E ∧
    b.power_series_evaluation_condition (z.comp x') (trdeg_of_independent_coordinate_polynomials β y) E' ∧ E' * intermediate_field_of_polynomial_hypotheses β = (c.map fun f => (z f : ℂ)) * E
variable (e) in
def PairedRepresentationBounds (α : transform_compatible D.n ℚ) (y : complex_coordinate_condition D.n ℝ) : Prop := integral_matrix_polynomial_bound.Eqv p 3 α 1 ∧ ∃ M, M.Coprime p ∧ ∃ a ∈ e.𝒜 (3 * M), ∃ a' ∈ e.𝒜 (3 * M), ∃ U x x' Γ,
  IsQuasiperiodicLift a N a' (skew_adjoint_of_hermitian_contraction p α) U x x' Γ ∧ ∃ z ∈ U.FilteredRationalSection, IndicatorDecomposition e N a a' (skew_adjoint_of_hermitian_contraction p α) α y ((e.ι.comp z).comp x) ((e.ι.comp z).comp x') (Γ.map (e.ι.comp z))
abbrev complex_power_series_subring (φ : a.R →+* a.R) (k : ℕ) := CompatibleRingLift p e.H e.μ e.valuation_ring_endomorphism k (e.exi_103 a φ) U
variable {a U} {φ : a.R →+* a.R} {k : ℕ} (I : complex_power_series_subring a U φ k)
def compatible_ring_homs (E₀ : OrthogonalTripotentDecomposition e) (g : transform_compatible e.s.N e.W) : Set (U.S →+* e.W) := {z | z ∈ U.FilteredRationalSection ∧ ∃ β E, ∃ ε : valuation_polynomial_data_1 e, int_102 D p β ∧
  a.power_series_evaluation_condition ((e.ι.comp z).comp I.x) (trdeg_of_independent_coordinate_polynomials β D.y₀) E ∧ bounded_weighted_family_estimate e ε * E * intermediate_field_of_polynomial_hypotheses β = E₀ ∧ val_166 p k (I.e.map z) (g * ε)}
def characteristic_locus (E₀ : OrthogonalTripotentDecomposition e) : Set (U.S →+* e.W) := {z | z ∈ U.FilteredRationalSection ∧ ∀ f, (∀ z' ∈ compatible_ring_homs I E₀ 1, (p : e.W) ∣ z' f) → (p : e.W) ∣ z f}
def HomogeneousMonomialCircuit (n : transform_compatible e.s.N e.W) (V : weighted_degree e) (π : U.S →+* V.S) (x' : a'.R →+* V.S) (g : transform_compatible e.s.N V.S) : Prop := a' ∈ e.𝒜 L ∧ κ ∈ exists_subgroup_matrix_decomposition D p 3 ∧
  SurjectiveParabolicLieEndomorphism U V π ∧ ProductFieldAutomorphism e.H.L g ∧ IsQuasiperiodicLift a N a' κ V (π.comp I.x) x' (g * n.map V.j * I.e.map π)
variable (e)
def padic_specialization_property (Q : ∀ {L : ℕ}, OrthogonalParitySystem e L → Prop) : Prop := ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), Q a
def uniform_parity_lift_condition (k : ℕ) (Q : ∀ {L : ℕ} {a : OrthogonalParitySystem e L} {U : weighted_degree e} {φ : a.R →+* a.R}, complex_power_series_subring a U φ k → Prop) : Prop :=
  padic_specialization_property e fun a => ∀ U φ (I : complex_power_series_subring a U φ k), integral_matrix_polynomial_bound.Lift a φ → ScaleDominates a U I.x → Q I
def finite_place_sum (k : ℕ) (E₀ : OrthogonalTripotentDecomposition e) : Set (transform_compatible e.s.N e.W) := {g | g ∈ satisfies_polynomial_system e.H e.μ e.valuation_ring_endomorphism ∧ uniform_parity_lift_condition e k fun I => compatible_ring_homs I E₀ g ⊆ characteristic_locus I E₀}

def valuation_compatibility_15 : Prop := uniform_matrix_algebra_condition fun {D _ _ _} e _ => integral_matrix_polynomial_bound.local_section_root_condition e.𝒜 e.r 3 D.y₀ e.𝔱
def multivariate_polynomial_valuation_condition_1 : Prop := uniform_matrix_algebra_condition fun e _ => integral_matrix_polynomial_bound.local_section_family_condition_1 e.𝒜
def mul_pair_matrix_eq_mul_single : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => padic_specialization_property e fun a => (∀ c, (∀ i, a.d i c = 0) → (∀ x : a.R →+* e.w.V, x c ∈ e.ι.range) ∧
    ∀ (A : Type) [CommRing A] (j : e.W →+* A) (x : a.R →+* A), comm_ring_condition p A → (differential_lie_comparison_reindex p A).IsPrime → x c ∈ j.range) ∧
  (∃ U x, ScaleDominates a U x ∧ ∀ (A : Type) [CommRing A] j ξ, IsAdicComplete (differential_lie_comparison_reindex p A) A → IntegralFieldRealization e a j ξ → ∃! y : U.S →+* A, y.comp x = ξ ∧ y.comp U.j = j) ∧
  ∀ U x, ScaleDominates a U x → (∀ (A : Type) [CommRing A] (y : U.S →+* A), IsHausdorff (differential_lie_comparison_reindex p A) A → (differential_lie_comparison_reindex p A).IsPrime →
      IntegralFieldRealization e a (y.comp U.j) (y.comp x)) ∧
    (∀ T, T = ⊤ ∨ integral_matrix_polynomial_bound.root_coroot_compatibility D.y₀ e.𝔱 T → ∀ z ∈ U.FilteredRationalSection, ∀ y ∈ D.analytic_sequence_of_auxiliary_hypotheses T D.y₀, ∀ E f, a.power_series_evaluation_condition ((e.ι.comp z).comp x) y E → IsUnit (z f) →
      ∃ α E', ∃ z' : U.S →+* e.w.V, integral_matrix_polynomial_bound.ThetaRelationEmbedding D e.r 3 T α ∧ z'.comp U.j = e.ι ∧ a.power_series_evaluation_condition (z'.comp x) (trdeg_of_independent_coordinate_polynomials α D.y₀) E' ∧ IsUnit (z' f)) ∧
    ∀ φ k, integral_matrix_polynomial_bound.Lift a φ → IsUnit (exists_open_root_multiplicity_bound e.H e.μ ((e.Φ a φ).map x)) → ∃ (J : weighted_degree e) (I : complex_power_series_subring a J φ k), ∃ π, UniversalFiniteLift I π x
def number_field_valuation_criterion : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => padic_specialization_property e fun a => padic_specialization_property e fun b => (∀ η g β U x, int_102 D p β → Over a b η g β → ScaleDominates a U x →
    ring_hom_condition_1 p η ∧ ThetaTransformationLaw a U b β x (x.comp η) (g.1.map x)) ∧ ∀ β (U V : weighted_degree e) x x' y E E', ∀ z ∈ U.FilteredRationalSection, ∀ z' ∈ V.FilteredRationalSection, int_102 D p β → ScaleDominates a U x → ScaleDominates b V x' →
  a.power_series_evaluation_condition ((e.ι.comp z).comp x) y E → b.power_series_evaluation_condition ((e.ι.comp z').comp x') (trdeg_of_independent_coordinate_polynomials β y) E' → ∀ M₀, Nat.Coprime M₀ p →
    ∃ M, M.Coprime p ∧ M₀ ∣ M ∧ ∃ c ∈ e.𝒜 (3 * M), ∃ η g η' g' E₁, ∃ (T : weighted_degree e) (π : U.S →+* T.S) (ρ : V.S →+* T.S) (x₁ : c.R →+* T.S), ∃ w ∈ T.FilteredRationalSection, Over c a η g 1 ∧ Over c b η' g' β ∧ SurjectiveParabolicLieEndomorphism U T π ∧
      T.auxiliary_matrix_minor ∧ ρ.comp V.j = T.j ∧ ring_hom_condition_1 p (MvPolynomial.eval₂Hom T.j (ρ ∘ V.t)) ∧ ring_hom_condition_1 p (MvPolynomial.eval₂Hom T.j (x₁ ∘ c.t)) ∧
      RingHom.comp x₁ η = π.comp x ∧ RingHom.comp x₁ η' = ρ.comp x' ∧ w.comp π = z ∧ w.comp ρ = z' ∧ c.power_series_evaluation_condition ((e.ι.comp w).comp x₁) y E₁
def valuation_polynomial_hypothesis_1 : Prop := uniform_matrix_algebra_condition fun {D 𝒞 _ _} e _ => padic_specialization_property e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ,
  (∀ ξ coordinate_values Γ, (matrix_point_compatibility e N a a' κ e.ι ξ coordinate_values Γ → ∃ α y, IndicatorDecomposition e N a a' κ α y ξ coordinate_values Γ) ∧ ((∀ f, (∀ α y ζ ζ' Γ', permutation_support_condition e.w D α →
    IndicatorDecomposition e N a a' κ α y ζ ζ' Γ' → val e a a' e.ι ζ ζ' Γ' f = 0) → val e a a' e.ι ξ coordinate_values Γ f = 0) →
      ∃ α y, permutation_support_condition e.w D α ∧ IndicatorDecomposition e N a a' κ α y ξ coordinate_values Γ)) ∧
  ∀ (K : Type) [Field K] [CharZero K] (j : e.W →+* K) x x' Γ, matrix_point_compatibility e N a a' κ j x x' Γ → (∀ i, IsAlgebraic x.range (x' (a'.t i))) ∧
    (∀ i i', IsAlgebraic x.range (Γ i i')) ∧ ∀ i f (O : ValuationSubring K), integral_matrix_polynomial_bound.SmoothCoordinateFrame a' i f → (∀ r, x r ∈ O) →
      ∃ T ∈ 𝒞.𝒯 3, ∀ l ∈ T, x' (f l) ≠ 0 ∧ ∀ l', x' (f l') / x' (f l) ∈ O
def polynomial_valuation_test_1 : Prop := uniform_matrix_algebra_condition fun e _ => padic_specialization_property e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ, ∃ P : Polynomial a.R, P ≠ 0 ∧ ∀ α y
  (x : a.R →+* RankedValueSpace.BasePointFreeForms e.s.m e.W) x' Γ, (∀ i, ∃ c, x (a.t i) = .C c + .X i) → RingBifiltration e.H e.μ Γ → BoundedLieFiltration a a' x x' Γ →
  let z := e.ι.comp MvPowerSeries.constantCoeff
  IndicatorDecomposition e N a a' κ α y (z.comp x) (z.comp x') (Γ.map z) → (∀ i, P.eval₂ x (x' (a'.t i)) = 0) ∧ ∀ i j, P.eval₂ x (Γ i j) = 0

def cocharacter_continuity_condition : Prop := uniform_matrix_algebra_condition fun e _ => ∃ F, SplitInvariantFrame e F
def valuation_transform_hypothesis : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => ∀ F, SplitInvariantFrame e F → (∀ k, ∀ t ∈ measure_coordinate_condition e, ∃ θ, ∃ t' ∈ measure_coordinate_condition e, int_102 D p θ ∧ trdeg_of_independent_coordinate_polynomials θ D.y₀ = D.y₀ ∧
  bounded_weighted_family_estimate e F * intermediate_field_of_polynomial_hypotheses θ = bounded_weighted_family_estimate e (t' * F) ∧ val_166 p k t' t) ∧ ∃ θ l, BasePointFreeForms e θ D.y₀ (bounded_weighted_family_estimate e F) l ∧ ∀ i, e.valuation_ring_endomorphism (l i) = l i
def period_lattice_pairing_1 : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => ∀ F, SplitInvariantFrame e F → ∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ T θ' l, ∃ π : valuation_polynomial_data_1 e, ∃ y ∈ D.analytic_sequence_of_auxiliary_hypotheses T D.y₀,
  ∃ g ∈ growth_subalgebra.G e.H ⊤ (⊤ : Subring ℂ), integral_matrix_polynomial_bound.root_coroot_compatibility D.y₀ e.𝔱 T ∧ AuxiliaryHypotheses e.H π i ∧ BasePointFreeForms e θ' y (g * bounded_weighted_family_estimate e F) l ∧
    (∃ j, AuxiliaryHypotheses e.H π j ∧ IsUnit (l j ^ (2 * (p - 1)) - 1)) ∧ ∀ ν (u : e.Wˣ), bounded_linear_family e.H π i ν → e.valuation_ring_endomorphism u = u → ∃ θ, ∃ t ∈ measure_coordinate_condition e, int_102 D p θ ∧
      bounded_weighted_family_estimate e F * intermediate_field_of_polynomial_hypotheses θ = bounded_weighted_family_estimate e (t * F) ∧ val_166 p 1 t (e.H.exists_uniform_valuation_bound_of_is_algebraic ν u) ∧ Commute θ θ' ∧ (∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses T D.y₀, trdeg_of_independent_coordinate_polynomials θ x = x) ∧
      ∀ α, integral_matrix_polynomial_bound.ThetaRelationEmbedding D e.r 3 T α → Commute α θ
def multivariate_valuation_bound : Prop := uniform_matrix_algebra_condition fun {_ _ p _} e _ => padic_specialization_property e fun a => ∀ θ y (E : OrthogonalTripotentDecomposition e) l ξ, ∀ g ∈ growth_subalgebra.G e.H ⊤ (⊤ : Subring ℂ), a.power_series_evaluation_condition ξ y E → BasePointFreeForms e θ y (g * E) l →
  ∃ x, ∃ ε : valuation_polynomial_data_1 e, ∃ t ∈ growth_subalgebra.T e.H (⊤ : Subring ℂ), ξ = e.ι.comp x ∧ integral_transform_condition e.H ε ∧ RingBifiltration e.H e.μ ε ∧ bounded_weighted_family_estimate e ε = t * g ∧ ∀ G, transform_compatible_at e a e.valuation_ring_endomorphism x G →
    ∃ u : valuation_polynomial_data_1 e, valuation_transform_condition e.H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ e.μ) u ∧ com_120 e.valuation_ring_endomorphism G (bounded_bilinear_relation_complexity p e.H e.μ e.W * u) ε ∧ diagonal (e.valuation_ring_endomorphism ∘ l) * u = u * diagonal l
def finite_family_index_3 : Prop := uniform_matrix_algebra_condition fun e _ => ∃ E₀, ArithmeticProjectorData e E₀
def valuation_polynomial_growth : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => ∀ k E₀, ArithmeticProjectorData e E₀ → (∀ g ∈ finite_place_sum e k E₀, ∀ g' ∈ finite_place_sum e k E₀, g * g' ∈ finite_place_sum e k E₀) ∧
  (∀ g ∈ satisfies_polynomial_system e.H e.μ e.valuation_ring_endomorphism, val_166 p k g 1 ∨ g ∈ growth_subalgebra.T e.H ⊤ → g ∈ finite_place_sum e k E₀) ∧ uniform_parity_lift_condition e k fun {_ a _ _} I => ∀ z ∈ characteristic_locus I E₀, ∀ θ y E (c : valuation_polynomial_data_1 e),
    ∀ g ∈ satisfies_polynomial_system e.H e.μ e.valuation_ring_endomorphism, int_102 D p θ → trdeg_of_independent_coordinate_polynomials θ y = y → a.power_series_evaluation_condition ((e.ι.comp z).comp I.x) y E → E * intermediate_field_of_polynomial_hypotheses θ = bounded_weighted_family_estimate e c * E →
      val_166 p k (g * I.e.map z * c) (I.e.map z) → g ∈ finite_place_sum e k E₀
def polynomial_valuation_condition_82 : Prop := uniform_matrix_algebra_condition fun {_ _ p _} e _ => ∀ k E₀, 0 < k → ArithmeticProjectorData e E₀ → ∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ h ∈ finite_place_sum e k E₀, ∃ π : valuation_polynomial_data_1 e,
  AuxiliaryHypotheses e.H π i ∧ (∀ ν (u : e.Wˣ), bounded_linear_family e.H π i ν → e.valuation_ring_endomorphism u = u → val_166 p 1 (h * e.H.exists_uniform_valuation_bound_of_is_algebraic ν u) (e.H.exists_uniform_valuation_bound_of_is_algebraic ν u * h)) ∧ ∃ (x : e.W) (v : complex_coordinate_condition e.s.N e.W),
    IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j
def valuation_polynomial_compatibility_1 : Prop := uniform_matrix_algebra_condition fun e _ => ∀ k E₀, ArithmeticProjectorData e E₀ → uniform_parity_lift_condition e k fun {_ _ U _} I => ∀ g ∈ satisfies_polynomial_system e.H e.μ e.valuation_ring_endomorphism, U.polynomial_ideal_point_set_condition (compatible_ring_homs I E₀ g)

def valuation_polynomial_condition_4 : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => padic_specialization_property e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ U x x' Γ, IsQuasiperiodicLift a N a' κ U x x' Γ →
  subspace_weight e N a a' κ U.j x x' Γ ∧ RingBifiltration e.H e.μ Γ ∧ FilteredCoefficientConditions a a' x x' Γ ∧
  (∀ φ, integral_matrix_polynomial_bound.Lift a' φ → IsUnit (exists_open_root_multiplicity_bound e.H e.μ ((e.Φ a' φ).map x'))) ∧ (∀ z : U.S →+* e.w.V, z.comp U.j = e.ι →
    ∃ α y, permutation_support_condition e.w D α ∧ IndicatorDecomposition e N a a' κ α y (z.comp x) (z.comp x') (Γ.map z)) ∧
  (∀ V π, SurjectiveParabolicLieEndomorphism U V π → IsQuasiperiodicLift a N a' κ V (π.comp x) (π.comp x') (Γ.map π)) ∧
  ∀ b ∈ e.𝒜 L, ∀ c ∈ e.𝒜 L, ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ η g η' g', Over c a' η g 1 → Over c b η' g' (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1) → ∀ (A : Type) [CommRing A]
    (z : U.S →+* A) (ζ : c.R →+* A), IsAdicComplete (differential_lie_comparison_reindex p A) A → ζ.comp η = z.comp x' → ∃ (V : weighted_degree e) (π : _) (ζ' : c.R →+* V.S) (z' : V.S →+* A),
      SurjectiveParabolicLieEndomorphism U V π ∧ z'.comp π = z ∧ z'.comp ζ' = ζ ∧ RingHom.comp ζ' η = π.comp x' ∧ IsQuasiperiodicLift a N b (skew_adjoint_of_hermitian_contraction p (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1) * κ) V (π.comp x)
        (RingHom.comp ζ' η') ((g' * g⁻¹).1.map ζ' * Γ.map π)
def product_locus_dimension_bound_1 : Prop := uniform_matrix_algebra_condition fun {_ _ p _} e _ => ∀ N, uniform_parity_lift_condition e (4 * N + 1) fun {_ _ U _} I => U.auxiliary_matrix_minor → ∀ n ∈ PeriodPairCorrespondence p e.H e.μ e.valuation_ring_endomorphism N,
  ∃ a' κ V π x' g, HomogeneousMonomialCircuit N a' κ I n V π x' g ∧ V.auxiliary_matrix_minor
def complexity_derivative_condition : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => ∀ N α y β β' α', PairedRepresentationBounds e N α y → int_102 D p β → int_102 D p β' → α' * β = β' * α →
  WeightedPullbackData D D (p ^ (2 * N)) α' → padic_specialization_property e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ ξ coordinate_values E E', a.power_series_evaluation_condition ξ (trdeg_of_independent_coordinate_polynomials β y) E → a'.power_series_evaluation_condition coordinate_values (trdeg_of_independent_coordinate_polynomials α' (trdeg_of_independent_coordinate_polynomials β y)) E' →
    ∃ U x x' Γ, IsQuasiperiodicLift a N a' (skew_adjoint_of_hermitian_contraction p α') U x x' Γ ∧ ∃ z ∈ U.FilteredRationalSection, ξ = (e.ι.comp z).comp x ∧ coordinate_values = (e.ι.comp z).comp x' ∧
      IndicatorDecomposition e N a a' (skew_adjoint_of_hermitian_contraction p α') α' (trdeg_of_independent_coordinate_polynomials β y) ξ coordinate_values (Γ.map (e.ι.comp z))
def exists_adjoint_weight_projector : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => ∀ N α, PairedRepresentationBounds e N α D.y₀ → permutation_support_condition e.w D α ∧ WeightedPullbackData D D (p ^ N) (α * (e.δ ^ N)⁻¹) ∧
  (∃ j, 0 < j ∧ WeightedPullbackData D D (p ^ j) (α * e.δ ^ j * α⁻¹))
def number_field_mv_polynomial_condition : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => ∀ N β, int_102 D p β → (∀ α, WeightReflectionOrbit e N α (trdeg_of_independent_coordinate_polynomials β D.y₀) → WeightedPullbackData D D (p ^ (2 * N)) α → integral_matrix_polynomial_bound.Eqv p 3 α 1 →
    PairedRepresentationBounds e N α (trdeg_of_independent_coordinate_polynomials β D.y₀)) ∧ ∀ α α', PairedRepresentationBounds e N α (trdeg_of_independent_coordinate_polynomials β D.y₀) → PairedRepresentationBounds e N α' (trdeg_of_independent_coordinate_polynomials β D.y₀) → padic_specialization_property e fun b => padic_specialization_property e fun b' => ∀ ξ coordinate_values (E E' : OrthogonalTripotentDecomposition e)
      (g : transform_compatible e.s.N e.w.V), b.power_series_evaluation_condition ξ (trdeg_of_independent_coordinate_polynomials α (trdeg_of_independent_coordinate_polynomials β D.y₀)) E → b'.power_series_evaluation_condition coordinate_values (trdeg_of_independent_coordinate_polynomials α' (trdeg_of_independent_coordinate_polynomials β D.y₀)) E' → IsUnit g →
      E' * intermediate_field_of_polynomial_hypotheses α' = g.map e.w.V.subtype * E * intermediate_field_of_polynomial_hypotheses α → ∃ γ ∈ D.norm_kronecker_eq_mul 3, α' = integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1 * α
def weighted_residue_bound : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => padic_specialization_property e fun {L} a => ∀ a₁ ∈ e.𝒜 L, ∀ a₂ ∈ e.𝒜 L, ∀ N, ∀ κ₁ ∈ exists_subgroup_matrix_decomposition D p 3, ∀ κ₂ ∈ exists_subgroup_matrix_decomposition D p 3,
  ∀ (U : weighted_degree e) x x₁ x₂ (Γ g : transform_compatible e.s.N U.S), IsUnit g → IsQuasiperiodicLift a N a₁ κ₁ U x x₁ Γ → IsQuasiperiodicLift a N a₂ κ₂ U x x₂ (g * Γ) →
    subspace_weight e 0 a₁ a₂ (κ₂ * κ₁⁻¹) U.j x₁ x₂ g
def integer_polynomial_root_and_separation_bounds : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => padic_specialization_property e fun {L} a => ∀ (A : Type) [CommRing A] (j : e.W →+* A), comm_ring_condition p A →
  ∀ κ ∈ exists_subgroup_matrix_decomposition D p 3, (∀ b ∈ e.𝒜 L, ∀ x x' g i f i' f', subspace_weight e 0 a b κ j x x' g → integral_matrix_polynomial_bound.SmoothCoordinateFrame a i f → integral_matrix_polynomial_bound.SmoothCoordinateFrame b i' f' →
    ∀ l l', x (f l) * x' (f' l') = x (f l') * x' (f' l)) ∧ ∃ (n : ℕ) (u u' : Fin n → a.R), (p : a.R) ∣ ∑ l, u l * u' l - 1 ∧
    ∀ (x x' : a.R →+* A) g, subspace_weight e 0 a a κ j x x' g → IsUnit (∑ l, x (u l) * x' (u' l)) → Nontrivial A → x = x' ∧ g = 1 ∧ matrix_congruent_at_level L κ 1
def bounded_splitting_with_affine_relations : Prop := uniform_matrix_algebra_condition fun {_ _ p _} e _ => ∀ N k, uniform_parity_lift_condition e k fun I => ∀ n a' κ V π x' g, HomogeneousMonomialCircuit N a' κ I n V π x' g →
  ∀ (O K : Type) [CommRing O] [Field K] [IsAlgClosed K] (ρ : O →+* LaurentSeries K) (z : V.S →+* O), comm_ring_condition p O → Function.Surjective ρ →
    RingHom.ker ρ = differential_lie_comparison_reindex p O → laurent_series_compatible ρ (z.comp (π.comp I.x)) → ∃ (V' : weighted_degree e) (z' : V'.S →+* O), ∃ b π' y g', SurjectiveParabolicLieEndomorphism V V' π' ∧
      HomogeneousMonomialCircuit N b κ I n V' (π'.comp π) y g' ∧ z'.comp π' = z ∧ laurent_series_compatible ρ (z'.comp y)
def independent_multiples_small_span_bound : Prop := uniform_matrix_algebra_condition fun {_ _ p _} e _ => ∀ N, uniform_parity_lift_condition e (4 * N + 1) fun {_ _ U _} I => ∀ n ∈ PeriodPairCorrespondence p e.H e.μ e.valuation_ring_endomorphism N,
  ∀ P : Ideal U.S, P.IsPrime → (p : U.S) ∈ P → ∃ a' κ V π x' g, HomogeneousMonomialCircuit N a' κ I n V π x' g ∧ ∃ Q : Ideal V.S, Q.IsPrime ∧ Q.comap π = P
def lattice_span_and_multiple_condition : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => ∀ N, uniform_parity_lift_condition e (4 * N + 1) fun {L a U _} I => ∀ a' ∈ e.𝒜 L, ∀ κ ∈ exists_subgroup_matrix_decomposition D p 3,
  ∀ (O : Type) [CommRing O] φ (z : U.S →+* O) x' Γ, action_order_condition p φ φ (RingHom.id O) → subspace_weight e N a a' κ (z.comp U.j) (z.comp I.x) x' Γ →
    ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (i : O →+* T), ∃ n ∈ PeriodPairCorrespondence p e.H e.μ e.valuation_ring_endomorphism N, ∃ (V : weighted_degree e) (w : V.S →+* T), ∃ π y g, action_order_condition p φ ψ i ∧
      HomogeneousMonomialCircuit N a' κ I n V π y g ∧ w.comp π = i.comp z ∧ w.comp y = i.comp x' ∧ (g * n.map V.j * I.e.map π).map w = Γ.map i
def polynomial_valuation_condition_65 : Prop := automorphic_norm_condition_1 → prime_integrality_condition_1 → prime_ideal_condition_5 → subspace_weight_under_matrix_action → pair_lift_with_constant_coefficients → ComplexMatrixHypotheses → ideal_condition_6 → polynomial_integrality_principle → bounded_presentation_embedding → analytic_polynomial_family_condition_2 → mv_polynomial_integrality → theta_integrality_condition → polynomial_integrality_condition → integral_polynomial_hypothesis_1 → filtration_even_theta_condition → polynomial_descent_of_iterate → integral_evaluation_condition_1 → mul_pair_matrix_eq_mul_single → valuation_polynomial_hypothesis_1 →
  valuation_polynomial_condition_4 → weighted_residue_bound → integer_polynomial_root_and_separation_bounds → bounded_splitting_with_affine_relations → independent_multiples_small_span_bound → lattice_span_and_multiple_condition → sized_presentation_condition
def polynomial_valuation_extension : Prop := automorphic_norm_condition_1 → mv_polynomial_integrality_condition_1 → mv_polynomial_integrality → irreducibility_polynomial_measure_condition → mul_pair_matrix_eq_mul_single → number_field_valuation_criterion → finite_family_index_3 → subspace_weight_descent

end finite_scale_index.period_coordinate_list
