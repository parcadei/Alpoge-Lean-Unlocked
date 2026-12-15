import P.AnalyticParametrization_M51321
import P.FiniteRelationWitnesses_M03304

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison
open Matrix finite_scale_index.RankedValueSpace Filter Topology
open multivariate_polynomial_analytic_hypothesis (Pad_200 Ari_100 Eqv pairing_condition_of_abs_det_le CommonFormallyEtaleHypersurfaceChart valuation_neighborhood_condition sum_sq_norm_inner_matrix_mul_vec_eq)

def DifferentialTaylorMap (φ : ℂ → ℂ) (S : PowerSeries ℂ) : Prop :=
  AnalyticAt ℂ φ 0 ∧ ∀ n, PowerSeries.coeff n S = iteratedDeriv n φ 0 / n.factorial
section
variable {D : IsHypersurfacePresentation} (s : HomogeneousMonomialCircuit)
abbrev DifferentialGeneratingSystem (D : IsHypersurfacePresentation) := Matrix (Fin s.s.N) (Fin D.n) ℂ
def ZeroFreePolydisc (E : DifferentialGeneratingSystem s D) (Z : complex_coordinate_condition s.s.N ℂ) (x : complex_coordinate_condition D.n ℝ) : Prop := x ∈ D.X ∧ integral_matrix_polynomial_bound.Frame s.s x (ex s.H (-Z) * E)
def BranchedFiberData (E : DifferentialGeneratingSystem s D) (Z : complex_coordinate_condition s.s.N ℂ) (w : ℂ → complex_coordinate_condition D.n ℝ) : Prop := ad s.H.L ℂ Z ^ 3 = 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), ZeroFreePolydisc s E (z • Z) (w z)
def BoundedLieFiltration (Λ : growth_subalgebra.IntegralLieBracketBasis s.l) (E : DifferentialGeneratingSystem s D) : Set (complex_coordinate_condition D.n ℝ) := {x | ∃ Z, wit_100 s.H s.μ Λ Z ∧ ZeroFreePolydisc s E Z x}
def ConvexEquivariantParametrization (Λ : growth_subalgebra.IntegralLieBracketBasis s.l) (E : DifferentialGeneratingSystem s D) (S : Set (complex_coordinate_condition D.n ℝ)) : Prop :=
  ∀ Z w, wit_100 s.H s.μ Λ Z → BranchedFiberData s E Z w → ∀ᶠ z in 𝓝 (0 : ℂ), w z ∈ S
def growth_coordinate_locus (Λ : growth_subalgebra.IntegralLieBracketBasis s.l) : Set (complex_coordinate_condition s.s.N ℂ) := {a | ∀ i, a i ≠ 0 → s.H.wt i ∈ Λ}
def root_lattice_data (U : RootCorootAxioms D.n) (t : complex_coordinate_condition D.n ℤ) (y : complex_coordinate_condition D.n ℝ) (Λ : growth_subalgebra.IntegralLieBracketBasis s.l) (E : DifferentialGeneratingSystem s D) : Prop :=
  GeneralPosition_1 D U t y ∧ ZeroFreePolydisc s E 0 y ∧ E.mulVec '' invariant_eq_prod_one_sub_sq D U t y = growth_coordinate_locus s Λ
def det_linear_evaluations_eq_det_mul_det (Λ : growth_subalgebra.IntegralLieBracketBasis s.l) : ℕ := Nat.card {i // s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ}
end
def universal_directional_condition (Q : ∀ (D : IsHypersurfacePresentation) (s : HomogeneousMonomialCircuit), DifferentialGeneratingSystem s D → complex_coordinate_condition D.n ℝ → Prop) : Prop := ∀ D s E y, ZeroFreePolydisc s E 0 y → Q D s E y
def zero_free_polydisc_criterion : Prop := universal_directional_condition fun D s E y => (∀ x, ZeroFreePolydisc s E 0 x → x = y) ∧ (∀ q, Lie.ProductFieldAutomorphism s.H.L q → RingBifiltration s.H s.μ q → ZeroFreePolydisc s (q * E) 0 y) ∧
  (∀ E', ZeroFreePolydisc s E' 0 y → ∃ q, Lie.ProductFieldAutomorphism s.H.L q ∧ RingBifiltration s.H s.μ q ∧ E' = q * E) ∧
  (∀ d α E', integral_matrix_polynomial_bound.WeightedPullbackData D D d α → E' * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α = E → ZeroFreePolydisc s E' 0 (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α y)) ∧ ∀ Z, ad s.H.L ℂ Z ^ 3 = 0 → (∃ w, BranchedFiberData s E Z w) ∧
    ∀ w, BranchedFiberData s E Z w → AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) 0 ∧ (fun z => w z - y) =O[𝓝 0] fun z => z
def analytic_polynomial_condition_7 : Prop := universal_directional_condition fun D s E _ => ∀ V y₁, D.lie_subspace_compatible V y₁ → ∃ T : Set (MvPolynomial (Fin s.s.N) ℂ), ∀ Z x,
  wit_100 s.H s.μ ⊤ Z → ZeroFreePolydisc s E Z x → (x ∈ D.analytic_sequence_of_auxiliary_hypotheses V y₁ ↔ ∀ P ∈ T, MvPolynomial.eval Z P = 0)
def polynomial_valuation_test_1 : Prop := universal_directional_condition fun D s E _ => ∀ Λ M U y₀, D.lie_subspace_compatible U y₀ → ConvexEquivariantParametrization s Λ E (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y₀)) →
  ∃ γ ∈ D.norm_kronecker_eq_mul M, BoundedLieFiltration s Λ E ⊆ arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U y₀
def analytic_substitution_hypothesis : Prop := universal_directional_condition fun _ s E _ => ∀ Λ, ∀ q ∈ growth_subalgebra.G s.H Λ ⊤, RingBifiltration s.H s.μ q → ConvexEquivariantParametrization s Λ (q * E) (BoundedLieFiltration s Λ E)
def local_bounded_lie_filtration_condition : Prop := ∀ (D : IsHypersurfacePresentation) s U t y Λ (E : DifferentialGeneratingSystem s D), root_lattice_data s U t y Λ E → BoundedLieFiltration s Λ E ⊆ D.analytic_sequence_of_auxiliary_hypotheses U y ∧ det_linear_evaluations_eq_det_mul_det s Λ = D.dyadic_quadratic_valuation_bound U y ∧
  ∀ᶠ x in 𝓝[D.analytic_sequence_of_auxiliary_hypotheses U y] y, x ∈ BoundedLieFiltration s Λ E

variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ}
def hom_100 (C : D.LevelIndexedCoordinateFamily) (v : Pad_200 p) (κ : ℕ) (f : complex_coordinate_condition D.n ℝ → ℂ) (y : complex_coordinate_condition D.n ℝ) : ℝ := v.ν (f y) / sum_sq_norm_inner_matrix_mul_vec_eq C v y ^ κ
def finite_place_sum (D : IsHypersurfacePresentation) {p : ℕ} (j M : ℕ) (k : transform_compatible D.n (EventuallyRingHom p)) : Set (transform_compatible D.n ℚ) := {α | integral_matrix_polynomial_bound.WeightedPullbackData D D (p ^ j) α ∧ matrix_congruent_at_level M (skew_adjoint_of_hermitian_contraction p α) k}
def substitution_valuation_extension_condition : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) p (v : Pad_200 p) k M, RationalBoxApproximation.DifferentialHeightData D 3 (C.θ 3) k → 0 < M → 3 ∣ M →
  (∀ κ f, (CommonFormallyEtaleHypersurfaceChart C v M κ f → D.OrthogonalTripotentDecomposition M (k * κ) f) ∧ (D.OrthogonalTripotentDecomposition M (k * κ) f → ∃ a : ℂ, a ≠ 0 ∧ CommonFormallyEtaleHypersurfaceChart C v M κ (a • f))) ∧
  (∀ y ∈ D.X, ∃ (κ : ℕ) (g : complex_coordinate_condition D.n ℝ → ℂ), g y ≠ 0 ∧ ∀ a, CommonFormallyEtaleHypersurfaceChart C v M κ fun x => g x * C.θ M x a) ∧
  (∀ S, fib_100.SubspaceDivisorData D M S → ∀ y ∈ D.X, y ∉ S → ∃ κ f, CommonFormallyEtaleHypersurfaceChart C v M κ f ∧ f y ≠ 0 ∧ ∀ x ∈ S, f x = 0) ∧
  ∀ (w : integral_matrix_polynomial_bound.PadicComplexValuation p) κ f i, (∀ x, x ∈ w.V ↔ v.ν x ≤ 1) → CommonFormallyEtaleHypersurfaceChart C v M κ f → integral_matrix_polynomial_bound.has_normalized_inverse_data w C M i fun x => f x / C.θ 3 x i ^ κ
def analytic_growth_condition : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) k M κ f i, Top.is_admissible_form D → RationalBoxApproximation.DifferentialHeightData D 3 (C.θ 3) k → 0 < M → 3 ∣ M → D.OrthogonalTripotentDecomposition M (k * κ) f →
  ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → ∃ (n : ℕ) (g : Bool → complex_coordinate_condition D.n ℝ → ℂ), (∀ x ∈ D.X, f x * C.θ 3 x i ^ n = g true x - g false x) ∧
    ∀ b, D.OrthogonalTripotentDecomposition M (k * (κ + n)) (g b) ∧ ∃ P : Polynomial (MvPolynomial (Fin (C.r 3)) ℂ),
      (∀ x ∈ D.X, C.θ 3 x i ≠ 0 → P.eval₂ (MvPolynomial.eval (SiegelGeometry.F.exists_intermediate_field_with_indep_generators (C.θ 3) i x)) (g b x / C.θ 3 x i ^ (κ + n)) = 0) ∧
      P.derivative.eval₂ (MvPolynomial.eval (SiegelGeometry.F.exists_intermediate_field_with_indep_generators (C.θ 3) i y)) (g b y / C.θ 3 y i ^ (κ + n)) ≠ 0
def bounded_finite_place_representatives : Prop := ∀ (D : IsHypersurfacePresentation) (d M : ℕ), 0 < M → (∃ T : Finset (transform_compatible D.n ℚ), ∀ α, integral_matrix_polynomial_bound.WeightedPullbackData D D d α → ∃ β ∈ T, ∃ γ ∈ D.norm_kronecker_eq_mul M,
    α = inv_height_bound_iff_mul_mem γ * β) ∧ ∀ (p j : ℕ) (k : transform_compatible D.n (EventuallyRingHom p)), M.Coprime p → ∃ T : Finset (transform_compatible D.n ℚ), T.card ≤ p ^ (2 * j * D.n ^ 2) ∧
    ↑T ⊆ finite_place_sum D j M k ∧ ∀ α ∈ finite_place_sum D j M k, ∃! β, β ∈ T ∧ ∃ γ ∈ D.norm_kronecker_eq_mul M, α = inv_height_bound_iff_mul_mem γ * β
def intermediate_field_valuation_condition_22 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (p : ℕ) [Fact p.Prime] (v : Pad_200 p) j a M κ f (k : transform_compatible D.n (EventuallyRingHom p)), Ari_100 p M → finite_feature_condition C v j a →
  CommonFormallyEtaleHypersurfaceChart C v M κ f → (finite_place_sum D j M k).Nonempty →
  ∃ (n : ℕ) (Ψ : complex_coordinate_condition D.n ℝ → ℂ), 0 < n ∧ n ≤ p ^ (2 * j * D.n ^ 2) ∧ CommonFormallyEtaleHypersurfaceChart C v M (n * κ) Ψ ∧ ∀ y ∈ D.X,
    (∀ β ∈ finite_place_sum D j M k, hom_100 C v (n * κ) Ψ y ≤ hom_100 C v κ f (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials β y) ∧ ∀ m, valuation_neighborhood_condition D f (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials β y) m → valuation_neighborhood_condition D Ψ y m) ∧
    ∃ β ∈ finite_place_sum D j M k, hom_100 C v κ f (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials β y) ^ n ≤ p ^ ((a + 1) * κ * n) * hom_100 C v (n * κ) Ψ y
def analytic_polynomial_condition_129 : Prop := substitution_valuation_extension_condition → bounded_finite_place_representatives → height_lower_bound_under_transport

def Com_101 (s : HomogeneousMonomialCircuit) {m : ℕ} {R A : Type} [CommRing R] [CommRing A] (t : Fin m → R) (B : Fin m → complex_coordinate_condition s.s.N R)
    (ψ : R →+* PowerSeries A) (Z : complex_coordinate_condition s.s.N A) : Prop := ∃ Y : transform_compatible s.s.N (PowerSeries A),
  Y.map PowerSeries.constantCoeff = 1 ∧ RingBifiltration s.H s.μ (Y * ex s.H fun i => .X * .C (Z i)) ∧
    Y.map PowerSeries.derivativeFun = ad s.H.L _ (∑ j, (ψ (t j)).derivativeFun • fun c => ψ (B j c)) * Y
def generic_fiberwise_relations_uniqueness : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (s : HomogeneousMonomialCircuit) K N (g : integral_matrix_polynomial_bound.IntegerRingDomain C s.s K N) (ψ ψ' : g.R →+* PowerSeries ℂ) Z,
  (∀ r, (ψ r).constantCoeff = (ψ' r).constantCoeff) → (∀ a, ψ (g.o a) = ψ' (g.o a)) → Com_101 s g.t g.A ψ Z → Com_101 s g.t g.A ψ' Z → ψ = ψ'
def generic_fiberwise_taylor_realization : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (s : HomogeneousMonomialCircuit) K N (g : integral_matrix_polynomial_bound.IntegerRingDomain C s.s K N) x y E Z w, g.power_series_evaluation_condition x y E → BranchedFiberData s E Z w →
  ∃ ψ : g.R →+* PowerSeries ℂ, (∀ r, (ψ r).constantCoeff = x r) ∧ (∀ a, ψ (g.o a) = .C (x (g.o a))) ∧ Com_101 s g.t g.A ψ Z ∧
    ∀ j, DifferentialTaylorMap (fun z => SiegelGeometry.F.exists_intermediate_field_with_indep_generators (C.θ 3) g.i (w z) j) (ψ (g.f j))
def power_series_lift_of_ad_cube_eq_zero : Prop := embedding_family_condition fun {p} e _ => ∀ (R : Type) [CommRing R] (a : ScaledLaurentMonomialData e.s.N e.s.m R) (x : R →+* e.w.V) (Z : complex_coordinate_condition e.s.N e.w.V),
  a.AffineRelationSystem p e.H e.μ ⊤ → ad e.H.L _ Z ^ 3 = 0 → ∃ ψ : R →+* PowerSeries e.w.V, PowerSeries.constantCoeff.comp ψ = x ∧
    (∀ c, (∀ i, a.d i c = 0) → ψ c = .C (x c)) ∧ Com_101 e.toHomogeneousMonomialCircuit a.t a.A ψ ((p : e.w.V) • Z) ∧
    ∀ ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V, ∃ Y, SelfAdjointLieProjection e.H a (Ideal.span {(p : e.w.V)}) x (ev.toRingHom.comp ψ) Y ∧
      RingBifiltration e.H e.μ (Y * ex e.H ((ev .X * p) • Z))
def analytic_polynomial_family_condition : Prop := ∀ p (e : Loc p) (m : ℕ), (∀ τ : Fin m → e.w.V, (∀ i, e.v.ν (τ i).1 < 1) →
    ∃! ev : MvPowerSeries (Fin m) e.w.V →ₐ[e.w.V] e.w.V, ∀ i, ev (.X i) = τ i) ∧
  (∀ h_arg_1796 : MvPowerSeries (Fin m) e.W →+* e.w.V, (∀ x, h_arg_1796 (.C x) = e.ι x) →
    ∃ ev : MvPowerSeries (Fin m) e.w.V →ₐ[e.w.V] e.w.V, ev.toRingHom.comp (MvPowerSeries.map e.ι) = h_arg_1796) ∧
  ∀ (G : MvPowerSeries (Fin m) e.w.V) (ev eval_sum_eq_zero_map : MvPowerSeries (Fin m) e.w.V →ₐ[e.w.V] e.w.V) (A ρ : ℝ) (B : ℕ), 0 < B →
    (p : ℝ)⁻¹ ^ B ≤ ρ → ρ < 1 → (∀ i, e.v.ν (eval_sum_eq_zero_map (.X i) - ev (.X i)).1 ≤ ρ) → (∀ h_arg_14743 : _ →ₐ[e.w.V] e.w.V,
      (∀ i, e.v.ν (h_arg_14743 (.X i) - ev (.X i)).1 ≤ (p : ℝ)⁻¹ ^ B) → e.v.ν (h_arg_14743 G).1 ≤ p ^ (-A)) → e.v.ν (eval_sum_eq_zero_map G).1 ≤ ρ ^ (A / B)

variable [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p}
def LieRepresentationData (M : ℕ) (k : transform_compatible D.n (EventuallyRingHom p)) (P : WittCoordinateLift e) (y : complex_coordinate_condition D.n ℝ) (E : OrthogonalTripotentDecomposition e) : Prop :=
  k ∈ exists_subgroup_matrix_decomposition D p 3 ∧ ∃ a ∈ exists_subgroup_matrix_decomposition D p M, RankedValueSpace.Eq P ⟨y, a * k, E⟩
def AffineLieMorphism (P : WittCoordinateLift e) (h : transform_compatible e.s.N ℂ) : Prop := IsUnit h ∧ ∃ c x, ∃ k : transform_compatible e.s.N e.w.V, Lie.ProductFieldAutomorphism e.H.L k ∧ RingBifiltration e.H e.μ k ∧
  EtaleSolution P c x (h * k.map e.w.V.subtype)
def AlgebraicCoordinateData (P : WittCoordinateLift e) (h : transform_compatible e.s.N ℂ) (Z : complex_coordinate_condition e.s.N ℂ) (Q : WittCoordinateLift e) : Prop := rational_matrix_point_condition P Q ∧ ZeroFreePolydisc e.toHomogeneousMonomialCircuit (h⁻¹ * Q.E) Z Q.y
variable (e) in
def WeightedIrreducibilityBounds (B : ℕ) (Z : complex_coordinate_condition e.s.N ℂ) : Prop := ad e.H.L ℂ Z ^ 3 = 0 ∧ ∀ i, e.v.ν (Z i) ≤ (p : ℝ)⁻¹ ^ B
def signed_level_modular_matrix_condition : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => (∀ P : WittCoordinateLift e, P.AffineRelationSystem → ∃ k y E, ∀ M, LieRepresentationData M k P y E) ∧
  (∀ M k (P : WittCoordinateLift e) y E, Ari_100 p M → LieRepresentationData M k P y E →
    (∀ y' E', LieRepresentationData M k P y' E' ↔ ∃ γ ∈ D.norm_kronecker_eq_mul M, y' = arithmeticAction_1 γ y ∧ E' * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (inv_height_bound_iff_mul_mem γ) = E) ∧
    (∀ Q, CompatibleValuationFamily P Q → Q.AffineRelationSystem → ∃ y' E', LieRepresentationData M k Q y' E') ∧ ∀ j Q k' y' E', orbit_approximation (p ^ j) P Q → LieRepresentationData M k' Q y' E' →
      ∃ α ∈ finite_place_sum D j M (k' * k⁻¹), y' = integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α y ∧ E' * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α = E) ∧
  ∀ (P : WittCoordinateLift e) h, AffineLieMorphism P h → (∀ M k y E, LieRepresentationData M k P y E → ZeroFreePolydisc e.toHomogeneousMonomialCircuit (h⁻¹ * E) 0 y) ∧ ∀ Z, WeightedIrreducibilityBounds e 1 Z →
    (∃ Q, AlgebraicCoordinateData P h Z Q) ∧ ∀ Q, AlgebraicCoordinateData P h Z Q → AffineLieMorphism Q (h * ex e.H Z) ∧ ∀ Q', AlgebraicCoordinateData P h Z Q' → RankedValueSpace.Eq Q Q'
def exists_bounded_signed_level_realization : Prop := uniform_matrix_algebra_condition fun {_ C p _} e _ => ∀ M k (P : WittCoordinateLift e) c h (σ : Type) [Finite σ] (F : c.R →+* MvPowerSeries σ e.w.V), Ari_100 p M →
  EtaleSolution P c (MvPowerSeries.constantCoeff.comp F) h → ∀ i f₀, integral_matrix_polynomial_bound.SmoothCoordinateFrame c i f₀ → ∀ κ f, CommonFormallyEtaleHypersurfaceChart C e.v M κ f →
    ∃ G : MvPowerSeries σ e.w.V, ∀ (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) Q h' y E, CompatibleValuationFamily P Q →
      EtaleSolution Q c (ev.toRingHom.comp F) h' → LieRepresentationData M k Q y E → integral_matrix_polynomial_bound.ScaledLaurentMonomialData e.w C i y ∧ f y / C.θ 3 y i ^ κ = (ev G).1
def analytic_continuation_condition_1 : Prop := uniform_matrix_algebra_condition fun {_ C p _} e _ => ∀ M k (P : WittCoordinateLift e) h y E Z w, Ari_100 p M → AffineLieMorphism P h → LieRepresentationData M k P y E → WeightedIrreducibilityBounds e 1 Z →
  BranchedFiberData e.toHomogeneousMonomialCircuit (h⁻¹ * E) Z w → ∃ i, integral_matrix_polynomial_bound.ScaledLaurentMonomialData e.w C i y ∧ ∀ κ f, CommonFormallyEtaleHypersurfaceChart C e.v M κ f → ∃ S : PowerSeries e.w.V,
    DifferentialTaylorMap (fun z => f (w z) / C.θ 3 (w z) i ^ κ) (S.map e.w.V.subtype) ∧ ∀ (ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V) Q y' E',
      AlgebraicCoordinateData P h ((ev .X).1 • Z) Q → LieRepresentationData M k Q y' E' → integral_matrix_polynomial_bound.ScaledLaurentMonomialData e.w C i y' ∧ f y' / C.θ 3 y' i ^ κ = (ev S).1
def analytic_continuation_of_valued_polynomial : Prop := RankedValueSpace.valuation_reduction_principle → box_prime_integrality_condition → prime_integrality_condition_1 → zero_free_polydisc_criterion → substitution_valuation_extension_condition → analytic_growth_condition → generic_fiberwise_relations_uniqueness → generic_fiberwise_taylor_realization → power_series_lift_of_ad_cube_eq_zero → analytic_polynomial_family_condition → signed_level_modular_matrix_condition → exists_bounded_signed_level_realization → analytic_continuation_condition_1
def frobenius_lift_coordinate_realization : Prop := uniform_matrix_algebra_condition fun {_ _ p _} e _ => ∀ Λ (P : WittCoordinateLift e) (Δ : PowerSeriesFrobeniusLift Λ P), (AffineLieMorphism P (e.C Δ.h) → ∃ ev, Δ.power_series_evaluation_condition 0 P ev (e.C Δ.h)) ∧
  ∀ ρ U ev g, Δ.power_series_evaluation_condition ρ U ev g → AffineLieMorphism U g ∧ ((p : ℝ)⁻¹ ≤ ρ → (∀ Z Q, WeightedIrreducibilityBounds e 1 Z → AlgebraicCoordinateData U g Z Q → Z ∈ growth_coordinate_locus e.toHomogeneousMonomialCircuit Λ →
    ∃ eval_sum_eq_zero_map g', Δ.power_series_evaluation_condition ρ Q eval_sum_eq_zero_map g') ∧ ∀ (B : ℕ) (eval_sum_eq_zero_map : _ →+* e.w.V), 0 < B → (∀ x, eval_sum_eq_zero_map (.C x) = e.ι x) →
      (∀ i, e.v.ν (eval_sum_eq_zero_map (.X i) - ev (.X i)).1 ≤ (p : ℝ)⁻¹ ^ B) → ∃ Z Q g', wit_100 e.H e.μ Λ Z ∧ WeightedIrreducibilityBounds e B Z ∧ AlgebraicCoordinateData U g Z Q ∧ Δ.power_series_evaluation_condition ρ Q eval_sum_eq_zero_map g')
def analytic_polynomial_compatibility_1 : Prop := uniform_matrix_algebra_condition fun {D C p _} e _ => ∀ M k Λ (P : WittCoordinateLift e) (Δ : PowerSeriesFrobeniusLift Λ P) ρ U ev g y E U' eval_sum_eq_zero_map g' y' E', Ari_100 p M → (p : ℝ)⁻¹ ≤ ρ →
  Δ.power_series_evaluation_condition ρ U ev g → LieRepresentationData M k U y E → Δ.power_series_evaluation_condition ρ U' eval_sum_eq_zero_map g' → LieRepresentationData M k U' y' E' →
  (∀ S, fib_100.SubspaceDivisorData D M S → ConvexEquivariantParametrization e.toHomogeneousMonomialCircuit Λ (g⁻¹ * E) S → ConvexEquivariantParametrization e.toHomogeneousMonomialCircuit Λ (g'⁻¹ * E') S) ∧ ∀ κ f, CommonFormallyEtaleHypersurfaceChart C e.v M κ f →
    (∀ m, valuation_neighborhood_condition D f y m → hom_100 C e.v κ f y' ≤ ρ ^ m) ∧ ∀ (A : ℝ) (B : ℕ), 0 < B → (∀ Z Q x F, wit_100 e.H e.μ Λ Z → WeightedIrreducibilityBounds e B Z →
      AlgebraicCoordinateData U g Z Q → LieRepresentationData M k Q x F → hom_100 C e.v κ f x ≤ p ^ (-A)) → hom_100 C e.v κ f y' ≤ ρ ^ (A / B)
def analytic_polynomial_growth_condition : Prop := RankedValueSpace.valuation_reduction_principle → zero_free_polydisc_criterion → substitution_valuation_extension_condition → analytic_polynomial_family_condition → signed_level_modular_matrix_condition → exists_bounded_signed_level_realization → analytic_continuation_condition_1 → frobenius_lift_coordinate_realization → analytic_polynomial_compatibility_1
def transport_up_to_two_group_actions : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => ∀ M k k' (U U' Q Q' : WittCoordinateLift e) h h' y E y' E' d α Z x F x' F', Ari_100 p M → AffineLieMorphism U h → AffineLieMorphism U' h' →
  LieRepresentationData M k U y E → LieRepresentationData M k' U' y' E' → integral_matrix_polynomial_bound.WeightedPullbackData D D d α → y' = integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α y → E' * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α = E → WeightedIrreducibilityBounds e 2 Z → WeightedIrreducibilityBounds e 2 ((h'⁻¹ * h) *ᵥ Z) →
  AlgebraicCoordinateData U h Z Q → AlgebraicCoordinateData U' h' ((h'⁻¹ * h) *ᵥ Z) Q' → LieRepresentationData M k Q x F → LieRepresentationData M k' Q' x' F' →
    ∃ γ ∈ D.norm_kronecker_eq_mul M, ∃ γ' ∈ D.norm_kronecker_eq_mul M, x' = arithmeticAction_1 γ' (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α (arithmeticAction_1 γ x))
def analytic_polynomial_hypothesis_15 : Prop := zero_free_polydisc_criterion → substitution_valuation_extension_condition → analytic_polynomial_family_condition → signed_level_modular_matrix_condition → analytic_continuation_condition_1 → transport_up_to_two_group_actions
def exists_translate_with_prime_power_estimate : Prop := uniform_matrix_algebra_condition fun {D C p _} e c => ∀ M k k' Λ (P P' : WittCoordinateLift e) (Δ : PowerSeriesFrobeniusLift Λ P) (Δ' : PowerSeriesFrobeniusLift Λ P') (r j a : ℕ) A U U' A' h_le_7084 h_le_7728 h_arg_5987
  h_arg_3186 g₁ g₂ g₃ g₄ y E y' E', Ari_100 p M → 0 < r → finite_feature_condition C e.v j a → Δ.power_series_evaluation_condition (p ^ (-1 / r : ℝ)) A h_le_7084 g₁ → Δ.power_series_evaluation_condition (p ^ (-1 / r : ℝ)) U h_le_7728 g₂ →
  Δ'.power_series_evaluation_condition (p ^ (-1 / r : ℝ)) U' h_arg_5987 g₃ → Δ'.power_series_evaluation_condition (p ^ (-1 / r : ℝ)) A' h_arg_3186 g₄ → orbit_approximation (p ^ j) U' U →
  (∀ i i', e.v.ν ((g₂⁻¹ * g₃) i i') ≤ p ^ j) → LieRepresentationData M k A y E → LieRepresentationData M k' A' y' E' → ∀ κ f m, CommonFormallyEtaleHypersurfaceChart C e.v M κ f → valuation_neighborhood_condition D f y m →
    ∃ β ∈ finite_place_sum D j M (k * k'⁻¹), hom_100 C e.v κ f (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials β y') ≤ p ^ (((a + 1) * κ : ℝ) - m / (r ^ 2 * p ^ (c * (j + 1))))
def analytic_polynomial_extension_condition_2 : Prop := RankedValueSpace.valuation_reduction_principle → zero_free_polydisc_criterion → intermediate_field_valuation_condition_22 → signed_level_modular_matrix_condition → frobenius_lift_coordinate_realization → analytic_polynomial_compatibility_1 → transport_up_to_two_group_actions → exists_translate_with_prime_power_estimate
def finite_place_action_factorization : Prop := ∀ (D : IsHypersurfacePresentation) (p : ℕ) [Fact p.Prime] U t y j z, ∀ k ∈ exists_subgroup_matrix_decomposition D p 3, 3 < p → GeneralPosition_1 D U t y →
  (∀ M, Ari_100 p M → ∃ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, ∃ β ∈ finite_place_sum D j M k, z = integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials β x) →
  ∃ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, ∃ (w : ℕ → matrix_transformation_group D.n), ∃ β₀ ∈ finite_place_sum D j 3 k, z = integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials β₀ x ∧ TwoPointTestFunction (fun M => (w M).1) (k⁻¹ * skew_adjoint_of_hermitian_contraction p β₀) ∧
    ∀ M, Ari_100 p M → (w M ∈ D.norm_kronecker_eq_mul 3 ∧ (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, pairing_condition_of_abs_det_le (w M).1 *ᵥ a ∈ U) ∧
      ∃ β ∈ finite_place_sum D j M k, z = integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials β (arithmeticAction_1 (w M) x)
def even_theta_condition_of_analytic_hypotheses : Prop := RankedValueSpace.valuation_reduction_principle → eliminant_differential_continuity_condition → box_prime_integrality_condition → zero_free_polydisc_criterion → polynomial_valuation_test_1 → analytic_substitution_hypothesis → local_bounded_lie_filtration_condition → intermediate_field_valuation_condition_22 → signed_level_modular_matrix_condition → frobenius_lift_coordinate_realization → analytic_polynomial_compatibility_1 → exists_translate_with_prime_power_estimate → finite_place_action_factorization → even_theta_compatibility

end finite_scale_index.PadicLieComparison
