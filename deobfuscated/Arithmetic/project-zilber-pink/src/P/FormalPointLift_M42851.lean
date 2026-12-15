import P.WeightedIrreducibilityBounds_M79516
import P.ExistsLocalAnalyticTest_M73067

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison
open Matrix finite_scale_index.RankedValueSpace Filter Topology
open multivariate_polynomial_analytic_hypothesis (Pad_200 Ari_100)
open W (BoundedAlgebraicInteger)

def automorphy_factor_submodule (s : HomogeneousMonomialCircuit) (Λ : growth_subalgebra.IntegralLieBracketBasis s.l) (a : complex_coordinate_condition s.s.N ℂ) : Prop := ∀ Z, wit_100 s.H s.μ Λ Z → ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 →
  (ex s.H (-Z) *ᵥ a) i ≠ 0 → s.H.wt i ∈ Λ
def exists_bifiltered_root_lattice_data : Prop := universal_directional_condition fun D s E y => ∀ U t, GeneralPosition_1 D U t y → ∃ q ∈ growth_subalgebra.G s.H ⊤ ⊤, RingBifiltration s.H s.μ q ∧ ∃ Λ, root_lattice_data s U t y Λ (q * E)
def mem_growth_locus_iff_ad_zero_and_automorphy : Prop := ∀ (D : IsHypersurfacePresentation) s U t y Λ (E : DifferentialGeneratingSystem s D), root_lattice_data s U t y Λ E → ∀ a, a ∈ growth_coordinate_locus s Λ ↔
  ad s.H.L ℂ (E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ∧ automorphy_factor_submodule s Λ a
def matrix_vector_condition_of_zariski_density : Prop := ∀ (s : HomogeneousMonomialCircuit) Λ q (T : Set (complex_coordinate_condition s.s.N ℂ)), Lie.ProductFieldAutomorphism s.H.L q → (∀ Z ∈ T, wit_100 s.H s.μ Λ Z ∧ ∃ Z', wit_100 s.H s.μ Λ Z' ∧
    RingBifiltration s.H s.μ (ex s.H (-Z') * q * ex s.H Z)) → (∀ P : MvPolynomial _ ℂ, (∀ Z ∈ T, MvPolynomial.eval Z P = 0) →
    ∀ Z, wit_100 s.H s.μ Λ Z → MvPolynomial.eval Z P = 0) → ∀ a, q *ᵥ a ∈ growth_coordinate_locus s Λ → automorphy_factor_submodule s Λ a

def exists_ad_polynomial_with_fixed_space_eq_ker : Prop := ∀ (D : IsHypersurfacePresentation) (p : ℕ), p.Prime → ∀ y ∈ D.X, ∀ t : complex_coordinate_condition D.n ℤ, fib_100.centralizes_rational_vector D y (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) → ∃ θ N, Nat.Coprime N p ∧ integral_matrix_polynomial_bound.WeightedPullbackData D D N θ ∧
  θ ∈ Algebra.adjoin ℚ {ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)} ∧ ∀ m : ℕ, 0 < m → ∀ a, θ ^ m *ᵥ a = a ↔ ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) *ᵥ a = 0
def ad_kernel_equiv_under_matrix_action : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => ∀ (P : WittCoordinateLift e) b γ η j (t : complex_coordinate_condition D.n ℤ), AnalyticParametrization P b γ → subset_polynomial P γ η j → fib_100.centralizes_rational_vector D P.y (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) →
  η *ᵥ isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) → ∀ a, ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ↔
    ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ e.C j *ᵥ a = 0
def exists_eventually_eq_of_polynomial_relations : Prop := ∀ (𝕜 : Type) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] (ι ι' κ : Type) [Fintype ι] [Fintype ι'] [Fintype κ]
  (G : (ι → 𝕜) × (ι' → 𝕜) → κ → 𝕜) G' (φ : ℕ → (ι → 𝕜) → ι' → 𝕜) (ε : ℕ → NNReal) (r : ℝ), 0 < r → HasStrictFDerivAt (𝕜 := 𝕜) G G' 0 →
  Function.Injective G' → Tendsto ε atTop (𝓝 0) → (∀ n, LipschitzOnWith (ε n) (φ n) (Metric.ball 0 r) ∧ ‖φ n 0‖ ≤ ε n) →
  (∀ I : Option ι → κ, ∃ R : MvPolynomial (Option ι) 𝕜, R ≠ 0 ∧ ∀ n, ∀ z ∈ Metric.ball 0 r,
    MvPolynomial.eval (G (z, φ n z) ∘ I) R = 0) → ∃ n n', n ≠ n' ∧ ∃ z ∈ Metric.ball 0 r, φ n =ᶠ[𝓝 z] φ n'
def exists_bounded_invariant_family_and_order : Prop := uniform_matrix_algebra_condition fun {_ C p _} e _ => ∀ (P : WittCoordinateLift e) h, AffineLieMorphism P h → ∃ (i : _) (G : Fin (C.r 3) → MvPowerSeries (Fin e.s.m) e.w.V),
  Function.Injective (of fun a k => (MvPowerSeries.coeff (Finsupp.single k 1) (G a)).1).mulVec ∧
  ∀ (ev : MvPowerSeries (Fin e.s.m) e.w.V →ₐ[e.w.V] e.w.V) Q y E,
    AlgebraicCoordinateData P h (∑ k, ((p : ℂ) * (ev (.X k)).1) • Pi.single (e.s.low k).1 1) Q → LieRepresentationData 3 1 Q y E →
      C.θ 3 y i ≠ 0 ∧ ∀ a, SiegelGeometry.F.exists_intermediate_field_with_indep_generators (C.θ 3) i y a = (ev (G a)).1
def analytic_polynomial_condition_112 : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => ∀ U t Λ (P : WittCoordinateLift e) b γ η j, GeneralPosition_1 D U t P.y → witt_lift_compatible U t Λ P → AnalyticParametrization P b γ → subset_polynomial P γ η j →
  η *ᵥ isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) → (∀ a ∈ U, η *ᵥ isa_101 p a ∈ Submodule.span (EventuallyRingHom p) (isa_101 p '' (U : Set (complex_coordinate_condition D.n ℚ)))) →
  ∃ n : ℕ, 0 < n ∧ ∀ a, e.C j ^ n *ᵥ a ∈ growth_coordinate_locus e.toHomogeneousMonomialCircuit Λ → automorphy_factor_submodule e.toHomogeneousMonomialCircuit Λ a
def intermediate_field_condition_55 : Prop := even_theta_relations_condition_5 → theta_valuation_condition → box_prime_integrality_condition → is_admissible_selector → zero_free_polydisc_criterion → local_bounded_lie_filtration_condition → substitution_valuation_extension_condition → analytic_polynomial_family_condition → signed_level_modular_matrix_condition → analytic_continuation_condition_1 → exists_bounded_invariant_family_and_order → exists_eventually_eq_of_polynomial_relations → matrix_vector_condition_of_zariski_density → analytic_polynomial_condition_112
def number_field_prime_condition : Prop := embedding_family_condition fun e _ => ∀ Λ b j ϱ (n : ℕ), 0 < n → (∃ k ∈ growth_subalgebra.G e.H ⊤ e.W.toSubring, b = k * e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ e.ϖ) → e.Gal_100 ⊤ ϱ →
  e.root_datum_compatible ϱ b → e.root_datum_compatible ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) → (∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1) →
  (∀ a, e.C j ^ n *ᵥ a ∈ growth_coordinate_locus e.toHomogeneousMonomialCircuit Λ → a ∈ growth_coordinate_locus e.toHomogeneousMonomialCircuit Λ) →
  (∃ k ∈ growth_subalgebra.G e.H Λ e.W.toSubring, b = k * e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ e.ϖ) ∧ ∃ h_loc_11591, e.Gal_100 Λ h_loc_11591 ∧ ∀ g, e.root_datum_compatible ϱ g → e.root_datum_compatible h_loc_11591 g
def field_extension_condition_12 : Prop := growth_subalgebra.siegel_family_number_field_valuation_condition → signed_level_modular_matrix_condition → mem_growth_locus_iff_ad_zero_and_automorphy → ad_kernel_equiv_under_matrix_action → analytic_polynomial_condition_112 → number_field_prime_condition → compatible_galois_orbit_of_witt_lift

def tangent_size (B : ℝ) (x : ℂ) : Prop := ∃ d, d ≠ 0 ∧ BoundedAlgebraicInteger B d ∧ BoundedAlgebraicInteger B (d * x)
def prime_power_valuation_comparison : Prop := ∀ D, Top.is_admissible_form D → Lie.Isn_100 D.L → polynomial_differentiation_condition_1.has_valuation_pullback_bounds D
def branched_fiber_eventual_transport : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (s : HomogeneousMonomialCircuit) K N (g : integral_matrix_polynomial_bound.IntegerRingDomain C s.s K N) x y E (σ : ℂ ≃+* ℂ) u M S Z w w', Top.is_admissible_form D → 0 < M →
  3 ∣ M → g.power_series_evaluation_condition x y E → (∀ r, σ (x r) = x r) → σ (C.ζ 3) = C.ζ 3 → C.GaloisLevelCompatibility σ y y u → fib_100.SubspaceDivisorData D M S →
  BranchedFiberData s E Z w → BranchedFiberData s E (σ ∘ Z) w' →
  (∀ᶠ z in 𝓝 (0 : ℂ), w z ∈ S) → ∀ᶠ z in 𝓝 (0 : ℂ), w' z ∈ SiegelGeometry.F.prime_degree_bounds_map_cast_int_matrix (C.conjugate_orbit_condition σ u M) S
def even_theta_arithmetic_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ D (g : LocalSubgroupData D (S.C D)), Top.is_admissible_form D → ∀ a ∈ g.𝒢, ∀ x y E U t (σ : ℂ ≃+* ℂ), a.power_series_evaluation_condition x y E → GeneralPosition_1 D U t y →
  (∀ r, σ (x r) = x r) → ∀ z ∈ E.mulVec '' invariant_eq_prod_one_sub_sq D U t y, σ ∘ z ∈ E.mulVec '' invariant_eq_prod_one_sub_sq D U t y
def tripotent_decomposition_of_adjoint_approximation : Prop := ∀ d J : ℕ, ∃ c : ℕ, ∀ (X : ℝ) (τ : Fin d → ℂ) (φ : MvPowerSeries (Fin d) ℂ) (P : MvPolynomial (Option (Fin d)) ℂ),
  2 ≤ X → P ≠ 0 → (P.totalDegree : ℝ) ≤ X → (∀ μ, BoundedAlgebraicInteger X (P.coeff μ)) → (∀ i, tangent_size X (τ i)) →
  MvPolynomial.aeval (fun o : Option _ => o.elim φ fun i => .C (τ i) + .X i) P = 0 →
  ∀ ν : _ →₀ ℕ, ν.degree ≤ J → tangent_size (X ^ c) (φ.coeff ν)
structure FormalPointLift {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} (s : HomogeneousMonomialCircuit) {K N} (g : integral_matrix_polynomial_bound.IntegerRingDomain C s.s K N) (x : g.R →+* ℂ) {d : ℕ}
    (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : complex_coordinate_condition s.s.N (MvPowerSeries (Fin d) ℂ)) : Prop where
  pt : (∀ r, (ψ r).constantCoeff = x r) ∧ ∀ a, ψ (g.o a) = .C (x (g.o a))
  low : wit_100 s.H s.μ ⊤ W ∧ ∀ i, (W i).constantCoeff = 0
  has_deriv_at_deformation : ∃ Y : transform_compatible s.s.N (MvPowerSeries (Fin d) ℂ), Y.map MvPowerSeries.constantCoeff = 1 ∧ RingBifiltration s.H s.μ (Y * ex s.H W) ∧
    ∀ δ : Derivation ℂ (MvPowerSeries (Fin d) ℂ) (MvPowerSeries (Fin d) ℂ),
      Y.map δ = ad s.H.L _ (∑ j, δ (ψ (g.t j)) • fun c => ψ (g.A j c)) * Y
def intermediate_field_descent_condition_1 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (s : HomogeneousMonomialCircuit) K N (g : integral_matrix_polynomial_bound.IntegerRingDomain C s.s K N) x y E Λ (q c : transform_compatible s.s.N ℂ) n δ, g.power_series_evaluation_condition x y E → Lie.ProductFieldAutomorphism s.H.L q →
  RingBifiltration s.H s.μ q → integral_matrix_polynomial_bound.WeightedPullbackData D D n δ → integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials δ y = y → E * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ = c * E → ∃ (I : Fin (det_linear_evaluations_eq_det_mul_det s Λ) → _) (ψ ψ' : _)
    (W W' Z : complex_coordinate_condition s.s.N (MvPowerSeries (Fin (det_linear_evaluations_eq_det_mul_det s Λ)) ℂ)),
    FormalPointLift s g x ψ W ∧ FormalPointLift s g x ψ' W' ∧ (∀ i, ψ (g.f (I i)) = .C (x (g.f (I i))) + .X i) ∧ wit_100 s.H s.μ Λ Z ∧
    Function.Injective (of fun a k => MvPowerSeries.coeff (Finsupp.single k 1) (Z a)).mulVec ∧
    RingBifiltration s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) ∧ RingBifiltration s.H s.μ (ex s.H (-W') * c.map MvPowerSeries.C * ex s.H W) ∧
    ∀ R : MvPolynomial (Fin (C.r 3) ⊕ Fin (C.r 3)) ℂ, ConvexEquivariantParametrization s Λ (q * E) {z | MvPolynomial.eval (Sum.elim (SiegelGeometry.F.exists_intermediate_field_with_indep_generators (C.θ 3) g.i z)
      (SiegelGeometry.F.exists_intermediate_field_with_indep_generators (C.θ 3) g.i (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials δ z))) R = 0} → MvPolynomial.aeval (Sum.elim (ψ ∘ g.f) (ψ' ∘ g.f)) R = 0
def polynomial_extension_condition : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (s : HomogeneousMonomialCircuit) K N (g : integral_matrix_polynomial_bound.IntegerRingDomain C s.s K N) (d J : ℕ), FiniteDimensional ℚ K → ∃ c : ℕ,
  ∀ (X : ℝ) (x : g.R →+* ℂ) (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : complex_coordinate_condition s.s.N (MvPowerSeries (Fin d) ℂ)), 2 ≤ X →
    (∀ a, x (g.o a) = (a : K)) → FormalPointLift (d := d) s g x ψ W →
    (∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → tangent_size X ((ψ (g.f j)).coeff ν)) → ∀ i (ν : _ →₀ ℕ), ν.degree ≤ J → tangent_size (X ^ c) ((W i).coeff ν)
def bounded_kernel_presentation_of_series_data : Prop := ∀ s : HomogeneousMonomialCircuit, (∀ a : complex_coordinate_condition s.s.N ℂ, (∀ Z, wit_100 s.H s.μ ⊤ Z → ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (ex s.H Z *ᵥ a) i = 0) → a = 0) →
  ∃ c : ℕ, ∀ (X : ℝ) Λ (q : transform_compatible s.s.N ℂ) (W Z : complex_coordinate_condition s.s.N (MvPowerSeries (Fin (det_linear_evaluations_eq_det_mul_det s Λ)) ℂ)), 2 ≤ X → Lie.ProductFieldAutomorphism s.H.L q → wit_100 s.H s.μ ⊤ W →
    wit_100 s.H s.μ Λ Z → (∀ i, (W i).constantCoeff = 0 ∧ (Z i).constantCoeff = 0) →
    Function.Injective (of fun a k => MvPowerSeries.coeff (Finsupp.single k 1) (Z a)).mulVec →
    RingBifiltration s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → tangent_size X ((W i).coeff ν)) →
    (∃ L : transform_compatible s.s.N ℂ, (∀ i j, tangent_size (X ^ c) (L i j)) ∧ ∀ a, automorphy_factor_submodule s Λ (q *ᵥ a) ↔ L *ᵥ a = 0) ∧
      (Λ = ⊤ → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → tangent_size X ((Z i).coeff ν)) → ∀ i j, tangent_size (X ^ c) (q i j))
def theta_field_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ D (g : LocalSubgroupData D (S.C D)), Top.is_admissible_form D → polynomial_differentiation_condition_1.has_valuation_pullback_bounds D → ∃ c : ℕ, ∀ a ∈ g.𝒢, ∀ x y E k η U t (B : ℕ), a.power_series_evaluation_condition x y E →
  (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η → GeneralPosition_1 D U t y → D.subalgebra_compatibility U B → (∀ i, |t i| ≤ B) → ∃ L : Fin 2 → transform_compatible g.s.N ℂ,
    (∀ l i j, tangent_size ((Module.finrank ℚ k + η + B + 2) ^ c) (L l i j)) ∧ ∀ z, z ∈ E.mulVec '' invariant_eq_prod_one_sub_sq D U t y ↔ ∀ l, L l *ᵥ z = 0
def number_field_extension_condition_159 : Prop := ∀ S, indexed_polynomial_row.number_field_absolute_value_condition_17 S → indexed_polynomial_row.prime_map_matrix_norm_bound → bounded_witness_of_ad_mul_vec_eq_zero → zero_free_polydisc_criterion → local_bounded_lie_filtration_condition → exists_bifiltered_root_lattice_data → mem_growth_locus_iff_ad_zero_and_automorphy → tripotent_decomposition_of_adjoint_approximation → intermediate_field_descent_condition_1 → polynomial_extension_condition → bounded_kernel_presentation_of_series_data → theta_field_condition S
def bounded_degree_field_witness : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (𝓡 : Set (MvPolynomial (κ ⊕ κ') ℚ)), ∃ c : ℕ, ∀ (x : κ → ℂ) (k : H.Equ_100) (X : ℝ),
  FiniteDimensional ℚ k → 2 ≤ X → (∀ i, x i ∈ k ∧ tangent_size X (x i)) → (∃ z : κ' → ℂ, ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0) →
  ∃ (z : κ' → ℂ) (k' : H.Equ_100), k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧
    (∀ i, z i ∈ k' ∧ tangent_size ((Module.finrank ℚ k + X) ^ c) (z i)) ∧ ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0
def polynomial_arithmetic_valuation_condition : Prop := ∀ s : HomogeneousMonomialCircuit, ∃ c r : ℕ, ∀ (k : H.Equ_100) (X : ℝ) (L : Fin 2 → transform_compatible s.s.N ℂ) Λ, ∀ q ∈ growth_subalgebra.G s.H ⊤ (⊤ : Subring ℂ), FiniteDimensional ℚ k →
  2 ≤ X → (∀ l i j, tangent_size X (L l i j)) → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ z, (∀ l, L l *ᵥ z = 0) → ∀ l, L l *ᵥ (σ ∘ z) = 0) →
  RingBifiltration s.H s.μ q → (∀ z, q *ᵥ z ∈ growth_coordinate_locus s Λ ↔ ∀ l, L l *ᵥ z = 0) → ∃ (k' : H.Equ_100) (b : Fin r → ℂ), k ≤ k' ∧ FiniteDimensional ℚ k' ∧
    Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ (∀ i, b i ∈ k' ∧ tangent_size ((Module.finrank ℚ k + X) ^ c) (b i)) ∧
    ∃ q' ∈ growth_subalgebra.G s.H ⊤ (Subring.closure (Set.range b)), RingBifiltration s.H s.μ q' ∧ ∀ z, q' *ᵥ z ∈ growth_coordinate_locus s Λ ↔ ∀ l, L l *ᵥ z = 0
def number_field_extension_condition_19 : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (k : H.Equ_100) (X : ℝ) (b : Fin n → ℂ), FiniteDimensional ℚ k → 2 ≤ X → (∀ i, b i ∈ k ∧ tangent_size X (b i)) →
  ∃ (r : ℕ) (_ : NumberField (IntermediateField.adjoin ℚ (Set.range b))), 0 < r ∧ Real.log r ≤ (Module.finrank ℚ k + X) ^ c ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr (IntermediateField.adjoin ℚ (Set.range b)) → q ∣ r) ∧
    ∀ p (v : Pad_200 p), ¬ p ∣ r → (∀ i, v.ν (b i) ≤ 1) ∧ ((∀ i, v.σ (b i) = b i) →
      ∀ a ∈ IntermediateField.adjoin ℚ (Set.range b), ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε)
def number_field_descent_condition : Prop := ∀ S, Top.analytic_continuation_hypothesis_1 → growth_subalgebra.siegel_family_number_field_valuation_condition → automorphic_norm_condition_1 → prime_integrality_condition_1 → ComplexMatrixHypotheses → RankedValueSpace.valuation_reduction_principle → box_prime_integrality_condition → rational_box_prime_integrality → prime_power_valuation_comparison → exists_bifiltered_root_lattice_data → even_theta_arithmetic_condition S → theta_field_condition S → polynomial_arithmetic_valuation_condition → number_field_extension_condition_19 → even_theta_number_field_witnesses S
def number_field_extension_condition_152 : Prop := ∀ S, polynomial_differentiation_condition_1.even_theta_size_condition S → H.matrix_descent_1 → galois_level_hom_compatibility → prime_power_valuation_comparison → substitution_valuation_extension_condition → has_bounded_valuation_representation S

end finite_scale_index.PadicLieComparison
