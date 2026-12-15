import P.NumberFieldApproximationData_M32103

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralExtensions
open Matrix Filter Topology
open multivariate_polynomial_analytic_hypothesis (Pad_200)

abbrev InvariantTensorStabilizer := ℂ ≃+* ℂ
structure bounded_lattice_pairs_of_mem (p : ℕ) [Fact p.Prime] where
  v : Pad_200 p
  K : Subfield ℂ
  W : Subring ℂ
  j : ℚ_[p] →+* ℂ
  hW : ∀ a, a ∈ W ↔ a ∈ K ∧ v.ν a ≤ 1
  hj : ∀ a, j a ∈ K ∧ v.ν (j a) = ‖a‖
  tendsto_of_completion_fixed : ∀ x : ℕ → ℂ, Tendsto (fun i => v.ν (x (i + 1) - x i)) atTop (𝓝 0) →
    ∃ a, Tendsto (fun i => v.ν (x i - a)) atTop (𝓝 0) ∧ ((∀ i, x i ∈ K) → a ∈ K)
  derivation_of_leibniz_1 : (∀ a ∈ K, v.ν a < 1 → v.ν a ≤ (p : ℝ)⁻¹) ∧ ∀ a, v.ν a ≤ 1 → ∃ b ∈ K, v.ν (a - b) < 1
  den : ∀ a (ε : ℝ), 0 < ε → ∃ b, IsAlgebraic K b ∧ v.ν (a - b) < ε
  ranked_height_criterion : ∀ a, v.σ a ∈ K ↔ a ∈ K
variable {p n : ℕ} [Fact p.Prime] (u : bounded_lattice_pairs_of_mem p)
def bounded_lattice_pairs_of_mem.G (b : Finset ℂ) : Set InvariantTensorStabilizer := {σ | (∀ a, u.v.ν (σ a) = u.v.ν a) ∧ (∀ a ∈ u.K, σ a = a) ∧ ∀ a ∈ b, σ a = a}
def bounded_lattice_pairs_of_mem.is_dependent_over_set (b : Finset ℂ) : Prop := ∀ a ∈ b, IsAlgebraic u.K a
def LieRepresentationData (G : Set InvariantTensorStabilizer) (is_dependent_over_set : Finset ℂ → Prop) (ρ : InvariantTensorStabilizer → transform_compatible n ℤ_[p]) : Prop := ρ 1 = 1 ∧ (∀ σ ∈ G, ∀ τ ∈ G, ρ (σ * τ) = ρ σ * ρ τ) ∧
  ∀ ε : ℝ, 0 < ε → ∃ b, is_dependent_over_set b ∧ ∀ σ ∈ G, (∀ a ∈ b, σ a = a) → ∀ i i', ‖(ρ σ - 1) i i'‖ < ε
def bounded_lattice_pairs_of_mem.SubmoduleLimitModel (b : Finset ℂ) (ρ : InvariantTensorStabilizer → transform_compatible n ℤ_[p]) : Prop := u.is_dependent_over_set b ∧ LieRepresentationData (u.G b) u.is_dependent_over_set ρ
def matrix_condition_quadratic_update (A : transform_compatible n ℤ_[p]) : transform_compatible n ℚ_[p] := A.map (↑)
abbrev GeneratedDegreeBound (n : ℕ) (R : Type) [CommRing R] := MvPolynomial (Fin n × Fin n) R
def ev {R : Type} [CommRing R] (j : ℚ_[p] →+* R) (Q : GeneratedDegreeBound n ℚ_[p]) (A : transform_compatible n R) : R := MvPolynomial.eval₂ j (fun i => A i.1 i.2) Q
def polynomial_coordinate_transform (j : ℚ_[p] →+* ℂ) (Q : GeneratedDegreeBound n ℚ_[p]) (Θ : transform_compatible n ℂ) : Prop := ∀ N, Polynomial.X ^ N ∣ ev (Polynomial.C.comp j) Q
  (∑ i ∈ Finset.range N, (Polynomial.X : Polynomial ℂ) ^ i • (((i.factorial : ℂ)⁻¹ • Θ ^ i).map Polynomial.C))
def padic_unit_stabilizer_condition (σ : InvariantTensorStabilizer) (z : ℤ_[p]ˣ) : Prop := ∀ (i : ℕ) (ζ : ℂ), ζ ^ p ^ i = 1 → σ ζ = ζ ^ z.1.appr i
def witt_matrix_compatibility (O : Subring ℂ) (s : O →+* ℂ) (G G' : Set InvariantTensorStabilizer) (ρ ρ' : InvariantTensorStabilizer → transform_compatible n ℤ_[p]) : Prop := ∀ σ ∈ G, ∀ σ' ∈ G',
  (∀ a a' : O, σ a = a' → σ' (s a) = s a') → ρ' σ' = ρ σ
structure PowerSeriesIntegralModel (e : PowerSeries u.W →+* ℂ) (O : Subring ℂ) : Prop where
  inj : Function.Injective e
  alg : ∀ a : ℂ, IsAlgebraic e.range a
  int : ∀ a, a ∈ O ↔ IsIntegral e.range a
def weighted_trace_comparison {A : Type} [CommRing A] (e : A →+* ℂ) : Set InvariantTensorStabilizer := {σ | ∀ f, σ (e f) = e f}
def valuation_comparison_at_level (e : PowerSeries u.W →+* ℂ) (u' : bounded_lattice_pairs_of_mem p) (s : ℂ →+* ℂ) : Prop :=
  ∀ f, s (e f) ∈ u'.W ∧ (u'.v.ν (s (e f)) < 1 ↔ (p : PowerSeries u.W) ∣ f)
structure PadicIntertwinerCompatibility (S : bounded_lattice_pairs_of_mem p → (InvariantTensorStabilizer → transform_compatible n ℤ_[p]) → transform_compatible n ℂ) : Prop where
  affine_relation_arithmetic_action : ∀ (u : bounded_lattice_pairs_of_mem p) b ρ ρ' (h : transform_compatible n ℚ_[p]), u.SubmoduleLimitModel b ρ → u.SubmoduleLimitModel b ρ' → (∀ σ ∈ u.G b, h * matrix_condition_quadratic_update (ρ σ) = matrix_condition_quadratic_update (ρ' σ) * h) →
    h.map u.j * S u ρ = S u ρ' * h.map u.j
  nat : ∀ (u u' : bounded_lattice_pairs_of_mem p) (s : ℂ →+* ℂ) b b' ρ ρ', (∀ a, u'.v.ν (s a) = u.v.ν a) → (∀ a ∈ u.K, s a ∈ u'.K) → u.SubmoduleLimitModel b ρ →
    u'.SubmoduleLimitModel b' ρ' → witt_matrix_compatibility ⊤ (s.comp (Subring.subtype ⊤)) (u.G b) (u'.G b') ρ ρ' → S u' ρ' = (S u ρ).map s
  fubini_study_form_identity : ∀ (u : bounded_lattice_pairs_of_mem p) b ρ, u.SubmoduleLimitModel b ρ → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ ρ', u.SubmoduleLimitModel b ρ' →
    (∀ σ ∈ u.G b, ∀ i i', ‖(ρ' σ - ρ σ) i i'‖ < η) → ∀ i i', u.v.ν ((S u ρ' - S u ρ) i i') < ε
  loc : ∀ (u : bounded_lattice_pairs_of_mem p) b ρ Q, u.SubmoduleLimitModel b ρ → (∀ σ ∈ u.G b, ev (RingHom.id _) Q (matrix_condition_quadratic_update (ρ σ)) = 0) → polynomial_coordinate_transform u.j Q (S u ρ)
  cyc : ∀ (u : bounded_lattice_pairs_of_mem p) b ρ (w : Fin n → ℤ), u.SubmoduleLimitModel b ρ → (∀ σ ∈ u.G b, ∀ z : ℤ_[p]ˣ, padic_unit_stabilizer_condition σ z → ρ σ = diagonal fun i => (z ^ w i).1) →
    S u ρ = diagonal fun i => (w i : ℂ)
  analytic_at_orbit_coordinates : ∀ (u : bounded_lattice_pairs_of_mem p) (e : PowerSeries u.W →+* ℂ) (O : Subring ℂ) (s₀ : O →+* ℂ) ρ ρ₀ (Q : GeneratedDegreeBound n ℚ_[p]), PowerSeriesIntegralModel u e O → LieRepresentationData (weighted_trace_comparison e) (fun _ => True) ρ →
    (∀ V : ValuationSubring ℂ, (∀ f, e f ∈ V) → (p : ℂ)⁻¹ ∈ V → ∀ σ ∈ weighted_trace_comparison e, (∀ a ∈ V, V.valuation (σ a - a) < 1) → ρ σ = 1) →
    (∀ f (a : O), a.1 = e f → s₀ a = (PowerSeries.constantCoeff f : u.W).1) → u.SubmoduleLimitModel ∅ ρ₀ → witt_matrix_compatibility O s₀ (weighted_trace_comparison e) (u.G ∅) ρ ρ₀ →
    (∀ (u' : bounded_lattice_pairs_of_mem p) (s : ℂ →+* ℂ) ρ', valuation_comparison_at_level u e u' s → u'.SubmoduleLimitModel ∅ ρ' → witt_matrix_compatibility ⊤ (s.comp (Subring.subtype ⊤)) (weighted_trace_comparison e) (u'.G ∅) ρ ρ' → ev u'.j Q (S u' ρ') = 0) →
    ev u.j Q (S u ρ₀) = 0
def exists_padic_intertwiner_of_odd_prime : Prop := ∀ (p n : ℕ) [Fact p.Prime], 2 < p → ∃ S, PadicIntertwinerCompatibility (p := p) (n := n) S
def valuation_integrality_condition_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : bounded_lattice_pairs_of_mem p) (a : ℂ), 2 < p → ((∀ σ ∈ u.G ∅, σ a = a) → a ∈ u.K) ∧
  (a ∈ u.K → u.v.σ a = a → a ∈ u.j.range)

def PositiveTraceInvolution (D : IsHypersurfacePresentation) (Q : MvPolynomial (Fin D.n) ℚ) : Prop := ∀ x : complex_coordinate_condition D.n ℚ,
  ∑ i, MvPolynomial.pderiv i Q * ((ad D.L ℚ x).map MvPolynomial.C *ᵥ MvPolynomial.X) i = 0
def CompatibleLevelCorrespondences {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (σ : InvariantTensorStabilizer) (y y' : complex_coordinate_condition D.n ℝ) (a : transform_compatible D.n ℤ_[p]) : Prop := ∃ w, C.GaloisLevelCompatibility σ y y' w ∧
  ∀ j i i', (p : ℤ_[p]) ^ j ∣ a i i' - (w (p ^ j) i i' : ℤ_[p])
def even_theta_valuation_condition_1 (S : DerivationEmbeddingInvariance) : Prop := ∀ D, Top.is_admissible_form D → ∀ y k, (S.C D).GeneratedFunctionAlgebra k y → ∀ r : ℕ, 0 < r → ∃ (p : ℕ) (_ : Fact p.Prime) (j : ℚ_[p] →+* ℂ)
  (θ : complex_coordinate_condition D.n ℂ) (ε : ℤˣ), ¬ p ∣ r ∧ (∀ Q, PositiveTraceInvolution D Q → MvPolynomial.aeval θ Q = MvPolynomial.aeval (ε • Complex.I • block_mem_lie_algebra_iff D.y₀) Q) ∧
    ∀ (k' : Top.BoundedLieFiltration) (Q : GeneratedDegreeBound D.n ℚ_[p]), FiniteDimensional ℚ k' →
      (∀ σ a, (∀ z ∈ k', σ z = z) → CompatibleLevelCorrespondences (S.C D) σ y y a → ev (RingHom.id _) Q (matrix_condition_quadratic_update a) = 0) → polynomial_coordinate_transform j Q (ad D.L ℂ θ)

end finite_scale_index.IntegralExtensions
