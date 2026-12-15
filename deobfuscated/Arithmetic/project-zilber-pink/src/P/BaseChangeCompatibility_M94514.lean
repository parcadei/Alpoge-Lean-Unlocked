import P.DualDerivationBasis_M66537

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsLocalRing
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
structure IsTerm (p ε : ℕ) (K F : Type) [Field K] [Field F] where
  ι : K →+* F
  W : ValuationSubring K
  O : ValuationSubring F
  ϖ : Kˣ
  v : Fˣ
  ζ : Fˣ
  σ : K ≃+* K
  s : F ≃+* F
  τ : F ≃+* F
  int : ∀ a, ι a ∈ O ↔ a ∈ W
  valuation_of_independent_coordinates : growth_subalgebra.is_valuation_uniformizer W ϖ ∧ growth_subalgebra.is_valuation_uniformizer O v ∧ ϖ.1 = p ∧ v.1 ^ ε = p ∧ p.Prime ∧ 0 < ε
  tendsto_of_completion_fixed : IsAdicComplete (maximalIdeal W) W ∧ IsAdicComplete (maximalIdeal O) O ∧ IsAlgClosed (ResidueField W) ∧
    IsAlgClosed (ResidueField O)
  exists_independent_descent : (∀ a, s (ι a) = ι (σ a)) ∧ s v = v ∧ τ v = ζ * v ∧ τ ζ = ζ ∧ τ ^ ε = 1 ∧ ζ ^ ε = 1 ∧ (∀ x, τ x = x ↔ ∃ a, ι a = x) ∧
    ∀ i : ℕ, (ζ.1 ^ i - 1) / v ∈ O → ε ∣ i
  iso : ∀ x, (s x ∈ O ↔ x ∈ O) ∧ (τ x ∈ O ↔ x ∈ O) ∧ (x ∈ O → (s x - x ^ p) / v ∈ O ∧ (τ x - x) / v ∈ O ∧
    ∃ P : Polynomial W, P.eval₂ (ι.comp W.subtype) v = x)
variable {p : ℕ} (e : Loc p)
def Loc.OrderedFamilyIso (τ : ℂ ≃+* ℂ) : Prop := ∀ a, e.v.ν (τ a) = e.v.ν a
structure Loc.BaseChangeCompatibility {ε : ℕ} {F : Subfield ℂ} (T : IsTerm p ε e.K F) : Prop where
  base : (∀ a, (T.ι a : ℂ) = a) ∧ T.W = e.W ∧ T.ϖ = e.ϖ ∧ T.σ = e.σ ∧ ∀ x : F, x ∈ T.O ↔ e.v.ν x ≤ 1
  ext : ∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), ∃ τ, e.OrderedFamilyIso τ ∧ ∀ x : F, (g x : ℂ) = τ x
  root : ∀ d, d ∣ ε → ∀ (Γ : Subgroup (ℂ ≃+* ℂ)) (Q : Type) [Group Q] (φ : Γ →* Q), (∀ τ, τ ∈ Γ ↔ e.OrderedFamilyIso τ ∧ ∀ a ∈ e.K, τ a = a) →
    Nat.card Q ∣ d → ∀ x, IsAlgebraic e.K x → (∀ τ, φ τ = 1 → τ.1 x = x) → x ∈ F ∧
      (x ≠ 0 → ∃ r : ℤ, e.v.ν x = e.v.ν (T.v.1 : F) ^ ((ε / d : ℕ) * r))
def number_field_prime_condition_16 : Prop := ∀ p (e : Loc p) (F : IntermediateField e.K ℂ) (x y : ℂ), Algebra.IsAlgebraic e.K F → IsAlgebraic F x →
  Polynomial.aeval y (minpoly F x) = 0 → ∃ τ, e.OrderedFamilyIso τ ∧ (∀ a ∈ F, τ a = a) ∧ τ x = y
def exists_base_change_compatible_term : Prop := ∀ p (e : Loc p) ε, 0 < ε → ε < p → ∃ (F : Subfield ℂ) (T : IsTerm p ε e.K F), e.BaseChangeCompatibility T
def intermediate_field_valuation_of_norm_and_prime : Prop := automorphic_norm_condition_1 → number_field_prime_condition_16 → exists_base_change_compatible_term
def scalar_extension_hypothesis : Prop := growth_subalgebra.box_parametrization_principle fun H c Λ => ∀ (K F : Type) [Field K] [Field F] (ι : K →+* F), growth_subalgebra.AffineRelationSystem c (⊤ : Subring K) →
  ∀ g : transform_compatible _ K, g.map ι ∈ growth_subalgebra.G H Λ ⊤ → g ∈ growth_subalgebra.G H Λ ⊤
def matrix_descent_1 : Prop := ∀ s : HomogeneousMonomialCircuit, ∃ ε c, 0 < ε ∧ ∀ p (e : Loc p), e.toHomogeneousMonomialCircuit = s → c < p → ∀ (F : Subfield ℂ) (T : IsTerm p ε e.K F), e.BaseChangeCompatibility T →
  ∀ Λ ϱ (B : ℕ), e.Gal_100 Λ ϱ → (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ t ∈ growth_subalgebra.T e.H ⊤, ∃ h_loc_11591 ∈ growth_subalgebra.G e.H Λ (⊤ : Subring F),
    h_loc_11591.map F.subtype = ϱ * t ∧ (∀ i j, (p : F) ^ (c * B) * h_loc_11591 i j ∈ T.O) ∧
      ∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), h_loc_11591⁻¹ * h_loc_11591.map g ∈ growth_subalgebra.N e.H Λ T.O.toSubring
def matrix_descent_of_integrality : Prop := scalar_extension_hypothesis → matrix_descent_1
def polynomial_identity_condition_5 : Prop := growth_subalgebra.box_parametrization_principle fun H c Λ => ∀ μ, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → ∀ (F : Type) [Field F] (O : ValuationSubring F) (v : Fˣ),
  growth_subalgebra.is_valuation_uniformizer O v → growth_subalgebra.AffineRelationSystem c O.toSubring → ∀ k ∈ growth_subalgebra.G H Λ O.toSubring, (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → k i j / v ∈ O) →
    ∃ Z : complex_coordinate_condition _ F, wit_100 H μ Λ Z ∧ (∀ i, Z i / v ∈ O) ∧ RingBifiltration H μ (k * ex H Z)
def scaled_corrections_mem_valuation_subring {n : ℕ} {F : Type} [Field F] (O : ValuationSubring F) (v : Fˣ) (k : transform_compatible n F) : Prop := ∀ i j, (k - 1) i j / v ∈ O
def bounded_hypersurface_condition_2 : Prop := growth_subalgebra.box_parametrization_principle fun {n _} H c Λ => ∀ p ε (K F : Type) [Field K] [Field F] (T : IsTerm p ε K F) μ b ϱ, c + 2 * ε < p →
  (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → IntegralValuations_3.NumberFieldApproximationData H Λ T.W.toSubring T.ϖ μ b → b.map T.σ = b → ϱ ∈ growth_subalgebra.G H Λ ⊤ →
  ϱ⁻¹ * b.map T.ι * ϱ ∈ growth_subalgebra.T H ⊤ → (∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), ϱ⁻¹ * ϱ.map g ∈ growth_subalgebra.N H Λ T.O.toSubring) →
  ∃ h ∈ growth_subalgebra.G H Λ (⊤ : Subring K), (∃ k ∈ growth_subalgebra.G H Λ T.W.toSubring, h⁻¹ * b * h.map T.σ = k * H.exists_uniform_valuation_bound_of_is_algebraic μ T.ϖ) ∧
    (∀ i j, (p : F) * (ϱ⁻¹ * h.map T.ι) i j ∈ T.O) ∧
    (∀ j ∈ growth_subalgebra.G H Λ (⊤ : Subring K), scaled_corrections_mem_valuation_subring T.O T.v (ϱ⁻¹ * j.map T.ι * ϱ) → h⁻¹ * j * h ∈ growth_subalgebra.G H Λ T.W.toSubring) ∧
    h⁻¹ * h.map (T.σ ^ (n.factorial * ε.factorial * (p ^ (n.factorial * ε.factorial) - 1)) : K ≃+* K) ∈ growth_subalgebra.G H Λ T.W.toSubring ∧
    ∃ w ∈ growth_subalgebra.N H Λ (⊤ : Subring F), ∃ k ∈ growth_subalgebra.G H Λ T.O.toSubring, scaled_corrections_mem_valuation_subring T.O T.v k ∧ RingBifiltration H μ ((ϱ * w)⁻¹ * h.map T.ι * k)
def arithmetic_polynomial_hypothesis_2 : Prop := growth_subalgebra.polynomial_valuation_condition_9 → growth_subalgebra.valuative_polynomial_condition → bounded_hypersurface_condition_2
def intermediate_field_valuation_condition_47 : Prop := exists_base_change_compatible_term → scalar_extension_hypothesis → matrix_descent_1 → polynomial_identity_condition_5 → bounded_hypersurface_condition_2 → analytic_number_field_condition_1

end finite_scale_index.RankedValueSpace
