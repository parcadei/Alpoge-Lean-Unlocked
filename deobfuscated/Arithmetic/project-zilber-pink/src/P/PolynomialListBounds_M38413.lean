import P.InvariantPolynomialCorrespondence_M99124

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_matrix_polynomial_bound
open Matrix

variable {p : ℕ} [Fact p.Prime] (v : PadicComplexValuation p) {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {M : ℕ}
def permutation_support_condition (D : IsHypersurfacePresentation) (α : transform_compatible D.n ℚ) : Prop := ∀ x : complex_coordinate_condition D.n ℂ, (∀ y ∈ D.X, D.complex_structure_intertwine y *ᵥ x = 0) → ((∀ i, x i ∈ v.V) ↔ ∀ i, (intermediate_field_of_polynomial_hypotheses α *ᵥ x) i ∈ v.V)
def PolynomialListBounds (D : IsHypersurfacePresentation) (M j : ℕ) (o : Prop) (α₀ : transform_compatible D.n ℚ) : Set (transform_compatible D.n ℚ) := {α | WeightedPullbackData D D (p ^ j) α ∧ Eqv p M α α₀ ∧ (o → permutation_support_condition v D α)}
variable {v} (a a' : AnalyticLocalSection v C s M)
structure FiniteComparisonData (𝓗 : Set (transform_compatible D.n ℚ)) (B : Type) [CommRing B] (ι : a.R →+* B) (ι' : a'.R →+* B) (ω : B) (ζ : v.V) (e : ℕ)
    (c : transform_compatible s.N B) : Prop where
  fin : (ι.range ⊔ ι'.range).subtype.Finite ∧ ∃ q : ℕ, q.Coprime p ∧ ω ^ q = 1 ∧ ζ ^ q = 1
  homogeneous_system_of_integral_extension : ∀ x x' (Γ : transform_compatible s.N ℂ), (∃ z : B →+* v.V, z ω = ζ ∧ z.comp ι = x ∧ z.comp ι' = x' ∧ Γ = c.map fun b => (z b : ℂ)) ↔
    ∃ α ∈ 𝓗, ∃ y E E', a.power_series_evaluation_condition x y E ∧ a'.power_series_evaluation_condition x' (trdeg_of_independent_coordinate_polynomials α y) E' ∧ (p : ℂ) ^ e • (E' * intermediate_field_of_polynomial_hypotheses α) = Γ * E
  lie : RingBifiltration c ∧ scaled_matrix_condition s ((p : B) ^ e) c
  aev_100 : ∀ i, ∃ (k : ℕ) (d : Derivation ℤ B B), (∀ f, d (ι f) = p ^ k * ι (a.d i f)) ∧
    (∀ f, d (ι' f) = ∑ j, ι' (a'.d j f) * d (ι' (a'.t j))) ∧ c.map d + c * ad s.L B ((p : B) ^ k • fun r => ι (a.A i r)) =
      ad s.L B (∑ j, d (ι' (a'.t j)) • fun r => ι' (a'.A j r)) * c
  alg : ∀ b, (b ∈ Set.range (ι' ∘ a'.t) ∨ ∃ i j, b = c i j) → (∃ P : Polynomial a.R, P ≠ 0 ∧ P.eval₂ ι b = 0) ∧
    ∀ (F : Type) [Field F] [CharZero F] (z : B →+* F), IsAlgebraic (z.comp ι).range (z b)
  norm_sq_mul_pow_le_sum_of_squares : ∀ i f, SmoothCoordinateFrame a' i f → ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (z : B →+* K), (∀ r, z (ι r) ∈ O) →
    ∃ T ∈ C.𝒯 3, ∀ l ∈ T, z (ι' (f l)) ≠ 0 ∧ ∀ l', z (ι' (f l')) / z (ι' (f l)) ∈ O
def admissible_local_sections (𝒜 : ∀ M, Set (AnalyticLocalSection v C s M)) : Prop := ∀ M, M.Coprime p → ∀ a ∈ 𝒜 (3 * M), ∀ a' ∈ 𝒜 (3 * M), ∀ j o α₀,
  ∃ (B : Type) (_ : CommRing B), ∃ ι ι' ω ζ e c, FiniteComparisonData a a' (PolynomialListBounds v D (3 * M) j o α₀) B ι ι' ω ζ e c
def valuation_hom_compatibility {A : Type} [CommRing A] {W₀ : Subring v.V} (j : W₀ →+* A) (ξ : a.R →+* A) : Prop :=
  ∃ x y E, a.power_series_evaluation_condition x y E ∧ ∀ c, (∀ i, a.d i c = 0) → ∃ w : W₀, w.1 = x c ∧ ξ c = j w
def local_section_family_condition (𝒜 : ∀ M, Set (AnalyticLocalSection v C s M)) : Prop := ∀ M, M.Coprime p → ∀ a ∈ 𝒜 (3 * M), ∀ b ∈ 𝒜 (3 * M), ∀ i f i' f', SmoothCoordinateFrame a i f →
  SmoothCoordinateFrame b i' f' → ∀ (A : Type) [CommRing A] (W₀ : Subring v.V) (j : W₀ →+* A) ξ coordinate_values, IsAdicComplete (Ideal.span {(p : A)}) A →
    IsDomain (A ⧸ Ideal.span {(p : A)}) → (∀ c ∈ 𝒜 (3 * M), ∀ x y E r, c.power_series_evaluation_condition x y E → (∀ i, c.d i r = 0) → x r ∈ W₀) →
    valuation_hom_compatibility a j ξ → valuation_hom_compatibility b j coordinate_values → (∀ l l', ξ (f l) * coordinate_values (f' l') = ξ (f l') * coordinate_values (f' l)) → ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ c ∈ 𝒜 (3 * M),
      ∃ η η' g g' ζ, Over c a η g 1 ∧ Over c b η' g' (pairing_condition_of_abs_det_le γ.1) ∧ RingHom.comp ζ η = ξ ∧ RingHom.comp ζ η' = coordinate_values ∧ valuation_hom_compatibility c j ζ

end finite_scale_index.integral_matrix_polynomial_bound
