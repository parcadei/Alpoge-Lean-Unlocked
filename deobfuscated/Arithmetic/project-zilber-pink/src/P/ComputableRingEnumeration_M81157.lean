import P.PadicComplexValuation_M34871
import P.IntegralLieBracketBasis_M19799

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_matrix_polynomial_bound
open Matrix MvPolynomial

variable {p : ℕ} (v : PadicComplexValuation p) {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily)
def bounded_root_coordinate_condition (r m M : ℕ) (c : complex_coordinate_condition D.n ℝ) (U : RootCorootAxioms D.n) : Prop := ∀ i f f', has_normalized_inverse_data v C M i f → has_normalized_inverse_data v C M i f' → (U = ⊤ → f' = f) →
  (∃ y ∈ D.analytic_sequence_of_auxiliary_hypotheses U c, ScaledLaurentMonomialData v C i y ∧ v.V.valuation (f y) = 1) → (∃ y ∈ D.analytic_sequence_of_auxiliary_hypotheses U c, ScaledLaurentMonomialData v C i y ∧ v.V.valuation (f' y) = 1) →
  ∃ j α, WeightedPullbackData D D (r ^ j) α ∧ Eqv r m α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧ (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧
    ScaledLaurentMonomialData v C i (trdeg_of_independent_coordinate_polynomials α c) ∧ v.V.valuation (f (trdeg_of_independent_coordinate_polynomials α c) * f' (trdeg_of_independent_coordinate_polynomials α c)) = 1
structure AdjointReductionConditions (r m : ℕ) (c : complex_coordinate_condition D.n ℝ) (𝔱 : RootCorootAxioms D.n) (δ : transform_compatible D.n ℚ) : Prop extends MatrixSplittingConditions v C r m c 𝔱 δ where
  norm_kronecker_eq_mul : ∀ M : ℕ, M.Coprime p → ∀ U, U = ⊤ ∨ root_coroot_compatibility c 𝔱 U → bounded_root_coordinate_condition v C r m (3 * M) c U
  red : ∀ y y', GermExpressionBound v C 3 0 y y' ↔ ∃ i, ScaledLaurentMonomialData v C i y ∧ ScaledLaurentMonomialData v C i y' ∧
    ∀ j, v.V.valuation (C.θ 3 y j / C.θ 3 y i - C.θ 3 y' j / C.θ 3 y' i) < 1
def ComputableRingEnumeration : Prop := ∃ (l : Matrix (Fin (mollify_support_and_fderiv D.L D.y₀ - 2)) (Fin (C.r 3)) ℂ) (ε : ℝ), 0 < ε ∧
  ∀ y ∈ D.X, ε ≤ H.theta_family_height D (C.θ 3) (C.𝒯 3) y ∨ ε * ‖C.θ 3 y‖ ≤ ‖l *ᵥ C.θ 3 y‖
def theta_integral_valuation_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ D, Top.is_admissible_form D → ComputableRingEnumeration (S.C D)
def Stab (j : ℕ) (𝓗 : Set (transform_compatible D.n ℚ)) : Prop := ∀ β ∈ 𝓗, WeightedPullbackData D D (p ^ j) β ∧ Eqv p 3 β 1 ∧ ∀ (σ : ℂ ≃+* ℂ) β' y y' y'' u u'',
  (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) → C.GaloisLevelCompatibility σ y y' u → C.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials β y) y'' u'' → ScaledFiltrationCompatibility u u'' β β' → β' ∈ 𝓗
variable [Fact p.Prime] (s : ValuativeRankOneBounds) {l : ℕ} (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l)
structure UniformSectionStability (δ : transform_compatible D.n ℚ) (𝒜 : ∀ M, Set (AnalyticLocalSection v C s M))
    (Φ : ∀ {M} (a : AnalyticLocalSection v C s M), (a.R →+* a.R) → transform_compatible s.N a.R) : Prop extends LocalSectionCover v C s δ 𝒜 Φ where
  homogeneous_triple_comparison : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, SmoothCoordinateFrame a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B)
    (power_series_evaluation_condition : (B →+* v.V) → complex_coordinate_condition D.n ℝ → transform_compatible D.n ℚ → Prop) (e : ℕ) (g : Fin (C.r 3) → B),
      ι.Finite ∧ IsRegular (p : B) ∧ (Localization.awayMap ι p).Etale ∧ IsIntegrallyClosedIn B (Localization.Away (p : B)) ∧
      (∀ x y E, a.power_series_evaluation_condition x y E → ∀ β ∈ 𝓗, ∃! x', RingHom.comp x' ι = x ∧ power_series_evaluation_condition x' y β) ∧
      (∀ x' y E, a.power_series_evaluation_condition (RingHom.comp x' ι) y E → ∃ β ∈ 𝓗, ∀ β', power_series_evaluation_condition x' y β' ↔ ∃ γ ∈ D.norm_kronecker_eq_mul 3, β' = pairing_condition_of_abs_det_le γ.1 * β) ∧
      (∀ x' y β, power_series_evaluation_condition x' y β → ∀ l, (x' (g l) : ℂ) * (D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses β) y ^ k * C.θ 3 y i) = p ^ e * C.θ 3 (trdeg_of_independent_coordinate_polynomials β y) l) ∧
      ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (x' : B →+* O),
        ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x' (g l) ≠ 0 ∧ ∀ l', x' (g l) ∣ x' (g l')
  fin : ∀ M : ℕ, M.Coprime p → ∃ 𝓕 ⊆ 𝒜 (3 * M), 𝓕.Finite ∧ ∀ y, admissible_real_coordinates v C y → ∃ a ∈ 𝓕, ∃ x E, a.power_series_evaluation_condition x y E
  of_frobenius_congruence : ∀ (e : ℕ) i y, 0 < e → ScaledLaurentMonomialData v C i y → (∀ j, v.V.valuation ((C.θ 3 y j / C.θ 3 y i) ^ p ^ e - C.θ 3 y j / C.θ 3 y i) < 1) →
    ∃ a ∈ 𝒜 3, ∃ x E, a.power_series_evaluation_condition x y E ∧ ∀ f, v.V.valuation ((x f : ℂ) ^ p ^ e - x f) < 1
  eta : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, SmoothCoordinateFrame a i f → ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale
  split_frame_polynomial_bound : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ x y E x' y' E', a.power_series_evaluation_condition x y E → b.power_series_evaluation_condition x' y' E' →
    ∃ g ∈ growth_subalgebra.G H ⊤ (⊤ : Subring ℂ), E' = g * E
  proj_comp_smul_add : ComputableRingEnumeration C → ∃ π : Matrix (Fin (s.m + 1)) (Fin (C.r 3)) ℤ, (∀ y ∈ D.X, ∃ k, (¬ admissible_real_coordinates v C y → k.1 + 3 ≤ s.m) ∧
          ∀ j, v.V.valuation (C.θ 3 y j) ≤ v.V.valuation ((π.map (Int.cast : ℤ → ℂ) *ᵥ C.θ 3 y) k)) ∧
    ∃ a ∈ 𝒜 3, ∃ i f, SmoothCoordinateFrame a i f ∧ IsUnit ((π.map (Int.cast : ℤ → a.R) *ᵥ f) 0) ∧
      ∀ k, a.t k * (π.map (Int.cast : ℤ → a.R) *ᵥ f) 0 = (π.map (Int.cast : ℤ → a.R) *ᵥ f) k.succ
def even_theta_relations_compatibility_1 (S : DerivationEmbeddingInvariance) : Prop := ∀ D c 𝔱, ContainsSpecialLinear_1 D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : ValuativeRankOneBounds) (l : ℕ) (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (f : Polynomial ℤ), s.L = H.L ∧ growth_subalgebra.Std H ∧ (∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧
  0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ f.Monic ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : PadicComplexValuation p, (∀ M ∈ filtered_action_condition D.n p, mem_and_fixed_by_compatible_automorphisms v (S.C D) M 0) ∧
    ((f.map (Int.castRingHom (ZMod p))).Splits → ∃ δ, AdjointReductionConditions v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, UniformSectionStability v (S.C D) s H δ 𝒜 Φ))

end finite_scale_index.integral_matrix_polynomial_bound
