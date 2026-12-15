import P.ComputableRingEnumeration_M81157

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_matrix_polynomial_bound
open Matrix

variable {p : ℕ} [Fact p.Prime] {v : PadicComplexValuation p} {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {M : ℕ} (a : AnalyticLocalSection v C s M) (b : AnalyticLocalSection v C s 3)
  {B : Type} [CommRing B] (ι : a.R →+* B) (power_series_evaluation_condition : (B →+* v.V) → complex_coordinate_condition D.n ℝ → transform_compatible D.n ℚ → Prop) (g : Fin (C.r 3) → B)
def InvariantPolynomialCorrespondence (k e : ℕ) (i : Fin (C.r 3)) (𝓗 : Set (transform_compatible D.n ℚ)) : Prop :=
  ι.Finite ∧ IsRegular (p : B) ∧ (Localization.awayMap ι p).Etale ∧ IsIntegrallyClosedIn B (Localization.Away (p : B)) ∧
    (∀ x y E, a.power_series_evaluation_condition x y E → ∀ β ∈ 𝓗, ∃! x', RingHom.comp x' ι = x ∧ power_series_evaluation_condition x' y β) ∧
    (∀ x' y E, a.power_series_evaluation_condition (RingHom.comp x' ι) y E → ∃ β ∈ 𝓗, ∀ β', power_series_evaluation_condition x' y β' ↔ ∃ γ ∈ D.norm_kronecker_eq_mul 3, β' = pairing_condition_of_abs_det_le γ.1 * β) ∧
    (∀ x' y β, power_series_evaluation_condition x' y β → ∀ l, (x' (g l) : ℂ) * (D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses β) y ^ k * C.θ 3 y i) = p ^ e * C.θ 3 (trdeg_of_independent_coordinate_polynomials β y) l) ∧
    ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (x' : B →+* O),
      ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x' (g l) ≠ 0 ∧ ∀ l', x' (g l) ∣ x' (g l')
def coordinate_integrality_condition_1 (i : Fin (C.r 3)) (f : Fin (C.r 3) → b.R) : Prop := ∃ (e n : ℕ) (u : Fin n → B) (w : Fin n → transform_compatible s.N b.R),
  (∀ x' ψ y β E E', power_series_evaluation_condition x' y β → a.power_series_evaluation_condition (x'.comp ι) y E → b.power_series_evaluation_condition ψ (trdeg_of_independent_coordinate_polynomials β y) E' →
    ((p : ℂ) ^ e) • (E' * intermediate_field_of_polynomial_hypotheses β) = (∑ k, x' (u k) • (w k).map ψ).map (fun z => (z : ℂ)) * E) ∧
  ∀ (A : Type) [CommRing A] (x' : B →+* A) (ψ : b.R →+* A), IsRegular (p : A) → IsHausdorff (Ideal.span {(p : A)}) A →
    (∀ l, x' (g l) = x' (g i) * ψ (f l)) → ∀ c, c = ∑ k, x' (u k) • (w k).map ψ → RingBifiltration c ∧ scaled_matrix_condition s ((p : A) ^ e) c ∧
      ∀ d : Derivation ℤ A A, c.map d + c * ad s.L A (∑ j, d (x' (ι (a.t j))) • fun r => x' (ι (a.A j r))) =
        ad s.L A (∑ j, d (ψ (b.t j)) • fun r => ψ (b.A j r)) * c
variable (v C s) {l : ℕ} (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l)
structure LocalSectionIntersection (δ : transform_compatible D.n ℚ) (𝒜 : ∀ M, Set (AnalyticLocalSection v C s M))
    (Φ : ∀ {M} (a : AnalyticLocalSection v C s M), (a.R →+* a.R) → transform_compatible s.N a.R) : Prop extends UniformSectionStability v C s H δ 𝒜 Φ where
  meet : ∀ M, ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ x x' y E E', a.power_series_evaluation_condition x y E → b.power_series_evaluation_condition x' y E' → ∃ c ∈ 𝒜 M, ∃ η η' g g' x'',
    Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp x'' η = x ∧ RingHom.comp x'' η' = x' ∧ ∃ E'', c.power_series_evaluation_condition x'' y E''
  exists_ring_data : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, SmoothCoordinateFrame a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B),
    ∃ power_series_evaluation_condition e g, InvariantPolynomialCorrespondence a ι power_series_evaluation_condition g k e i 𝓗 ∧ ∀ b ∈ 𝒜 3, ∀ i' f', SmoothCoordinateFrame b i' f' → coordinate_integrality_condition_1 a b ι power_series_evaluation_condition g i' f'
def even_theta_integrality_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ D c 𝔱, ContainsSpecialLinear_1 D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : ValuativeRankOneBounds) (l : ℕ) (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (f : Polynomial ℤ), s.L = H.L ∧ growth_subalgebra.Std H ∧ (∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧
  0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ f.Monic ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : PadicComplexValuation p, (∀ M ∈ filtered_action_condition D.n p, mem_and_fixed_by_compatible_automorphisms v (S.C D) M 0) ∧
    ((f.map (Int.castRingHom (ZMod p))).Splits → ∃ δ, AdjointReductionConditions v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, LocalSectionIntersection v (S.C D) s H δ 𝒜 Φ))

end finite_scale_index.integral_matrix_polynomial_bound
