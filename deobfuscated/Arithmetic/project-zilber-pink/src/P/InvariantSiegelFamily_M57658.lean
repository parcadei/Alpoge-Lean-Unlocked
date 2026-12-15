import P.CompatibleTorsionAction_M99344
import P.BoundedLatticePairs_M92253

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_matrix_polynomial_bound
open Matrix finite_scale_index.valuation_polynomial_data_1

variable {p : ℕ} [Fact p.Prime] {v : PadicComplexValuation p} {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {M : ℕ} (a : AnalyticLocalSection v C s M) (b : AnalyticLocalSection v C s 3)
  {B : Type} [CommRing B] (ι : a.R →+* B) (power_series_evaluation_condition : (B →+* v.V) → complex_coordinate_condition D.n ℝ → transform_compatible D.n ℚ → Prop) (g : Fin (C.r 3) → B)
def ring_coordinate_condition (f : Fin (C.r 3) → a.R) (r : a.R) : Prop := ∀ (F : Type) [Field F] [CharZero F] (z : a.R →+* F),
  IsAlgebraic (Subring.closure (z '' (Set.range f ∪ {c | ∀ i, a.d i c = 0}))) (z r)
def coordinate_field_relation (i : Fin (C.r 3)) (f : Fin (C.r 3) → b.R) : Prop := ∃ (e n : ℕ) (u : Fin n → B) (w : Fin n → transform_compatible s.N b.R),
  ((∀ k r r', ring_coordinate_condition b f (w k r r')) ∧ ∀ j, ring_coordinate_condition b f (b.t j)) ∧
  (∀ x' ψ y β E E', power_series_evaluation_condition x' y β → a.power_series_evaluation_condition (x'.comp ι) y E → b.power_series_evaluation_condition ψ (trdeg_of_independent_coordinate_polynomials β y) E' →
    ((p : ℂ) ^ e) • (E' * intermediate_field_of_polynomial_hypotheses β) = (∑ k, x' (u k) • (w k).map ψ).map (fun z => (z : ℂ)) * E) ∧
  ∀ (A : Type) [CommRing A] (x' : B →+* A) (ψ : b.R →+* A), IsRegular (p : A) → IsHausdorff (Ideal.span {(p : A)}) A →
    (∀ l, x' (g l) = x' (g i) * ψ (f l)) → ∀ c, c = ∑ k, x' (u k) • (w k).map ψ → RingBifiltration c ∧ scaled_matrix_condition s ((p : A) ^ e) c ∧
      ∀ d : Derivation ℤ A A, c.map d + c * ad s.L A (∑ j, d (x' (ι (a.t j))) • fun r => x' (ι (a.A j r))) =
        ad s.L A (∑ j, d (ψ (b.t j)) • fun r => ψ (b.A j r)) * c
def projective_coordinate_compatibility {T : CompatibleLevelOperators} (o : ProjectiveRealization T D) (m : T.PadicComplexRealization) (e : Fin (C.r 3) → m.κ) (f : Fin (C.r 3) → a.R) : Prop :=
  ∀ x' y β I τ (ϑ : B →+* IntegralValuations.ZeroFreePolydisc T ℂ), power_series_evaluation_condition x' (o.pr y) (o.mat β) → IntegralValuations.valuation_relation_condition m v.V y I τ →
    (∀ r, MvPowerSeries.constantCoeff (ϑ r) = x' r) → (∀ j l, ϑ (ι (f j)) * τ (m.z (e l)) = ϑ (ι (f l)) * τ (m.z (e j))) →
    ∀ j l, ϑ (g j) * τ (T.ρ β⁻¹ (m.z (e l))) = ϑ (g l) * τ (T.ρ β⁻¹ (m.z (e j)))
variable (v C s) {l : ℕ} (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) (𝒜 : ∀ M, Set (AnalyticLocalSection v C s M))
structure Inv_100 {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (IntegerRingDomain C s K N)) (r m₀ : ℕ) (c : complex_coordinate_condition D.n ℝ) (𝔱 : RootCorootAxioms D.n) {T : CompatibleLevelOperators} (o : ProjectiveRealization T D)
    (m : T.PadicComplexRealization) (e₀ : Fin (C.r 3) → m.κ) : Prop extends PrimeToLevelCover v C s H 𝒜 𝒢 r m₀ c 𝔱 where
  exists_uniform_chart_extension : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, SmoothCoordinateFrame a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B),
    ∃ power_series_evaluation_condition e g, InvariantPolynomialCorrespondence a ι power_series_evaluation_condition g k e i 𝓗 ∧ projective_coordinate_compatibility a ι power_series_evaluation_condition g o m e₀ f ∧ ∀ b ∈ 𝒜 3, ∀ i' f', SmoothCoordinateFrame b i' f' → coordinate_field_relation a b ι power_series_evaluation_condition g i' f'
  prime_degree_bounds_map_cast_int_matrix : ∀ a ∈ 𝒜 3, ∀ i f, SmoothCoordinateFrame a i f → ∀ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) ℤ), h.IsHomogeneous k →
    (∃ y, PeriodIsogenyData v C (h.map (Int.castRingHom _)) y) → ¬ (p : a.R) ∣ MvPolynomial.aeval f h
  exp : ∀ a ∈ 𝒜 3, ∀ i f, SmoothCoordinateFrame a i f → ∀ x y E I τ, a.power_series_evaluation_condition x (o.pr y) E → IntegralValuations.valuation_relation_condition m v.V y I τ → ∃ Θ : a.R →+* IntegralValuations.ZeroFreePolydisc T ℂ,
    (∀ r, IntegralValuations.CompatibleRingLift v.V (Θ r) ∧ MvPowerSeries.constantCoeff (Θ r) = x r) ∧ ∀ j l, Θ (f j) * τ (m.z (e₀ l)) = Θ (f l) * τ (m.z (e₀ j))
variable {v C s H 𝒜} {Φ : ∀ {M} (a : AnalyticLocalSection v C s M), (a.R →+* a.R) → transform_compatible s.N a.R}
theorem cover_estimates_of_valuation {K : IntermediateField ℚ ℂ} {N : ℕ} {𝒢 : Set (IntegerRingDomain C s K N)} {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {r m₀ e₀ c 𝔱 δ}
    (F : Inv_100 v C s H 𝒜 𝒢 r m₀ c 𝔱 o m e₀) (G : QuadraticValuationEstimates v C s H 𝒜 Φ c δ) : QuadraticCoverEstimates v C s H 𝒜 Φ 𝒢 r m₀ c 𝔱 δ :=
  { F.toPrimeToLevelCover, G with
    phi := fun M a h => ⟨(F.dom M a h).1, (F.dom M a h).2, G.linear_map_comp_zero M a h⟩
    sig := fun σ σ' M y y' u h1 h2 h3 a ha => by
      obtain ⟨b, hb, ι, ⟨c, hc, j, s1, s2⟩, h⟩ := F.adic_lifting_of_twisted_difference σ σ' M y y' u h1 h2 h3 a ha
      exact ⟨b, hb, ι, fun i => ⟨(congrArg ι (s1.1 i).1).symm.trans (s2.1 i).1,
        fun r => (congrArg ι ((s1.1 i).2 r)).symm.trans ((s2.1 i).2 r)⟩, G.iso M a ha b hb c hc ι j s1 s2, h⟩
    exists_ring_data := F.exists_uniform_chart_extension.imp fun _ h M j 𝓗 h1 a ha i f h2 => by
      obtain ⟨B, r, ι, power_series_evaluation_condition, e, g, h, -, h'⟩ := h M j 𝓗 h1 a ha i f h2
      refine ⟨B, r, ι, power_series_evaluation_condition, e, g, h, fun b hb i' f' h3 => ?_⟩
      obtain ⟨e, n, u, w, -, k⟩ := h' b hb i' f' h3
      exact ⟨e, n, u, w, k⟩ }

end finite_scale_index.integral_matrix_polynomial_bound
