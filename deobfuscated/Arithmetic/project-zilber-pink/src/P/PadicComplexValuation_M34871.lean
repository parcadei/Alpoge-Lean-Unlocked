import P.GradedWittAction_M80413
import P.GradedFractionGenerators_M58596
import P.GradedAnalyticSystem_M35759
import P.CommonFormallyEtaleHypersurfaceChart_M43593

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_matrix_polynomial_bound
open Matrix MvPolynomial

structure PadicComplexValuation (p : ℕ) where
  V : ValuationSubring ℂ
  lt : V.valuation p < 1
variable {p : ℕ} (v : PadicComplexValuation p) {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily)
def PadicComplexValuation.theta_ratio_frobenius_congruence (σ : ℂ ≃+* ℂ) : Prop := ∀ x ∈ v.V, v.V.valuation (σ x - x ^ p) < 1
def PadicComplexValuation.preserves_tagged_data (σ : ℂ ≃+* ℂ) : Prop := ∀ x ∈ v.V, v.V.valuation (σ x - x) < 1
abbrev pairing_condition_of_abs_det_le {n : ℕ} (A : transform_compatible n ℤ) : transform_compatible n ℚ := A.map Int.cast
abbrev intermediate_field_of_polynomial_hypotheses {n : ℕ} (A : transform_compatible n ℚ) : transform_compatible n ℂ := A.map Rat.cast
def trdeg_of_independent_coordinate_polynomials {D' : IsHypersurfacePresentation} (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (y : complex_coordinate_condition D.n ℝ) : complex_coordinate_condition D'.n ℝ := α.map (Rat.cast : ℚ → ℝ) *ᵥ y
def WeightedPullbackData (D D' : IsHypersurfacePresentation) (d : ℕ) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := 0 < d ∧ D.Hom D' α ∧ ∃ β, D'.Hom D β ∧
  β * α = 1 ∧ α * β = 1 ∧ ∀ i j, (d * α i j).den = 1 ∧ (d * β j i).den = 1
def Eqv {n : ℕ} (l M : ℕ) (α β : transform_compatible n ℚ) : Prop := ∃ (k : ℕ) (A : transform_compatible n ℤ), (l : ℚ) ^ k • (α - β) = (M : ℚ) • pairing_condition_of_abs_det_le A
def uniform_polynomial_criterion (D : IsHypersurfacePresentation) (j : ℕ) (α β : transform_compatible D.n ℚ) : Prop := ∀ x : complex_coordinate_condition D.n ℂ, (∀ i, x i ∈ v.V) → (∀ y ∈ D.X, D.complex_structure_intertwine y *ᵥ x = 0) →
  ∀ i, ∃ w ∈ v.V, (intermediate_field_of_polynomial_hypotheses (α - β) *ᵥ x) i = p ^ j * w
def arithmetic_function_family_of_intertwining (D : IsHypersurfacePresentation) (M j : ℕ) : Set (matrix_transformation_group D.n) := {γ | γ ∈ D.norm_kronecker_eq_mul M ∧ uniform_polynomial_criterion v D j (pairing_condition_of_abs_det_le γ.1) 1}
def ScaledLaurentMonomialData (i : Fin (C.r 3)) (y : complex_coordinate_condition D.n ℝ) : Prop := y ∈ D.X ∧ C.θ 3 y i ≠ 0 ∧ (∀ j, C.θ 3 y j / C.θ 3 y i ∈ v.V) ∧
  ∃ T ∈ C.𝒯 3, ∀ j ∈ T, v.V.valuation (C.θ 3 y j / C.θ 3 y i) = 1
def admissible_real_coordinates (y : complex_coordinate_condition D.n ℝ) : Prop := ∃ i, ScaledLaurentMonomialData v C i y
def has_normalized_inverse_data (M : ℕ) (i : Fin (C.r 3)) (f : complex_coordinate_condition D.n ℝ → ℂ) : Prop := (∀ y, ScaledLaurentMonomialData v C i y → f y ∈ v.V) ∧
  ∀ y₀ ∈ D.X, C.θ 3 y₀ i ≠ 0 → ∃ (k : ℕ) (P Q : MvPolynomial (Fin (C.r M)) ℂ), P.IsHomogeneous k ∧ Q.IsHomogeneous k ∧
    eval (C.θ M y₀) Q ≠ 0 ∧ ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → f y * eval (C.θ M y) Q = eval (C.θ M y) P
def GermExpressionBound (M j : ℕ) (y y' : complex_coordinate_condition D.n ℝ) : Prop := ∃ i, ScaledLaurentMonomialData v C i y ∧ ScaledLaurentMonomialData v C i y' ∧ ∀ f, has_normalized_inverse_data v C (M * p ^ j) i f →
  (∀ γ ∈ arithmetic_function_family_of_intertwining v D M j, ∀ x ∈ D.X, C.θ 3 x i ≠ 0 → f (arithmeticAction_1 γ x) = f x) → v.V.valuation (f y - f y') < 1
def PeriodIsogenyData (h : MvPolynomial (Fin (C.r 3)) v.V) (y : complex_coordinate_condition D.n ℝ) : Prop :=
  ∃ i, ScaledLaurentMonomialData v C i y ∧ v.V.valuation (aeval (fun j => C.θ 3 y j / C.θ 3 y i) h) = 1
def SublatticeShiftAndTailConditions (M j : ℕ) : Prop := ∀ y y', GermExpressionBound v C 3 0 y y' → (∃ γ ∈ D.norm_kronecker_eq_mul 3, GermExpressionBound v C M j (arithmeticAction_1 γ y) y') ∧
  ∀ γ ∈ D.norm_kronecker_eq_mul 3, GermExpressionBound v C M j (arithmeticAction_1 γ y) y → γ ∈ arithmetic_function_family_of_intertwining v D M j
def graded_family_bound_2 {D' : IsHypersurfacePresentation} (C' : D'.LevelIndexedCoordinateFamily) (M j d : ℕ) : Prop :=
  ∀ α y y', WeightedPullbackData D D' d α → GermExpressionBound v C (M * d ^ 2) j y y' → GermExpressionBound v C' M j (trdeg_of_independent_coordinate_polynomials α y) (trdeg_of_independent_coordinate_polynomials α y')
def mem_and_fixed_by_compatible_automorphisms (M j : ℕ) : Prop := ∀ (k : IntermediateField ℚ ℂ) σ y u, (∀ i i', C.θ 3 y i / C.θ 3 y i' ∈ k) →
  (∀ x ∈ v.V, IsAlgebraic k x → v.V.valuation (σ x - x) < 1) → admissible_real_coordinates v C y → C.GaloisLevelCompatibility σ y y u →
  ConjugatePeriodLattice M (u M) 1 ∧ uniform_polynomial_criterion v D j (pairing_condition_of_abs_det_le (u (p ^ j))) 1
def filtered_action_condition (n p : ℕ) : Set ℕ := {M | 0 < M ∧ ∀ l, l.Prime → l ∣ M → ¬ p ∣ l * Nat.card (GL (Fin n) (ZMod l))}
def even_theta_integrality (S : DerivationEmbeddingInvariance) : Prop := ∀ D D' : IsHypersurfacePresentation, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p, p.Prime → ¬ p ∣ N₀ → ∀ v : PadicComplexValuation p,
  (∀ M ∈ filtered_action_condition D.n p, SublatticeShiftAndTailConditions v (S.C D) (3 * M) 0 ∧ ∀ d ∈ filtered_action_condition D.n p, graded_family_bound_2 v (S.C D) (S.C D') (3 * M) 0 d) ∧
  (∀ d α y, WeightedPullbackData D D' d α → admissible_real_coordinates v (S.C D) y → admissible_real_coordinates v (S.C D') (trdeg_of_independent_coordinate_polynomials α y)) ∧ ∀ y ∈ D.X, D.sd y = 0 → admissible_real_coordinates v (S.C D) y

def root_coroot_compatibility (c : complex_coordinate_condition D.n ℝ) (𝔱 U : RootCorootAxioms D.n) : Prop := D.ultrafilter_bounded U c ∧ (∀ a ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U) ∧
  Module.finrank ℚ U = 3 * Module.finrank ℚ ↥(U ⊓ 𝔱) ∧ ∀ x ∈ U, IsNilpotent (ad D.L ℚ x) → x = 0
def ContainsSpecialLinear_1 (D : IsHypersurfacePresentation) (c : complex_coordinate_condition D.n ℝ) (𝔱 : RootCorootAxioms D.n) : Prop := D.SmallRangeSequence 𝔱 c ∧ (∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) ∧
  D.pp c ≤ ⨆ U, ⨆ _ : root_coroot_compatibility c 𝔱 U, derivation_residue_set U
def eventual_linear_change_height_criterion : Prop := ∀ D, Top.is_admissible_form D → ∃ 𝔱, ContainsSpecialLinear_1 D D.y₀ 𝔱
def power_series_local_valuation_condition : Prop := ∀ (L : Type) [Field L] [NumberField L] (ι : NumberField.RingOfIntegers L ≃+* NumberField.RingOfIntegers L),
  (∀ (τ : L →+* ℂ) a, τ (ι a : L) = starRingEnd ℂ (τ a)) → (∃ a, ι a ≠ a) → ∀ m : ℕ, 0 < m →
  ∃ (N₀ : ℕ) (f : Polynomial ℤ), 0 < N₀ ∧ f.Monic ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → (f.map (Int.castRingHom (ZMod p))).Splits →
    ∀ P : Ideal (NumberField.RingOfIntegers L), P.IsMaximal → (p : NumberField.RingOfIntegers L) ∈ P →
      ∃ a, a * ι a = p ^ 2 ∧ (m : NumberField.RingOfIntegers L) ∣ a - p ∧
        Ideal.span {a} * P.map ι = Ideal.span {(p : NumberField.RingOfIntegers L)} * P
def Gal_100 (𝔱 : RootCorootAxioms D.n) (m : ℕ) (h : complex_coordinate_condition D.n ℂ) (δ : transform_compatible D.n ℚ) : Prop := (∃ j, WeightedPullbackData D D (p ^ j) δ) ∧ (∀ a ∈ 𝔱, δ *ᵥ a = a) ∧
  Eqv p m δ 1 ∧ ∀ (x : complex_coordinate_condition D.n ℂ) (k : ℤ) (l : ℂ), x ≠ 0 → ad D.L ℂ h *ᵥ x = (k : ℂ) • x → intermediate_field_of_polynomial_hypotheses δ *ᵥ x = l • x →
    v.V.valuation l = v.V.valuation p ^ k
def point_set_condition (r m : ℕ) (c : complex_coordinate_condition D.n ℝ) (U : RootCorootAxioms D.n) : Prop := ∀ (k : ℕ) (h h' : MvPolynomial (Fin (C.r 3)) v.V),
  h.IsHomogeneous k → h'.IsHomogeneous k → (∃ y ∈ D.analytic_sequence_of_auxiliary_hypotheses U c, PeriodIsogenyData v C h y) → (∃ y ∈ D.analytic_sequence_of_auxiliary_hypotheses U c, PeriodIsogenyData v C h' y) →
  ∃ j α, WeightedPullbackData D D (r ^ j) α ∧ Eqv r m α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
    (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧ PeriodIsogenyData v C (h * h') (trdeg_of_independent_coordinate_polynomials α c)
def DifferentialGeneratingSystem (α : transform_compatible D.n ℚ) (y : complex_coordinate_condition D.n ℝ) : Prop := ∀ σ y' u, v.theta_ratio_frobenius_congruence σ → C.GaloisLevelCompatibility σ y y' u → ∀ M j : ℕ, M.Coprime p →
  ∃ γ ∈ D.norm_kronecker_eq_mul 3, GermExpressionBound v C (3 * M) j (arithmeticAction_1 γ (trdeg_of_independent_coordinate_polynomials α y)) y' ∧ Eqv p (3 * M) (pairing_condition_of_abs_det_le γ.1 * α) (pairing_condition_of_abs_det_le (u (3 * M))) ∧
    uniform_polynomial_criterion v D j (pairing_condition_of_abs_det_le γ.1 * α) (pairing_condition_of_abs_det_le (u (p ^ j)))
structure MatrixSplittingConditions (r m : ℕ) (c : complex_coordinate_condition D.n ℝ) (𝔱 : RootCorootAxioms D.n) (δ : transform_compatible D.n ℚ) : Prop where
  prime_power_move_estimate : Gal_100 v 𝔱 m (Complex.I • block_mem_lie_algebra_iff c) δ
  difference_eq_sum_self_pairings : ∀ h ∈ Submodule.span ℂ (block_mem_lie_algebra_iff '' (derivation_residue_set 𝔱 : Set (complex_coordinate_condition D.n ℝ))),
    (∀ (x : complex_coordinate_condition D.n ℂ) (l : ℂ), x ≠ 0 → ad D.L ℂ h *ᵥ x = l • x → ∃ k : ℤ, l = k) → ∃ δ', Gal_100 v 𝔱 m h δ'
  fix : ∀ σ, v.theta_ratio_frobenius_congruence σ ∨ v.preserves_tagged_data σ → σ (C.ζ 3) = C.ζ 3 ∧ ∃ u, C.GaloisLevelCompatibility σ c c u
  dense : point_set_condition v C r m c ⊤ ∧ ∀ U, root_coroot_compatibility c 𝔱 U → point_set_condition v C r m c U ∧ ∀ y ∈ D.analytic_sequence_of_auxiliary_hypotheses U c, admissible_real_coordinates v C y
  tower_1 : ∀ M j : ℕ, M.Coprime p → SublatticeShiftAndTailConditions v C (3 * M) j ∧ mem_and_fixed_by_compatible_automorphisms v C M j ∧ ∀ d : ℕ, d.Coprime p → graded_family_bound_2 v C C (3 * M) j d
  symplectic_phase_eq : DifferentialGeneratingSystem v C δ c ∧ ∃ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) v.V), h.IsHomogeneous k ∧ PeriodIsogenyData v C h c ∧
    ∀ y, PeriodIsogenyData v C h y → ∃ γ ∈ D.norm_kronecker_eq_mul 3, DifferentialGeneratingSystem v C (δ * pairing_condition_of_abs_det_le γ.1) y
  valuation_transfer_of_scalar_tower : ∀ σ u (π : ℂ), v.preserves_tagged_data σ → C.GaloisLevelCompatibility σ c c u → π ^ (p - 1) = -p → ∀ i j, v.V.valuation
    ((intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le (u p)) - (1 + (σ π / π - 1) • D.pm c + (π / σ π - 1) • D.exi_101 c)) i j) < 1

structure ValuativeRankOneBounds where
  N : ℕ
  L : IntegralLieBracket N
  w : Fin N → Fin 3
  transfer_invariant_valuation_predicate : ∀ a b c, L.c a c b ≠ 0 → (w c : ℕ) + 1 = w a + w b
  m : ℕ
  low : Fin m ≃ {a // w a = 0}
variable [Fact p.Prime] (s : ValuativeRankOneBounds)
def scaled_matrix_condition {R : Type} [CommRing R] (k : R) (G : transform_compatible s.N R) : Prop := ∀ x, k • (G * ad s.L R x) = ad s.L R (G *ᵥ x) * G
def Frame (y : complex_coordinate_condition D.n ℝ) (E : Matrix (Fin s.N) (Fin D.n) ℂ) : Prop := E.rank = s.N ∧
  (∀ x, E * ad D.L ℂ x = ad s.L ℂ (E *ᵥ x) * E) ∧ (∀ x, E *ᵥ x = 0 ↔ ∀ y' ∈ D.X, D.complex_structure_intertwine y' *ᵥ x = 0) ∧
    (E * D.exi_101 y).rank = s.m ∧ ∀ a, (s.w a ≠ 2 → E a ᵥ* D.exi_101 y = 0) ∧ (s.w a = 0 → E a ᵥ* D.pm y = E a)
structure AnalyticLocalSection (M : ℕ) where
  R : Type
  [ring : CommRing R]
  tendsto_of_completion_fixed : IsAdicComplete (Ideal.span {(p : R)}) R
  aeval_mem_span_of_quotient_span : IsRegular (p : R)
  t : Fin s.m → R
  exists_unique_adic_variable_lift : ∃ f : MvPolynomial (Fin s.m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
    ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i)
  d : Fin s.m → Derivation ℤ R R
  dt : ∀ i j, d i (t j) = if i = j then 1 else 0
  A : Fin s.m → complex_coordinate_condition s.N R
  is_algebraic_of_forall_valuation_subrings : ∀ i j a, d i (A j a) - d j (A i a) = (ad s.L R (A i) *ᵥ A j) a
  translated_coordinate_estimate : IsUnit (Matrix.of fun i j => A i (s.low j).1).det
  power_series_evaluation_condition : (R →+* v.V) → complex_coordinate_condition D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ → Prop
  ex : ∀ x x' y E, power_series_evaluation_condition x y E → (∀ c, (∀ i, d i c = 0) → x' c = x c) → ∃ y' E', power_series_evaluation_condition x' y' E'
  fr : ∀ x y E, power_series_evaluation_condition x y E → admissible_real_coordinates v C y ∧ Frame s y E ∧ ∀ y' E', power_series_evaluation_condition x y' E' ↔
    ∃ γ ∈ D.norm_kronecker_eq_mul M, y' = arithmeticAction_1 γ y ∧ E' * γ.1.map (Int.cast : ℤ → ℂ) = E
  scaled_ball_mean_le_integral : ∀ x y E, power_series_evaluation_condition x y E → ∀ y', GermExpressionBound v C M 0 y y' ↔
    ∃! x', (∃ E', power_series_evaluation_condition x' y' E') ∧ ∀ f, v.V.valuation (x f - x' f : ℂ) < 1
attribute [instance] AnalyticLocalSection.ring
variable {v C s} {M M' : ℕ} (a : AnalyticLocalSection v C s M) (b : AnalyticLocalSection v C s M')
def Flat (η : b.R →+* a.R) (G : transform_compatible s.N a.R) : Prop := ∀ i,
  G.map (a.d i) + G * ad s.L a.R (a.A i) = ad s.L a.R (∑ j, a.d i (η (b.t j)) • fun c => η (b.A j c)) * G
def EtaleSolution (k : ℕ) (η : b.R →+* a.R) (G : transform_compatible s.N a.R) (α : transform_compatible D.n ℚ) (x : a.R →+* v.V) (y : complex_coordinate_condition D.n ℝ) : Prop :=
  ∃ E E', a.power_series_evaluation_condition x y E ∧ b.power_series_evaluation_condition (x.comp η) (trdeg_of_independent_coordinate_polynomials α y) E' ∧ (k : ℂ) • (E' * intermediate_field_of_polynomial_hypotheses α) = G.map (fun f => (x f : ℂ)) * E
def Lift (φ : a.R →+* a.R) : Prop := ∀ f, φ f - f ^ p ∈ Ideal.span {(p : a.R)}
def projective_residue_value (φ : a.R →+* a.R) (G : transform_compatible s.N a.R) : Prop := Flat a a φ G ∧ scaled_matrix_condition s (p : a.R) G ∧
  ∃ g : GL (Fin s.N) a.R, G = diagonal (fun c => (p : a.R) ^ (2 - s.w c : ℕ)) * g.1
def RingBifiltration {R : Type} [CommRing R] (G : transform_compatible s.N R) : Prop := ∀ c c', s.w c < s.w c' → G c c' = 0
def Over (η : b.R →+* a.R) (c : GL (Fin s.N) a.R) (α : transform_compatible D.n ℚ) : Prop := Flat a b η c.1 ∧ RingBifiltration c.1 ∧ scaled_matrix_condition s 1 c.1 ∧
  ∀ x y E, a.power_series_evaluation_condition x y E → EtaleSolution a b 1 η c.1 α x y
def exists_glued_residue_data : List (Fin s.m) → transform_compatible s.N a.R
  | [] => 1
  | i :: l => (exists_glued_residue_data l).map (a.d i) + exists_glued_residue_data l * ad s.L a.R (a.A i)
def exists_eventual_affine_exponent (I : Fin s.m → ℕ) : List (Fin s.m) := (List.finRange s.m).flatMap fun i => List.replicate (I i) i
def SmoothCoordinateFrame (i : Fin (C.r 3)) (f : Fin (C.r 3) → a.R) : Prop :=
  ∀ x y E, a.power_series_evaluation_condition x y E → ScaledLaurentMonomialData v C i y ∧ ∀ j, (x (f j) : ℂ) = C.θ 3 y j / C.θ 3 y i
def analytic_function_algebra (i : Fin (C.r 3)) (f : Fin (C.r 3) → a.R) : Prop := ∃ R₀ : Subring a.R, (∀ j, f j ∈ R₀) ∧
  (∀ j, a.t j ∈ R₀ ∧ ∀ c, a.A j c ∈ R₀) ∧ (∀ h, ∃ h₀ ∈ R₀, (p : a.R) ∣ h - h₀) ∧ ∀ x y E w, a.power_series_evaluation_condition x y E → D.PowerSeriesIntegralModel w → w 0 = y →
    ∃ (ξ : ℂ → a.R → ℂ) (F : ℂ → Matrix (Fin s.N) (Fin D.n) ℂ), (∀ h, ξ 0 h = x h) ∧ F 0 = E ∧ ∀ᶠ z in nhds (0 : ℂ),
      Frame s (w z) (F z) ∧ (∀ j, ξ z (f j) = C.θ 3 (w z) j / C.θ 3 (w z) i) ∧
      (∀ h ∈ R₀, (∀ j, a.d j h ∈ R₀) ∧ HasDerivAt (ξ · h) (∑ j, deriv (ξ · (a.t j)) z * ξ z (a.d j h)) z ∧
        ∀ h' ∈ R₀, ξ z (h + h') = ξ z h + ξ z h' ∧ ξ z (h * h') = ξ z h * ξ z h') ∧ ∀ c k, HasDerivAt (F · c k)
          ((ad s.L ℂ (∑ j, deriv (ξ · (a.t j)) z • fun c' => ξ z (a.A j c')) * F z) c k) z
variable (v C s)
structure LocalSectionCover (δ : transform_compatible D.n ℚ) (𝒜 : ∀ M, Set (AnalyticLocalSection v C s M))
    (Φ : ∀ {M} (a : AnalyticLocalSection v C s M), (a.R →+* a.R) → transform_compatible s.N a.R) : Prop where
  all : ∀ a ∈ 𝒜 3, ∀ x, ∃ y E, a.power_series_evaluation_condition x y E
  cover : ∀ M y, M.Coprime p → admissible_real_coordinates v C y → ∃ a ∈ 𝒜 (3 * M), ∃ x E, a.power_series_evaluation_condition x y E
  exists_pullback_evaluation : ∀ M d α y, ∀ b ∈ 𝒜 (3 * M), ∀ x' E', M.Coprime p → d.Coprime p → WeightedPullbackData D D d α → y ∈ D.X → b.power_series_evaluation_condition x' (trdeg_of_independent_coordinate_polynomials α y) E' →
    ∃ a ∈ 𝒜 (3 * M * d ^ 2), ∃ x η c, (∃ E, a.power_series_evaluation_condition x y E) ∧ x.comp η = x' ∧ Over a b η c α
  nat : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ η c α d, d.Coprime p → WeightedPullbackData D D d α → Over a b η c α → ∀ φ, Lift b φ → ∃ φ', Lift a φ' ∧
    φ'.comp η = η.comp φ ∧ (Φ b φ).map η * c.1 = c.1.map φ' * Φ a φ'
  phi : ∀ M, ∀ a ∈ 𝒜 M, IsDomain (a.R ⧸ Ideal.span {(p : a.R)}) ∧ (∃ x y E, a.power_series_evaluation_condition x y E) ∧ ∀ φ, Lift a φ → projective_residue_value a φ (Φ a φ)
  ord : ∀ a ∈ 𝒜 3, ∀ φ, Lift a φ → RingBifiltration (Φ a φ) → ∀ x y E, a.power_series_evaluation_condition x y E →
    ∃ γ ∈ D.norm_kronecker_eq_mul 3, DifferentialGeneratingSystem v C (δ * pairing_condition_of_abs_det_le γ.1) y ∧ EtaleSolution a a p φ (Φ a φ) (δ * pairing_condition_of_abs_det_le γ.1) x y
  can : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ x y E, Lift a φ → a.power_series_evaluation_condition x y E →
    IsUnit (x (Matrix.of fun c c' : {c // s.w c = 2} => Φ a φ c.1 c'.1).det) →
    ∃ b ∈ 𝒜 M, ∃ η c x' φ', Over b a η c 1 ∧ (∃ E', b.power_series_evaluation_condition x' y E') ∧ RingHom.comp x' η = x ∧ Lift b φ' ∧ RingBifiltration (Φ b φ')
  sig : ∀ σ (σ' : v.V →+* v.V) M y₀ h_loc_24971 u₀, v.theta_ratio_frobenius_congruence σ ∨ v.preserves_tagged_data σ → (∀ x, (σ' x : ℂ) = σ x) → C.GaloisLevelCompatibility σ y₀ h_loc_24971 u₀ → ∀ a ∈ 𝒜 M,
    ∃ b ∈ 𝒜 M, ∃ ι : b.R ≃+* a.R, (∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c) ∧
      (∀ φ φ', Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (Φ b φ').map ι = Φ a φ) ∧
      ∀ x y E y' u, a.power_series_evaluation_condition x y E → C.GaloisLevelCompatibility σ y y' u → ConjugatePeriodLattice M (u M) (u₀ M) → ∃ E', b.power_series_evaluation_condition ((σ'.comp x).comp ι.toRingHom) y' E'
  fn : ∀ M, ∀ a ∈ 𝒜 M, ∃ i f, SmoothCoordinateFrame a i f ∧ analytic_function_algebra a i f ∧ ∀ g, has_normalized_inverse_data v C M i g → ∃ (n : ℕ) (c : Fin n → v.V) (h : Fin n → a.R),
    ∀ x y E, a.power_series_evaluation_condition x y E → g y = (∑ l, c l * x (h l) : v.V)
  analytic_at_orbit_coordinates : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, SmoothCoordinateFrame a i f → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (ξ : a.R →+* LaurentSeries k), (∃ T ∈ C.𝒯 3, ∀ j ∈ T, ξ (f j) ≠ 0 ∧ ∀ j', ξ (f j') ≠ 0 → (ξ (f j)).order ≤ (ξ (f j')).order) →
    ∃ b ∈ 𝒜 M, ∃ c ∈ 𝒜 M, ∃ η η' g g' coordinate_values, ∃ ζ : b.R →+* PowerSeries k, Over c a η g 1 ∧ Over c b η' g' 1 ∧
      RingHom.comp coordinate_values η = ξ ∧ RingHom.comp coordinate_values η' = (algebraMap (PowerSeries k) (LaurentSeries k)).comp ζ
  residue_estimate_of_integral_span : ∃ k : ℕ, ∀ M j α, WeightedPullbackData D D (p ^ j) α → ∀ a ∈ 𝒜 M, ∀ i f, SmoothCoordinateFrame a i f →
    ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B) (power_series_evaluation_condition : (B →+* v.V) → complex_coordinate_condition D.n ℝ → Prop) (e : ℕ) (g : Fin (C.r 3) → B),
      ι.Finite ∧ IsRegular (p : B) ∧ (Localization.awayMap ι p).Etale ∧
      (∀ x y E, a.power_series_evaluation_condition x y E → ∃ x', RingHom.comp x' ι = x ∧ power_series_evaluation_condition x' y) ∧
      (∀ x' y, power_series_evaluation_condition x' y → ∀ l, (x' (g l) : ℂ) * (D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) y ^ k * C.θ 3 y i) = p ^ e * C.θ 3 (trdeg_of_independent_coordinate_polynomials α y) l) ∧
      ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (x' : B →+* O),
        ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x' (g l) ≠ 0 ∧ ∀ l', x' (g l) ∣ x' (g l')
  inv_product_pos_and_le_inv_mul_pow : ∀ M, ∀ a ∈ 𝒜 M, ∀ e : ℕ, 0 < e → ∃ c : ℕ, ∀ I, ∃ Q : transform_compatible s.N a.R,
    p ^ (c + (∑ i, I i) / e) • exists_glued_residue_data a (exists_eventual_affine_exponent I) = (∏ i, (I i).factorial) • Q
  exists_unique_power_series_lift : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ φ', Lift a φ → Lift a φ' → ∀ q : (Fin s.m → ℕ) → a.R,
    (∀ I, (∏ i, (I i).factorial) • q I = ∏ i, (φ' (a.t i) - φ (a.t i)) ^ I i) → ∀ k : ℕ, ∀ᶠ n in Filter.atTop,
      ∃ Q : transform_compatible s.N a.R, Φ a φ' - (∑ I ∈ Fintype.piFinset fun _ => Finset.range n, q I • (exists_glued_residue_data a (exists_eventual_affine_exponent I)).map φ) * Φ a φ =
        p ^ k • Q
def uniform_valuative_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ D c 𝔱, ContainsSpecialLinear_1 D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : ValuativeRankOneBounds) (r N₀ : ℕ) (f : Polynomial ℤ), r.Prime ∧ ¬ r ∣ 3 * m ∧
  0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ f.Monic ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : PadicComplexValuation p, (∀ M ∈ filtered_action_condition D.n p, mem_and_fixed_by_compatible_automorphisms v (S.C D) M 0) ∧
    ((f.map (Int.castRingHom (ZMod p))).Splits → ∃ δ, MatrixSplittingConditions v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, LocalSectionCover v (S.C D) s δ 𝒜 Φ))
def theta_integrality_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ D D' α z c 𝔱, Top.AffineLieMorphism D D' α z → ContainsSpecialLinear_1 D' c 𝔱 → ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p, p.Prime → ¬ p ∣ N₀ →
  ∀ v : PadicComplexValuation p, ∀ M ∈ filtered_action_condition D'.n p, mem_and_fixed_by_compatible_automorphisms v (S.C D) M 0
def theta_integrality_hypotheses : Prop := bounded_relation_of_valuation_cover ∧ local_approximation_bound ∧ alg_of_size_of_invariant_siegel_quot ∧ unlikely_intersection_height_bound_3 ∧ galois_level_hom_compatibility ∧ polynomial_family_property_1 ∧ special_locus_height_condition ∧ H.polynomial_condition_over_number_field ∧ H.matrix_descent_1 ∧
  fib_100.matrix_function_bound ∧ fib_100.joint_weight_filtration ∧ fib_100.analytic_polynomial_hypothesis_4 ∧ fib_100.matrix_extension_hypothesis ∧ fib_100.tagged_matrix_inverse_separation_condition ∧ fib_100.adjoint_exp_orbit_criterion ∧ fib_100.analytic_polynomial_bound_condition_1 ∧ analytic_on_complex_ball.graded_system_analytic_polynomial_condition_1
def integer_ring_condition_2 : Prop := theta_integrality_hypotheses → ∀ S, even_theta_integrality S
def analytic_extension_property_4 : Prop := theta_integrality_hypotheses → ∀ S, even_theta_integrality S → power_series_local_valuation_condition
def uniform_valuation_of_binary_map : Prop := theta_integrality_hypotheses → power_series_local_valuation_condition → ∀ S, even_theta_integrality S → uniform_valuative_condition S
def theta_integrality_of_even_theta_integrality : Prop := theta_integrality_hypotheses → ∀ S, even_theta_integrality S → uniform_valuative_condition S → theta_integrality_condition S

end finite_scale_index.integral_matrix_polynomial_bound
