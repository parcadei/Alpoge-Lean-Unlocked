import P.AlgebraicRelationOfCofiniteSpecializat_M74626
import P.AffineRelationSystem_M94191
import P.InvariantSiegelFamily_M57658

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra
open Matrix MvPolynomial NumberField Filter Topology finite_scale_index.integral_matrix_polynomial_bound
open valuation_matrix_subring (BoundedMatrixComparison rational_matrix_algebra_extension_condition OrderedFamilyIso PeriodGrowthBounds)
open Subring (inclusion closure)

abbrev BoundedLieFiltration := IntermediateField ℚ ℂ
def bou_100 (K : BoundedLieFiltration) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ K, σ a = a
def ThresholdIndexedPath (M : ℕ) : Prop := 0 < M ∧ 3 ∣ M
def CompatibleLevelCorrespondences {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (σ : ℂ ≃+* ℂ) (M : ℕ) : Prop := ∃ y y' u, C.GaloisLevelCompatibility σ y y' u ∧ ConjugatePeriodLattice M (u M) 1
structure LocalEvaluationField (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (s : ValuativeRankOneBounds) (K : BoundedLieFiltration) where
  F : Type
  [exists_bounded_conjugate_fields : Field F]
  [alg : Algebra Alg_100 F]
  L : complex_coordinate_condition D.n ℝ → Subring F
  ev : ∀ y, L y →+* ℂ
  π : transform_compatible D.n ℚ → F ≃ₐ[Alg_100] F
  k : ℕ
  ζ : transform_compatible D.n ℚ → Fin (C.r 3) → F
  κ : 𝓞 K →+* F
  n : ℕ
  i : Fin n → Fin (C.r 3)
  U : Fin n → MvPolynomial (Fin (C.r 3)) (𝓞 K)
  S : Fin n → Subring F
  P : ∀ j, BoundedMatrixComparison (S j) s.N s.m
  d : Fin n → Fin s.m → Derivation ℤ F F
  𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)
  E₀ : Matrix (Fin s.N) (Fin D.n) ℂ
  E : Fin n → complex_coordinate_condition D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ
  c : Fin n → Fin n → transform_compatible D.n ℚ → transform_compatible s.N F
attribute [instance] LocalEvaluationField.exists_bounded_conjugate_fields LocalEvaluationField.alg
namespace LocalEvaluationField
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} (W : LocalEvaluationField D C s K)
def IntegralMatrixHypotheses (y : complex_coordinate_condition D.n ℝ) (a : W.F) (z : ℂ) : Prop := y ∈ D.X ∧ ∃ h : a ∈ W.L y, W.ev y ⟨a, h⟩ = z
def WittCoordinateLift {S : Subring W.F} (y : complex_coordinate_condition D.n ℝ) (ε : S →+* ℂ) : Prop := ∀ a : S, W.IntegralMatrixHypotheses y a (ε a)
def f (i l : Fin (C.r 3)) : W.F := W.ζ 1 l / W.ζ 1 i
def Ari_100 (M : ℕ) : Subring W.F := ⨅ γ ∈ D.norm_kronecker_eq_mul M, RingHom.eqLocus (W.π (pairing_condition_of_abs_det_le γ.1) : W.F →+* W.F) (.id _)
def Z (O : Subring ℂ) (i : Fin (C.r 3)) : Subring W.F := algebraic_relation_of_cofinite_specializations W.F O ⊔ closure (Set.range (W.f i))
def action_mem_iff (S : Subring W.F) : Subring W.F := (integralClosure S W.F).toSubring
def B (O : Subring ℂ) (M : ℕ) (i : Fin (C.r 3)) : Subring W.F := W.Ari_100 M ⊓ W.action_mem_iff (W.Z O i)
def h (i : Fin (C.r 3)) (j' : Fin W.n) (α : transform_compatible D.n ℚ) : W.F := eval₂ W.κ (fun l => W.ζ α l / W.ζ 1 i) (W.U j')
def pS (α : transform_compatible D.n ℚ) (S : Subring W.F) : Subring W.F := S.map (W.π α : W.F →+* W.F)
def SplitInvariantFrame (O : Subring ℂ) (M : ℕ) : Prop := ∀ j, ∃ l : W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F O ≤ W.S j ⊔ W.B O M (W.i j), (inclusion l).Etale ∧ (inclusion l).Finite
def RationalAndLocalMatrixData (σ : ℂ ≃+* ℂ) (M : ℕ) (u₀ : transform_compatible D.n ℤ) (a a' : W.F) : Prop :=
  ∀ y y' u z, C.GaloisLevelCompatibility σ y y' u → ConjugatePeriodLattice M (u M) u₀ → W.IntegralMatrixHypotheses y a z → W.IntegralMatrixHypotheses y' a' (σ z)
structure AdmissibleSubobjectAction (σ : ℂ ≃+* ℂ) (u₀ : ℕ → transform_compatible D.n ℤ) (Ψ : W.F ≃+* W.F) : Prop where
  cs : ∀ c c' : Alg_100, c'.1 = σ c → Ψ (algebraMap _ _ c) = algebraMap _ _ c'
  fx : ∀ i l, Ψ (W.f i l) = W.f i l
  lv : ∀ M, ThresholdIndexedPath M → ∀ a, (Ψ a ∈ W.Ari_100 M ↔ a ∈ W.Ari_100 M) ∧ (a ∈ W.Ari_100 M → W.RationalAndLocalMatrixData σ M (u₀ M) a (Ψ a))
  hk : ∀ d α β x x' u, WeightedPullbackData D D d α → WeightedPullbackData D D d β → C.GaloisLevelCompatibility σ x x' u → ScaledFiltrationCompatibility u₀ u α β → ∀ i l, Ψ (W.ζ α l / W.ζ 1 i) = W.ζ β l / W.ζ 1 i
variable {l : ℕ} (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) (N : ℕ)
structure LocalArithmeticCompatibility : Prop where
  fin : FiniteDimensional ℚ K ∧ C.ζ 3 ∈ K ∧ 0 < N ∧ ∀ (a : 𝓞 K) (c : Alg_100), c.1 = (a : K) → W.κ a = algebraMap _ _ c
  loc : ∀ y ∈ D.X, (∀ c : Alg_100, W.IntegralMatrixHypotheses y (algebraMap _ _ c) c) ∧ ∀ a : W.L y, W.ev y a ≠ 0 → a.1⁻¹ ∈ W.L y
  den : ∀ A : Finset W.F, ∃ y ∈ D.X, ∀ a ∈ A, ∃ z, W.IntegralMatrixHypotheses y a z ∧ (z = 0 → a = 0)
  pull : ∀ d α, WeightedPullbackData D D d α → ∀ y ∈ D.X, ∀ a z, W.IntegralMatrixHypotheses y (W.π α a) z ↔ W.IntegralMatrixHypotheses (trdeg_of_independent_coordinate_polynomials α y) a z
  val : ∀ d α, WeightedPullbackData D D d α → ∀ i l, W.ζ α l / W.ζ 1 i ∈ W.action_mem_iff (W.Z ⊤ i) ∧ ∀ y ∈ D.X, D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) y ≠ 0 ∧ (C.θ 3 y i ≠ 0 →
    W.IntegralMatrixHypotheses y (W.ζ α l / W.ζ 1 i) (C.θ 3 (trdeg_of_independent_coordinate_polynomials α y) l / (D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) y ^ W.k * C.θ 3 y i)) ∧ W.IntegralMatrixHypotheses y (W.f i l) (C.θ 3 y l / C.θ 3 y i))
  automorphy_factor_action : ∀ d α d' β, WeightedPullbackData D D d α → WeightedPullbackData D D d' β → (∀ i l, W.π α (W.ζ β l / W.ζ 1 i) = W.ζ (β * α) l / W.ζ α i) ∧
    ∀ γ ∈ D.norm_kronecker_eq_mul 3, W.ζ (pairing_condition_of_abs_det_le γ.1 * α) = W.ζ α
  field_tower_polynomial_criterion : ∀ a, ∃ M, ThresholdIndexedPath M ∧ a ∈ W.Ari_100 M
  reg : ∀ y ∈ D.X, ∀ i, C.θ 3 y i ≠ 0 ↔ W.ζ 1 i ≠ 0 ∧ W.action_mem_iff (W.Z ⊤ i) ≤ W.L y
  homogeneous_system_of_integral_extension : ∀ M i (ε : W.B ⊤ M i →+* ℂ), ThresholdIndexedPath M → (∀ a (c : Alg_100), a.1 = algebraMap _ _ c → ε a = c) → W.ζ 1 i ≠ 0 →
    (∃ T ∈ C.𝒯 3, ∀ l ∈ T, ∀ a, a.1 = W.f i l → ε a ≠ 0) → ∃ y, W.WittCoordinateLift y ε
  sep : ∀ M i (ε : W.B ⊤ M i →+* ℂ) y y', ThresholdIndexedPath M → W.ζ 1 i ≠ 0 → W.WittCoordinateLift y ε → W.WittCoordinateLift y' ε → ∃ γ ∈ D.norm_kronecker_eq_mul M, y' = arithmeticAction_1 γ y
  free : ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ y ∈ D.X, arithmeticAction_1 γ y = y → γ = 1
  isi_100 : ∀ i, W.B ⊤ 3 i ≤ W.Z ⊤ i
  act : ∀ σ y y' u, bou_100 K σ → C.GaloisLevelCompatibility σ y y' u → ∃ Ψ, W.AdmissibleSubobjectAction σ u Ψ
  exists_polynomial_split_frame : ∀ M, ThresholdIndexedPath M → W.SplitInvariantFrame ⊤ M
  gen : ∀ j, W.S j = closure (Set.range W.κ ∪ Set.range (W.f (W.i j)) ∪ {(N : W.F)⁻¹, (W.h (W.i j) j 1)⁻¹}) ∧ W.h (W.i j) j 1 ≠ 0 ∧
    (∃ e, (W.U j).IsHomogeneous e) ∧ ∃ T ∈ C.𝒯 3, X (W.i j) * ∏ l ∈ T, X l ∣ W.U j
  local_orbit_comparison : ∀ T ∈ C.𝒯 3, ∀ i, W.ζ 1 i ≠ 0 → ∃ (a n : ℕ) (b : Fin W.n → _),
    (N : W.F) ^ a * (∏ l ∈ T, W.f i l) ^ n = ∑ j, eval₂ W.κ (W.f i) (b j * W.U j)
  exists_finite_valuation_neighborhood : ∀ M, ThresholdIndexedPath M → ∀ a ∈ W.Ari_100 M, ∃ A : Finset Alg_100, ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ A, σ c = c) → CompatibleLevelCorrespondences C σ M ∧ W.RationalAndLocalMatrixData σ M 1 a a
  exists_unique_adic_variable_lift : ∀ j, BoundedThetaHom (W.P j).t ∧ (W.P j).AffineRelationSystem ∧ valuation_matrix_subring.PeriodIsogenyData s (W.S j) ∧ (∀ b a, ((W.P j).d b a).1 = W.d j b a) ∧
    ∀ κ' : 𝓞 K →+* W.S j, (∀ a, (κ' a).1 = W.κ a) → (eval₂Hom κ' (W.P j).t).Etale
  scalar_tower_of_partial_relations : ∀ j (p e : ℕ), p.Prime → 0 < e → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (x : W.S j →+* k), (∀ a, x a ^ p ^ e = x a) →
    ∃ (R : Type) (_ : CommRing R) (ι : W.S j →+* R) (g : transform_compatible s.N R) (y : R →+* k),
      ι.Etale ∧ OrderedFamilyIso (W.P j) W.𝒬 ι g ∧ y.comp ι = x ∧ ∀ r, y r ^ p ^ e = y r
  fr : ∀ j y (ε : W.S j →+* ℂ), W.WittCoordinateLift y ε → (∃ g, OrderedFamilyIso (W.P j) W.𝒬 ε g) ∧ (∀ g, OrderedFamilyIso (W.P j) W.𝒬 ε g → Frame s y (g * W.E j y) ∧
    ∃ k ∈ growth_subalgebra.G H ⊤ (⊤ : Subring ℂ), g * W.E j y = k * W.E₀) ∧ ∀ γ ∈ D.norm_kronecker_eq_mul 3, W.E j (finite_scale_index.arithmeticAction_1 γ y) * γ.1.map (Int.cast : ℤ → ℂ) = W.E j y
  analytic_at_orbit_coordinates : ∀ j y (ε₀ : W.S j →+* ℂ) w, W.WittCoordinateLift y ε₀ → D.PowerSeriesIntegralModel w → w 0 = y → ∃ ε : ℂ → W.S j →+* ℂ, ∀ᶠ z in 𝓝 (0 : ℂ), W.WittCoordinateLift (w z) (ε z) ∧
    (∀ a, DifferentiableAt ℂ (ε · a) z) ∧ ∀ i k, HasDerivAt (fun z => W.E j (w z) i k)
      (((∑ b, deriv (ε · ((W.P j).t b)) z • ((W.P j).Γ b).map (ε z)) * W.E j (w z)) i k) z
  hk : ∀ j j' d α, WeightedPullbackData D D d α → (W.P j).DifferentialLieComparison (W.S j).subtype (W.P j') ((W.π α : W.F →+* W.F).comp (W.S j').subtype) (W.d j) (W.c j j' α) ∧
    ∀ y ∈ D.X, W.S j ≤ W.L y → W.S j' ≤ W.L (trdeg_of_independent_coordinate_polynomials α y) → ∃ c₀ : transform_compatible s.N ℂ, (∀ a b, W.IntegralMatrixHypotheses y (W.c j j' α a b) (c₀ a b)) ∧
      W.E j' (trdeg_of_independent_coordinate_polynomials α y) * intermediate_field_of_polynomial_hypotheses α = c₀ * W.E j y
def reduction_parameter_condition (O : Subring ℂ) (d : ℕ) : Prop := W.SplitInvariantFrame O (3 * d ^ 2) ∧ ∀ α, WeightedPullbackData D D d α → ∀ i l, W.ζ α l / W.ζ 1 i ∈ W.action_mem_iff (W.Z O i)
def valuation_embedding_condition_2 : Prop := ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ v : PadicComplexValuation p, ∀ d ∈ filtered_action_condition D.n p, W.reduction_parameter_condition v.V.toSubring d
variable {p : ℕ} (v : PadicComplexValuation p)
structure GoodReductionPrime : Prop where
  pr : p.Prime ∧ ¬ p ∣ 3 * N ∧ FilteredCoefficientConditions p v.V ∧ ∀ a ∈ K, a ∈ v.V → ∃ z : ℤ, (a - z) / p ∈ v.V
  exists_unique_adic_variable_lift : ∀ M, ThresholdIndexedPath M → M.Coprime p → W.SplitInvariantFrame v.V.toSubring M
  iso : ∀ d : ℕ, d.Coprime p → W.reduction_parameter_condition v.V.toSubring d
  isi_100 : ∀ i, W.B v.V.toSubring 3 i ≤ W.Z v.V.toSubring i
  norm_sq_mul_pow_le_sum_of_squares : ∀ d α y, WeightedPullbackData D D d α → admissible_real_coordinates v C y → admissible_real_coordinates v C (trdeg_of_independent_coordinate_polynomials α y)
  norm_correction_le_tenth : ∀ M i, ThresholdIndexedPath M → ∀ b ∈ W.B v.V.toSubring M i, ∃ g, has_normalized_inverse_data v C M i g ∧ ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → W.IntegralMatrixHypotheses y b (g y)
  norm_bound_high_imaginary : ∀ M j g, ThresholdIndexedPath M → M.Coprime p → has_normalized_inverse_data v C M (W.i j) g → ∃ (n : ℕ) (a : Fin n → v.V) (b : Fin n → ↥(W.S j ⊔ W.B v.V.toSubring M (W.i j))),
    ∀ y ε, W.WittCoordinateLift y ε → g y = ∑ l, a l * ε (b l)
  successor_submodule_condition : ∀ σ M, GeneratedFunctionAlgebra v.V σ → ThresholdIndexedPath M → M.Coprime p → ∃ y y' u, C.GaloisLevelCompatibility σ y y' u ∧ ConjugatePeriodLattice M (u M) 1 ∧ ∀ Ψ, W.AdmissibleSubobjectAction σ u Ψ → ∀ i,
    ∀ b ∈ W.B v.V.toSubring M i, ∃ n : ℕ, (Ψ b - b) ^ n / p ∈ W.B v.V.toSubring M i
  off : ∀ [Fact p.Prime] σ d α β y y' u u', bou_100 K σ → WeightedPullbackData D D d α → C.GaloisLevelCompatibility σ y y' u → C.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials α y) (trdeg_of_independent_coordinate_polynomials β y') u' → ScaledFiltrationCompatibility u u' α β →
    permutation_support_condition v D α → permutation_support_condition v D β
  res : ∀ b ∈ v.V, ∃ c : Alg_100, v.V.valuation (b - c) < 1
def absolute_value_profile_condition (S : Subring W.F) (σ : ℂ ≃+* ℂ) : Prop := ∀ c : Alg_100, algebraMap _ _ c ∈ S → σ c = c
def NumberFieldGenerationBounds (O : Subring ℂ) (M : ℕ) (i : Fin (C.r 3)) (S : Subring W.F) : Prop := ThresholdIndexedPath M ∧ S ≤ W.Ari_100 M ∧ ∃ h ∈ W.Ari_100 M, h ≠ 0 ∧
  h⁻¹ ∈ W.action_mem_iff (S ⊔ algebraic_relation_of_cofinite_specializations W.F O) ∧ ∀ a ∈ S, ∃ n, h ^ (n + 1) * a ∈ W.action_mem_iff (W.Z O i)
structure EtaleChartExtension (V : ValuationSubring ℂ) (M : ℕ) (j : Fin W.n) (S : Subring W.F) : Prop where
  le : W.S j ≤ S
  exists_unique_adic_variable_lift : (inclusion le).Etale
  full : W.B V.toSubring M (W.i j) ≤ S ⊔ algebraic_relation_of_cofinite_specializations W.F V.toSubring
  exists_finite_valuation_neighborhood : W.NumberFieldGenerationBounds V.toSubring M (W.i j) S
  germ_rigidity_of_local_constancy : ∀ σ, (W.absolute_value_profile_condition S σ → CompatibleLevelCorrespondences C σ M) ∧ (W.absolute_value_profile_condition S σ ∨ DirectSumDecomposition V σ → ∀ a ∈ S, W.RationalAndLocalMatrixData σ M 1 a a)
abbrev valuation_nat_eq_one_of_comap_eq {R : Type} [CommRing R] (x : R →+* v.V) : R →+* ℂ := v.V.subtype.comp x
structure ModularDivisibilityData (M : ℕ) (R : Type) [CommRing R] where
  j : Fin W.n
  S : Subring W.F
  mul_mem_both : W.EtaleChartExtension v.V M j S
  eventually_distance_bound_of_rationality : M.Coprime p
  lam : S →+* R
  g : transform_compatible s.N R
  transfer_invariant_valuation_predicate : GradedFractionGenerators p (lam.comp (inclusion mul_mem_both.le) ∘ (W.P j).t)
  iso : OrderedFamilyIso (W.P j) W.𝒬 (lam.comp (inclusion mul_mem_both.le)) g
  pt : ∃ (x : R →+* v.V) (y : _), W.WittCoordinateLift y ((valuation_nat_eq_one_of_comap_eq v x).comp lam)
variable {W v} {M M' : ℕ} {R R' : Type} [CommRing R] [CommRing R']
abbrev ModularDivisibilityData.φ (δ : W.ModularDivisibilityData v M R) : W.S δ.j →+* R := δ.lam.comp (inclusion δ.mul_mem_both.le)
abbrev ModularDivisibilityData.EtaleSolution (δ : W.ModularDivisibilityData v M R) (x : R →+* v.V) (y : complex_coordinate_condition D.n ℝ) : Prop := W.WittCoordinateLift y ((valuation_nat_eq_one_of_comap_eq v x).comp δ.lam)
def ModularDivisibilityData.DifferentialLieComparison (δ : W.ModularDivisibilityData v M R) (δ' : W.ModularDivisibilityData v M' R') (α : transform_compatible D.n ℚ) (η : R' →+* R) : Prop := (∃ d, WeightedPullbackData D D d α) ∧
  (∀ a : δ'.S, ∃ h : W.π α a ∈ δ.S, η (δ'.lam a) = δ.lam ⟨_, h⟩) ∧ ∀ a b, (W.c δ.j δ'.j α)⁻¹ a b ∈ δ.S ∧ W.c δ.j δ'.j α a b ∈ δ.S
def ModularDivisibilityData.WeightedIrreducibilityBounds (δ : W.ModularDivisibilityData v M R) (δ' : W.ModularDivisibilityData v M' R') (η : R' →+* R) : Prop := ∃ e : δ'.j = δ.j, δ'.g.map η = δ.g ∧
  ∀ a : W.S δ'.j, η (δ'.φ a) = δ.φ ⟨a.1, e ▸ a.2⟩
variable [Fact p.Prime]
structure BaseChangeCompatibility (a : AnalyticLocalSection v C s M) (δ : W.ModularDivisibilityData v M R) (ι : R →+* a.R) : Prop where
  cp : val_166 p ι
  t : ∀ b, a.t b = ι (δ.φ ((W.P δ.j).t b)) ∧ PeriodGrowthBounds (W.P δ.j) (ι.comp δ.φ) (δ.g.map ι) (a.d b) (a.A b)
  on : ∀ x y E, a.power_series_evaluation_condition x y E ↔ δ.EtaleSolution (x.comp ι) y ∧ E = δ.g.map (valuation_nat_eq_one_of_comap_eq v (x.comp ι)) * W.E δ.j y
variable (W v)
def local_section_set (M : ℕ) : Set (AnalyticLocalSection v C s M) := {a | ∃ (R : Type) (_ : CommRing R) (δ : W.ModularDivisibilityData v M R), ∃ ι, BaseChangeCompatibility a δ ι}
structure EtaleFamilyLift {N : ℕ} (a : IntegerRingDomain C s K N) (j : Fin W.n) (φ : W.S j →+* a.R) (g : transform_compatible s.N a.R) : Prop where
  exists_unique_adic_variable_lift : φ.Etale ∧ OrderedFamilyIso (W.P j) W.𝒬 φ g
  t : ∀ b, a.t b = φ ((W.P j).t b) ∧ PeriodGrowthBounds (W.P j) φ g (a.d b) (a.A b)
  on : ∀ x y E, a.power_series_evaluation_condition x y E ↔ W.WittCoordinateLift y (RingHom.comp x φ) ∧ E = g.map x * W.E j y
def integer_domain_family_condition (𝒢 : Set (IntegerRingDomain C s K N)) : Prop := 𝒢.Finite ∧ (∀ a ∈ 𝒢, ∃ j φ g, W.EtaleFamilyLift a j φ g) ∧ ∀ j (k : Type) [Field k] [IsAlgClosed k]
  (x : W.S j →+* k), ∃ a ∈ 𝒢, ∃ φ g, ∃ y : a.R →+* k, W.EtaleFamilyLift a j φ g ∧ y.comp φ = x
def complex_valuation_subring : Subring ℂ := ⨅ σ, ⨅ _ : DirectSumDecomposition v.V σ, RingHom.eqLocus (σ : ℂ →+* ℂ) (.id _)
def coordinate_transform_condition (j : Fin W.n) (𝓗 : Set (transform_compatible D.n ℚ)) (q : 𝓗 → W.F) : Prop := ∀ β, q β ∈ W.action_mem_iff (W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F ⊤) ∧ ∀ σ y y' u u' β' z, DirectSumDecomposition v.V σ →
  C.GaloisLevelCompatibility σ y y' u → C.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials β.1 y) (trdeg_of_independent_coordinate_polynomials β'.1 y') u' → ScaledFiltrationCompatibility u u' β.1 β'.1 → W.IntegralMatrixHypotheses y (q β) z → W.IntegralMatrixHypotheses y' (q β') (σ z)
def ProjectiveBoxChart {T : valuation_polynomial_data_1.CompatibleLevelOperators} (o : valuation_polynomial_data_1.ProjectiveRealization T D) (m : T.PadicComplexRealization) (e : Fin (C.r 3) → m.κ) : Prop := ∀ y (τ : T.R →ₐ[valuation_polynomial_data_1.Alg_100] IntegralValuations.ZeroFreePolydisc T ℂ),
  (∀ f, MvPowerSeries.constantCoeff (τ f) = T.ev y f) → ∃ τ' : W.L (o.pr y) →+* IntegralValuations.ZeroFreePolydisc T ℂ, (∀ a, MvPowerSeries.constantCoeff (τ' a) =
    W.ev _ a) ∧ ∀ i, C.θ 3 (o.pr y) i ≠ 0 → T.ev y (m.z (e i)) ≠ 0 ∧ ∀ β l a, a.1 = W.ζ (o.mat β) l / W.ζ 1 i →
      τ' a * τ (m.z (e i)) = τ (T.ρ β⁻¹ (m.z (e l)))
end LocalEvaluationField

end finite_scale_index.extended_lie_algebra
