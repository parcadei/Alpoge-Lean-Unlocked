import P.NumberFieldApproximationData_M32103
import P.CompatibleTorsionAction_M99344

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsHypersurfacePresentation
open multivariate_polynomial_analytic_hypothesis (Pad_200 WeightedLieBasis)
open Lie (ProductFieldAutomorphism)

section
variable (p : ℕ) {n l m : ℕ} (H : WeightedLieBasis n l) (μ : Fin l → ℤ) (Λ : growth_subalgebra.IntegralLieBracketBasis l) {A R : Type} [CommRing A] [CommRing R]
def valuation_transform_condition (g : transform_compatible n A) : Prop := ProductFieldAutomorphism H.L g ∧ ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ Λ
def RingBifiltration (g : transform_compatible n A) : Prop := ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → g i j = 0
def bounded_bilinear_relation_complexity (A : Type) [CommRing A] : transform_compatible n A := diagonal fun i => (p : A) ^ (1 - H.wt i ⬝ᵥ μ).toNat
def differential_family_bound (G : transform_compatible n A) : Prop := ∃ g, valuation_transform_condition H Λ g ∧ G = bounded_bilinear_relation_complexity p H μ A * g
def com_120 (φ : A →+* A) (G G' c : transform_compatible n A) : Prop := G' * c = c.map φ * G
def exists_open_root_multiplicity_bound (G : transform_compatible n A) : A := (G.submatrix (fun i : {i // H.wt i ⬝ᵥ μ = 1} => i.1) fun i => i.1).det
def wit_100 (X : complex_coordinate_condition n A) : Prop := ∀ i, X i ≠ 0 → H.wt i ⬝ᵥ μ = -1 ∧ H.wt i ∈ Λ
def ex (X : complex_coordinate_condition n A) : transform_compatible n A := 1 + ad H.L A X + Ring.inverse (2 : A) • ad H.L A X ^ 2
def dist_le_of_observable_family_close (I : Ideal A) (x x' : R →+* A) : Prop := ∀ f, x' f - x f ∈ I
def comm_ring_condition (A : Type) [CommRing A] : Prop := IsRegular (p : A) ∧ IsAdicComplete (Ideal.span {(p : A)}) A
def Lift (φ : A →+* A) : Prop := ∀ f, φ f - f ^ p ∈ Ideal.span {(p : A)}
def BoundedMatrixComparison (I : Ideal A) (π : A) : Prop := IsRegular (p : A) ∧ IsRegular π ∧ IsAdicComplete I A ∧ (p : A) ∈ I ∧ π ∈ I ∧
  ∃ q : ℕ → A, (∀ j, (j + 1).factorial • q j = π ^ j) ∧ (∀ j, q (j + 1) ∈ I) ∧ ∀ k, ∀ᶠ j in Filter.atTop, q j ∈ I ^ k
structure ScaledLaurentMonomialData (n m : ℕ) (R : Type) [CommRing R] where
  t : Fin m → R
  d : Fin m → Derivation ℤ R R
  A : Fin m → complex_coordinate_condition n R
  φ : R →+* R
  G : transform_compatible n R
variable (a : ScaledLaurentMonomialData n m R)
structure ScaledLaurentMonomialData.AffineRelationSystem : Prop where
  pad : comm_ring_condition p R ∧ Lift p a.φ
  exists_unique_adic_variable_lift : ∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B → (p : B) ∈ I → ∀ (x : R →+* B) (τ : Fin m → B),
    (∀ i, τ i - x (a.t i) ∈ I) → ∃! x', dist_le_of_observable_family_close I x x' ∧ ∀ i, x' (a.t i) = τ i
  dt : ∀ i j, a.d i (a.t j) = if i = j then 1 else 0
  sub : ∀ i c, a.A i c ≠ 0 → H.wt c ∈ Λ
  is_algebraic_of_forall_valuation_subrings : ∀ i j c, a.d i (a.A j c) - a.d j (a.A i c) = (ad H.L R (a.A i) *ᵥ a.A j) c
  translated_coordinate_estimate : ∃ e : Fin m ≃ {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ}, IsUnit (Matrix.of fun i j => a.A i (e j).1).det
  flat : ∀ i, a.G.map (a.d i) + a.G * ad H.L R (a.A i) =
    ad H.L R (∑ j, a.d i (a.φ (a.t j)) • fun c => a.φ (a.A j c)) * a.G
  wn : differential_family_bound p H μ Λ a.G
def exists_glued_residue_data : List (Fin m) → transform_compatible n R
  | [] => 1
  | i :: s => (exists_glued_residue_data s).map (a.d i) + exists_glued_residue_data s * ad H.L R (a.A i)
def SelfAdjointLieProjection (I : Ideal A) (x x' : R →+* A) (Y : transform_compatible n A) : Prop := dist_le_of_observable_family_close I x x' ∧ ∃ q : (Fin m → ℕ) → A,
  (∀ J, (∏ i, (J i).factorial) • q J = ∏ i, (x' (a.t i) - x (a.t i)) ^ J i) ∧ ∀ k, ∀ᶠ N in Filter.atTop,
    growth_subalgebra.coordinate_integrality_condition_1 (I ^ k) Y (∑ J ∈ Fintype.piFinset fun _ => Finset.range N,
      q J • (exists_glued_residue_data H a ((List.finRange m).flatMap fun i => List.replicate (J i) i)).map x)
def ControlledFiberMap (φ : A →+* A) (x : R →+* A) (G : transform_compatible n A) : Prop :=
  ∃ Y, SelfAdjointLieProjection H a (Ideal.span {(p : A)}) (x.comp a.φ) (φ.comp x) Y ∧ G = Y * a.G.map x
end
def uniform_paired_coordinate_condition (Q : ∀ (_ : ℕ) {n l : ℕ}, WeightedLieBasis n l → (Fin l → ℤ) → growth_subalgebra.IntegralLieBracketBasis l → ℕ → Prop) : Prop :=
  growth_subalgebra.box_parametrization_principle fun H c Λ => ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → Q p H μ Λ c

instance (q : Nat.Primes) : Fact q.1.Prime := ⟨q.2⟩
abbrev EventuallyRingHom (p : ℕ) := ∀ q : {q : Nat.Primes // q.1 ≠ p}, ℚ_[q.1.1]
structure HomogeneousMonomialCircuit where
  s : integral_matrix_polynomial_bound.ValuativeRankOneBounds
  l : ℕ
  H : WeightedLieBasis s.N l
  μ : Fin l → ℤ
  hH : growth_subalgebra.Std H ∧ H.L = s.L ∧ ∀ a, H.wt a ⬝ᵥ μ + 1 = (s.w a : ℕ)
structure Loc (p : ℕ) extends HomogeneousMonomialCircuit where
  v : Pad_200 p
  cp : IntegralValuations_3.val_166 v
  w : integral_matrix_polynomial_bound.PadicComplexValuation p
  valuation_le_pow_of_mem_pow : ∀ x, x ∈ w.V ↔ v.ν x ≤ 1
  K : Subfield ℂ
  σ : K ≃+* K
  hK : (∀ x, (σ x : ℂ) = v.σ x) ∧ ∀ x, x ∈ K ↔ ∀ ε : ℝ, 0 < ε →
    ∃ b ∈ Subfield.closure {ζ : ℂ | ∃ j : ℕ, j.Coprime p ∧ ζ ^ j = 1}, v.ν (x - b) < ε
  ϖ : Kˣ
  hϖ : ϖ.1 = p
section
variable {p : ℕ} (e : Loc p)
def Loc.W : ValuationSubring e.K := e.w.V.comap e.K.subtype
def Loc.ι : e.W →+* e.w.V := (e.K.subtype.comp e.W.subtype).codRestrict e.w.V fun a => a.2
def Loc.valuation_ring_endomorphism : e.W →+* e.W := (e.σ.toRingHom.comp e.W.subtype).codRestrict e.W fun a =>
  (e.valuation_le_pow_of_mem_pow _).2 (((congrArg e.v.ν (e.hK.1 a)).trans (e.v.fr _).1).trans_le ((e.valuation_le_pow_of_mem_pow _).1 a.2))
def Loc.SiegelGeometryCoreHypotheses (Λ : growth_subalgebra.IntegralLieBracketBasis e.l) (μ' : Fin e.l → ℤ) (b h : transform_compatible e.s.N e.K) : Prop := h ∈ growth_subalgebra.G e.H Λ ⊤ ∧
  IntegralValuations_3.NumberFieldApproximationData e.H Λ e.W.toSubring e.ϖ μ' (h⁻¹ * b * h.map e.σ)
def Loc.twisted_mul_iterate (b : transform_compatible e.s.N e.K) : ℕ → transform_compatible e.s.N e.K → transform_compatible e.s.N e.K
  | 0, h => h
  | N + 1, h => b * (Loc.twisted_mul_iterate b N h).map e.σ
def Loc.PolynomialExpressionBound (N : ℕ) (g : transform_compatible e.s.N e.K) : Prop := ∀ i j, (p : e.K) ^ N * g i j ∈ e.W
def Loc.transform_relation (h h' : transform_compatible e.s.N e.K) : Prop := ∃ k ∈ growth_subalgebra.G e.H ⊤ e.W.toSubring, h' = h * k
end
structure LocalSubgroupData (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) extends HomogeneousMonomialCircuit where
  r : ℕ
  N₀ : ℕ
  K₁ : IntermediateField ℚ ℂ
  𝒢 : Set (integral_matrix_polynomial_bound.IntegerRingDomain C s K₁ N₀)
  𝔱 : RootCorootAxioms D.n
  exi_138 : integral_matrix_polynomial_bound.ContainsSpecialLinear_1 D D.y₀ 𝔱
  matrix_specialization_of_nonzero_coord : r.Prime ∧ 0 < N₀ ∧ 3 * r ∣ N₀ ∧ integral_matrix_polynomial_bound.IsFiniteOrbitCover C s 𝒢
  l₀ : ℕ
  H₀ : WeightedLieBasis D.n l₀
  P₀ : transform_compatible D.n ℂ
  exists_generators_and_derivations : growth_subalgebra.Std H₀ ∧ IsUnit P₀ ∧ (∀ i j, IsAlgebraic ℚ (P₀ i j)) ∧ (∀ x, P₀ * ad H₀.L ℂ x = ad D.L ℂ (P₀ *ᵥ x) * P₀) ∧
    ∀ x, growth_subalgebra.LocalProjectiveCoordinates H₀ x → P₀ *ᵥ x ∈ Submodule.span ℂ (block_mem_lie_algebra_iff '' (derivation_residue_set 𝔱 : Set (complex_coordinate_condition D.n ℝ)))
structure RationalMatrixAlgebraConditions (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (p : ℕ) [Fact p.Prime] extends Loc p, LocalSubgroupData D C where
  δ : transform_compatible D.n ℚ
  𝒜 : ∀ M, Set (integral_matrix_polynomial_bound.AnalyticLocalSection w C s M)
  Φ : ∀ {M} (a : integral_matrix_polynomial_bound.AnalyticLocalSection w C s M), (a.R →+* a.R) → transform_compatible s.N a.R
  fix : ¬ p ∣ N₀ ∧ (∀ a ∈ K₁, v.σ a = a) ∧ ∀ i j, v.σ (P₀ i j) = P₀ i j
  weighted_monomial_mem : integral_matrix_polynomial_bound.AdjointReductionConditions w C r 3 D.y₀ 𝔱 δ
  integral_matrix_bound_data : integral_matrix_polynomial_bound.QuadraticCoverEstimates w C s H 𝒜 Φ 𝒢 r 3 D.y₀ 𝔱 δ
  norm_sq_mul_pow_le_sum_of_squares : ∀ d α y, integral_matrix_polynomial_bound.WeightedPullbackData D D d α → integral_matrix_polynomial_bound.admissible_real_coordinates w C y → integral_matrix_polynomial_bound.admissible_real_coordinates w C (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α y)
  cm : ∀ y ∈ D.X, D.sd y = 0 → integral_matrix_polynomial_bound.admissible_real_coordinates w C y
  add_le_mul_add_div : ¬ r ∣ 3
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] (e : RationalMatrixAlgebraConditions D C p)
abbrev OrthogonalTripotentDecomposition := Matrix (Fin e.s.N) (Fin D.n) ℂ
def RationalMatrixAlgebraConditions.exi_103 {M : ℕ} (a : integral_matrix_polynomial_bound.AnalyticLocalSection e.w C e.s M) (φ : a.R →+* a.R) : ScaledLaurentMonomialData e.s.N e.s.m a.R := ⟨a.t, a.d, a.A, φ, e.Φ a φ⟩
def skew_adjoint_of_hermitian_contraction {n : ℕ} (p : ℕ) (α : transform_compatible n ℚ) : transform_compatible n (EventuallyRingHom p) := α.map fun x _ => (x : ℚ_[_])
def matrix_congruent_at_level {n : ℕ} (M : ℕ) (a b : transform_compatible n (EventuallyRingHom p)) : Prop := ∀ i j q, ‖(a - b) i j q‖ ≤ ‖(M : ℚ_[q.1.1])‖
def TwoPointTestFunction {n : ℕ} (u : ℕ → transform_compatible n ℤ) (a : transform_compatible n (EventuallyRingHom p)) : Prop := ∀ M, 0 < M → M.Coprime p → matrix_congruent_at_level M (skew_adjoint_of_hermitian_contraction p (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le (u M))) a
variable (D p) in
def fib_100 : Set (transform_compatible D.n (EventuallyRingHom p)) := {a | ∃ d α k, integral_matrix_polynomial_bound.WeightedPullbackData D D d α ∧ a = skew_adjoint_of_hermitian_contraction p α * k ∧
  ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.norm_kronecker_eq_mul 3, matrix_congruent_at_level M (skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ)) k}
variable (D p) in
def exists_subgroup_matrix_decomposition (M : ℕ) : Set (transform_compatible D.n (EventuallyRingHom p)) := {k | k ∈ fib_100 D p ∧ matrix_congruent_at_level M k 1 ∧ matrix_congruent_at_level 1 k⁻¹ 0}
def RationalMatrixAlgebraConditions.eventual_transform_set : Set (transform_compatible D.n (EventuallyRingHom p)) := {a | ∃ d α, ∃ k ∈ exists_subgroup_matrix_decomposition D p 3, integral_matrix_polynomial_bound.WeightedPullbackData D D d α ∧ a = skew_adjoint_of_hermitian_contraction p α * k ∧
  ∀ c ∈ e.𝒜 3, ∀ x y E, c.power_series_evaluation_condition x y E → ∃ g ∈ growth_subalgebra.G e.H ⊤ (⊤ : Subring ℂ), E * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α = g * E}
structure WittCoordinateLift where
  y : complex_coordinate_condition D.n ℝ
  a : transform_compatible D.n (EventuallyRingHom p)
  E : OrthogonalTripotentDecomposition e
variable {e}
def WittCoordinateLift.AffineRelationSystem (P : WittCoordinateLift e) : Prop := integral_matrix_polynomial_bound.admissible_real_coordinates e.w C P.y ∧ P.a ∈ fib_100 D p
def WittCoordinateLift.exists_congruent_factor (P : WittCoordinateLift e) (η : transform_compatible D.n (EventuallyRingHom p)) : WittCoordinateLift e := ⟨P.y, P.a * η, P.E⟩
def WittCoordinateLift.exists_fraction_of_adjoin_eq (g : transform_compatible e.s.N e.K) (P : WittCoordinateLift e) : WittCoordinateLift e := ⟨P.y, P.a, g.map e.K.subtype * P.E⟩
def orbit_approximation (d : ℕ) (P Q : WittCoordinateLift e) : Prop := ∃ α, integral_matrix_polynomial_bound.WeightedPullbackData D D d α ∧ Q.y = integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α P.y ∧ Q.a = skew_adjoint_of_hermitian_contraction p α * P.a ∧ Q.E * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α = P.E
def Eq (P Q : WittCoordinateLift e) : Prop := ∃ d, d.Coprime p ∧ orbit_approximation d P Q
def EtaleSolution (P : WittCoordinateLift e) (c : integral_matrix_polynomial_bound.AnalyticLocalSection e.w C e.s 3) (x : c.R →+* e.w.V) (h : transform_compatible e.s.N ℂ) : Prop := c ∈ e.𝒜 3 ∧ P.AffineRelationSystem ∧
  ∃ Q, Eq P Q ∧ Q.a ∈ exists_subgroup_matrix_decomposition D p 3 ∧ ∃ E₀, c.power_series_evaluation_condition x Q.y E₀ ∧ Q.E = h * E₀
def CompatibleValuationFamily (P Q : WittCoordinateLift e) : Prop := ∃ P' Q', Eq P P' ∧ Eq Q Q' ∧ P'.a ∈ exists_subgroup_matrix_decomposition D p 3 ∧ ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.norm_kronecker_eq_mul 3,
  integral_matrix_polynomial_bound.GermExpressionBound e.w C (3 * M) 0 (arithmeticAction_1 γ P'.y) Q'.y ∧ matrix_congruent_at_level (3 * M) (skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ) * P'.a) Q'.a
def rational_matrix_point_condition (P Q : WittCoordinateLift e) : Prop := CompatibleValuationFamily P Q ∧ ∃ c x x' h φ, ∃ (π : e.w.V) (Y : transform_compatible e.s.N e.w.V), EtaleSolution P c x (h * Y.map e.w.V.subtype) ∧
  EtaleSolution Q c x' h ∧ e.v.ν π.1 ^ (p - 1) < (p : ℝ)⁻¹ ∧ SelfAdjointLieProjection e.H (e.exi_103 c φ) (Ideal.span {π}) x x' Y
def CompatibleLevelCorrespondences (P : WittCoordinateLift e) (h b : transform_compatible e.s.N e.K) : Prop := h ∈ growth_subalgebra.G e.H ⊤ ⊤ ∧ ∃ (c : integral_matrix_polynomial_bound.AnalyticLocalSection e.w C e.s 3) (x : c.R →+* e.W),
  EtaleSolution P c (e.ι.comp x) (h.map e.K.subtype) ∧ ∃ φ G, integral_matrix_polynomial_bound.Lift c φ ∧ ControlledFiberMap p e.H (e.exi_103 c φ) e.valuation_ring_endomorphism x G ∧
    b * h.map e.σ * G.map e.W.subtype = (p : e.K) • h
structure PowerSeriesFrobeniusLift (Λ : growth_subalgebra.IntegralLieBracketBasis e.l) (P : WittCoordinateLift e) where
  m : ℕ
  a : ScaledLaurentMonomialData e.s.N m (MvPowerSeries (Fin m) e.W)
  ok : a.AffineRelationSystem p e.H e.μ Λ ∧ (∀ i, a.t i = .X i ∧ a.φ (.X i) = .X i ^ p) ∧ ∀ x, a.φ (.C x) = .C (e.valuation_ring_endomorphism x)
  c : integral_matrix_polynomial_bound.AnalyticLocalSection e.w C e.s 3
  F : c.R →+* MvPowerSeries (Fin m) e.W
  k : transform_compatible e.s.N (MvPowerSeries (Fin m) e.W)
  iso : ProductFieldAutomorphism e.H.L k ∧ RingBifiltration e.H e.μ k ∧ ∃ φ G, integral_matrix_polynomial_bound.Lift c φ ∧ ControlledFiberMap p e.H (e.exi_103 c φ) a.φ F G ∧ com_120 a.φ G a.G k
  h : transform_compatible e.s.N e.K
  frobenius_constant_coeff_compatibility : h ∈ growth_subalgebra.G e.H Λ ⊤ ∧ ∃ P₀, rational_matrix_point_condition P P₀ ∧ EtaleSolution P₀ c (e.ι.comp (MvPowerSeries.constantCoeff.comp F))
    (h.map e.K.subtype * k.map fun f => ((MvPowerSeries.constantCoeff f : e.W) : e.K).1)
def PowerSeriesFrobeniusLift.power_series_evaluation_condition {Λ : growth_subalgebra.IntegralLieBracketBasis e.l} {P : WittCoordinateLift e} (Δ : PowerSeriesFrobeniusLift Λ P) (ρ : ℝ) (U : WittCoordinateLift e) (ev : MvPowerSeries (Fin Δ.m) e.W →+* e.w.V)
    (g : transform_compatible e.s.N ℂ) : Prop := CompatibleValuationFamily P U ∧ (∀ x, ev (.C x) = e.ι x) ∧ (∀ i, e.v.ν (ev (.X i)).1 ≤ ρ) ∧ ρ < 1 ∧
  g ∈ growth_subalgebra.G e.H Λ ⊤ ∧ EtaleSolution U Δ.c (ev.comp Δ.F) (g * Δ.k.map fun f => (ev f).1)
def RationalAndLocalMatrixData (τ : ℂ ≃+* ℂ) (P Q : WittCoordinateLift e) : Prop := ∃ c x x' h, EtaleSolution P c x h ∧ EtaleSolution Q c x' (h.map τ) ∧ (∀ f, (x' f : ℂ) = τ (x f)) ∧
  ∃ y' u u' E, C.GaloisLevelCompatibility τ P.y y' u ∧ TwoPointTestFunction u u' ∧ Eq ⟨y', u' * P.a, E⟩ Q
variable (e)
structure LevelCorrespondenceLifting (c : ℕ) (Y : ℕ → WittCoordinateLift e → transform_compatible e.s.N e.K → WittCoordinateLift e → Prop) : Prop where
  ex : ∀ N P h b h', CompatibleLevelCorrespondences P h b → e.SiegelGeometryCoreHypotheses ⊤ e.μ b h' → e.PolynomialExpressionBound N (h⁻¹ * h') → ∃ Q, Y N P h' Q
  mk' : ∀ N P h b h' Q, CompatibleLevelCorrespondences P h b → Y N P h' Q → ∃ h'', CompatibleLevelCorrespondences Q h'' b ∧ e.transform_relation (e.twisted_mul_iterate b N h') h''
  uniq : ∀ N P P' h' h'' Q Q', Y N P h' Q → Y N P' h'' Q' → rational_matrix_point_condition P P' → e.transform_relation h' h'' → rational_matrix_point_condition Q Q'
  hk : ∀ N P h' Q, ∀ η ∈ e.eventual_transform_set, Y N P h' Q → Y N (P.exists_congruent_factor η) h' (Q.exists_congruent_factor η)
  fr : ∀ N P h' Q, ∀ g ∈ growth_subalgebra.G e.H ⊤ ⊤, Y N P h' Q → Y N (P.exists_fraction_of_adjoin_eq g) (g * h') (Q.exists_fraction_of_adjoin_eq g)
  exists_alg_equiv_of_fixed_values : ∀ N P h' Q P' Q', Y N P h' Q → RationalAndLocalMatrixData e.v.σ P P' → RationalAndLocalMatrixData e.v.σ Q Q' → Y N P' (h'.map e.σ) Q'
  valuation_eq_one_and_power_bound : ∀ N P h b h' Q Λ (Δ : PowerSeriesFrobeniusLift Λ P) (Δ' : PowerSeriesFrobeniusLift Λ Q), CompatibleLevelCorrespondences P h b → Y N P h' Q → e.SiegelGeometryCoreHypotheses Λ e.μ b Δ.h → e.SiegelGeometryCoreHypotheses Λ e.μ b h' →
    ∃ U U' ev eval_sum_eq_zero_map g, Δ.power_series_evaluation_condition (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U ev 1 ∧ Δ'.power_series_evaluation_condition (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U' eval_sum_eq_zero_map g ∧
      orbit_approximation (p ^ (2 * N)) U U' ∧ ∀ i j, e.v.ν (g i j) ≤ p ^ (2 * N) ∧ e.v.ν (g⁻¹ i j) ≤ p ^ (2 * N)
def uniform_matrix_algebra_condition (Q : ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime], RationalMatrixAlgebraConditions D C p → ℕ → Prop) : Prop :=
  ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (g : LocalSubgroupData D C), Top.is_admissible_form D → ∃ c, 0 < c ∧
    ∀ (p : ℕ) [Fact p.Prime] (e : RationalMatrixAlgebraConditions D C p), e.toLocalSubgroupData = g → c < p → Q e c
def valued_extension_condition_3 : Prop := uniform_matrix_algebra_condition fun e c => ∃ Y, LevelCorrespondenceLifting e c Y

end finite_scale_index.RankedValueSpace
