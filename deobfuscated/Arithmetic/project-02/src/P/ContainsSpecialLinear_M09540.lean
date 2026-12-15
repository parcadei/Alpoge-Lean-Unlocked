import P.Frames_M49248
import P.ValuativeInterpolationHypotheses_M19262
import P.DegreeBoundLeOfLeGenus_M48933

noncomputable section

namespace w_arith.ValuativeSubspaces

open IntermediateFieldIndependence_2 indexed_field_extension_principle IntermediateField
open scoped NNReal

def AdmissiblePolynomialFamily : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] (X : Frame Ω F),
  10 ^ 20 ≤ prime_matrix_condition_of_siegel_geometry Ω F → admissible_valuation_frame X → ∀ (r : ℕ) (e : Fin r → F), LinearIndependent Ω e →
  Submodule.span Ω (Set.range e) = X.R 2 0 → ∃ (P N : Finset Ω) (c : Ω) (w : ℕ) (ε : ℝ), c ≠ 0 ∧ 0 < ε ∧
    (∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t → ∀ (b : AbsoluteValueExtensionPoint L t) (p : ℝ), frame_valuation_bound_1 L X b.1 p →
      exists_image_pair_of_cartier b.1 P N c ≤ w * (eta_100 (compact_chart_density_gluing Ω (frame_valuation X 2 b.1) e) - p)) ∧
    frame_base_change_condition X fun L _ F' _ _ _ _ _ _ t X' i _ => ∀ C : witt_homogeneous_certificate L F' t, C.X = X' → ε * C.mem_level_three_of_related ≤ ht L t i P - ht L t i N

def ContainsSpecialLinear_1 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] (X : Frame Ω F), 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F →
  ∃ (χ : Finset Ω) (c : ℝ), 0 < c ∧ (∀ d : Derivation ℤ Ω Ω, (∀ a ∈ χ, d a = 0) → Flat F d) ∧
    frame_base_change_condition X fun L _ F' _ _ _ _ _ _ t X' i _ => ∀ C : witt_homogeneous_certificate L F' t, C.X = X' → ht L t i χ ≤ c * C.mem_level_three_of_related

def polynomial_relation_condition_1 : Prop := ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] [IsCurveFunctionField Ω F],
  2 ≤ prime_matrix_condition_of_siegel_geometry Ω F → ∃ (F₀ : Type) (_ : Field F₀) (_ : Algebra (algebraicClosure (tower_intermediate_field k Ω F) Ω) F₀)
    (_ : IsCurveFunctionField (algebraicClosure (tower_intermediate_field k Ω F) Ω) F₀) (j : F₀ →+* F),
      GeneratingFieldBaseChange (algebraMap (algebraicClosure (tower_intermediate_field k Ω F) Ω) Ω) j

structure SmoothHomogeneousPresentation (k Ω F : Type) {K : Type} [Field k] [Field K] [Field Ω] [Field F] [Algebra k K] [Algebra K Ω]
    [Algebra Ω F] {r : ℕ} (x : Fin (r + 1) → K) (δ : Fin (r + 1) → Derivation k K K) : Prop where
  card : r + 4 = 3 * prime_matrix_condition_of_siegel_geometry Ω F
  basis : IsTranscendenceBasis k x
  dual : ∀ i j, δ i (x j) = if i = j then 1 else 0
  fg : (⊤ : IntermediateField k K).FG
  alg : Algebra.IsAlgebraic K Ω
  lifts : ∀ σ : Ω ≃ₐ[K] Ω, ResidueBasisLifts F σ
  eq_of_coefficient_map_eq : ∀ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap K Ω (algebraMap k K c)) = 0) → Flat F d → d = 0

def field_tower_predicate_1 (p : ∀ (k Ω F K : Type) [Field k] [Field K] [Field Ω] [Field F] [Algebra k K] [Algebra K Ω]
    [Algebra Ω F] [IsCurveFunctionField Ω F] (r : ℕ) (_ : Fin (r + 1) → K), (Fin (r + 1) → Derivation k K K) → Prop) : Prop :=
  ∀ (k Ω F K : Type) [Field k] [Field K] [Field Ω] [Field F] [Algebra k K] [Algebra K Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
    (r : ℕ) (x : Fin (r + 1) → K) (δ : Fin (r + 1) → Derivation k K K), SmoothHomogeneousPresentation k Ω F x δ → 10 ^ 20 ≤ prime_matrix_condition_of_siegel_geometry Ω F →
      p k Ω F K r x δ

section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] {r : ℕ}

structure FreeResidueCoordinates (O : ValuationSubring K) (z : Fin r → K) : Prop where
  const : ∀ a, algebraMap k K a ∈ O
  proper : O ≠ ⊤
  mem : ∀ i, z i ∈ O
  free : ∀ P : MvPolynomial (Fin r) k, P ≠ 0 → O.valuation (MvPolynomial.aeval z P) = 1

variable {k} in
def automorphy_factor_norm_bounds (δ : Fin (r + 1) → Derivation k K K) (t : K) (z : Fin r → K) : K :=
  (Matrix.of fun i j => δ j (Matrix.vecCons t z i)).det

end

def valuation_extension_condition_75 : Prop := field_tower_predicate_1 fun k Ω F K _ _ _ _ _ _ _ _ r _ δ =>
  ∃ (X : Frame Ω F) (e : Fin (r + 1) → F) (J : Ω), admissible_valuation_frame X ∧ LinearIndependent Ω e ∧
    Submodule.span Ω (Set.range e) = X.R 2 0 ∧ J ≠ 0 ∧ ∀ (O : ValuationSubring K) (z : Fin r → K), FreeResidueCoordinates k O z →
      ∃ (t : K) (L : Subfield Ω) (b : AbsoluteValueExtensionPoint L (algebraMap K Ω t)), t ∈ O ∧ TrivialPolynomialReduction L (algebraMap K Ω t) ∧
        (∀ c, algebraMap K Ω (algebraMap k K c) ∈ L) ∧ automorphy_factor_norm_bounds δ t z ≠ 0 ∧ (∀ a, b.1 (algebraMap K Ω a) ≤ 1 → a ∈ O) ∧
        ∀ σ : Ω ≃ₐ[K] Ω, ∃ b' : AbsoluteValueExtensionPoint L (algebraMap K Ω t), b.TranslatedFrame σ b' ∧ frame_valuation_bound_1 L X b'.1
          (eta_100 (compact_chart_density_gluing Ω (frame_valuation X 2 b'.1) e) - eta_100 (b'.1 (J / algebraMap K Ω (automorphy_factor_norm_bounds δ t z))))

def IntegralZeroSetBounds : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] (X : Frame Ω F),
  3 ≤ prime_matrix_condition_of_siegel_geometry Ω F → admissible_valuation_frame X → ∀ (L Ω' : Type) [Field L] [Field Ω'] [Algebra L Ω'] (t : Ω'), TrivialPolynomialReduction L t →
    ∀ i : Ω →+* Ω', ∃ (F' : Type) (_ : Field F') (_ : Algebra Ω' F') (_ : IsCurveFunctionField Ω' F') (C : witt_homogeneous_certificate L F' t)
      (j : F →+* F'), GeneratingFieldBaseChange i j ∧ C.X.x = j X.x

def Regular_1 : Prop := field_tower_predicate_1 fun k _ _ K _ _ _ _ _ _ _ _ r x δ => ∃ (f : K) (n : ℕ), f ≠ 0 ∧
  ∀ (O : ValuationSubring K) (z : Fin r → K), FreeResidueCoordinates k O z →
    ∃ t ∈ O, automorphy_factor_norm_bounds δ t z ≠ 0 ∧ f / automorphy_factor_norm_bounds δ t z ^ n ∈ O ∧ ∀ i, x i * (f / automorphy_factor_norm_bounds δ t z ^ n) ∈ O

def smooth_homogeneous_presentation_in_tower : Prop := ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (r : ℕ),
  r + 4 = 3 * prime_matrix_condition_of_siegel_geometry Ω F → Algebra.trdeg k (tower_intermediate_field k Ω F) = (r + 1 : ℕ) →
    ∃ (Ω₀ F₀ : Type) (_ : Field Ω₀) (_ : Field F₀) (_ : Algebra (tower_intermediate_field k Ω F) Ω₀) (_ : Algebra Ω₀ F₀)
      (_ : IsCurveFunctionField Ω₀ F₀) (x : Fin (r + 1) → tower_intermediate_field k Ω F) (δ : Fin (r + 1) → Derivation k _ _),
        SmoothHomogeneousPresentation k Ω₀ F₀ x δ

end w_arith.ValuativeSubspaces
