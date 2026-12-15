import P.RowDependenceOrExistsInvertibleMinor_M89188

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1 NumberField Module Height IntermediateField

namespace w_arith.ValuedFieldExtensions_1

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def projective_coordinate_condition (X : ProjectiveImageCriterion L K) (n : ℕ) (y : Fin (X.M + 1) → L) : Prop := ∃ (b : _) (σ : Fin n → Fin (X.M + 1)), y b ≠ 0 ∧
  ∀ i, ∃ (s : MvPolynomial (Fin (X.M + 1)) L) (r : Fin n → MvPolynomial (Fin (X.M + 1)) L),
    aeval (fun a => y a / y b) s ≠ 0 ∧
      aeval (fun a => X.x a / X.x b) (s * (.X i - C (y i / y b)) - ∑ j, r j * (.X (σ j) - C (y (σ j) / y b))) = 0

def projective_image_subfield (X : ProjectiveImageCriterion L K) (F : Type) [Field F] [Algebra F L] : Subfield K :=
  Subfield.closure (Set.range (algebraMap L K ∘ algebraMap F L) ∪ Set.range X.x)

def projective_image_specialization_condition (X : ProjectiveImageCriterion L K) {F : Type} [Field F] [Algebra F L] (A : Subring K) (φ : A →+* F)
    (y : Fin (X.M + 1) → F) : Prop := (∀ a ∈ projective_image_subfield X F, a ∈ A ∨ ∃ h : a⁻¹ ∈ A, φ ⟨a⁻¹, h⟩ = 0) ∧
  ∀ (G H : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e → H.IsHomogeneous e →
    aeval (algebraMap F L ∘ y) H ≠ 0 → aeval X.x G / aeval X.x H ∈ projective_image_subfield X F → ∃ h : aeval X.x G / aeval X.x H ∈ A,
      algebraMap F L (φ ⟨_, h⟩) = aeval (algebraMap F L ∘ y) G / aeval (algebraMap F L ∘ y) H

def fraction_field_place_extending_evaluation : Prop := ∀ (n : ℕ) (F R : Type) [Field F] [CharZero F] [CommRing R] [IsNoetherianRing R] [Algebra F R]
  (ev : R →ₐ[F] F) (t : Fin n → R) (D : Fin n → Derivation F R R), (∀ a, ev a ≠ 0 → IsUnit a) →
  (∀ a, ev a = 0 ↔ a ∈ Ideal.span (Set.range t)) → (∀ a i, D a (t i) = if a = i then 1 else 0) → IsDomain R ∧
    ∀ (K : Type) [Field K] [Algebra R K] [IsFractionRing R K], ∃ (A : Subring K) (φ : A →+* F),
      (∀ a, a ∈ A ∨ ∃ h : a⁻¹ ∈ A, φ ⟨a⁻¹, h⟩ = 0) ∧ ∀ a, ∃ h : algebraMap R K a ∈ A, φ ⟨_, h⟩ = ev a

def polynomial_chart_coordinate_space : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K) (y : Fin (X.M + 1) → L) b
  (P : MvPolynomial (Fin (X.M + 1)) L), point_character_compatible X y → y b ≠ 0 → aeval (fun a => X.x a / X.x b) P = 0 →
    aeval (fun a => y a / y b) P = 0

def Isn_100 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K) (n : ℕ)
  (y : Fin (X.M + 1) → L), HasTrdeg_1 L K n → projective_image_condition X → point_character_compatible X y → projective_coordinate_condition X n y

def number_field_generation_condition_4 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K) (n : ℕ)
  (y : Fin (X.M + 1) → L), HasTrdeg_1 L K n → point_character_compatible X y → projective_coordinate_condition X n y → ∃ (A : Subring K) (φ : A →+* L),
    (∀ a, a ∈ A ∨ ∃ h : a⁻¹ ∈ A, φ ⟨a⁻¹, h⟩ = 0) ∧ ∀ (G H : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e →
      H.IsHomogeneous e → aeval y H ≠ 0 → ∃ h : aeval X.x G / aeval X.x H ∈ A, φ ⟨_, h⟩ = aeval y G / aeval y H

def finite_descent_of_polynomial_relations : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (N : ℕ) (x : Fin N → K), ∃ A : Finset L,
  ∀ (F : Type) [Field F] [Algebra F L], (∀ a ∈ A, a ∈ Set.range (algebraMap F L)) → ∀ (φ : L →ₗ[F] F)
    (G : MvPolynomial (Fin N) L) (G' : MvPolynomial (Fin N) F), (∀ d, G'.coeff d = φ (G.coeff d)) → aeval x G = 0 →
      aeval x (MvPolynomial.map (algebraMap F L) G') = 0

def intermediate_field_degree_bound_9 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K), projective_image_condition X →
  ∃ A : Finset L, ∀ (F : Type) [Field F] [Algebra F L], (∀ a ∈ A, a ∈ Set.range (algebraMap F L)) →
    ∀ y : Fin (X.M + 1) → F, point_character_compatible X (algebraMap F L ∘ y) → ∃ (B : Subring K) (φ : B →+* F), projective_image_specialization_condition X B φ y

def absolute_value_valuation_compatibility_1 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (s : Set K) (T : Finset K), ∃ A : Finset L,
  ∀ (k : Type) [Field k] [Algebra k L] [Algebra k K] [IsScalarTower k L K], (∀ a ∈ A, a ∈ Set.range (algebraMap k L)) →
    ∀ a ∈ T, (a ∈ adjoin L s → a ∈ adjoin k s) ∧ (IsAlgebraic (adjoin L s) a → IsAlgebraic (adjoin k s) a)

def projective_coordinate_specialization_formula : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K) (E : IntermediateField L K)
  (Y : ProjectiveImageCriterion L E) (G₀ : Finset E), ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [Algebra F L] (A : Subring K) (φ : A →+* F) (y : Fin (X.M + 1) → F) (Q : Fin (Y.M + 1) → L),
      point_character_compatible X (algebraMap F L ∘ y) → projective_image_specialization_condition X A φ y → projective_map_relation X Y y Q → aeval Q G ≠ 0 → Q 0 ≠ 0 ∧
        (∀ a ∈ G₀, (a : K) ∈ projective_image_subfield X F → (a : K) ∈ A) ∧
          ∀ i, (Y.x i : K) ∈ projective_image_subfield X F → ∃ h : (Y.x i : K) ∈ A, Q i = Q 0 * algebraMap F L (φ ⟨_, h⟩)

def admissible_vector_of_finite_place_coordinates : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (FinitePlace F)), ∃ T : Finset F,
  ∑ c ∈ T, logHeight₁ c ≤ finrank ℚ F * ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ∧
    ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [Algebra F L] (X : ProjectiveImageCriterion L K) (Δ : GradedEquationFamily X) y,
      finite_place_coordinate_condition_2 Δ S y → admissible_value_vector Δ T y

def polynomial_image_of_admissible_values : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K)
  (Δ : GradedEquationFamily X) (p m : ℕ) (E : IntermediateField L K) (Y : ProjectiveImageCriterion L E) (τ : Fin p → E) (f : Fin (p + 1) → E),
  projective_image_condition X → HasTrdeg_1 L E p → Δ.projective_tuple_condition_1 m (fun a => (τ a : K)) (fun i => (f i : K)) →
  ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      projective_polynomial_image_condition X Y G {y | admissible_value_vector Δ T y}

def intermediate_field_hypothesis_5 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K) (E : IntermediateField L K)
  (Y : ProjectiveImageCriterion L E) (p g : ℕ) (G : MvPolynomial (Fin (Y.M + 1)) L) (F : Type) [Field F] [Algebra F L]
  (P : Set (Fin (X.M + 1) → F)), 0 < p → HasTrdeg_1 L E p → G.IsHomogeneous g → aeval Y.x G ≠ 0 → projective_polynomial_image_condition X Y G P →
    ¬ IsDense X P

def HeightTransfer_1 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X X' : ProjectiveImageCriterion L K) (F : Type)
  [Field F] [CharZero F] [Algebra F L], (⊤ : IntermediateField ℚ F).FG →
  IsDense X {y : Fin (X.M + 1) → F | point_character_compatible X (algebraMap F L ∘ y)} → ∃ F' : IntermediateField ℚ L,
    (⊤ : IntermediateField ℚ F').FG ∧ IsDense X' {y : Fin (X'.M + 1) → F' | point_character_compatible X' (algebraMap F' L ∘ y)}

def number_field_extension_condition_141 : Prop := ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (X : ProjectiveImageCriterion ℚ K) (Δ : GradedEquationFamily X),
  Δ.level = 2 ∧ (∀ j, Δ.weight j = 1) ∧ indexed_number_field_valuation_condition Δ 1 ∧ ¬ not_delta_valuation_condition_of_place Δ ∧
    IsDense X {y : Fin (X.M + 1) → ℚ | point_character_compatible X (algebraMap ℚ ℚ ∘ y)}

end w_arith.ValuedFieldExtensions_1
