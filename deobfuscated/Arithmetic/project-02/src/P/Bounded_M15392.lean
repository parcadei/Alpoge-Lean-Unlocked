import P.ExistsBranchedFibersAndPullback_M27511
import P.ExistsRealInvertibleIntertwiner_M42231
import P.ExistsColumnChoiceForDetProduct_M90629

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1 w_arith.ValuedFieldExtensions_1

namespace w_arith.uniform_bombieri_lang

variable {L K : Type} [Field L] [Field K] [Algebra L K] {t p n : ℕ}

def derivation_array_expression (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) (r : K) : K :=
  ∑ a, c a * row_100 D (Fin.cons r (y a))

def exists_common_source_indices (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) : K :=
  ∑ a, row_100 D (Fin.cons (c a) (y a))

def valuation_subring_derivation_condition (ω : ⋀[K]^p Ω[K⁄L]) : Prop := ∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → is_regular_differential O ω

def has_value_at (X : ProjectiveImageCriterion L K) (r : K) (y : Fin (X.M + 1) → L) (v : L) : Prop :=
  ∃ (G H : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e ∧ H.IsHomogeneous e ∧ aeval y H ≠ 0 ∧
    r = aeval X.x G / aeval X.x H ∧ v = aeval y G / aeval y H

def differential_coordinates_and_integrality : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (n : ℕ) (T : Finset K),
  Nonempty (ProjectiveImageCriterion L K) → HasTrdeg_1 L K n → ∃ X : ProjectiveImageCriterion L K, projective_image_condition X ∧ ∀ b (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)),
    q.asIdeal.IsMaximal → ∃ z : Fin n → K, (∀ i, z i ∈ X.localRing_1 b q) ∧
      (∀ w ∈ X.localRing_1 b q, ∃ c : Fin n → K, (∀ i, c i ∈ X.localRing_1 b q) ∧
        KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i)) ∧
      ∀ O : ValuationSubring K, X.localRing_1 b q ⊆ O → (∀ i, O.valuation (z i) = 1) → ∀ a ∈ T, a ∈ O

def arithmetic_system_condition : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ProjectiveImageCriterion ℂ K) (n : ℕ), HasTrdeg_1 ℂ K n → projective_image_condition X →
  ∃ (s r : ℕ) (G : Fin s → MvPolynomial (Fin (X.M + 1)) ℂ), n + 1 + r = X.M + 1 ∧ (∀ j, ∃ e, (G j).IsHomogeneous e) ∧
    (∀ y, point_character_compatible X y ↔ y ≠ 0 ∧ ∀ j, eval y (G j) = 0) ∧ ∀ y, point_character_compatible X y → ∃ μ : Fin r → Fin s,
      LinearIndependent ℂ (fun a i => eval y (pderiv i (G (μ a)))) ∧
        ∃ h, eval y h ≠ 0 ∧ ∀ j, h * G j ∈ Ideal.span (Set.range fun a => G (μ a))

def explicit_finite_place_condition : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p : ℕ),
  (∀ ω : ⋀[K]^p Ω[K⁄L], ∃ (t : ℕ) (c : Fin t → K) (y : _), ω = gram_form_eq_quadratic_of_sum L c y) ∧ ∀ (t t' : ℕ) (c : Fin t → K)
    (y : Fin t → Fin p → K) (c' : Fin t' → K) (y' : Fin t' → Fin p → K),
    (gram_form_eq_quadratic_of_sum L c y = gram_form_eq_quadratic_of_sum L c' y' → ∀ D : Fin p → Derivation L K K, ∑ a, c a * row_100 D (y a) = ∑ a, c' a * row_100 D (y' a)) ∧
    ∀ (n : ℕ) (D : Fin n → Derivation L K K) (z : Fin n → K), derivation_coordinate_condition D z → (∀ J : Fin p → Fin n, Function.Injective J →
      ∑ a, c a * row_100 (D ∘ J) (y a) = ∑ a, c' a * row_100 (D ∘ J) (y' a)) → gram_form_eq_quadratic_of_sum L c y = gram_form_eq_quadratic_of_sum L c' y'

def Dual : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (n : ℕ) (z : Fin n → K),
  (IsTranscendenceBasis L z → ∃ D : Fin n → Derivation L K K, derivation_coordinate_condition D z) ∧ ∀ (X : ProjectiveImageCriterion L K) b
    (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)), HasTrdeg_1 L K n → (∀ w ∈ X.localRing_1 b q, ∃ c : Fin n → K,
      (∀ i, c i ∈ X.localRing_1 b q) ∧ KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i)) →
      ∃ D : Fin n → Derivation L K K, derivation_coordinate_condition D z ∧ ∀ p ≤ q, ∀ i, ∀ w ∈ X.localRing_1 b p, D i w ∈ X.localRing_1 b p

def derivation_determinant_change_of_basis : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p t : ℕ)
  (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) (r : K),
  (∀ (t' : ℕ) (c' : Fin t' → K) (y' : _), gram_form_eq_quadratic_of_sum L c y = gram_form_eq_quadratic_of_sum L c' y' → derivation_array_expression D c y r = derivation_array_expression D c' y' r) ∧
  ∀ (D' : Fin (p + 1) → Derivation L K K) (z : Fin (p + 1) → K), derivation_coordinate_condition D' z →
    derivation_array_expression D' c y r = ∑ l, D' l r * derivation_array_expression D' c y (z l) ∧ derivation_array_expression D c y r = row_100 D z * derivation_array_expression D' c y r ∧
      exists_common_source_indices D c y = row_100 D z * exists_common_source_indices D' c y

def sum_derivation_expression_identity : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p t : ℕ) (D : Fin (p + 1) → Derivation L K K)
  (z : Fin (p + 1) → K) (c : Fin t → K) (y : Fin t → Fin p → K), derivation_coordinate_condition D z →
    ∑ l, D l (derivation_array_expression D c y (z l)) = exists_common_source_indices D c y

def matrix_family_continuity_condition : Prop := ∀ (L K L' K' : Type) [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
  (φ : K →+* K') (p t t' : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K) (c' : Fin t' → K) (y' : Fin t' → Fin p → K),
  (∀ a : L, φ (algebraMap L K a) ∈ Set.range (algebraMap L' K')) → gram_form_eq_quadratic_of_sum L c y = gram_form_eq_quadratic_of_sum L c' y' →
    gram_form_eq_quadratic_of_sum L' (φ ∘ c) (fun a => φ ∘ y a) = gram_form_eq_quadratic_of_sum L' (φ ∘ c') fun a => φ ∘ y' a

def bombieri_lang_height_hypothesis : Prop := ∀ (L K L' K' : Type) [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
  (φ : K →+* K') (n : ℕ) (D : Fin n → Derivation L K K) (z : Fin n → K) (D' : Derivation L' K' K') (w : K),
  (∀ a : L, φ (algebraMap L K a) ∈ Set.range (algebraMap L' K')) → derivation_coordinate_condition D z → D' (φ w) = ∑ i, φ (D i w) * D' (φ (z i))

def intermediate_field_embeds_complex : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (E : IntermediateField L K),
  Nonempty (ProjectiveImageCriterion L K) → Nonempty (E →+* ℂ)

def valuation_mem_of_independent_linear_combination : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (n : ℕ) (τ : Fin n → K),
  Nonempty (ProjectiveImageCriterion L K) → IsTranscendenceBasis L τ → ∃ (K' : Type) (_ : Field K') (_ : Algebra ℂ K') (φ : K →+* K'),
    (∀ a : L, φ (algebraMap L K a) = algebraMap ℂ K' (algebraMap L ℂ a)) ∧ Nonempty (ProjectiveImageCriterion ℂ K') ∧
      IsTranscendenceBasis ℂ (φ ∘ τ)

def valuation_parameter_condition : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p t : ℕ) (O : ValuationSubring K)
  (D : Fin (p + 1) → Derivation L K K) (z : Fin (p + 1) → K) (c : Fin t → K) (y : Fin t → Fin p → K) (i : Fin (p + 1)),
  derivation_coordinate_condition D z → (∀ a, ∀ w ∈ O, D a w ∈ O) → uniformizer_condition O (z i) → is_regular_differential O (gram_form_eq_quadratic_of_sum L c y) →
    derivation_array_expression D c y (z i) ∈ O ∧ ∀ l, z i * derivation_array_expression D c y (z l) ∈ O

def MatrixSplittingConditions : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p : ℕ) (O O' : ValuationSubring K) (π : K)
  (ω : ⋀[K]^(p + 1) Ω[K⁄L]), uniformizer_condition O π → is_regular_differential O' ω → ∃ (t t' : ℕ) (g : Fin t → K) (u : Fin t → Fin p → K)
    (g' : Fin t' → K) (u' : Fin t' → Fin (p + 1) → K), (∀ a, g a ∈ O' ∧ ∀ i, O.valuation (u a i) = 1) ∧
      (∀ a, g' a ∈ O' ∧ ∀ i, O.valuation (u' a i) = 1) ∧ ω = gram_form_eq_quadratic_of_sum L (fun a => g a / (π * ∏ i, u a i))
        (fun a => Fin.cons π (u a)) + gram_form_eq_quadratic_of_sum L (fun a => g' a / ∏ i, u' a i) u'

def valuation_direction_condition : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K) (n : ℕ)
  (O : ValuationSubring K) (D : Fin (n + 1) → Derivation L K K) (z : Fin (n + 1) → O) (i : Fin (n + 1))
  (hD : ∀ a, ∀ w ∈ O, D a w ∈ O), HasTrdeg_1 L K (n + 1) → projective_image_valuation_subring_condition X O → derivation_coordinate_condition D (fun l => (z l : K)) →
  valuation_subring_set_parameter_condition O (z i) → ∃ (κ : Type) (_ : Field κ) (_ : Algebra L κ) (φ : O →+* κ) (D' : Fin n → Derivation L κ κ),
    Function.Surjective φ ∧ (∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) ∧
    (∀ (a : L) h, φ ⟨algebraMap L K a, h⟩ = algebraMap L κ a) ∧ Nonempty (ProjectiveImageCriterion L κ) ∧ HasTrdeg_1 L κ n ∧
    derivation_coordinate_condition D' (fun a => φ (z (i.succAbove a))) ∧ ∀ a (w : O), D' a (φ w) = φ ⟨D (i.succAbove a) w, hD _ _ w.2⟩

def derivation_source_expression_vanishes (p : ℕ) : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K)
  (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K), Nonempty (ProjectiveImageCriterion ℂ K) → HasTrdeg_1 ℂ K (p + 1) →
    valuation_subring_derivation_condition (gram_form_eq_quadratic_of_sum ℂ c y) → derivation_coordinate_condition D z → exists_common_source_indices D c y = 0

def GradedCoefficientSystem : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ProjectiveImageCriterion ℂ K) (p t : ℕ) (O : ValuationSubring K)
  (D : Fin (p + 2) → Derivation ℂ K K) (z : Fin (p + 2) → K) (c : Fin t → K) (y : Fin t → Fin (p + 1) → K)
  (i : Fin (p + 2)), derivation_source_expression_vanishes p → HasTrdeg_1 ℂ K (p + 2) → projective_image_valuation_subring_condition X O → derivation_coordinate_condition D z → (∀ l, z l ∈ O) →
    (∀ a, ∀ w ∈ O, D a w ∈ O) → valuation_subring_set_parameter_condition O (z i) → valuation_subring_derivation_condition (gram_form_eq_quadratic_of_sum ℂ c y) → exists_common_source_indices D c y ∈ O

def local_value_condition (X : ProjectiveImageCriterion L K) (c : Fin t → K) (y : Fin t → Fin p → K) : Prop :=
  ∀ b (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)), q.asIdeal.IsMaximal → ∃ (z : Fin (p + 1) → K) (D : _), derivation_coordinate_condition (L := L) D z ∧
    (∀ l, z l ∈ X.localRing_1 b q ∧ ∀ w ∈ X.localRing_1 b q, D l w ∈ X.localRing_1 b q) ∧ exists_common_source_indices D c y ∈ X.localRing_1 b q ∧
      ∀ l, derivation_array_expression D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i ∈ X.localRing_1 b q

def Bounded_1 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (p t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K),
  (∀ p', p = p' + 1 → derivation_source_expression_vanishes p') → Nonempty (ProjectiveImageCriterion ℂ K) → HasTrdeg_1 ℂ K (p + 1) → valuation_subring_derivation_condition (gram_form_eq_quadratic_of_sum ℂ c y) →
    ∃ X : ProjectiveImageCriterion ℂ K, projective_image_condition X ∧ local_value_condition X c y

def ded_100 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K) (y : Fin (X.M + 1) → L) b,
  point_character_compatible X y → y b ≠ 0 → ∃ (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)) (ev : exists_column_choice_for_det_product q →ₐ[L] L), q.asIdeal.IsMaximal ∧
    ∀ r v, has_value_at X r y v ↔ ∃ h : r ∈ exists_column_choice_for_det_product q, ev ⟨r, h⟩ = v

def RationalUltrascale : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K) (y : Fin (X.M + 1) → L) (c : L),
  c ≠ 0 → (point_character_compatible X y → point_character_compatible X (c • y)) ∧ ∀ r v, has_value_at X r y v → has_value_at X r (c • y) v

def valuation_subring_hypothesis : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ProjectiveImageCriterion ℂ K),
  (∀ (G : MvPolynomial (Fin (X.M + 1)) ℂ) (e : ℕ), G.IsHomogeneous e → (∀ y, point_character_compatible X y → aeval y G = 0) →
    aeval X.x G = 0) ∧ ∀ T : Finset K, ∃ y, point_character_compatible X y ∧ ∀ r ∈ T, ∃ v, has_value_at X r y v

structure AnalyticGroupCoordinatesAtOne [Algebra ℂ K] (X : ProjectiveImageCriterion ℂ K) (b : Fin (X.M + 1)) (D : Fin n → Derivation ℂ K K) (z : Fin n → K)
    (U : Set (Fin n → ℂ)) (W : Set (Fin (X.M + 1) → ℂ)) (ψ : (Fin n → ℂ) → Fin (X.M + 1) → ℂ) : Prop where
  dual : derivation_coordinate_condition D z
  isOpen : IsOpen U ∧ IsOpen W
  smooth : ContDiffOn ℂ 1 ψ U
  point : ∀ w ∈ U, point_character_compatible X (ψ w) ∧ ψ w b = 1 ∧ ψ w ∈ W
  exists_theta_mem_mul_with_smul_identity : ∀ y ∈ W, point_character_compatible X y → y b = 1 → ∃ w ∈ U, ψ w = y
  compact : ∀ C ⊆ W, IsCompact C → IsCompact {w ∈ U | ψ w ∈ C}
  value : ∀ w ∈ U, ∀ i, has_value_at X (z i) (ψ w) (w i)
  deriv : ∀ w ∈ U, ∀ i l, has_value_at X (D i (X.x l / X.x b)) (ψ w) (fderiv ℂ ψ w (Pi.single i 1) l)

def weighted_valuation_extension_condition_1 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ProjectiveImageCriterion ℂ K) (n : ℕ) b (y : Fin (X.M + 1) → ℂ)
  (D : Fin n → Derivation ℂ K K) (z : Fin n → K) (T : Finset K), HasTrdeg_1 ℂ K n → projective_image_condition X → point_character_compatible X y →
  y b = 1 → derivation_coordinate_condition D z → (∀ i, ∃ v, has_value_at X (z i) y v) → (∀ i l, ∃ v, has_value_at X (D i (X.x l / X.x b)) y v) →
  (∀ r ∈ T, ∃ v, has_value_at X r y v) →
    ∃ U W ψ, AnalyticGroupCoordinatesAtOne X b D z U W ψ ∧ y ∈ W ∧ ∀ r ∈ T, ∀ w ∈ U, ∃ v, has_value_at X r (ψ w) v

def smooth_coordinate_value_derivative_formula : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ProjectiveImageCriterion ℂ K) (n : ℕ) b (D : Fin n → Derivation ℂ K K)
  (z : Fin n → K) U W ψ (S : Set (Fin n → ℂ)) (r : K) (g : (Fin n → ℂ) → ℂ), AnalyticGroupCoordinatesAtOne X b D z U W ψ → IsOpen S → S ⊆ U →
  (∀ w ∈ S, has_value_at X r (ψ w) (g w)) →
    ContDiffOn ℂ 1 g S ∧ ∀ w ∈ S, ∀ i, has_value_at X (D i r) (ψ w) (fderiv ℂ g w (Pi.single i 1))

def AffineChartSections : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ProjectiveImageCriterion ℂ K) (n : ℕ) b b'
  (D D' : Fin n → Derivation ℂ K K) (z z' : Fin n → K) U U' W W' ψ ψ', AnalyticGroupCoordinatesAtOne X b D z U W ψ →
  AnalyticGroupCoordinatesAtOne X b' D' z' U' W' ψ' → IsOpen {w ∈ U | ψ w b' ≠ 0 ∧ (ψ w b')⁻¹ • ψ w ∈ W'} ∧
    ∃ T : (Fin n → ℂ) → Fin n → ℂ, ∀ w ∈ U, ψ w b' ≠ 0 → (ψ w b')⁻¹ • ψ w ∈ W' → T w ∈ U' ∧
      ψ' (T w) = (ψ w b')⁻¹ • ψ w ∧ DifferentiableAt ℂ T w ∧ has_value_at X (row_100 D z') (ψ w) (fderiv ℂ T w).det ∧
        ∀ i l, has_value_at X (D i (z' l)) (ψ w) (fderiv ℂ T w (Pi.single i 1) l)

def chart_derivative_sum_eq_value : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ProjectiveImageCriterion ℂ K) (p t : ℕ) b
  (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K) U W ψ (c : Fin t → K) (y : Fin t → Fin p → K)
  (h : ℂ) (g : Fin (p + 1) → (Fin (p + 1) → ℂ) → ℂ), AnalyticGroupCoordinatesAtOne X b D z U W ψ →
  (∀ l, ∀ w ∈ U, has_value_at X (derivation_array_expression D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) (ψ w) (g l w)) → ∀ w ∈ U,
    has_value_at X (exists_common_source_indices D c y) (ψ w) h → (∀ l, w l ≠ 0) → ∑ l, fderiv ℂ (g l) w (Pi.single l 1) / omit_coordinate l w = h

def valuation_divisor_condition : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ProjectiveImageCriterion ℂ K) (p t : ℕ) (P : Fin (X.M + 1) → ℂ)
  (D D' : Fin (p + 1) → Derivation ℂ K K) (z z' : Fin (p + 1) → K) (c : Fin t → K) (y : Fin t → Fin p → K)
  (w w' g g' : Fin (p + 1) → ℂ) (h h' δ : ℂ) (A : Fin (p + 1) → Fin (p + 1) → ℂ), point_character_compatible X P → derivation_coordinate_condition D z →
  derivation_coordinate_condition D' z' → (∀ l, has_value_at X (z l) P (w l) ∧ has_value_at X (z' l) P (w' l) ∧
    has_value_at X (derivation_array_expression D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) P (g l) ∧
    has_value_at X (derivation_array_expression D' c y (z' l) * ∏ i ∈ Finset.univ.erase l, z' i) P (g' l) ∧ ∀ i, has_value_at X (D i (z' l)) P (A i l)) →
  has_value_at X (exists_common_source_indices D c y) P h → has_value_at X (exists_common_source_indices D' c y) P h' → has_value_at X (row_100 D z') P δ → h = δ * h' ∧
    ((∀ l, w l ≠ 0 ∧ w' l ≠ 0) → ∀ l, ∑ i, g i / omit_coordinate i w * A i l = δ * (g' l / omit_coordinate l w'))

def bounded_polynomial_direction : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : ProjectiveImageCriterion ℂ K) (p t : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K) (D : Fin (p + 1) → Derivation ℂ K K), HasTrdeg_1 ℂ K (p + 1) → projective_image_condition X → local_value_condition X c y →
    exists_common_source_indices D c y = 0

def Closed_1 : Prop := ∀ p, derivation_source_expression_vanishes p

def LocalPeriodChart : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p m : ℕ) (O : ValuationSubring K)
  (ω : ⋀[K]^p Ω[K⁄L]) (f : K), f ≠ 0 → regular_pluriform_at O (exists_branched_fibers_and_pullback (m + 1) ω f) → ∃ (t : ℕ) (c : Fin t → K)
    (y : Fin t → Fin p → K), (∀ a, f * c a ^ (m + 1) ∈ O) ∧ ω = gram_form_eq_quadratic_of_sum L (fun a => c a / ∏ i, y a i) y

def gram_form_cons_vanishing : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (p m t : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K) (f s : K), Nonempty (ProjectiveImageCriterion L K) → f ≠ 0 → (∀ O : ValuationSubring K,
    (∀ a : L, algebraMap L K a ∈ O) → regular_pluriform_at O (exists_branched_fibers_and_pullback m (gram_form_eq_quadratic_of_sum L c y) f) ∧ regular_pluriform_at O (exists_branched_fibers_and_pullback m (gram_form_eq_quadratic_of_sum L c y) (s * f))) →
    gram_form_eq_quadratic_of_sum L c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0

def vanishing_of_independent_coordinate_tests : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p t : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K), Nonempty (ProjectiveImageCriterion L K) → (∀ s : Fin p → K, AlgebraicIndependent L s →
    (∀ i, gram_form_eq_quadratic_of_sum L c (fun a => (Fin.cons (s i) (y a) : Fin (p + 1) → K)) = 0) → ∃ a : K, gram_form_eq_quadratic_of_sum L c y = a • wedgeD_1 L p s) ∧
  ∀ s : Fin (p + 1) → K, AlgebraicIndependent L s →
    (∀ i, gram_form_eq_quadratic_of_sum L c (fun a => (Fin.cons (s i) (y a) : Fin (p + 1) → K)) = 0) → gram_form_eq_quadratic_of_sum L c y = 0

def algebraicity_of_everywhere_regular_form : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : K),
  (∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → regular_pluriform_at O (exists_branched_fibers_and_pullback 0 ω f)) → IsAlgebraic L f

def pluriform_regularity_criteria : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p m : ℕ) (O : ValuationSubring K)
  (η : PluriForm_1 L K p m), (IsRegularOn_1 L p m (O : Set K) η → regular_pluriform_at O η) ∧ ∀ (X : ProjectiveImageCriterion L K) (Δ : GradedEquationFamily X),
    (∀ a : L, algebraMap L K a ∈ O) → Δ.plane_parametrization_condition O η → regular_pluriform_at O η

end w_arith.uniform_bombieri_lang
