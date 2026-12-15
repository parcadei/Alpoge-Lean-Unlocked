import P.ExistsJointModularModel_M63176

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1 IntermediateField
open scoped ENNReal

namespace w_arith.ValuedFieldExtensions_1

variable {L K : Type} [Field L] [Field K] [Algebra L K]

variable (L) in
def SeparatedBasisData (O : ValuationSubring K) {r : ℕ} (z : Fin r → K) : Prop :=
  ∀ P : MvPolynomial (Fin r) L, P ≠ 0 → O.valuation (aeval z P) = 1

def uniformizer_condition (O : ValuationSubring K) (π : K) : Prop :=
  valuation_subring_set_parameter_condition O π ∧ ∀ a, a ≠ 0 → ∃ j : ℤ, O.valuation a = O.valuation π ^ j

def DifferentialPointConfiguration (Y' Y : ProjectiveImageCriterion L K) : Prop := ∀ b', ∃ b, Y.exists_chart_for_parameter_fiber b ≤ Y'.exists_chart_for_parameter_fiber b'

def projective_image_compatibility_1 (X : ProjectiveImageCriterion L K) {E : IntermediateField L K} (Y : ProjectiveImageCriterion L E) : Prop := ∀ O, projective_image_valuation_subring_condition X O →
  O.comap (algebraMap E K) = ⊤ ∨ projective_image_valuation_subring_condition Y (O.comap (algebraMap E K))

def derivation_coordinate_condition {n : ℕ} (D : Fin n → Derivation L K K) (z : Fin n → K) : Prop := (∀ a i, D a (z i) = if a = i then 1 else 0) ∧
  ∀ w, KaehlerDifferential.D L K w = ∑ i, D i w • KaehlerDifferential.D L K (z i)

def row_100 {p : ℕ} (D : Fin p → Derivation L K K) (y : Fin p → K) : K := (Matrix.of fun a i => D a (y i)).det

def complement_jacobian {p : ℕ} (D : Fin p → Derivation L K K) (u : Fin p → K) : K := (Matrix.of fun a i => D a (u i) / u i).det

namespace GradedEquationFamily
variable {X : ProjectiveImageCriterion L K} (Δ : GradedEquationFamily X)

variable (X) in
def empty : GradedEquationFamily X :=
  ⟨0, 0, fun j => j.elim0, fun j => j.elim0, 1, fun j => j.elim0, one_pos, fun j => j.elim0, fun j => j.elim0⟩

def IntegralMonicRelation (O : ValuationSubring K) (j : Fin Δ.count) (z : K) : Prop := ∃ b l, (∀ i, X.x i / X.x b ∈ O) ∧
  O.valuation z = O.valuation (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j) ∧
    ∀ l', O.valuation (aeval X.x (Δ.eqn j l')) ≤ O.valuation (aeval X.x (Δ.eqn j l))

def plane_parametrization_condition {p m : ℕ} (O : ValuationSubring K) (ω : PluriForm_1 L K p m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K) (scaled_pair_sum : Fin t → Fin m → Fin p → Option (Fin Δ.count)),
    (∀ a e i, (scaled_pair_sum a e i).elim (O.valuation (z a e i) = 1) fun j => Δ.IntegralMonicRelation O j (z a e i) ∨
      (Δ.weight j = 0 ∧ ∃ x, Δ.IntegralMonicRelation O j x ∧ O.valuation x < 1)) ∧
    (∀ a, O.valuation (c a) ^ Δ.level ≤ ∏ e, ∏ i, O.valuation (z a e i) ^ (scaled_pair_sum a e i).elim 0 Δ.weight) ∧
      ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => wedgeD_1 L p (z a e) : PluriForm_1 L K p m)

def projective_tuple_condition_1 {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) : Prop := 0 < p ∧
  IndependentRatios_1 L p m (fun i => exists_joint_modular_model L m τ (f i)) ∧
    ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) → Δ.plane_parametrization_condition O (exists_joint_modular_model L m τ (f i))

end GradedEquationFamily

def exists_valuation_normalized_jacobian_data : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K)
  (Δ : GradedEquationFamily X) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.projective_tuple_condition_1 m τ f →
  AlgebraicIndependent L τ ∧ (∀ i, IsAlgebraic (adjoin L (Set.range τ)) (f i)) ∧
  ∃ D : Fin p → Derivation L K K, (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧
    ∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → ∃ (u : Fin p → K) (y : K),
      (∀ i, u i ∈ adjoin L (Set.range τ ∪ Set.range f)) ∧ complement_jacobian D u ≠ 0 ∧ y ≠ 0 ∧
      (∀ i, (f i / complement_jacobian D u ^ m) ^ Δ.level / y ^ m ∈ O) ∧ (((∀ i, O.valuation (u i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧ (y = x ^ Δ.level ∨ ∃ j, Δ.IntegralMonicRelation O j x ∧ y = x ^ Δ.weight j))

def CosetPolynomialFamily : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p : ℕ),
  (∀ τ : Fin p → K, AlgebraicIndependent L τ →
    ∃ D : Fin p → Derivation L K K, ∀ a i, D a (τ i) = if a = i then 1 else 0) ∧
  (∀ τ : Fin p → K, IsTranscendenceBasis L τ →
    Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (τ i)) = ⊤ ∧
      ∀ (m : ℕ) (ω : PluriForm_1 L K p m), ∃ f, ω = exists_joint_modular_model L m τ f) ∧
  ∀ (m : ℕ) (D : Fin p → Derivation L K K), ∃ ev : PluriForm_1 L K p m →ₗ[K] K, ∀ z : Fin m → Fin p → K,
    ev (PiTensorProduct.tprod K fun e => wedgeD_1 L p (z e)) = ∏ e, row_100 D (z e)

def valued_field_comparison_1 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (Y : ProjectiveImageCriterion L K),
  ∃ Y' : ProjectiveImageCriterion L K, projective_image_condition Y' ∧ DifferentialPointConfiguration Y' Y

def absolute_value_condition_12 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K) (n : ℕ),
  HasTrdeg_1 L K n → projective_image_condition X → ∀ b, subalgebra_dimension_condition n (X.exists_chart_for_parameter_fiber b)

def parameter_size_condition_1 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K) (n : ℕ) b
  (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)), HasTrdeg_1 L K n → projective_image_condition X → q.asIdeal.IsMaximal →
    ∃ z : Fin n → K, is_unit_of_specialized_block_matrix (X.localRing_1 b q) z = affine_ratio_relations X b q

def Generate_1 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K) (n : ℕ) b
  (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)) (z : Fin n → K), q.asIdeal.IsMaximal → is_unit_of_specialized_block_matrix (X.localRing_1 b q) z = affine_ratio_relations X b q →
    ∀ w ∈ X.localRing_1 b q, ∃ c : Fin n → K, (∀ i, c i ∈ X.localRing_1 b q) ∧
      KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i)

def derivation_intermediate_valuation_condition : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K], Nonempty (ProjectiveImageCriterion L K) → ∃ n, HasTrdeg_1 L K n

def valuation_tuple_compatibility : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K) (O : ValuationSubring K),
  (∀ a : L, algebraMap L K a ∈ O) → ∃ (b : _) (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)), q.asIdeal.IsMaximal ∧ X.localRing_1 b q ⊆ O

def CenteredValuation : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K) (O : ValuationSubring K),
  projective_image_valuation_subring_condition X O → (∀ a : L, algebraMap L K a ∈ O) ∧ ∃ π, uniformizer_condition O π

def polynomial_submodule_integrality_condition : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K) (n : ℕ)
  (O : ValuationSubring K), HasTrdeg_1 L K n → projective_image_condition X → projective_image_valuation_subring_condition X O → IsDivisorial_1 L n O

def mem_base_ring_of_valuation_tests : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K) (n : ℕ) b
  (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)) (w : K), HasTrdeg_1 L K n → projective_image_condition X →
  (∀ (O : ValuationSubring K) p, O ≠ ⊤ → p ≤ q → (O : Set K) = X.localRing_1 b p → w ∈ O) → w ∈ X.localRing_1 b q

def finite_projective_valuation_support : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K) (a : K), a ≠ 0 →
  {O | projective_image_valuation_subring_condition X O ∧ O.valuation a ≠ 1}.Finite

def ProjectivePresentationMap : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (E : IntermediateField L K) (n p : ℕ)
  (O : ValuationSubring K), HasTrdeg_1 L K n → HasTrdeg_1 L E p → IsDivisorial_1 L n O → O.comap (algebraMap E K) ≠ ⊤ →
    IsDivisorial_1 L p (O.comap (algebraMap E K))

def global_valuation_bound : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (Y : ProjectiveImageCriterion L K) (T : Finset K),
  ∃ Y' : ProjectiveImageCriterion L K, DifferentialPointConfiguration Y' Y ∧ ∀ b, ∀ z ∈ T, z ∈ Y'.exists_chart_for_parameter_fiber b ∨ z⁻¹ ∈ Y'.exists_chart_for_parameter_fiber b

def pol_104 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p : ℕ) (O : ValuationSubring K)
  (y : Fin p → K), HasTrdeg_1 L K p → O ≠ ⊤ → (∀ a : L, algebraMap L K a ∈ O) → (∀ i, y i ∈ O) →
    ∃ (P : MvPolynomial (Fin p) L) (i : Fin p), O.valuation (aeval y P) < 1 ∧ O.valuation (aeval y (pderiv i P)) = 1

def meromorphic_valuation_condition : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (Y : ProjectiveImageCriterion L K) (p : ℕ) b
  (O : ValuationSubring K) (z : Fin (p - 1) → K), HasTrdeg_1 L K p → projective_image_condition Y → O ≠ ⊤ → (∀ a ∈ Y.exists_chart_for_parameter_fiber b, a ∈ O) →
  SeparatedBasisData L O z → (∀ i, ∃ g ∈ Y.exists_chart_for_parameter_fiber b, ∃ h ∈ Y.exists_chart_for_parameter_fiber b, O.valuation h = 1 ∧ z i = g / h) → projective_image_valuation_subring_condition Y O

def projective_coordinate_units_and_separated_basis : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K)
  (E : IntermediateField L K) (Y : ProjectiveImageCriterion L E) (n p : ℕ), HasTrdeg_1 L K n → HasTrdeg_1 L E p → projective_image_condition X →
  ∃ T : Finset K, 0 ∉ T ∧ ∀ O, projective_image_valuation_subring_condition X O → (∀ a ∈ T, O.valuation a = 1) →
    (∀ i, O.valuation (Y.x i : K) = 1) ∧ ∃ σ : Fin (p - 1) → Fin (Y.M + 1), SeparatedBasisData L O fun i => (Y.x (σ i) : K)

def transform_valuation_condition : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K)
  (E : IntermediateField L K), projective_image_condition X → Nonempty (ProjectiveImageCriterion L E) → ∃ Y : ProjectiveImageCriterion L E, projective_image_condition Y ∧ projective_image_compatibility_1 X Y

def affine_ratio_cover_point_coordinates : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K) (n : ℕ) b
  (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)) (z : Fin n → K), HasTrdeg_1 L K n → q.asIdeal.IsMaximal →
  is_unit_of_specialized_block_matrix (X.localRing_1 b q) z = affine_ratio_relations X b q → ∃ D : Fin n → Derivation L K K, derivation_coordinate_condition D z ∧
    ∀ p ≤ q, ∀ i, ∀ w ∈ X.localRing_1 b p, D i w ∈ X.localRing_1 b p

def absolute_value_growth_condition : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (n p m : ℕ)
  (D : Fin n → Derivation L K K) (z : Fin n → K) (τ : Fin p → K) (f : K), derivation_coordinate_condition D z → exists_joint_modular_model L m τ f =
    ∑ J : Fin m → Fin p → Fin n, ((f * ∏ e, row_100 (D ∘ J e) τ) / (p.factorial : K) ^ m) •
      (PiTensorProduct.tprod K fun e => wedgeD_1 L p (z ∘ J e) : PluriForm_1 L K p m)

def ProjectiveKobayashiChain : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p : ℕ)
  (τ y : Fin p → E), IsTranscendenceBasis L τ → ∃ j : E, wedgeD_1 L p y = j • wedgeD_1 L p τ ∧
    ∀ D : Fin p → Derivation L K K, row_100 D (fun i => (y i : K)) = j * row_100 D fun i => (τ i : K)

def independent_ratios_iff_of_scalar_extension : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p m : ℕ)
  (τ : Fin p → E) (f : Fin (p + 1) → E), AlgebraicIndependent L τ → (IndependentRatios_1 L p m (fun i => exists_joint_modular_model L m τ (f i)) ↔
    IndependentRatios_1 L p m fun i => exists_joint_modular_model L m (fun a => (τ a : K)) (f i : K))

def derivation_det_product_expansion : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p m : ℕ)
  (τ : Fin p → E) (g : E) (S : Set E), IsTranscendenceBasis L τ → IsRegularOn_1 L p m S (exists_joint_modular_model L m τ g) →
  ∃ (t : ℕ) (c : Fin t → E) (y : Fin t → Fin m → Fin p → E), (∀ a, c a ∈ S) ∧ (∀ a e i, y a e i ∈ S) ∧
    ∀ D : Fin m → Fin p → Derivation L K K,
      g * ∏ e, row_100 (D e) (fun i => (τ i : K)) = ∑ a, c a * ∏ e, row_100 (D e) fun i => (y a e i : K)

def Order : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p e : ℕ)
  (O : ValuationSubring K) (π : K) (u : E) (D : Fin p → Derivation L K K) (y : Fin p → E), HasTrdeg_1 L E p →
  (∀ a : L, algebraMap L K a ∈ O) → valuation_subring_set_parameter_condition O π → valuation_subring_set_parameter_condition (O.comap (algebraMap E K)) u →
  O.valuation (u : K) = O.valuation π ^ e → (∀ a, ∀ w ∈ O, D a w ∈ O) → (∀ i, (y i : K) ∈ O) →
    O.valuation (row_100 D fun i => (y i : K)) * O.valuation π ≤ O.valuation (u : K) ∧
      ((∀ a, D a π = 0) → O.valuation (row_100 D fun i => (y i : K)) ≤ O.valuation (u : K))

def valuation_subring_weight_dichotomy : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K)
  (Δ : GradedEquationFamily X) (n : ℕ) b (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)) (z : Fin n → K) ι (D : Fin n → Derivation L K K)
  (O : ValuationSubring K), ChartParameterSystem Δ b q z ι → derivation_coordinate_condition D z → projective_image_valuation_subring_condition X O → X.localRing_1 b q ⊆ O →
  (∀ a, ∀ w ∈ O, D a w ∈ O) → valuation_subring_weight Δ O = 1 ∨
    ∃ j i, ι j = some i ∧ valuation_subring_set_parameter_condition O (z i) ∧ valuation_subring_weight Δ O = (Δ.level : ℝ≥0∞) / Δ.weight j

def extension_condition_for_valuations : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K) (Δ : GradedEquationFamily X)
  (n p m : ℕ) (E : IntermediateField L K) (Y : ProjectiveImageCriterion L E) (τ : Fin p → E) (g : E) b (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b))
  (z : Fin n → K) ι, indexed_number_field_valuation_condition Δ n → projective_image_compatibility_1 X Y → IsTranscendenceBasis L τ →
  pluriform_measure_condition Y (restricted_valuation_mass X (valuation_subring_weight Δ) E) (exists_joint_modular_model L m τ g) → q.asIdeal.IsMaximal →
  ChartParameterSystem Δ b q z ι → pluriform_coordinate_condition Δ (X.localRing_1 b q) z ι (exists_joint_modular_model L m (fun a => (τ a : K)) (g : K))

def valued_field_extension_condition_1 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K) (Δ : GradedEquationFamily X)
  (n p m : ℕ) b (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)) (z : Fin n → K) ι (ω : PluriForm_1 L K p m) (O : ValuationSubring K),
  (∀ j, Δ.weight j ≤ Δ.level) → ChartParameterSystem Δ b q z ι → pluriform_coordinate_condition Δ (X.localRing_1 b q) z ι ω → X.localRing_1 b q ⊆ O →
    Δ.plane_parametrization_condition O ω

def global_height_condition_5 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p m : ℕ) (O : ValuationSubring K) (u c : K)
  (w : Fin p → K), uniformizer_condition O u → (∀ i, w i ≠ 0) → O.valuation c ≤ O.valuation u ^ m →
    IsRegularOn_1 L p m (O : Set K) (exists_joint_modular_model L m w (c / (∏ i, w i) ^ m))

def pluriform_measure_transfer : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K)
  (Δ : GradedEquationFamily X) (p m : ℕ) (E : IntermediateField L K) (Y : ProjectiveImageCriterion L E) (τ : Fin p → E) (f : Fin (p + 1) → E),
  HasTrdeg_1 L E p → Δ.projective_tuple_condition_1 m (fun a => (τ a : K)) (fun i => (f i : K)) →
    ∀ i, pluriform_measure_condition Y (restricted_valuation_mass X (valuation_subring_weight Δ) E) (exists_joint_modular_model L m τ (f i))

def valuation_extension_property_4 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (E : IntermediateField L K),
  Nonempty (ProjectiveImageCriterion L K) → Nonempty (ProjectiveImageCriterion L E)

def relative_polynomial : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K) (Δ : GradedEquationFamily X)
  (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.projective_tuple_condition_1 m τ f → ∃ (E : IntermediateField L K)
    (τ₀ : Fin p → E) (f₀ : Fin (p + 1) → E), Nonempty (ProjectiveImageCriterion L E) ∧ intermediate_field_condition_14 E ∧
      IsTranscendenceBasis L τ₀ ∧ (∀ a, (τ₀ a : K) = τ a) ∧ ∀ i, (f₀ i : K) = f i

def relative_place_bound : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K)
  (E : IntermediateField L K), intermediate_field_ramification_condition E → intermediate_field_valuation_condition_12 (GradedEquationFamily.empty X) E

def derivation_det_integral_valuation_condition : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K) (Δ : GradedEquationFamily X)
  (n p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), indexed_number_field_valuation_condition Δ n →
    (differential_coordinate_condition Δ n m τ f ↔ Δ.projective_tuple_condition_1 m τ f)

def intermediate_field_valuation_hypothesis : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (t : K), Transcendental L t →
  (∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → O.valuation (t ^ 6 - 1) < 1 →
    ∃ ξ, O.valuation ξ < 1 ∧ O.valuation (t ^ 6 - 1) ≤ O.valuation ξ ^ 2) → intermediate_field_ramification_condition (adjoin L {t})

end w_arith.ValuedFieldExtensions_1
