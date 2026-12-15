import P.BombieriLangConjecture_M17540

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1 NumberField Module Height
open scoped ENNReal

namespace w_arith.ValuedFieldExtensions_1

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def projective_image_condition (X : ProjectiveImageCriterion L K) : Prop := ∀ b, Algebra.Smooth L (X.exists_chart_for_parameter_fiber b)

def projective_image_valuation_subring_condition (X : ProjectiveImageCriterion L K) (O : ValuationSubring K) : Prop := O ≠ ⊤ ∧ ∃ b q, (O : Set K) = X.localRing_1 b q

def valuation_subring_set_parameter_condition (O : ValuationSubring K) (π : K) : Prop :=
  π ≠ 0 ∧ ∀ a, O.valuation a < 1 ↔ O.valuation a ≤ O.valuation π

def ramification_index_condition_1 (E : IntermediateField L K) (O : ValuationSubring K) (D : ValuationSubring E) (e : ℕ) : Prop :=
  O.comap (algebraMap E K) = D ∧
    ∃ (π : K) (u : E), valuation_subring_set_parameter_condition O π ∧ valuation_subring_set_parameter_condition D u ∧ O.valuation (u : K) = O.valuation π ^ e

def restricted_valuation_mass (X : ProjectiveImageCriterion L K) (μ : ValuationSubring K → ℝ≥0∞) (E : IntermediateField L K)
    (D : ValuationSubring E) : ℝ≥0∞ := ⨅ (O) (e : ℕ) (_ : projective_image_valuation_subring_condition X O ∧ ramification_index_condition_1 E O D e), e * μ O

def pluriform_measure_condition (Y : ProjectiveImageCriterion L K) (μ : ValuationSubring K → ℝ≥0∞) {p m : ℕ} (ω : PluriForm_1 L K p m) : Prop :=
  ∀ D, projective_image_valuation_subring_condition Y D →
    ∃ (u : K) (a : ℕ), valuation_subring_set_parameter_condition D u ∧ a + m / μ D ≤ m ∧ IsRegularOn_1 L p m (D : Set K) (u ^ a • ω)

def projective_measure_condition (Y : ProjectiveImageCriterion L K) (μ : ValuationSubring K → ℝ≥0∞) (p : ℕ) : Prop :=
  ∃ (m : ℕ) (ω : Fin (p + 1) → PluriForm_1 L K p m), IndependentRatios_1 L p m ω ∧ ∀ i, pluriform_measure_condition Y μ (ω i)

def projective_image_compatibility {E : IntermediateField L K} (X : ProjectiveImageCriterion L K) (Y : ProjectiveImageCriterion L E) : Prop :=
  ∀ b q, ∃ c, ∀ i, ((Y.x i / Y.x c : E) : K) ∈ X.localRing_1 b q

def intermediate_field_condition_14 (E : IntermediateField L K) : Prop := ∀ x : K, IsAlgebraic E x → x ∈ E

def intermediate_field_ramification_condition (E : IntermediateField L K) : Prop := Nonempty (ProjectiveImageCriterion L E) ∧ ∃ p, 0 < p ∧ HasTrdeg_1 L E p ∧
  ∀ (X : ProjectiveImageCriterion L K) (Y : ProjectiveImageCriterion L E), projective_image_condition X → projective_image_condition Y → projective_image_compatibility X Y → projective_measure_condition Y (restricted_valuation_mass X 1 E) p

variable (L K) in
def not_ramification_condition_of_place : Prop := ∀ E : IntermediateField L K, intermediate_field_condition_14 E → ¬ intermediate_field_ramification_condition E

def is_unit_of_specialized_block_matrix (R : Set K) {ι : Type} [Fintype ι] (z : ι → K) : Set K :=
  {w | ∃ c : ι → K, (∀ i, c i ∈ R) ∧ w = ∑ i, c i * z i}

def affine_ratio_relations (X : ProjectiveImageCriterion L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)) : Set K :=
  {w | ∃ s a : X.exists_chart_for_parameter_fiber b, s ∉ q.asIdeal ∧ a ∈ q.asIdeal ∧ (s : K) * w = a}

structure GradedEquationFamily (X : ProjectiveImageCriterion L K) where
  count : ℕ
  size : ℕ
  eqn : Fin count → Fin size → MvPolynomial (Fin (X.M + 1)) L
  deg : Fin count → ℕ
  level : ℕ
  weight : Fin count → ℕ
  trace_constant_pos : 0 < level
  homogeneous : ∀ j l, (eqn j l).IsHomogeneous (deg j)
  proper : ∀ j, ∃ l, aeval X.x (eqn j l) ≠ 0

variable (L) in
def exists_joint_modular_model {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : K) : PluriForm_1 L K p m :=
  f • (PiTensorProduct.tprod K fun _ => wedgeD_1 L p τ : PluriForm_1 L K p m)

def point_character_compatible (X : ProjectiveImageCriterion L K) (y : Fin (X.M + 1) → L) : Prop :=
  y ≠ 0 ∧ ∀ (G : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e → aeval X.x G = 0 → aeval y G = 0

variable {X : ProjectiveImageCriterion L K} (Δ : GradedEquationFamily X)

def exists_local_hypersurface_presentation (b : Fin (X.M + 1)) (j : Fin Δ.count) (l : Fin Δ.size) : K := aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j

structure ChartParameterSystem (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)) {n : ℕ} (z : Fin n → K)
    (ι : Fin Δ.count → Option (Fin n)) : Prop where
  parameters : is_unit_of_specialized_block_matrix (X.localRing_1 b q) z = affine_ratio_relations X b q
  distinct : ∀ j j' i, ι j = some i → ι j' = some i → j = j'
  ideal : ∀ j, is_unit_of_specialized_block_matrix (X.localRing_1 b q) (exists_local_hypersurface_presentation Δ b j) = is_unit_of_specialized_block_matrix (X.localRing_1 b q) ![(ι j).elim 1 z]

def indexed_number_field_valuation_condition (n : ℕ) : Prop := HasTrdeg_1 L K n ∧ projective_image_condition X ∧ (∀ j, Δ.weight j ≤ Δ.level) ∧
  ∀ b (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)), q.asIdeal.IsMaximal → ∃ (z : Fin n → K) (ι : _), ChartParameterSystem Δ b q z ι

def valuation_subring_weight (O : ValuationSubring K) : ℝ≥0∞ := 1 ⊔ ⨆ (j) (_ : ∃ b, (∀ i, X.x i / X.x b ∈ O) ∧
  ∀ l, O.valuation (exists_local_hypersurface_presentation Δ b j l) < 1), (Δ.level : ℝ≥0∞) / Δ.weight j

def intermediate_field_valuation_condition_12 (E : IntermediateField L K) : Prop := Nonempty (ProjectiveImageCriterion L E) ∧ ∃ p, 0 < p ∧ HasTrdeg_1 L E p ∧
  ∀ Y : ProjectiveImageCriterion L E, projective_image_condition Y → projective_measure_condition Y (restricted_valuation_mass X (valuation_subring_weight Δ) E) p

def not_delta_valuation_condition_of_place : Prop := ∀ E : IntermediateField L K, intermediate_field_condition_14 E → ¬ intermediate_field_valuation_condition_12 Δ E

def pluriform_coordinate_condition (R : Set K) {n p m : ℕ} (z : Fin n → K) (ι : Fin Δ.count → Option (Fin n)) (ω : PluriForm_1 L K p m) :
    Prop := ∃ c : (Fin m → Fin p → Fin n) → K, (∀ J, c J ∈ R) ∧ ω = ∑ J, (c J / ∏ j, (ι j).elim 1 fun i =>
      z i ^ (Fintype.card {a : Fin m × Fin p // J a.1 a.2 = i} * (Δ.level - Δ.weight j) / Δ.level)) •
        (PiTensorProduct.tprod K fun e => wedgeD_1 L p (z ∘ J e) : PluriForm_1 L K p m)

def differential_coordinate_condition (n : ℕ) {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) : Prop := 0 < p ∧
  IndependentRatios_1 L p m (fun i => exists_joint_modular_model L m τ (f i)) ∧ ∀ i b (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (ι : _), ChartParameterSystem Δ b q z ι ∧ pluriform_coordinate_condition Δ (X.localRing_1 b q) z ι (exists_joint_modular_model L m τ (f i))

variable {F : Type} [Field F] [Algebra F L]

def finite_place_coordinate_condition_2 [NumberField F] (S : Finset (FinitePlace F)) (y : Fin (X.M + 1) → F) : Prop :=
  point_character_compatible X (algebraMap F L ∘ y) ∧ ∃ a : Fin Δ.count → Fin Δ.size → F,
    (∀ j l, algebraMap F L (a j l) = aeval (algebraMap F L ∘ y) (Δ.eqn j l)) ∧ ∀ w ∉ S, ∀ j,
      1 ≤ (⨆ l, w (a j l)) / (⨆ b, w (y b)) ^ Δ.deg j ∨ ((⨆ l, w (a j l)) / (⨆ b, w (y b)) ^ Δ.deg j) ^ Δ.weight j *
        (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level ≤ 1

def admissible_value_vector (T : Finset F) (y : Fin (X.M + 1) → F) : Prop :=
  point_character_compatible X (algebraMap F L ∘ y) ∧ ∃ a : Fin Δ.count → Fin Δ.size → F,
    (∀ j l, algebraMap F L (a j l) = aeval (algebraMap F L ∘ y) (Δ.eqn j l)) ∧ ∀ O : ValuationSubring F,
      (∀ c ∈ T, c ∈ O) → ∀ j b, y b ≠ 0 → (∀ i, y i / y b ∈ O) → (∃ l, 1 ≤ O.valuation (a j l / y b ^ Δ.deg j)) ∨
        ∃ x, O.valuation x < 1 ∧ ∀ l, O.valuation (a j l / y b ^ Δ.deg j) ^ Δ.weight j ≤ O.valuation x ^ Δ.level

variable (X) in
def IsDense (P : Set (Fin (X.M + 1) → F)) : Prop := ∀ (G : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e →
  (∀ y ∈ P, aeval (algebraMap F L ∘ y) G = 0) → aeval X.x G = 0

variable (X) in
def projective_map_relation {E : IntermediateField L K} (Y : ProjectiveImageCriterion L E) (y : Fin (X.M + 1) → F) (Q : Fin (Y.M + 1) → L) : Prop :=
  ∃ (e : ℕ) (q : Fin (Y.M + 1) → MvPolynomial (Fin (X.M + 1)) L) (c : K), ∀ i, (q i).IsHomogeneous e ∧
    aeval X.x (q i) = c * (Y.x i : K) ∧ aeval (algebraMap F L ∘ y) (q i) = Q i

variable (X) in
def projective_polynomial_image_condition {E : IntermediateField L K} (Y : ProjectiveImageCriterion L E) (G : MvPolynomial (Fin (Y.M + 1)) L)
    (P : Set (Fin (X.M + 1) → F)) : Prop :=
  {Q : Projectivization L (Fin (Y.M + 1) → L) | aeval Q.rep G ≠ 0 ∧ ∃ y ∈ P, projective_map_relation X Y y Q.rep}.Finite

def finite_projective_points_off_zero_locus {N : ℕ} (G : MvPolynomial (Fin N) L) (P : Set (Fin N → F)) : Prop :=
  {Q : Projectivization L (Fin N → L) | aeval Q.rep G ≠ 0 ∧ ∃ y ∈ P, ∃ c : L, Q.rep = c • (algebraMap F L ∘ y)}.Finite

def bombieri_lang_conjecture_12 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K) (F : Type)
  [Field F] [CharZero F] [Algebra F L], (⊤ : IntermediateField ℚ F).FG →
    IsDense X {y : Fin (X.M + 1) → F | point_character_compatible X (algebraMap F L ∘ y)} → not_ramification_condition_of_place L K

def finite_place_condition_21 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K)
  (E : IntermediateField L K) (Y : ProjectiveImageCriterion L E), projective_image_condition X → intermediate_field_ramification_condition E →
  ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra F L], (⊤ : IntermediateField ℚ F).FG →
      projective_polynomial_image_condition X Y G {y : Fin (X.M + 1) → F | point_character_compatible X (algebraMap F L ∘ y)}

def finite_valuation_of_dense_admissible_vectors : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K)
  (Δ : GradedEquationFamily X) (n : ℕ), indexed_number_field_valuation_condition Δ n →
  (∀ (F : Type) [Field F] [NumberField F] [Algebra F L] (S : Finset (FinitePlace F)),
    IsDense X {y | finite_place_coordinate_condition_2 Δ S y} → not_delta_valuation_condition_of_place Δ) ∧
  ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
    IsDense X {y | admissible_value_vector Δ T y} → not_delta_valuation_condition_of_place Δ

def global_number_field_condition_2 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K)
  (Δ : GradedEquationFamily X) (n : ℕ) (E : IntermediateField L K) (Y : ProjectiveImageCriterion L E), indexed_number_field_valuation_condition Δ n → intermediate_field_valuation_condition_12 Δ E →
  ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    (∀ (F : Type) [Field F] [NumberField F] [Algebra F L] (S : Finset (FinitePlace F)),
      projective_polynomial_image_condition X Y G {y | finite_place_coordinate_condition_2 Δ S y}) ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      projective_polynomial_image_condition X Y G {y | admissible_value_vector Δ T y}

def projective_valuation_condition_5 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K)
  (Δ : GradedEquationFamily X) (n : ℕ), 0 < n → indexed_number_field_valuation_condition Δ n → projective_measure_condition X (valuation_subring_weight Δ) n →
  ∃ (G : MvPolynomial (Fin (X.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval X.x G ≠ 0 ∧
    (∀ (F : Type) [Field F] [NumberField F] [Algebra F L] (S : Finset (FinitePlace F)),
      finite_projective_points_off_zero_locus G {y | finite_place_coordinate_condition_2 Δ S y}) ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      finite_projective_points_off_zero_locus G {y | admissible_value_vector Δ T y}

def number_field_polynomial_condition_27 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [Field K] [Algebra L K]
  (X : ProjectiveImageCriterion L K) (Δ : GradedEquationFamily X) (n : ℕ) (E : IntermediateField L K) (Y : ProjectiveImageCriterion L E), indexed_number_field_valuation_condition Δ n →
  intermediate_field_valuation_condition_12 Δ E → ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ) (A : Finset L), G.IsHomogeneous g ∧
    aeval Y.x G ≠ 0 ∧ ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra F L], finrank ℚ F = d →
      (∀ a ∈ A, a ∈ Set.range (algebraMap F L)) → ∀ (S : Finset (FinitePlace F)) y (Q : Fin (Y.M + 1) → F),
        finite_place_coordinate_condition_2 Δ S y → projective_map_relation X Y y (algebraMap F L ∘ Q) → aeval (algebraMap F L ∘ Q) G ≠ 0 → logHeight Q ≤
          C * (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))

def valuation_condition_iff_differential_coordinates : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K)
  (Δ : GradedEquationFamily X) (n : ℕ), indexed_number_field_valuation_condition Δ n →
  (not_delta_valuation_condition_of_place Δ ↔ ¬ ∃ (p m : ℕ) (τ : Fin p → K) (f : _), differential_coordinate_condition Δ n m τ f) ∧
  ∀ (E : IntermediateField L K) (p : ℕ), Nonempty (ProjectiveImageCriterion L E) → HasTrdeg_1 L E p → (intermediate_field_valuation_condition_12 Δ E ↔
    ∃ (m : ℕ) (τ : Fin p → E) (f : Fin (p + 1) → E), differential_coordinate_condition Δ n m (fun i => (τ i : K)) fun i => (f i : K))

def number_field_valuation_condition_27 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K],
  Nonempty (ProjectiveImageCriterion L K) → (not_ramification_condition_of_place L K ↔ ¬ ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
    IndependentRatios_1 L p m (fun i => exists_joint_modular_model L m τ (f i)) ∧ ∀ i (O : ValuationSubring K),
      (∀ a : L, algebraMap L K a ∈ O) → IsRegularOn_1 L p m (O : Set K) (exists_joint_modular_model L m τ (f i))) ∧
    (not_ramification_condition_of_place L K ↔ ∀ E : IntermediateField L K, ¬ intermediate_field_ramification_condition E)

end w_arith.ValuedFieldExtensions_1
