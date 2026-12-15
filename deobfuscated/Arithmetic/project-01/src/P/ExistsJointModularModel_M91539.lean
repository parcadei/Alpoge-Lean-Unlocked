import P.BombieriLangConjecture_M17540
import P.FieldValuedPoint_M53298

noncomputable section

open MvPolynomial w_arith.V w_arith.V.SchemeSetting_1 NumberField Module

namespace w_arith.dyadic_derivation_condition

variable {k K : Type} [Field k] [Field K] [Algebra k K]

variable (k) in
def exists_joint_modular_model {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : K) : PluriForm_1 k K p m :=
  f • (PiTensorProduct.tprod K fun _ => wedgeD_1 k p τ : PluriForm_1 k K p m)

variable (k K) in
def bombieri_lang_bound_1 : Prop := ¬ ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
  IndependentRatios_1 k p m (fun i => exists_joint_modular_model k m τ (f i)) ∧ ∀ i (O : ValuationSubring K),
    (∀ a : k, algebraMap k K a ∈ O) → IsRegularOn_1 k p m (O : Set K) (exists_joint_modular_model k m τ (f i))

def bombieri_lang_conjecture_12 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : HomogeneousPrimeIdeal k) (F : Type) [Field F]
  [NumberField F] [Algebra k F], ¬ V.bombieri_field_condition F → bombieri_lang_bound_1 k V.coordinate_field_of_two_families

structure GradedEquationFamily (Y : ProjectiveImageCriterion k K) where
  count : ℕ
  size : ℕ
  eqn : Fin count → Fin size → MvPolynomial (Fin (Y.M + 1)) k
  deg : Fin count → ℕ
  level : ℕ
  weight : Fin count → ℕ
  trace_constant_pos : 0 < level
  homogeneous : ∀ j l, (eqn j l).IsHomogeneous (deg j)
  proper : ∀ j, ∃ l, aeval Y.x (eqn j l) ≠ 0

namespace GradedEquationFamily
variable {Y : ProjectiveImageCriterion k K} (Δ : GradedEquationFamily Y)

def IntegralMonicRelation (O : ValuationSubring K) (j : Fin Δ.count) (z : K) : Prop := ∃ b l, (∀ i, Y.x i / Y.x b ∈ O) ∧
  O.valuation z = O.valuation (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j) ∧
    ∀ l', O.valuation (aeval Y.x (Δ.eqn j l')) ≤ O.valuation (aeval Y.x (Δ.eqn j l))

def plane_parametrization_condition {p m : ℕ} (O : ValuationSubring K) (ω : PluriForm_1 k K p m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K) (scaled_pair_sum : Fin t → Fin m → Fin p → Option (Fin Δ.count)),
    (∀ a e i, (scaled_pair_sum a e i).elim (O.valuation (z a e i) = 1) fun j => Δ.IntegralMonicRelation O j (z a e i) ∨
      (Δ.weight j = 0 ∧ ∃ x, Δ.IntegralMonicRelation O j x ∧ O.valuation x < 1)) ∧
    (∀ a, O.valuation (c a) ^ Δ.level ≤ ∏ e, ∏ i, O.valuation (z a e i) ^ (scaled_pair_sum a e i).elim 0 Δ.weight) ∧
      ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => wedgeD_1 k p (z a e) : PluriForm_1 k K p m)

def projective_tuple_condition_1 {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) : Prop := 0 < p ∧
  IndependentRatios_1 k p m (fun i => exists_joint_modular_model k m τ (f i)) ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → Δ.plane_parametrization_condition O (exists_joint_modular_model k m τ (f i))

def finite_place_point_condition {F : Type} [Field F] [NumberField F] [Algebra k F] (y : Fin (Y.M + 1) → F) (w : FinitePlace F) : Prop :=
  ∃ j, (⨆ l, w (aeval y (Δ.eqn j l))) / (⨆ b, w (y b)) ^ Δ.deg j < 1 ∧
    1 < ((⨆ l, w (aeval y (Δ.eqn j l))) / (⨆ b, w (y b)) ^ Δ.deg j) ^ Δ.weight j *
      (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level

def projective_height {F : Type} [Field F] [NumberField F] [Algebra k F] (y : Fin (Y.M + 1) → F) : ℝ :=
  ∑ᶠ (w : FinitePlace F) (_ : Δ.finite_place_point_condition y w), Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)

end GradedEquationFamily

def point_character_compatible (Y : ProjectiveImageCriterion k K) {F : Type} [Field F] [Algebra k F] (y : Fin (Y.M + 1) → F) : Prop :=
  y ≠ 0 ∧ ∀ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e → aeval Y.x G = 0 → aeval y G = 0

def bombieri_lang_condition_3 : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : ProjectiveImageCriterion k K)
  (Δ : GradedEquationFamily Y) (p m e : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) (q : Fin (p + 1) → MvPolynomial (Fin (Y.M + 1)) k)
  (c : K), Δ.projective_tuple_condition_1 m τ f → (∀ i, (q i).IsHomogeneous e ∧ aeval Y.x (q i) = c * f i) → ∀ ε > (0 : ℝ),
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧ ∀ d, ∃ C : ℝ,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F = d → ∀ y : Fin (Y.M + 1) → F, point_character_compatible Y y →
        aeval y G ≠ 0 → Height.logHeight (fun i => aeval y (q i)) ≤
          (1 + ε) * m * Δ.projective_height y + C * (1 + Real.log |(discr F : ℝ)|)

def exists_homogeneous_separator_3 : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : ProjectiveImageCriterion k K)
  (Δ : GradedEquationFamily Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.projective_tuple_condition_1 m τ f →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (S : Finset (FinitePlace F)),
      ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
        ∀ y : Fin (Y.M + 1) → F, point_character_compatible Y y → (∀ w, Δ.finite_place_point_condition y w → w ∈ S) → aeval y G = 0

variable (k) in
def derivation_eval_quotient (y : K) : Ω[K⁄k] := y⁻¹ • KaehlerDifferential.D k K y

variable (k) in
def dis_101 (O : ValuationSubring K) (E : Set K) : Submodule O Ω[K⁄k] := Submodule.span O (derivation_eval_quotient k '' E)

variable (k) in
def differential_pair_span (O : ValuationSubring K) (l : K → ℚ) (E : Set K) : Submodule O (Ω[K⁄k] × K) := Submodule.span O
  ((fun y => (derivation_eval_quotient k y, (l y : K))) '' (E \ {0}) ∪ (fun c => (0, c)) '' {c | O.valuation c < 1})

def valuation_subring_functional_condition (O : ValuationSubring K) (l : K → ℚ) : Prop :=
  (∀ x y, x ≠ 0 → y ≠ 0 → l (x * y) = l x + l y) ∧ ∀ x, O.valuation x = 1 → l x = 0

def bombieri_lang_hypothesis_2 : Prop := ∀ (k K E : Type) [Field k] [CharZero k] [Field K] [Field E] [Algebra k K] [Algebra k E]
  [Algebra K E] [IsScalarTower k K E] [FiniteDimensional K E] [IsGalois K E] (O : ValuationSubring E),
  (∀ a : k, algebraMap k E a ∈ O) → ∀ y : E, (∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ y = y) →
    derivation_eval_quotient k y ∈ dis_101 k O (Set.range (algebraMap K E))

def bombieri_lang_condition_2 : Prop := ∀ (k K E : Type) [Field k] [CharZero k] [Field K] [Field E] [Algebra k K] [Algebra k E]
  [Algebra K E] [IsScalarTower k K E] [FiniteDimensional K E] [IsGalois K E] (O : ValuationSubring E),
  (∀ a : k, algebraMap k E a ∈ O) → (∀ (σ : E ≃ₐ[K] E) x, σ x ∈ O ↔ x ∈ O) → ∀ y : E,
    derivation_eval_quotient k y ∈ dis_101 k O (Set.range (algebraMap K E))

def bombieri_lang_conjecture_3 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
  (O : ValuationSubring L) (E : IntermediateField k L) (y : L), (∀ a : k, algebraMap k L a ∈ O) → IsAlgebraic E y →
    derivation_eval_quotient k y ∈ dis_101 k O E

def valuation_unit_polynomial_factorization : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
  (O : ValuationSubring L) (l : L → ℚ) (E : IntermediateField k L) (y : L), (∀ a : k, algebraMap k L a ∈ O) →
    valuation_subring_functional_condition O l → y ≠ 0 → IsAlgebraic E y → (derivation_eval_quotient k y, (l y : L)) ∈ differential_pair_span k O l E

variable (k) in
def WeightedOperatorDegreeBound (O : ValuationSubring K) (l : K → ℚ) (E T : Set K) (r : (Ω[K⁄k] × K) →ₗ[K] Ω[K⁄k] × K) : Prop :=
  (∀ y ∈ E, ∀ c, r (KaehlerDifferential.D k K y, c) = (KaehlerDifferential.D k K y, c)) ∧
    ∀ z ∈ T, z ≠ 0 → r (derivation_eval_quotient k z, (l z : K)) ∈ differential_pair_span k O l E

def exists_weighted_operator_degree_bound : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (O : ValuationSubring L)
  (l : L → ℚ) (E : IntermediateField k L) [IsAlgClosed E] (t : L) (T : Finset L), (∀ a : k, algebraMap k L a ∈ O) →
    valuation_subring_functional_condition O l → Transcendental E t → (∀ z ∈ T, z ∈ IntermediateField.adjoin E {t}) → ∃ r, WeightedOperatorDegreeBound k O l E T r

def finite_pair_condition : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
  (O : ValuationSubring L) (l : L → ℚ) (E : IntermediateField k L) (T : Finset L), (∀ a : k, algebraMap k L a ∈ O) →
    valuation_subring_functional_condition O l → ∃ r, WeightedOperatorDegreeBound k O l E T r

def complement_jacobian {p : ℕ} (D : Fin p → Derivation k K K) (u : Fin p → K) : K := (Matrix.of fun a i => D a (u i) / u i).det

def global_valuation_condition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (O : ValuationSubring K)
  (E : IntermediateField k K) (p : ℕ) (τ : Fin p → E) (T : Finset K), (∀ a : k, algebraMap k K a ∈ O) →
  IsTranscendenceBasis k τ → ∃ (u : Fin p → K) (D : Fin p → Derivation k K K), (∀ i, u i ∈ E) ∧
    (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧ complement_jacobian D u ≠ 0 ∧ ∀ z : Fin p → K, (∀ i, z i ∈ T) →
      O.valuation (complement_jacobian D z) ≤ O.valuation (complement_jacobian D u) ∧ ((∃ i, O.valuation (u i) ≠ 1) →
        (∀ i, O.valuation (z i) = 1) → O.valuation (complement_jacobian D z) < O.valuation (complement_jacobian D u))

def polynomial_bound_hypothesis : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p : ℕ),
  (∀ τ : Fin p → K, wedgeD_1 k p τ ≠ 0 → AlgebraicIndependent k τ) ∧ ∀ (m : ℕ) (D : Fin p → Derivation k K K),
    ∃ ev : PluriForm_1 k K p m →ₗ[K] K, ∀ z : Fin m → Fin p → K,
      ev (PiTensorProduct.tprod K fun e => wedgeD_1 k p (z e)) = ∏ e, (Matrix.of fun a i => D a (z e i)).det

def bombieri_lang_conjecture : Prop := ∀ (K ι : Type) [Field K] (A B : ι → Finset K),
  (∀ O : ValuationSubring K, ∃ i, (∀ a ∈ A i, a ∈ O) ∧ ∀ b ∈ B i, O.valuation b < 1) →
    ∃ s : Finset ι, ∀ O : ValuationSubring K, ∃ i ∈ s, (∀ a ∈ A i, a ∈ O) ∧ ∀ b ∈ B i, O.valuation b < 1

def bombieri_lang_conjecture_10 : Prop := ∀ (K F : Type) [Field K] [Field F] (z : FieldValuedPoint K F) (w : AbsoluteValue F ℝ),
  IsNonarchimedean w → ∃ O : ValuationSubring K, ∀ a ∈ z.A,
    (a ∈ O ↔ w (z.val a) ≤ 1) ∧ (O.valuation a < 1 ↔ w (z.val a) < 1)

def bombieri_lang_property : Prop := ∀ (K B : Type) [Field K] [CharZero K] [Fintype B] (g : B → K) (f : K), (∀ β, g β ≠ 0) →
  (∀ O : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ O) → ∃ β, f / g β ∈ O) → ∃ (G : Finset K) (N C : ℕ), 0 < N ∧
    ∀ (F : Type) [Field F] [CharZero F] (z : FieldValuedPoint K F), (∀ a ∈ G, a ∈ z.A) → ∀ w : AbsoluteValue F ℝ,
      w N * w (z.val f) ≤ C * ⨆ β, w (z.val (g β))

def TrivialPolynomialReduction {p : ℕ} (τ : Fin p → K) (f : Fin (p + 1) → K) (P : AbcStatement_1.Pair) (ι : P.K →+* K) (h : P.n = p)
    (τ₀ : Fin P.n → P.K) (f₀ : Fin (p + 1) → P.K) : Prop := (∀ a : k, algebraMap k K a ∈ ι.range) ∧
  (∀ i, ι (τ₀ i) = τ (i.cast h)) ∧ (∀ i, ι (f₀ i) = f i) ∧ IsTranscendenceBasis ℚ τ₀ ∧
    ∀ a i, P.aev_100 a (τ₀ i) = if a = i then 1 else 0

def polynomial_identity_condition : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : ProjectiveImageCriterion k K)
  (Δ : GradedEquationFamily Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.projective_tuple_condition_1 m τ f →
    ∃ P ι h τ₀ f₀, TrivialPolynomialReduction (k := k) τ f P ι h τ₀ f₀

def bombieri_lang_conjecture_11 : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : ProjectiveImageCriterion k K)
  (Δ : GradedEquationFamily Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) P ι h τ₀ f₀, Δ.projective_tuple_condition_1 m τ f →
  TrivialPolynomialReduction (k := k) τ f P ι h τ₀ f₀ → ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
    ∃ (u : Fin P.n → P.K) (y : K), P.der_117 u ≠ 0 ∧ y ≠ 0 ∧
      (∀ i, (f i / ι (P.der_117 u) ^ m) ^ Δ.level / y ^ m ∈ O) ∧
      (((∀ i, O.valuation (ι (u i)) = 1) ∧ y = 1) ∨ ∃ x, O.valuation x < 1 ∧
        (y = x ^ Δ.level ∨ ∃ j, Δ.IntegralMonicRelation O j x ∧ y = x ^ Δ.weight j))

def bombieri_lang_statement : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : ProjectiveImageCriterion k K)
  (Δ : GradedEquationFamily Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) P ι h τ₀ f₀, Δ.projective_tuple_condition_1 m τ f →
  TrivialPolynomialReduction (k := k) τ f P ι h τ₀ f₀ → ∃ (r : ℕ) (u : Fin r → Fin P.n → P.K) (G : Finset K) (C : ℝ),
    (∀ β, P.der_117 (u β) ≠ 0) ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : FieldValuedPoint K F),
      (∀ a ∈ G, a ∈ z.A) → (∀ a : k, z.val (algebraMap k K a) = algebraMap k F a) → ∃ a b,
        Height.logHeight (fun i => z.val (f i)) ≤
          m * adelic_height (fun β => z.val (ι (P.der_117 (u β)))) (fun β i => z.val (ι (u β i))) a b +
            m * Δ.projective_height (fun i => z.val (Y.x i)) + C * finrank ℚ F

def bombieri_lang_variant : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : ProjectiveImageCriterion k K)
  (Δ : GradedEquationFamily Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.projective_tuple_condition_1 m τ f → ∀ ε > (0 : ℝ),
    ∃ G : Finset K, ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F = d →
      ∀ z : FieldValuedPoint K F, (∀ a ∈ G, a ∈ z.A) → (∀ a : k, z.val (algebraMap k K a) = algebraMap k F a) →
        Height.logHeight (fun i => z.val (f i)) ≤
          (1 + ε) * m * Δ.projective_height (fun i => z.val (Y.x i)) + C * (1 + Real.log |(discr F : ℝ)|)

def projective_point_lift_away_from_polynomial : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : ProjectiveImageCriterion k K) (T : Finset K),
  ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [Algebra k F] (y : Fin (Y.M + 1) → F), point_character_compatible Y y → aeval y G ≠ 0 → ∃ z : FieldValuedPoint K F,
      (∀ a ∈ T, a ∈ z.A) ∧ (∀ a : k, z.val (algebraMap k K a) = algebraMap k F a) ∧
        ∀ i, Y.x i ∈ z.A ∧ y i = y 0 * z.val (Y.x i)

def Fra_100 : Prop := admissible_error_bound Set.univ fun C L => C * (1 + L)

end w_arith.dyadic_derivation_condition
