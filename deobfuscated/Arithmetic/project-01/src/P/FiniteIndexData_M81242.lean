module
public import P.ContractingGradedExpansion_M95733
public import P.ValuationExtensionBound_M61112
public import P.InjectiveCommutingContraction_M77983

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial Matrix Height w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition)
open w_arith.V.EffectiveHeightBounds (ChartedDeformationData)
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst section_frame_intermediate_field_condition subfield_descent_condition)
open Fintype (card)

def size (L : ℕ) : ℕ := 2 ^ 2 ^ L

def submodule_dimension_bound_of_span (a k : ℕ) : ℕ := (1000 * (a + 1)) ^ k

def Sized_1 (X L : ℕ) {σ K : Type} [CommRing K] (y : σ → K) (f : K) : Prop :=
  ∃ P : MvPolynomial (Option σ) ℤ, P ≠ 0 ∧ projective_point_field_condition X (size L) P ∧ aeval (fun o : Option σ => o.elim f y) P = 0

structure Germ (F : Type) [Field F] : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis ℚ T
  D : Fin s → Derivation ℚ K K
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0
  z : FieldValuedPoint K F
  isLocal : ChartedDeformationData z
  exists_valuation_extension_adjoin : Subfield.closure (z.A : Set K) = ⊤
  mem : ∀ i, T i ∈ z.A

attribute [instance] Germ.field Germ.charZero

namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)

def EquivariantDomainMap (X L : ℕ) (f : 𝒢.K) : Prop := f ∈ 𝒢.z.A ∧ Sized_1 X L 𝒢.T f

def IndependentTriple (X L : ℕ) {κ : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) : Prop :=
  LinearIndependent 𝒢.K v ∧ ∀ a i, 𝒢.EquivariantDomainMap X L (v a (𝒢.T i))

def derivation_family_bound (X L : ℕ) {κ β : Type} [Fintype κ] [Fintype β] (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) :
    Prop := 𝒢.IndependentTriple X L (Sum.elim v u) ∧ card κ + card β = 𝒢.s

def exists_complementary_rank_minor {κ ι : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (f : ι → 𝒢.K) : Matrix κ ι F :=
  Matrix.of fun a l => 𝒢.z.val (v a (f l))

def ArithmeticScaleConditions (a X L k : ℕ) : Prop := 𝒢.s ≤ a ∧ a ≤ L ∧ 2 ≤ X ∧
  ∀ H : MvPolynomial (Fin 𝒢.s) ℤ, H ≠ 0 → projective_point_field_condition X (size (L + submodule_dimension_bound_of_span a k)) H → aeval (𝒢.z.val ∘ 𝒢.T) H ≠ 0

def Wro_100 (a X L L' : ℕ) (J : ℝ) : Prop := 𝒢.s ≤ a ∧ a ≤ L ∧ 0 < L ∧ 2 ≤ X ∧
  ∃ m : ℕ, ((m + 2) ^ size L' : ℕ) * Real.log X ≤ J ∧
    ∀ H : MvPolynomial (Fin 𝒢.s) ℤ, H ≠ 0 → w_arith.has_negligible_height (size L') m J H → aeval (𝒢.z.val ∘ 𝒢.T) H ≠ 0

def ScaleSeparationBounds (a X L : ℕ) {ι : Type} [Fintype ι] (f : ι → 𝒢.K) : Prop :=
  card ι ≤ a ∧ ∀ l, 𝒢.EquivariantDomainMap X L (f l) ∧ 𝒢.z.val (f l) ≠ 0

def IterateUpperBound (𝒢 : Germ ℚ) (a X L : ℕ) (J : ℝ) {ι : Type} [Fintype ι] (f : ι → 𝒢.K) : Prop :=
  𝒢.ScaleSeparationBounds a X L f ∧ ∑ l, logHeight₁ (𝒢.z.val (f l)) ≤ a * J

structure GermEmbedding {F' : Type} [Field F'] [Algebra F F'] (𝒢' : Germ F') where
  j : 𝒢.K →+* 𝒢'.K
  e : Fin 𝒢.s ↪ Fin 𝒢'.s
  coord : ∀ i, 𝒢'.T (e i) = j (𝒢.T i)
  val : ∀ x ∈ 𝒢.z.A, j x ∈ 𝒢'.z.A ∧ 𝒢'.z.val (j x) = algebraMap F F' (𝒢.z.val x)
  deriv : ∀ x, (∀ i, 𝒢'.D (e i) (j x) = j (𝒢.D i x)) ∧ ∀ k ∉ Set.range e, 𝒢'.D k (j x) = 0
end Germ

def polynomial_eval_size_bound : Prop := ∀ (a X L : ℕ) (K ι : Type) [Field K] [CharZero K] [Fintype ι] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (h : MvPolynomial ι ℤ) (x : ι → K), card ι ≤ 2 ^ (a + 2) → a ≤ L → 2 ≤ X →
  (∀ i, projective_point_field_condition X (size L) (ρ i)) → projective_point_field_condition X (size L) h → polynomial_coordinate_family_condition T ρ x →
    Sized_1 X (L + 900 * (a + 1)) (fun t : T => x t) (aeval x h)

def absolute_value_integrality_condition_1 : Prop := ∀ (a X L s : ℕ) (K ι : Type) [Field K] [CharZero K] [Fintype ι] (T : Fin s → K) (y : ι → K),
  IsTranscendenceBasis ℚ T → s ≤ a → a ≤ L → 2 ≤ X → card ι ≤ 2 ^ a → (∀ l, Sized_1 X L T (y l)) →
    (∀ P, projective_point_field_condition X (size L) P → Sized_1 X (L + submodule_dimension_bound_of_span a 1) T (aeval y P)) ∧ ∀ f, Sized_1 X L T f → AlgebraicIndependent ℚ y →
      IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) f → Sized_1 X (L + submodule_dimension_bound_of_span a 1) y f

def exists_bounded_relation_with_nat_leading_coeff : Prop := ∀ (a X L s : ℕ) (K μ : Type) [Field K] [CharZero K] [Fintype μ] (T : Fin s → K) (y : μ → K)
  (b : K), IsTranscendenceBasis ℚ T → s ≤ a → a ≤ L → 2 ≤ X → card μ ≤ a → (∀ m, Sized_1 X L T (y m)) → Sized_1 X L T b →
  IsIntegral (Algebra.adjoin ℚ (Set.range y)) b → ∃ (P : Polynomial (MvPolynomial μ ℤ)) (N : ℕ), 0 < N ∧
    P.leadingCoeff = C (N : ℤ) ∧ exists_symplectic_action_with_shift.IntegralPolynomialModel_1.bounded_integral_polynomial X (size (L + submodule_dimension_bound_of_span a 3)) P ∧ P.eval₂ (aeval y).toRingHom b = 0

def absolute_value_integral_condition : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ),
  (∀ X' L' f, 1 ≤ X → X ≤ X' → L ≤ L' → 𝒢.EquivariantDomainMap X L f → 𝒢.EquivariantDomainMap X' L' f) ∧ (2 ≤ X → 𝒢.IndependentTriple X L 𝒢.D ∧ ∀ i, 𝒢.EquivariantDomainMap X L (𝒢.T i)) ∧
  (∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i) ∧
  (∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X → card ι ≤ 2 ^ a →
    (∀ l, 𝒢.EquivariantDomainMap X L (y l)) → projective_point_field_condition X (size L) P → 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 1) (aeval y P)) ∧
  (∀ f, 𝒢.ArithmeticScaleConditions a X L 0 → 𝒢.EquivariantDomainMap X L f → (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.EquivariantDomainMap X (L + 1) f⁻¹) ∧
  (∀ f (v : Derivation ℚ 𝒢.K 𝒢.K), 𝒢.ArithmeticScaleConditions a X L 2 → 𝒢.EquivariantDomainMap X L f → (∀ i, 𝒢.EquivariantDomainMap X L (v (𝒢.T i))) →
    𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 2) (v f)) ∧
  ∀ L' J, 𝒢.Wro_100 a X L L' J → ((2 ^ size L' : ℕ) * Real.log X ≤ J) ∧ ∀ a₁ L₁ L₁', 𝒢.s ≤ a₁ → a₁ ≤ L₁ → 0 < L₁ →
    (L₁' ≤ L' → 𝒢.Wro_100 a₁ X L₁ L₁' J) ∧ (∀ k, L₁ + submodule_dimension_bound_of_span a₁ k ≤ L' → 𝒢.ArithmeticScaleConditions a₁ X L₁ k) ∧
    ∀ k, L₁ + submodule_dimension_bound_of_span a₁ k < L' → 𝒢.ArithmeticScaleConditions a₁ (X ^ 2 ^ size L₁) L₁ k

def polynomial_family_hypothesis_2 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ), 𝒢.ArithmeticScaleConditions a X L 2 →
  (∀ (μ ν : Type) [Fintype μ] [Fintype ν] (M : Matrix μ ν 𝒢.K), card ν ≤ a → (∀ i j, 𝒢.EquivariantDomainMap X L (M i j)) →
    (M.map 𝒢.z.val).rank = M.rank) ∧
  (∀ (μ : Type) [Fintype μ] [DecidableEq μ] (M : Matrix μ μ 𝒢.K), card μ ≤ a → (∀ i j, 𝒢.EquivariantDomainMap X L (M i j)) →
    𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 2) M.det ∧ (∀ i j, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 2) (M⁻¹ i j)) ∧ M⁻¹.map 𝒢.z.val = (M.map 𝒢.z.val)⁻¹) ∧
  ∀ (κ : Type) [Fintype κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.IndependentTriple X L v → card κ ≤ 𝒢.s ∧
    (∀ c : κ → 𝒢.K, (∀ i, 𝒢.EquivariantDomainMap X L ((∑ b, c b • v b) (𝒢.T i))) → ∀ b, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 2) (c b)) ∧
    ∀ (μ : Type) (A : μ → Fin 𝒢.s → 𝒢.K), (∀ m i, 𝒢.EquivariantDomainMap X L (A m i)) → (∀ m b, ∑ i, A m i * v b (𝒢.T i) = 0) →
      ∃ (n : ℕ) (u : Fin n → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.IndependentTriple X (L + submodule_dimension_bound_of_span a 2) (Sum.elim v u) ∧ ∀ d : Derivation ℚ 𝒢.K 𝒢.K,
        d ∈ Submodule.span 𝒢.K (Set.range (Sum.elim v u)) ↔ ∀ m, ∑ i, A m i * d (𝒢.T i) = 0

def exists_diagonal_derivations : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ) (κ : Type) [Fintype κ]
  [DecidableEq κ] (t : κ → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.ArithmeticScaleConditions a X L 3 → 𝒢.ScaleSeparationBounds a X L t → 𝒢.IndependentTriple X L v →
  der_108 v t ≠ 0 → ∃ P : Matrix κ κ 𝒢.K, let v' := fun i => ∑ b, P i b • v b
    (∀ i b, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 3) (P i b)) ∧ P.map 𝒢.z.val = (jacobian_minor (𝒢.z.val ∘ t) (𝒢.exists_complementary_rank_minor v t) id)⁻¹ ∧
    (jacobian_minor (𝒢.z.val ∘ t) (𝒢.exists_complementary_rank_minor v t) id).det ≠ 0 ∧ 𝒢.IndependentTriple X (L + submodule_dimension_bound_of_span a 3) v' ∧
    (∀ i k, v' i (t k) = if i = k then t k else 0) ∧
    (derivation_subspace_condition (Submodule.span 𝒢.K (Set.range v)) → ∀ i k, ⁅v' i, v' k⁆ = 0)

def pol_104 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (β : Type) [Fintype β] (y : β → 𝒢.K),
  (AlgebraicIndependent ℚ y ↔ LinearIndependent 𝒢.K fun b i => 𝒢.D i (y b)) ∧ ∀ (a X L : ℕ) (f : 𝒢.K),
    𝒢.ArithmeticScaleConditions a X L 2 → AlgebraicIndependent ℚ y → (∀ b, 𝒢.EquivariantDomainMap X L (y b)) → 𝒢.EquivariantDomainMap X L f →
    (∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ b, d (y b) = 0) → d f = 0) → ∃ P : MvPolynomial (Option β) ℤ,
      projective_point_field_condition X (size (L + submodule_dimension_bound_of_span a 2)) P ∧ aeval (fun o : Option β => o.elim f y) P = 0 ∧
        aeval (fun o : Option β => 𝒢.z.val (o.elim f y)) (pderiv none P) ≠ 0

def integral_element_absolute_value_bound : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L d : ℕ) (μ : Type) [Fintype μ]
  (y : μ → 𝒢.K) (b : 𝒢.K) (w : AbsoluteValue F ℝ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X → card μ ≤ a → (∀ m, 𝒢.EquivariantDomainMap X L (y m)) →
  𝒢.EquivariantDomainMap X L b → IsIntegral (Algebra.adjoin ℚ (Set.range y)) b → (∀ n : ℕ, n ≠ 0 → 1 ≤ w n * n ^ d) →
  (∀ m, w (𝒢.z.val (y m)) ≤ 1) → w (𝒢.z.val b) ≤ X ^ ((d + 1) * size (L + submodule_dimension_bound_of_span a 4))

def absolute_value_integrality_condition_2 : Prop := ∀ (F₀ F : Type) [Field F₀] [Field F] [CharZero F] [Algebra F₀ F] (𝒢 : Germ F₀) (a X L : ℕ)
  (π τ : Type) [Fintype π] [Fintype τ] (p : π → 𝒢.K) (U : Finset τ) (ρ : τ → MvPolynomial (π ⊕ τ) ℤ) (ω : τ → F),
  𝒢.s ≤ a → a ≤ L → 2 ≤ X → card π + card τ ≤ 2 ^ a → (∀ k, 𝒢.EquivariantDomainMap X L (p k)) → (∀ i, projective_point_field_condition X (size L) (ρ i)) →
  polynomial_coordinate_family_condition U (fun i => subst (fun k => algebraMap F₀ F (𝒢.z.val (p k))) (ρ i)) ω →
    ∃ (𝒢' : Germ F) (ε : 𝒢.GermEmbedding 𝒢') (c : τ → 𝒢'.K) (e : Fin 𝒢.s ⊕ U ≃ Fin 𝒢'.s),
      (∀ i, 𝒢'.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 1) (c i) ∧ 𝒢'.z.val (c i) = ω i) ∧ (∀ i, e (.inl i) = ε.e i) ∧
      (∀ i, 𝒢'.T (e (.inr i)) = c i) ∧ ∀ i ∉ U, aeval (Sum.elim (ε.j ∘ p) c) (ρ i) = 0

def arithmetic_polynomial_condition : Prop := ∀ (𝒢 : Germ ℚ) (a X L A : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ), 𝒢.s + card τ ≤ a →
  submodule_dimension_bound_of_span a 3 ≤ A → 𝒢.Wro_100 a X L (A ^ (2 * card τ + 2) * L) J →
    ∃ (𝒢' : Germ ℚ) (ε : 𝒢.GermEmbedding 𝒢') (c : τ → 𝒢'.K) (X' L' : ℕ), X ≤ X' ∧ L ≤ L' ∧ L' ≤ A ^ (2 * card τ + 1) * L ∧
      𝒢'.s ≤ 𝒢.s + card τ ∧ (∀ i, 𝒢'.EquivariantDomainMap X' L' (c i) ∧ 𝒢'.z.val (c i) = ω i) ∧
      (∀ k ∉ Set.range ε.e, 𝒢'.T k ∈ Set.range c) ∧ 𝒢'.Wro_100 a X' L' (A * L') J

def integral_absolute_value_condition_4 : Prop := (∀ (F₀ F : Type) [Field F₀] [Field F] [Algebra F₀ F] (𝒢 : Germ F₀) (𝒢' : Germ F)
    (ε : 𝒢.GermEmbedding 𝒢') (X L : ℕ) f, 𝒢.EquivariantDomainMap X L f → 𝒢'.EquivariantDomainMap X L (ε.j f)) ∧
  ∃ 𝒢 : Germ ℚ, 𝒢.s = 0 ∧ ∀ a L L' (J : ℝ), a ≤ L → 0 < L → (2 ^ size L' : ℕ) ≤ J → 𝒢.Wro_100 a 2 L L' J

def FiniteIndexData : Prop := ∀ (𝒢 : Germ ℚ) (a X L : ℕ) (J : ℝ) (ι κ β : Type) [Fintype ι] [Fintype κ] [Fintype β] [DecidableEq β]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < a → 𝒢.Wro_100 a X L (submodule_dimension_bound_of_span a 9 * L) J →
  𝒢.IterateUpperBound a X L J f → 𝒢.derivation_family_bound X L v u → (∀ i l, v i (f l) = 0) → LinearIndependent ℚ (𝒢.exists_complementary_rank_minor u f).row →
    ¬ rational_matrix_bound_3 (𝒢.z.val ∘ f) (empty_row_matrix ι) (𝒢.exists_complementary_rank_minor u f) (J / a)

def integral_absolute_value_bound_1 : Prop := CoprimeSumHypotheses.siegel_generator_iteration_bounds → (∀ a, CoprimeSumHypotheses.valuation_extension_polynomial_estimate a (CoprimeSumHypotheses.power_growth_bound a)^[81]) → polynomial_eval_size_bound
def integral_abs_value_condition : Prop := number_field_arithmetic_condition_7 → FieldExtensionData.absolute_value_valuation_condition_1 → polynomial_eval_size_bound → absolute_value_integrality_condition_1
def integral_absolute_value_condition_6 : Prop := FieldExtensionData.absolute_value_valuation_condition_1 → absolute_value_integrality_condition_1 → absolute_value_integral_condition
def absolute_value_integrality_condition_3 : Prop := absolute_value_integral_condition → polynomial_family_hypothesis_2
def integral_norm_bound : Prop := absolute_value_integral_condition → polynomial_family_hypothesis_2 → exists_diagonal_derivations
def integral_span_lift : Prop := number_field_arithmetic_condition_7 → absolute_value_integrality_condition_1 → absolute_value_integral_condition → pol_104
def absolute_integrability_condition : Prop := CoprimeSumHypotheses.siegel_generator_iteration_bounds → (∀ a, CoprimeSumHypotheses.valuation_extension_integrality_condition a (CoprimeSumHypotheses.power_growth_bound a)^[81]) → absolute_value_integrality_condition_1 →
  exists_bounded_relation_with_nat_leading_coeff
def integral_absolute_value_bound : Prop := exists_bounded_relation_with_nat_leading_coeff → integral_element_absolute_value_bound
def integral_abs_bound_1 : Prop := section_frame_intermediate_field_condition → number_field_arithmetic_condition_7 → FieldExtensionData.absolute_value_valuation_condition_1 → polynomial_eval_size_bound → absolute_value_integrality_condition_2
def section_frame_number_field_adjoin_condition : Prop := subfield_descent_condition → absolute_value_integral_condition → absolute_value_integrality_condition_2 → arithmetic_polynomial_condition
def specialization_condition_2 : Prop := One.arithmetic_polynomial_condition_107 → rational_matrix_bound_transfer_and_empty_rows → absolute_value_integral_condition → polynomial_family_hypothesis_2 → pol_104 → FiniteIndexData

end w_arith.V.number_field_polynomial_2
