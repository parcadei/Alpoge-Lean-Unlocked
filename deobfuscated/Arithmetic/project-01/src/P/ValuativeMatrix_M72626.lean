import P.ValuativeRankOneBounds_M26280

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial NumberField Module Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.V.EffectiveForm_1 translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error w_arith.RelativeForm_1
open w_arith.One (lead local_section_absolute_value_condition)
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open AbcStatement_1 (ht)
open Fintype (card)

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]

def weighted_transpose {s : ℕ} (x : ι → F) (V : Matrix (Fin s) ι F) : Matrix ι (Fin s) F :=
  fun l a => V a l / x l

def valuative_matrix (κ : ValuativeRankOneBounds ι) (u : F) : Matrix ι ι F :=
  if κ.kind = 1 then (Matrix.updateCol (1 : Matrix ι ι F) κ.i₀ fun l => (κ.e l : F) / u)⁻¹
  else 1

def finite_place_matrix_condition_1 (x : ι → F) (Φ : FinitePlace F → Matrix ι ι F) (S : Finset (FinitePlace F)) :
    Prop :=
  ∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1) ∧
    ∀ v : ι → F, (∀ l, w ((Φ w).mulVec (fun l => v l / x l) l) ≤ 1) → finite_place_vector_condition w x v

def finite_place_matrix_bounds {s : ℕ} (x : ι → F) (V : Matrix (Fin s) ι F) (Φ : FinitePlace F → Matrix ι ι F)
    (ν : Matrix ι (Fin s) F) (L : Fin s → ℝ) : Prop :=
  (∃ C : Matrix (Fin s) (Fin s) F, C.det ≠ 0 ∧ ν = weighted_transpose x V * C) ∧ Monotone L ∧
  (∀ l a, (∀ w : FinitePlace F, w ((Φ w * ν) l a) ≤ 1) ∧
    ∀ w : InfinitePlace F, w (ν l a) ≤ Real.exp (L a)) ∧
  (∀ a, L a ≤ ∑ l, ∑ b, ht (weighted_transpose x V l b) + 2 * logarithmic_field_height F) ∧
  ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
    (o' : InfinitePlace F → ℝ), (∀ w ∈ T, ∀ τ, w (lead (Φ w * ν) τ j) ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) τ, w (lead ν τ j) ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k : Fin s with k.val < j.val, L k ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * logarithmic_field_height F)

def local_polynomial_height_conditions (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (infinite_place_bounds_1 : InfinitePlace F → ValuativeRankOneBounds ι)
    (κ₁ : FinitePlace F → ValuativeRankOneBounds ι) (S : Finset (FinitePlace F)) : Prop :=
  (∀ a, u a ≠ 0 ∧ ht (u a) ≤ (6 * K + 1) * J) ∧
  (∀ w, (infinite_place_bounds_1 w).valuation_weight_bound W ∧ (infinite_place_bounds_1 w).real = true ∧ (infinite_place_bounds_1 w).kind = 2 ∧ w (u true) ≤ 1 ∧
    ∀ l, w (x l * u true ^ (-(infinite_place_bounds_1 w).e l)) ≤ 1 ∧ w (u true ^ ((infinite_place_bounds_1 w).e l + 1) / x l) ≤ 1) ∧
  (∀ w, (κ₁ w).valuation_weight_bound W ∧ (κ₁ w).real = false ∧ (w ∉ S → (κ₁ w).kind = 0) ∧
    w (u false) ≤ 1 ∧
    (∀ l, w (x l * u false ^ (-(κ₁ w).e l)) ≤ 1 ∧
      w (u false ^ ((κ₁ w).e l + if (κ₁ w).kind = 2 then 1 else 0) / x l) ≤ 1) ∧
    ((κ₁ w).kind = 1 → order w (u false) = 1 ∧ w ((κ₁ w).e (κ₁ w).i₀) = 1)) ∧
  -(∑ w : InfinitePlace F, w.mult * (infinite_place_bounds_1 w).coordinate_pow_mem_of_homogeneous_system D W * Real.log (w (u true)) +
    ∑ w ∈ S, (κ₁ w).coordinate_pow_mem_of_homogeneous_system D W * Real.log (w (u false))) ≤
    (D + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) +
      finrank ℚ F * (10 * (K + 1) ^ 2 * J)
end Defs

def multivariate_elimination_condition_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r g : ℕ)
  (𝓛 : PointedFieldExtension (Fin s) r) (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A, 𝓛.Pol_100 g → s + r ≤ g →
  EtaleSolution 𝓛 c x V A → ∀ a l, Quo_100 ((g + 1) ^ 3) (Sum.elim c x) (V a l)

def finite_place_coordinate_bound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (infinite_place_bounds_1 : InfinitePlace F → ValuativeRankOneBounds ι)
  (κ₁ : FinitePlace F → ValuativeRankOneBounds ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  local_polynomial_height_conditions K D W x J u infinite_place_bounds_1 κ₁ S → finite_place_matrix_condition_1 x (fun w => valuative_matrix (κ₁ w) (u false)) S

def number_field_polynomial_hypothesis_13 : Prop := ∀ (F : Type) [Field F] [NumberField F] (k s r : ℕ)
  (x : Fin s ⊕ Fin r → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
  (Φ : FinitePlace F → Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F) (S : Finset (FinitePlace F))
  (J : ℝ), 0 < k → (∀ l, x l ≠ 0) → (∀ i j, V i (.inl j) = if i = j then 1 else 0) →
  finite_place_matrix_condition_1 x Φ S → ¬ exists_nonzero_vec_mul_place_bounds x V (J / k) →
  ∃ ν L, finite_place_matrix_bounds x V Φ ν L ∧ ∀ a, J / k < L a

def bounded_valuation_weight_enumeration : Prop := ∀ s r K W : ℕ, 0 < s → s + r ≤ K → (K + 1) ^ K ≤ W →
  ∃ (φ : Type) (_ : Fintype φ) (κ : φ → ValuativeRankOneBounds (Fin s ⊕ Fin r))
    (τ : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)),
    card φ ≤ (W + 2) ^ (4 * K) ∧ (∀ f, (κ f).valuation_weight_bound W) ∧
      ∀ κ' : ValuativeRankOneBounds (Fin s ⊕ Fin r), κ'.valuation_weight_bound W → ∀ τ', ∃ f, κ f = κ' ∧ τ f = τ'

def number_field_polynomial_conclusion : Prop := ∀ (F : Type) [Field F] [NumberField F] (K W g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), K ≤ W → W ≤ g →
  (hom_congruence_of_trace_nondegenerate 0 2 g : ℝ) * (height_1 c + logarithmic_field_height F) ≤ J →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * logarithmic_field_height F ≤ J

def polynomial_growth_condition_14 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (K k s r D W T θ y g : ℕ) (𝓛 : PointedFieldExtension (Fin s) r) (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A
  (J : ℝ) (u : Bool → F) (infinite_place_bounds_1 : InfinitePlace F → ValuativeRankOneBounds (Fin s ⊕ Fin r))
  (κ₁ : FinitePlace F → ValuativeRankOneBounds (Fin s ⊕ Fin r)) (S : Finset (FinitePlace F))
  (ν : Matrix (Fin s ⊕ Fin r) (Fin s) F) (L : Fin s → ℝ),
  0 < k → 0 < s → s + r ≤ K → D + 1 ≤ T → T ≤ W → (K + 1) ^ K ≤ W → r * T + 3 ≤ θ + y →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  𝓛.Pol_100 g → EtaleSolution 𝓛 c x V A → G g * (height_1 c + logarithmic_field_height F) ≤ J → ∑ l, ht (x l) ≤ K * J →
  ¬ exists_nonzero_vec_mul_place_bounds x V (J / k) → (∀ a l, Quo_100 ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
  local_polynomial_height_conditions K D W x J u infinite_place_bounds_1 κ₁ S → finite_place_matrix_bounds x V (fun w => valuative_matrix (κ₁ w) (u false)) ν L →
  (∀ a, J / k < L a) →
  ∃ (φ : Type) (_ : Fintype φ) (P : SplitIndexSystem s r φ), card φ ≤ (W + 2) ^ (4 * K) ∧
    P.RankLevelSizeBounds W T θ (G g) ∧ ∀ e : ℕ, ∃ (z : WeightedLevelRepresentation s r φ F) (a : InfinitePlace F → φ)
      (b : FinitePlace F → φ), z.x = x ∧ P.AuxiliarySizeBounds z D W T e (G g) ∧ P.ScaleSeparationBounds z (· ≠ 0) ∧
      P.absolute_value_predicate_condition z (ht · ≤ G g * J) ∧ (∀ i, witt_constraint_polynomials (fun i => subst c (𝓛.ρ i)) z i = 0) ∧
      (∀ j (w : InfinitePlace F) i, w (P.eval2_pderiv_sum_smul_map z j (a w) i) ≤ 1) ∧
      (∀ j (w : FinitePlace F) i, w (P.eval2_pderiv_sum_smul_map z j (b w) i) ≤ 1) ∧
      ∀ j, (∀ j' : Fin (s + 1), j = some j' → P.j₁ ≤ j'.val) →
        finrank ℚ F * J ≤ place_selection_height (z.β j) a b

def block_matrix_transfer : Prop := partial_sum_le_place_and_height_bound → number_field_polynomial_hypothesis_13
def valuative_matrix_polynomial_condition : Prop := siegel_generator_iteration_bounds → number_field_polynomial_conclusion
def arithmetic_projection_condition : Prop := siegel_generator_iteration_bounds → bombieri_lang_height_conjecture_1 → quot_of_size_height_bound (hom_congruence_of_trace_nondegenerate 0 1) → local_section_absolute_value_condition →
  absolute_value_comparison_1 → bounded_valuation_weight_enumeration → polynomial_growth_condition_14 (hom_congruence_of_trace_nondegenerate 0 2)

end w_arith.FixedDegree_1
