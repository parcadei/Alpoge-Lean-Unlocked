import P.ExistsChartForParameterFiber_M12801
import P.ValuativeRankOneBounds_M81933
import P.ModularScaleParameters_M54040

namespace w_arith.FixedDegree_1

theorem reduction_of_auxiliary_conditions (chain : filtered_submodule_of_generators) (mono : is_polynomial_relation) (prime_finite_criterion : map_of_equiv_add_smul_one_eq_shift)
    (change : witt_coefficient_submodule_membership) (weight : polynomial_evaluation_condition_32) (degree : normalized_index_sum)
    (witt_transform_of_linear_independent : polynomial_exponent_bound_mono_1)
    (coeff_map_add_smul_mem_witt_eval_submodule : is_polynomial_specialization_1) (h_arg_10663 : polynomial_degree_condition_115) (top : polynomial_degree_of_elimination_conditions) (indexed_block_matrix : parameter_fiber_polynomial_representation)
    (local_derivation_defect : polynomial_parameter_transfer) (local_exponent_sum_sub_correction : fixed_degree_polynomial_transfer) (inverse : polynomial_degree_condition_48)
    (exists_supported_symplectic_reduction : auxiliary_polynomial_reduction)
    (shift : mv_polynomial_identity) (step : auxiliary_estimate_of_growth) (finite_encoding_criterion : parameter_fiber_polynomial_interpolation) (exists_uniform_bound_of_induction : absolute_growth_of_uniform_polynomial_bound) :
    absolute_value_growth_of_degree_bound := by
  intro span linear exists_universal_chart_overlap normal exists_chart_for_parameter_fiber matrix_entry_poly G hG
  have inv := inverse span
  exact exists_uniform_bound_of_induction chain span weight coeff_map_add_smul_mem_witt_eval_submodule h_arg_10663 degree
    (step span exists_universal_chart_overlap weight (top span normal mono weight h_arg_10663)
      (local_exponent_sum_sub_correction span linear exists_universal_chart_overlap matrix_entry_poly weight (indexed_block_matrix span exists_chart_for_parameter_fiber witt_transform_of_linear_independent weight)
        (local_derivation_defect span linear change))
      (exists_supported_symplectic_reduction span linear change inv))
    (shift span linear prime_finite_criterion weight inv) G (finite_encoding_criterion span degree G hG)

end w_arith.FixedDegree_1

namespace w_arith.FixedDegree_1
open NumberField Matrix

theorem absolute_value_bound_of_integral_basis (hD : uniform_denominator) (hF : finite_place_matrix_reduction)
    (hE : integral_field_of_number_field_integrality) (hI : archimedean_matrix_bound) (hM : monotone_column_height_of_compatible_matrix)
    (hA : arithmetic_integrality_condition_1) (hP : has_integral_basis_1) : uniform_absolute_value_bound_3 := by
  intro hB F ι _ _ _ _ s V Φ S hV hΦ
  have hst : ModularScaleParameters V Φ S := ⟨hV, hΦ⟩
  obtain ⟨C, hC⟩ := hE (hF hD) F ι s V Φ S hst
  have hpos : ∀ k, 0 < matrix_vector_height V (fun i => C i k) := fun k =>
    (hI F ι s V _).2 hV fun h => hC.1 (Matrix.det_eq_zero_of_column_eq_zero k fun i =>
      congrFun h i)
  refine ⟨C, fun k => Real.log (matrix_vector_height V (fun i => C i k)), hC.1, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact Real.log_le_log (hpos a) (hM F ι s V Φ C hC hab)
  · intro l k
    refine ⟨fun w => ?_, fun w => ?_⟩
    · have h := (hC.2 k).1 w l
      rw [← Matrix.mul_assoc]
      exact h
    · rw [Real.exp_log (hpos k)]
      exact (hI F ι s V (fun i => C i k)).1 w l
  · intro k
    rw [Real.log_le_iff_le_exp (hpos k)]
    exact hA hB F ι s V Φ S hst C hC k
  · intro j T o o' h₁ h₂
    exact hP F ι s V Φ S hst C hC j T o o' h₁ h₂

end w_arith.FixedDegree_1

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

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 translated_modular_norm
open w_arith.AllDegreesForm_1 w_arith.RelativeForm_1
open w_arith.One (local_section_absolute_value_condition)
open AbcStatement_1 (ht)
open Fintype (card)

def polynomial_height_condition_14 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : ℕ) (x : Fin s ⊕ Fin 0 → F)
  (V : Matrix (Fin s) (Fin s ⊕ Fin 0) F) (X : ℝ), 0 < s → 0 ≤ X → (∀ l, x l ≠ 0) →
  (∀ i j, V i (.inl j) = if i = j then 1 else 0) → exists_nonzero_vec_mul_place_bounds x V X

def is_absolutely_irreducible : Prop := siegel_generator_iteration_bounds → logarithmic_height_finite_place_condition → quot_of_size_height_bound (hom_congruence_of_trace_nondegenerate 0 1) →
  ∀ (F : Type) [Field F] [NumberField F] (k s r g : ℕ) (𝓛 : PointedFieldExtension (Fin s) r) (c : 𝓛.γ → F)
    (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → 0 < s → k ≤ g → s + r ≤ g → EtaleSolution 𝓛 c x V A →
    (∀ a l, Quo_100 ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
    (hom_congruence_of_trace_nondegenerate 0 2 g : ℝ) * (height_1 c + logarithmic_field_height F) ≤ J → ¬ exists_nonzero_vec_mul_place_bounds x V (J / k) →
    ∃ l, J ≤ hom_congruence_of_trace_nondegenerate 0 2 g * ht (x l)

def place_selection_height_lower_bound : Prop := ∀ (F ι φ : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (infinite_place_bounds_1 : InfinitePlace F → ValuativeRankOneBounds ι)
  (κ₁ : FinitePlace F → ValuativeRankOneBounds ι) (S : Finset (FinitePlace F)) (sh : φ → ValuativeRankOneBounds ι)
  (a : InfinitePlace F → φ) (b : FinitePlace F → φ) (l₁ : ι) (e t : ℕ), (∀ l, x l ≠ 0) →
  local_polynomial_height_conditions K D W x J u infinite_place_bounds_1 κ₁ S → (∀ w, sh (a w) = infinite_place_bounds_1 w) → (∀ w, sh (b w) = κ₁ w) →
  finrank ℚ F * t * ht (x l₁) ≤
    place_selection_height (fun f => x l₁ ^ (if 0 ≤ (sh f).e l₁ then e + t else e)) a b

def polynomial_height_bound_1 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (infinite_place_bounds_1 : InfinitePlace F → ValuativeRankOneBounds ι)
  (κ₁ : FinitePlace F → ValuativeRankOneBounds ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  local_polynomial_height_conditions K D W x J u infinite_place_bounds_1 κ₁ S →
  -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) ≤ 2 * finrank ℚ F * ∑ l, ht (x l)

def number_field_polynomial_bound_9 : Prop := siegel_generator_iteration_bounds → bombieri_lang_height_conjecture_1 → logarithmic_height_finite_place_condition →
  quot_of_size_height_bound (hom_congruence_of_trace_nondegenerate 0 1) → local_section_absolute_value_condition → absolute_value_comparison_1 → bounded_valuation_weight_enumeration → polynomial_growth_condition_14 (hom_congruence_of_trace_nondegenerate 0 2)

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField w_arith.V.CoprimeSumHypotheses w_arith.RelativeForm_1
open w_arith.One (local_section_absolute_value_condition)

theorem fixed_degree_place_of_polynomial_conditions (hq : multivariate_elimination_condition_3) (hf : finite_place_coordinate_bound)
    (hm : block_matrix_transfer) (hc : bounded_valuation_weight_enumeration) (hs : valuative_matrix_polynomial_condition) (hp : number_field_polynomial_bound_9) :
    fixed_degree_place_criterion := by
  intro hF hB hBD hQ hP hLK hM hD F _ _ K k s r D W T θ y g 𝓛 c x V A J hk hs0 hK h_loc_10976 h_loc_15266 hKW
    hθ hT h_le_8422 hL h_loc_14065 blo_104 hx intermediate_field_valuation_condition_holds_3
  have hx0 := h_loc_14065.ne_zero
  have : Nonempty (Fin s ⊕ Fin r) := ⟨.inl ⟨0, hs0⟩⟩
  have h_le_4512 : K ≤ W := le_trans (Nat.lt_pow_self (by omega : 1 < K + 1)).le hKW
  obtain ⟨u, infinite_place_bounds_1, κ₁, S, hk'⟩ := hLK F (Fin s ⊕ Fin r) K D W x J (by simpa using hK) (by omega)
    (by omega) hx0 (hs hF F K W g 𝓛.γ c J h_le_4512 h_le_8422 blo_104) hx
  have hΦ := hf F _ K D W x J u infinite_place_bounds_1 κ₁ S hx0 hk'
  obtain ⟨ν, L, hν, hL'⟩ := hm hM F k s r x V _ S J hk hx0 h_loc_14065.dual hΦ intermediate_field_valuation_condition_holds_3
  exact hp hF hB hBD hQ hP hD hc F K k s r D W T θ y g 𝓛 c x V A J u infinite_place_bounds_1 κ₁ S ν L hk hs0 hK h_loc_10976
    h_loc_15266 hKW hθ hT h_le_8422 hL h_loc_14065 blo_104 hx intermediate_field_valuation_condition_holds_3 (hq F s r g 𝓛 c x V A hL (by omega) h_loc_14065) hk' hν hL'

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 translated_modular_norm
open w_arith.AllDegreesForm_1 w_arith.RelativeForm_1
open w_arith.One (lead row_100)
open AbcStatement_1 (ht)
open Fintype (card)

structure NumberFieldBoundParameters (F : Type) [Field F] [NumberField F] (s r : ℕ) where
  K : ℕ
  D : ℕ
  W : ℕ
  T : ℕ
  y : ℕ
  t : ℕ
  J : ℝ
  x : Fin s ⊕ Fin r → F
  ν : Matrix (Fin s ⊕ Fin r) (Fin s) F
  L : Fin s → ℝ
  u : Bool → F
  infinite_place_bounds_1 : InfinitePlace F → ValuativeRankOneBounds (Fin s ⊕ Fin r)
  κ₁ : FinitePlace F → ValuativeRankOneBounds (Fin s ⊕ Fin r)

structure OrderedIndexShapes (s r : ℕ) (φ : Type) where
  π : ℕ → Fin (s + r) → Fin s ⊕ Fin r
  l₁ : Fin s ⊕ Fin r
  shape : φ → ValuativeRankOneBounds (Fin s ⊕ Fin r)
  order : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)
  cls : ValuativeRankOneBounds (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ

namespace NumberFieldBoundParameters
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : NumberFieldBoundParameters F s r)

def eval_weighted_homogeneous_scale : ℕ := ⌈Real.exp (d.J / (10 * d.K * d.T))⌉₊

def absolute_value_constant : ℝ := Real.log d.eval_weighted_homogeneous_scale

def size (j : ℕ) (k : Fin (s + r)) : ℕ :=
  if h : (k : ℕ) < j ∧ (k : ℕ) < s then
    ⌈(max (d.L ⟨k, h.2⟩) 0 + ((s + r) ^ 2 : ℕ) * Real.log 2) / d.absolute_value_constant⌉₊
  else ⌈((s + r) ^ 2 : ℕ) * Real.log 2 / d.absolute_value_constant⌉₊

def local_derivation_defect (j : ℕ) : ℕ :=
  if s ≤ j then d.y else
    local_derivation_defect (j + 1) + (2 * local_derivation_defect (j + 1) + 1) * (j + 2) + 1 + 11 * (d.K + 1)
termination_by s - j

def first : ℕ := max 1 (Finset.univ.filter fun k : Fin s => d.L k < 2 * d.K * d.J).card

def lower_place_index (j : ℕ) : ℕ := if h : 0 < s + r then d.size j ⟨0, h⟩ else 0

def upper_place_index (j : ℕ) : ℕ := if h : j - 1 < s + r then d.size j ⟨j - 1, h⟩ else 0

def exists_joint_modular_model (j : ℕ) : ℕ :=
  if j = d.first then
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + (d.local_derivation_defect j + 3) * d.lower_place_index j -
      d.T * d.lower_place_index j
  else
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + d.local_derivation_defect j * d.upper_place_index j -
      d.local_derivation_defect (j - 1) * d.upper_place_index j

end NumberFieldBoundParameters

namespace NumberFieldBoundParameters
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : NumberFieldBoundParameters F s r) {φ : Type}

def valuation_comparison_of_linear_forms (π : Fin (s + r) → Fin s ⊕ Fin r) (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  fun l k => if h : (k : ℕ) < j ∧ (k : ℕ) < s then d.ν l ⟨k, h.2⟩ else if l = π k then 1 else 0

def bool_scalar (b : Bool) : F := if b then ((d.eval_weighted_homogeneous_scale : ℕ) : F)⁻¹ else 1

def indexed_valuation_matrix (ch : OrderedIndexShapes s r φ) (κ : ValuativeRankOneBounds (Fin s ⊕ Fin r)) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  valuative_matrix κ (d.u κ.real) * d.valuation_comparison_of_linear_forms (ch.π j) j *
    Matrix.diagonal fun k => d.bool_scalar κ.real ^ d.size j k
end NumberFieldBoundParameters

section Factors
variable {F ι : Type} [Field F] {n : ℕ}

def matrix_factorization_condition (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) (Y : Matrix ι (Fin n) F)
    (B : Matrix (Fin n) (Fin n) F) : Prop :=
  M = Y * B ∧ (∀ i k, k < i → B i k = 0) ∧ (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
    (∀ l i, Quo_100 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (Y l i)) ∧
    (∀ i k, Quo_100 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (B i k)) ∧
    ∀ w : AbsoluteValue F ℝ, (∀ i l, w (One.row_100 M τ i l) ≤ w (lead M τ i.succ)) → ∀ c : ℝ,
      ((2 : ℝ) ^ n ^ 2 ≤ c ∨ 1 ≤ c ∧ IsNonarchimedean w) → (∀ l i, w (Y l i) ≤ 1) ∧
      (∀ k (X : ℝ), (∀ l, w (M l k) ≤ X) → ∀ i, w (B i k) ≤ c * X) ∧
      ∀ τ' j, w (lead M τ' j) ≤ c * w (lead M τ j)

open Classical in
def valuation_cover_of_finite_data (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) :
    Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F :=
  if ∀ i, lead M τ i ≠ 0 then Classical.epsilon fun p => matrix_factorization_condition M τ p.1 p.2 else (M, 1)

def matrix_row_equiv {s r : ℕ} (w : AbsoluteValue F ℝ) (M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F) :
    Fin (s + r) ≃ Fin s ⊕ Fin r :=
  @Classical.epsilon _ ⟨finSumFinEquiv.symm⟩ fun τ =>
    (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.row_100 M τ i l) ≤ w (lead M τ i.succ)
end Factors

namespace NumberFieldBoundParameters
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : NumberFieldBoundParameters F s r) {φ : Type}

def chart_matrix_pair (ch : OrderedIndexShapes s r φ) (f : φ) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F × Matrix (Fin (s + r)) (Fin (s + r)) F :=
  valuation_cover_of_finite_data (d.indexed_valuation_matrix ch (ch.shape f) j) (ch.order f (Fin.ofNat _ j))

def exists_bounded_multiplicities (ch : OrderedIndexShapes s r φ) : SplitIndexSystem s r φ :=
  ⟨d.first, ch.π, d.size, d.local_derivation_defect, d.exists_joint_modular_model, ch.shape, ch.l₁⟩

def specialization_at_marked_point (ch : OrderedIndexShapes s r φ) (e : ℕ) : WeightedLevelRepresentation s r φ F where
  x := d.x
  ν := d.ν
  u := d.u
  v := d.bool_scalar
  u' f l := d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l)
  t f l := d.u (ch.shape f).real ^ (if (ch.shape f).kind = 2 then 1 else 0) /
    (d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l))
  y j f q := match q.1 with
    | some l => if (ch.shape f).kind = 1 ∧ l = (ch.shape f).i₀ then 0
        else (d.chart_matrix_pair ch f j).1 l q.2
    | none => if (ch.shape f).kind = 1 then (d.chart_matrix_pair ch f j).1 (ch.shape f).i₀ q.2 else 0
  b j f q := (d.chart_matrix_pair ch f j).2 q.1 q.2
  β o f := match o with
    | none => d.x ch.l₁ ^ (if 0 ≤ (ch.shape f).e ch.l₁ then e + d.t else e)
    | some j => (∏ l, d.x l) ^ d.D *
        (∏ i : Fin (s + r) with j.val ≤ i.val, (d.chart_matrix_pair ch f j).2 i i) ^
          (d.T - 2 * d.local_derivation_defect j - 1) /
        (d.u (ch.shape f).real ^ (ch.shape f).coordinate_pow_mem_of_homogeneous_system d.D d.W *
          d.bool_scalar (ch.shape f).real ^ d.exists_joint_modular_model j)

def infinite_place_label_1 (ch : OrderedIndexShapes s r φ) (w : InfinitePlace F) : φ :=
  ch.cls (d.infinite_place_bounds_1 w) fun j => matrix_row_equiv w.1 (d.indexed_valuation_matrix ch (d.infinite_place_bounds_1 w) j)

def finite_place_index (ch : OrderedIndexShapes s r φ) (w : FinitePlace F) : φ :=
  ch.cls (d.κ₁ w) fun j => matrix_row_equiv w.1 (d.indexed_valuation_matrix ch (d.κ₁ w) j)
end NumberFieldBoundParameters
end w_arith.FixedDegree_1

end
