module

public import P.SmoothHomogeneousPresentation_M15920

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_10
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ReductionMeasure

theorem sum_add_eq_of_eq_off {α : Type*} [DecidableEq α] {s : Finset α} {a : α} (ha : a ∈ s) (u w : α → ℕ)
    (h : ∀ x ∈ s, x ≠ a → u x = w x) : ∑ x ∈ s, u x + w a = ∑ x ∈ s, w x + u a := by
  rw [← Finset.add_sum_erase s u ha, ← Finset.add_sum_erase s w ha,
    Finset.sum_congr rfl fun x hx => h x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)]
  ring

open Classical in
theorem sum_update_add_old_1 (E : BlowupSequenceOpenCover L) (g : PolynomialListBounds L) (τ : L ≃ₐ[ℚ] L) (j : ℕ) (hj : j < E.preserves_product_and_polynomial) (v : ℕ) :
    E.lie_word_functional_of_graph_condition (Function.update g τ (Function.update (g τ) j v)) + g τ j = E.lie_word_functional_of_graph_condition g + v := by
  have hout := sum_add_eq_of_eq_off (Finset.mem_univ τ)
    (fun τ' => ∑ j' ∈ Finset.range E.preserves_product_and_polynomial, Function.update g τ (Function.update (g τ) j v) τ' j')
    (fun τ' => ∑ j' ∈ Finset.range E.preserves_product_and_polynomial, g τ' j') (fun x _ hx => by simp only [Function.update_of_ne hx])
  have combine_arithmetic_bounds := sum_add_eq_of_eq_off (Finset.mem_range.mpr hj) (fun j' => Function.update (g τ) j v j')
    (fun j' => g τ j') (fun x _ hx => by simp only [Function.update_of_ne hx])
  simp only [Function.update_self] at hout combine_arithmetic_bounds
  unfold ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.lie_word_functional_of_graph_condition
  omega

open Classical in
theorem exists_polynomial_data_extension (E : BlowupSequenceOpenCover L) (m : ℕ) : ∀ (n : ℕ) (f : PolynomialListBounds L), (∀ τ j, f τ j ≤ m) →
    E.lie_word_functional_of_graph_condition f = n → ∃ F : ℕ → PolynomialListBounds L, E.filtered_submodule_condition m n F ∧ ∀ τ, ∀ j < E.preserves_product_and_polynomial, F n τ j = f τ j := by
  intro n
  induction n with
  | zero =>
    intro f _ h_le_3987
    refine ⟨fun _ => 0, ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ _ => Nat.zero_le _⟩, ?_⟩
    intro τ j hj
    unfold ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.lie_word_functional_of_graph_condition at h_le_3987
    have h1 := (Finset.sum_eq_zero_iff.mp h_le_3987) τ (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff.mp h1) j (Finset.mem_range.mpr hj)
    rw [h2]
    rfl
  | succ n ih =>
    intro f hf h_le_3987
    obtain ⟨τ, j, hj, hpos⟩ : ∃ τ j, j < E.preserves_product_and_polynomial ∧ 0 < f τ j := by
      by_contra eva_108
      push_neg at eva_108
      have h0 : E.lie_word_functional_of_graph_condition f = 0 := by
        unfold ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.lie_word_functional_of_graph_condition
        exact Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun j hj =>
          Nat.le_zero.mp (eva_108 τ j (Finset.mem_range.mp hj))
      omega
    have hlo_102 := sum_update_add_old_1 E f τ j hj (f τ j - 1)
    obtain ⟨f', hf'⟩ : ∃ f' : PolynomialListBounds L, f' = Function.update f τ (Function.update (f τ) j (f τ j - 1)) := ⟨_, rfl⟩
    rw [← hf'] at hlo_102
    have h_le_4256 : E.lie_word_functional_of_graph_condition f' = n := by omega
    have com_102 : ∀ τ' j', f' τ' j' = if τ' = τ ∧ j' = j then f τ j - 1 else f τ' j' := by
      intro τ' j'
      rw [hf']
      by_cases h1 : τ' = τ
      · subst h1
        by_cases h2 : j' = j
        · subst h2; simp
        · simp [h2]
      · simp [h1]
    have h_le_497 : ∀ τ' j', f' τ' j' ≤ m := by
      intro τ' j'
      rw [com_102]
      split_ifs with h
      · have := hf τ j; omega
      · exact hf τ' j'
    obtain ⟨F', hC, hA⟩ := ih f' h_le_497 h_le_4256
    have hnext : ∀ τ' j', Function.update (F' n) τ (Function.update (F' n τ) j (F' n τ j + 1)) τ' j' =
        if τ' = τ ∧ j' = j then F' n τ j + 1 else F' n τ' j' := by
      intro τ' j'
      by_cases h1 : τ' = τ
      · subst h1
        by_cases h2 : j' = j
        · subst h2; simp
        · simp [h2]
      · simp [h1]
    refine ⟨fun i => if i ≤ n then F' i else
      Function.update (F' n) τ (Function.update (F' n τ) j (F' n τ j + 1)), ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [Nat.zero_le, if_true]
      exact hC.1
    · intro i hi
      by_cases combine_arithmetic_bounds : i < n
      · obtain ⟨τ', j', hj', heq⟩ := hC.2.1 i combine_arithmetic_bounds
        refine ⟨τ', j', hj', ?_⟩
        simp only [show i + 1 ≤ n from combine_arithmetic_bounds, show i ≤ n from combine_arithmetic_bounds.le, if_true]
        exact heq
      · obtain rfl : i = n := by omega
        refine ⟨τ, j, hj, ?_⟩
        simp only [if_neg (Nat.not_succ_le_self i), if_pos (le_refl i)]
    · intro i hi τ' j'
      by_cases combine_arithmetic_bounds : i ≤ n
      · simp only [combine_arithmetic_bounds, if_true]
        exact hC.2.2 i combine_arithmetic_bounds τ' j'
      · simp only [combine_arithmetic_bounds, if_false]
        rw [hnext]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          have h3 := hA τ' j' hj
          rw [com_102, if_pos ⟨rfl, rfl⟩] at h3
          have := hf τ' j'
          omega
        · exact hC.2.2 n le_rfl τ' j'
    · intro τ' j' hj'
      simp only [if_neg (Nat.not_succ_le_self n)]
      rw [hnext]
      have h3 := hA τ' j' hj'
      rw [com_102] at h3
      split_ifs at h3 ⊢ with h
      · obtain ⟨rfl, rfl⟩ := h
        omega
      · exact h3

end ReductionMeasure

theorem exists_bounded_matrix_chain (E : BlowupSequenceOpenCover L) (m : ℕ) (f : PolynomialListBounds L) (hf : ∀ τ j, f τ j ≤ m) :
    ∃ F : ℕ → PolynomialListBounds L, E.filtered_submodule_condition m (E.lie_word_functional_of_graph_condition f) F ∧ ∀ τ, ∀ j < E.preserves_product_and_polynomial, F (E.lie_word_functional_of_graph_condition f) τ j = f τ j :=
  ReductionMeasure.exists_polynomial_data_extension E m _ f hf rfl

theorem cls_eq_of_eventually_eq (E : BlowupSequenceOpenCover L) {f g : PolynomialListBounds L} (h : ∀ τ, ∀ j < E.preserves_product_and_polynomial, f τ j = g τ j) : E.exists_multiple_of_eigenvalue_mem f = E.exists_multiple_of_eigenvalue_mem g := by
  funext τ k μ
  unfold ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem
  exact Finset.sum_congr rfl fun j hj => by rw [h τ j (Finset.mem_range.mp hj)]

theorem compatible_polynomial_bounds_congr (E : BlowupSequenceOpenCover L) {f g f' g' : PolynomialListBounds L} (h : ∀ τ, ∀ j < E.preserves_product_and_polynomial, f τ j = g τ j)
    (h' : ∀ τ, ∀ j < E.preserves_product_and_polynomial, f' τ j = g' τ j) (hT : E.compatible_polynomial_bounds f f') : E.compatible_polynomial_bounds g g' := by
  intro x y hx hy h1 h2
  exact hT x y hx hy (by rwa [h x.1 x.2 hx]) (by rwa [h' y.1 y.2 hy])

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_10

end
