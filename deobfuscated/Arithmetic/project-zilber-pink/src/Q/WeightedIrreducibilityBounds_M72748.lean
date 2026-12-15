module
public import Q.ExistsUniformValuationBoundOfIsAlgebra_M38425

@[expose] public section

namespace FiniteCombinatorics_1
open Finset FiniteModularCombinatorics
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
scoped instance (priority := 100000) h_arg_10724 {ι : Type} {α : ι → Type} [Fintype ι]
    [∀ i, Fintype (α i)] : Fintype (∀ i, α i) :=
  @Pi.instFintype ι α (fun a b => propDecidable (a = b)) _ _

variable {E W : Type} [Field E] [Fintype W] [Inhabited W] {Λ Λ' ι α : Type} {A A' S S' : ℕ}

def linear_transform_condition (A : ℕ) (φ : (Λ → W) → α) : Prop :=
  ∃ s : Finset Λ, #s ≤ A ∧ ∀ x y, (∀ i ∈ s, x i = y i) → φ x = φ y

lemma linear_transform_condition.mono {φ : (Λ → W) → α} (h : linear_transform_condition A φ) (hA : A ≤ A') : linear_transform_condition A' φ :=
  let ⟨s, hs, h⟩ := h; ⟨s, hs.trans hA, h⟩
lemma linear_transform_condition.reindex_bounded_family [Fintype ι] (g : ι → Λ) (ψ : (ι → W) → α) (h : Fintype.card ι ≤ A) :
    linear_transform_condition A fun x => ψ fun i => x (g i) :=
  ⟨univ.image g, card_image_le.trans h, fun x y h => congrArg ψ (funext fun i => h _ (by simp))⟩
lemma linear_transform_condition.tendsto_of_flat_valuation_transfer (i : Λ) (ψ : W → α) : linear_transform_condition 1 fun x => ψ (x i) :=
  linear_transform_condition.reindex_bounded_family (fun _ : Unit => i) (fun y => ψ (y ())) le_rfl
lemma linear_transform_condition.exists_rescaled_parameter_bounds {β γ} {φ : (Λ → W) → α} {ψ : (Λ → W) → β} (h : linear_transform_condition A φ) (h' : linear_transform_condition A' ψ)
    (g : α → β → γ) : linear_transform_condition (A + A') fun x => g (φ x) (ψ x) :=
  let ⟨s, hs, h⟩ := h; let ⟨t, ht, h'⟩ := h'
  ⟨s ∪ t, (card_union_le s t).trans (by omega), fun x y e => congrArg₂ g
    (h x y fun i m => e i (mem_union_left t m)) (h' x y fun i m => e i (mem_union_right s m))⟩
lemma linear_transform_condition.const (a : α) : linear_transform_condition A fun _ : Λ → W => a :=
  ⟨∅, by simp, fun _ _ _ => rfl⟩
lemma linear_transform_condition.exists_complex_lattice_realization (i : Λ) : linear_transform_condition 1 fun x : Λ → W => x i :=
  linear_transform_condition.tendsto_of_flat_valuation_transfer i id

variable {f g : (Λ → W) → E}

variable {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ}
lemma padic_matrix_norm_le_one (h : c ≤ c') : z ^ c ≤ z ^ c' :=
  Nat.pow_le_pow_right (by linarith [hz.out]) h
lemma normalized_inverse_data_add_1 {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a + b ≤ z ^ (c + c' + 1) := by
  have := h.trans (padic_matrix_norm_le_one (Nat.le_add_right c c'))
  have := h'.trans (padic_matrix_norm_le_one (Nat.le_add_left c' c))
  rw [pow_succ]
  nlinarith [hz.out]
lemma int_cast_matrix_mul {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a * b ≤ z ^ (c + c') :=
  pow_add z c c' ▸ Nat.mul_le_mul h h'
lemma le_pow_self (a : ℕ) : a ≤ z ^ a :=
  (Nat.lt_pow_self (by linarith [hz.out])).le

def WeightedIrreducibilityBounds (z c : ℕ) (ι : Type) [Fintype ι] : Prop := Fintype.card ι ≤ z ^ c
lemma WeightedIrreducibilityBounds.algebraic_relation_of_cofinite_specializations (ι : Type) [Fintype ι] : WeightedIrreducibilityBounds z (Fintype.card ι) ι :=
  le_pow_self _
lemma WeightedIrreducibilityBounds.fin : WeightedIrreducibilityBounds z 1 (Fin z) := by
  simp [WeightedIrreducibilityBounds]
lemma WeightedIrreducibilityBounds.witt_filtration_finset_prod [Fintype ι] [Fintype α] (h : WeightedIrreducibilityBounds z c ι) (h' : WeightedIrreducibilityBounds z c' α) :
    WeightedIrreducibilityBounds z (c + c') (ι × α) := by
  simpa [WeightedIrreducibilityBounds] using int_cast_matrix_mul h h'
lemma WeightedIrreducibilityBounds.pol_100 [Fintype ι] [Fintype α] (h : WeightedIrreducibilityBounds z c ι) (h' : WeightedIrreducibilityBounds z c' α) :
    WeightedIrreducibilityBounds z (c + c' + 1) (ι ⊕ α) := by
  simpa [WeightedIrreducibilityBounds] using normalized_inverse_data_add_1 h h'
lemma WeightedIrreducibilityBounds.mono [Fintype ι] (h : WeightedIrreducibilityBounds z c ι) (h' : c ≤ c') : WeightedIrreducibilityBounds z c' ι :=
  h.trans (padic_matrix_norm_le_one h')

end
end FiniteCombinatorics_1
