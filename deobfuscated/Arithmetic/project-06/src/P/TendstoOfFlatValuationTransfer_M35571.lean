module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M76933

@[expose] public section

open Finset

namespace Ari_102

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] {E : Type} [Fintype E] [DecidableEq E]
  {en : E → Bool → V} {A B : E → Type} [∀ e, Fintype (A e)] [∀ e, DecidableEq (A e)] [∀ e, Fintype (B e)]
  [∀ e, DecidableEq (B e)] {S : (∀ v, X v) → ℚ}

def vertex_compatible_assignments (en : E → Bool → V) (v : V) (y y' : ∀ e, A e) : Prop := ∀ e b, en e b = v → y e = y' e

instance (en : E → Bool → V) (v : V) (y y' : ∀ e, A e) : Decidable (vertex_compatible_assignments en v y y') := by
  unfold vertex_compatible_assignments; infer_instance

theorem sum_product_incidence_expansion (T : ∀ v, X v → (∀ e, A e) → ℚ) (x : ∀ v, X v) :
    map_sum_bilinear_columns T (eval_section_eq_edge_sum en A) x = ∑ y : ∀ e, A e, ∏ v, ∑ w, if vertex_compatible_assignments en v w y then T v (x v) w else 0 := by
  simp only [map_sum_bilinear_columns, prod_univ_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp only [prod_ite_zero, mem_univ, true_imp_iff]
  rw [Fintype.sum_eq_single fun e => z (en e false) e]
  · have : (∀ v, vertex_compatible_assignments en v (z v) fun e => z (en e false) e) ↔ ∀ e, z (en e false) e = z (en e true) e := by
      refine ⟨fun h e => (h _ e true rfl).symm, ?_⟩
      rintro h _ e (_ | _) rfl
      exacts [rfl, (h e).symm]
    simp [eval_section_eq_edge_sum, this]
  · intro y hy
    exact ite_eq_right fun h => hy (funext fun e => (h _ e false rfl).symm)

theorem tensor_comparison.exists_factorization_of_labels (h : tensor_comparison S (eval_section_eq_edge_sum en A)) : ∃ a : ∀ v, X v → (∀ e, A e) → ℤ,
    (∀ v x y y', vertex_compatible_assignments en v y y' → a v x y = a v x y') ∧ ∀ x, S x = ∑ y, ∏ v, (a v (x v) y : ℚ) := by
  obtain ⟨T, hT⟩ := h
  refine ⟨fun v x y => ∑ w, if vertex_compatible_assignments en v w y then T v x w else 0, fun v x y y' h => ?_, fun x => ?_⟩
  · refine sum_congr rfl fun w _ => if_congr ?_ rfl rfl
    exact forall₃_congr fun e b he => by rw [h e b he]
  · simp only [hT, sum_product_incidence_expansion, Int.cast_sum, Int.cast_ite, Int.cast_zero]

theorem tensor_comparison.tensor_comparison_of_product_expansion [∀ e, Nonempty (A e)] (a : ∀ v, X v → (∀ e, A e) → ℤ)
    (ha : ∀ v x y y', vertex_compatible_assignments en v y y' → a v x y = a v x y') (h : ∀ x, S x = ∑ y, ∏ v, (a v (x v) y : ℚ)) :
    tensor_comparison S (eval_section_eq_edge_sum en A) := by
  obtain ⟨y₀⟩ : Nonempty (∀ e, A e) := inferInstance
  refine ⟨fun v x w => if ∀ e, (∀ b, en e b ≠ v) → w e = y₀ e then a v x w else 0, fun x => ?_⟩
  rw [h, sum_product_incidence_expansion]
  refine sum_congr rfl fun y _ => prod_congr rfl fun v _ => ?_
  beta_reduce
  have hs : vertex_compatible_assignments en v (fun e => if ∀ b, en e b ≠ v then y₀ e else y e) y :=
    fun e b he => ite_eq_right fun h => h b he
  rw [Fintype.sum_eq_single fun e => if ∀ b, en e b ≠ v then y₀ e else y e]
  · rw [ite_eq_left hs, ite_eq_left fun e he => ite_eq_left he, ha v _ _ _ hs]
  · intro w hw
    split_ifs with h1 h2
    · refine absurd (funext fun e => ?_) hw
      split_ifs with he
      · exact h2 e he
      · push Not at he
        exact he.elim (h1 e)
    · simp
    · rfl

theorem tensor_comparison.tensor_of_local_factorization [∀ e, Nonempty (A e)] {F : Type} [Fintype F] (loc : F → V)
    (a : ∀ f, X (loc f) → (∀ e, A e) → ℤ) (ha : ∀ f x y y', vertex_compatible_assignments en (loc f) y y' → a f x y = a f x y')
    (h : ∀ x, S x = ∑ y, ∏ f, (a f (x (loc f)) y : ℚ)) : tensor_comparison S (eval_section_eq_edge_sum en A) := by
  refine tensor_comparison.tensor_comparison_of_product_expansion (fun v x y => ∏ f, if hf : loc f = v then a f (hf ▸ x) y else 1)
    (fun v x y y' hy => prod_congr rfl fun f _ => ?_) fun x => ?_
  · split_ifs with hf
    · subst hf
      exact ha f _ _ _ hy
    · rfl
  · rw [h]
    refine sum_congr rfl fun y _ => ?_
    simp only [← Int.cast_prod]
    rw [prod_comm]
    refine congrArg _ (prod_congr rfl fun f _ => ?_)
    rw [Fintype.prod_eq_single (loc f)]
    · simp
    · exact fun v wed_100 => dite_eq_right wed_100.symm

theorem tensor_comparison_of_card_le_1 {E' : Type} [Fintype E'] [DecidableEq E'] {A : E' → Type} [∀ e, Fintype (A e)]
    [∀ e, DecidableEq (A e)] (r : E' → E)
    (h : ∀ e, ∏ e' with r e' = e, Fintype.card (A e') ≤ Fintype.card (B e)) :
    tensor_comparison (eval_section_eq_edge_sum (fun e' => en (r e')) A) (eval_section_eq_edge_sum en B) := by
  have hι : ∀ e, Nonempty ((∀ e' : {e' // r e' = e}, A e') ↪ B e) := fun e => by
    refine Function.Embedding.nonempty_of_card_le (le_of_eq_of_le ?_ (h e))
    rw [Fintype.card_pi, prod_subtype (F := inferInstance) (p := fun e' => r e' = e) _ (by simp)]
  obtain ⟨ι⟩ : Nonempty (∀ e, (∀ e' : {e' // r e' = e}, A e') ↪ B e) := inferInstance
  refine tensor_comparison.sub' (fun _ z e => ι e fun e' => z e') fun z => if_congr ?_ rfl rfl
  simp only [EmbeddingLike.apply_eq_iff_eq, funext_iff]
  exact ⟨fun h e e' => by have := h e'; rwa [e'.2] at this, fun h e' => h _ ⟨e', rfl⟩⟩

theorem tensor_comparison_eval_section (h : ∀ e, Fintype.card (A e) ≤ Fintype.card (B e)) : tensor_comparison (eval_section_eq_edge_sum en A) (eval_section_eq_edge_sum en B) :=
  tensor_comparison_of_card_le_1 id fun e => by simpa [filter_eq'] using h e

abbrev permutation_statistic_condition (en : E → Bool → V) (S : (∀ v, X v) → ℚ) (n : E → ℕ) : Prop :=
  tensor_comparison S (eval_section_eq_edge_sum en fun e => Fin (n e))

variable [∀ v, Fintype (X v)] {n n' : E → ℕ}

theorem permutation_statistic_condition.exists_bounded_local_ideal_expansion [Nonempty V] : permutation_statistic_condition en (0 : (∀ v, X v) → ℚ) n :=
  ⟨fun _ _ _ => 0, fun _ => by simp [map_sum_bilinear_columns]⟩

theorem permutation_statistic_condition.tendsto_of_flat_valuation_transfer : permutation_statistic_condition en (1 : (∀ v, X v) → ℚ) fun _ => 1 :=
  tensor_comparison.sub' (fun _ _ _ => 0) fun _ => by simp [eval_section_eq_edge_sum]

theorem permutation_statistic_condition.mono (h : permutation_statistic_condition en S n) (hn : ∀ e, n e ≤ n' e) : permutation_statistic_condition en S n' :=
  h.trans (tensor_comparison_eval_section (by simpa using hn))

protected theorem permutation_statistic_condition.exists_bounded_integer_kernel_generators {Y : V → Type} [∀ v, Fintype (Y v)] {T : (∀ v, Y v) → ℚ} (h : permutation_statistic_condition en S n)
    (h' : permutation_statistic_condition en T n') : permutation_statistic_condition en (exists_bounded_integer_kernel_generators S T) fun e => n e * n' e := by
  have h1 : tensor_comparison (exists_bounded_integer_kernel_generators (eval_section_eq_edge_sum en fun e => Fin (n e)) (eval_section_eq_edge_sum en fun e => Fin (n' e)))
      (eval_section_eq_edge_sum en fun e => Fin (n e) × Fin (n' e)) :=
    tensor_comparison.sub' (fun _ z e => (z.1 e, z.2 e)) fun z => by
      simp only [exists_bounded_integer_kernel_generators, eval_section_eq_edge_sum, Prod.mk.injEq, forall_and, ite_and, ite_mul, one_mul, zero_mul]
  exact ((tensor_comparison.exists_bounded_integer_kernel_generators h h').trans h1).trans (tensor_comparison_eval_section (by simp))

protected theorem permutation_statistic_condition.family_comparison_of_pointwise {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {n : ι → E → ℕ} (h : ∀ i, permutation_statistic_condition en (S i) (n i)) :
    permutation_statistic_condition en (family_comparison_of_pointwise S) fun e => ∏ i, n i e := by
  have h1 : tensor_comparison (family_comparison_of_pointwise fun i => eval_section_eq_edge_sum en fun e => Fin (n i e)) (eval_section_eq_edge_sum en fun e => ∀ i, Fin (n i e)) :=
    tensor_comparison.sub' (fun _ z e i => z i e) fun z => by
      simp only [family_comparison_of_pointwise, eval_section_eq_edge_sum, prod_ite_zero, mem_univ, true_imp_iff, prod_const_one, funext_iff]
      exact if_congr forall_comm rfl rfl
  exact ((tensor_comparison.family_comparison_of_pointwise h).trans h1).trans (tensor_comparison_eval_section (by simp))

end Ari_102
