module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M76933

@[expose] public section

open Finset

namespace Ari_102

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] {E : Type} [Fintype E]
  [DecidableEq E] {en : E → Bool → V} {A B : E → Type} [∀ e, Fintype (A e)]
  [∀ e, DecidableEq (A e)] [∀ e, Fintype (B e)]
  [∀ e, DecidableEq (B e)] {S : (∀ v, X v) → ℚ}

def vertex_compatible_assignments (en : E → Bool → V) (v : V) (y y' : ∀ e, A e) : Prop :=
  ∀ e b, en e b = v → y e = y' e

instance (en : E → Bool → V) (v : V) (y y' : ∀ e, A e) : Decidable (vertex_compatible_assignments en v y y') := by
  unfold vertex_compatible_assignments; infer_instance

theorem sum_product_incidence_expansion (T : ∀ v, X v → (∀ e, A e) → ℚ) (x : ∀ v, X v) :
    map_sum_bilinear_columns T (eval_section_eq_edge_sum en A) x =
      ∑ y : ∀ e, A e, ∏ v, ∑ w, if vertex_compatible_assignments en v w y then T v (x v) w else 0 := by
  simp only [map_sum_bilinear_columns, eval_section_eq_edge_sum, Fintype.prod_sum, Fintype.prod_ite_zero]
  rw [sum_comm]
  refine Fintype.sum_congr _ _ fun z => ?_
  rw [Fintype.sum_eq_single fun e => z (en e false) e, mul_ite, mul_one, mul_zero]
  · refine if_congr ⟨fun h v e b hb => ?_, fun h e => (h _ e true rfl).symm⟩ rfl rfl
    subst hb; cases b
    exacts [rfl, (h e).symm]
  · exact fun y hy => if_neg fun h => hy (funext fun e => (h _ e false rfl).symm)

theorem tensor_comparison.exists_factorization_of_labels (h : tensor_comparison S (eval_section_eq_edge_sum en A)) : ∃ a : ∀ v, X v → (∀ e, A e) → ℤ,
    (∀ v x y y', vertex_compatible_assignments en v y y' → a v x y = a v x y') ∧
      ∀ x, S x = ∑ y, ∏ v, (a v (x v) y : ℚ) := by
  obtain ⟨T, hT⟩ := h
  refine ⟨fun v x y => ∑ w, if vertex_compatible_assignments en v w y then T v x w else 0,
    fun v x y y' h => sum_congr rfl fun w _ => if_congr ?_ rfl rfl, fun x => ?_⟩
  · exact forall₃_congr fun e b hb => by rw [h e b hb]
  · simp [hT, sum_product_incidence_expansion]

theorem tensor_comparison.tensor_comparison_of_product_expansion [∀ e, Nonempty (A e)] (a : ∀ v, X v → (∀ e, A e) → ℤ)
    (ha : ∀ v x y y', vertex_compatible_assignments en v y y' → a v x y = a v x y')
    (h : ∀ x, S x = ∑ y, ∏ v, (a v (x v) y : ℚ)) :
    tensor_comparison S (eval_section_eq_edge_sum en A) := by
  let y₀ : ∀ e, A e := fun _ => Classical.arbitrary _
  refine ⟨fun v x w => if ∀ e, (∀ b, en e b ≠ v) → w e = y₀ e then a v x w else 0, fun x => ?_⟩
  simp only [h, sum_product_incidence_expansion]
  refine sum_congr rfl fun y _ => prod_congr rfl fun v _ => ?_
  have hw : vertex_compatible_assignments en v (fun e => if ∃ b, en e b = v then y e else y₀ e) y :=
    fun e b hb => if_pos ⟨b, hb⟩
  have h0 : ∀ e, (∀ b, en e b ≠ v) → (if ∃ b, en e b = v then y e else y₀ e) = y₀ e :=
    fun e he => if_neg fun ⟨b, hb⟩ => he b hb
  rw [Fintype.sum_eq_single (fun e => if ∃ b, en e b = v then y e else y₀ e), if_pos hw]
  · dsimp only
    rw [if_pos h0, ha v _ _ _ hw]
  intro w eva_108
  by_cases hs : vertex_compatible_assignments en v w y
  · rw [if_pos hs, if_neg, Int.cast_zero]
    refine fun h0 => eva_108 (funext fun e => ?_)
    split_ifs with he
    · obtain ⟨b, hb⟩ := he; exact hs e b hb
    · exact h0 e fun b hb => he ⟨b, hb⟩
  · rw [if_neg hs]

theorem tensor_comparison.tensor_of_local_factorization [∀ e, Nonempty (A e)] {F : Type} [Fintype F] (loc : F → V)
    (a : ∀ f, X (loc f) → (∀ e, A e) → ℤ)
    (ha : ∀ f x y y', vertex_compatible_assignments en (loc f) y y' → a f x y = a f x y')
    (h : ∀ x, S x = ∑ y, ∏ f, (a f (x (loc f)) y : ℚ)) : tensor_comparison S (eval_section_eq_edge_sum en A) := by
  refine tensor_comparison.tensor_comparison_of_product_expansion (fun v x y => ∏ f, if hf : loc f = v then a f (hf ▸ x) y else 1)
    (fun v x y y' hs => prod_congr rfl fun f _ => ?_) fun x => ?_
  · split_ifs with hf
    · subst hf; exact ha _ _ _ _ hs
    · rfl
  · rw [h]
    refine sum_congr rfl fun y _ => ?_
    simp only [← Int.cast_prod]
    rw [prod_comm]
    exact congrArg _ (prod_congr rfl fun f _ =>
      ((Fintype.prod_eq_single (loc f) fun v wed_100 => dif_neg (Ne.symm wed_100)).trans (dif_pos rfl)).symm)

theorem tensor_comparison_of_card_le_1 {E' : Type} [Fintype E'] [DecidableEq E'] {A : E' → Type}
    [∀ e, Fintype (A e)] [∀ e, DecidableEq (A e)] (r : E' → E)
    (h : ∀ e, ∏ e' with r e' = e, Fintype.card (A e') ≤ Fintype.card (B e)) :
    tensor_comparison (eval_section_eq_edge_sum (fun e' => en (r e')) A) (eval_section_eq_edge_sum en B) := by
  have hφ : ∀ e, Nonempty ((∀ e' : {e' // r e' = e}, A e') ↪ B e) := fun e =>
    Function.Embedding.nonempty_of_card_le <| by
      rw [Fintype.card_pi]
      exact (prod_subtype (univ.filter fun e' => r e' = e) (by simp)
        fun e' => Fintype.card (A e')).symm.trans_le (h e)
  let φ := fun e => (hφ e).some
  refine tensor_comparison.sub' (fun _ z e => φ e fun e' => z e'.1) fun z => ?_
  simp only [eval_section_eq_edge_sum]
  refine if_congr ⟨fun hz e => congrArg (φ e) (funext fun e' => ?_), fun hz e' => ?_⟩ rfl rfl
  · have := hz e'.1
    rwa [e'.2] at this
  · exact congrFun ((φ (r e')).injective (hz (r e'))) ⟨e', rfl⟩

theorem tensor_comparison_eval_section (h : ∀ e, Fintype.card (A e) ≤ Fintype.card (B e)) :
    tensor_comparison (eval_section_eq_edge_sum en A) (eval_section_eq_edge_sum en B) :=
  tensor_comparison_of_card_le_1 id fun e => by simpa [filter_eq'] using h e

abbrev permutation_statistic_condition (en : E → Bool → V) (S : (∀ v, X v) → ℚ) (n : E → ℕ) : Prop :=
  tensor_comparison S (eval_section_eq_edge_sum en fun e => Fin (n e))

variable [∀ v, Fintype (X v)] {n n' : E → ℕ}

theorem permutation_statistic_condition.exists_bounded_local_ideal_expansion [Nonempty V] : permutation_statistic_condition en (0 : (∀ v, X v) → ℚ) n := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨0, fun x => by simp [map_sum_bilinear_columns, prod_eq_zero (mem_univ v)]⟩

theorem permutation_statistic_condition.tendsto_of_flat_valuation_transfer : permutation_statistic_condition en (1 : (∀ v, X v) → ℚ) fun _ => 1 :=
  tensor_comparison.sub' (fun _ _ _ => 0) fun _ => by simp [eval_section_eq_edge_sum]

theorem permutation_statistic_condition.mono (h : permutation_statistic_condition en S n) (hn : ∀ e, n e ≤ n' e) : permutation_statistic_condition en S n' :=
  tensor_comparison.trans h (tensor_comparison_eval_section fun e => by simpa using hn e)

protected theorem permutation_statistic_condition.exists_bounded_integer_kernel_generators {Y : V → Type} [∀ v, Fintype (Y v)] {T : (∀ v, Y v) → ℚ}
    (h : permutation_statistic_condition en S n) (h' : permutation_statistic_condition en T n') : permutation_statistic_condition en (exists_bounded_integer_kernel_generators S T) fun e => n e * n' e :=
  ((tensor_comparison.exists_bounded_integer_kernel_generators h h').trans (tensor_comparison.sub' (fun _ z e => (z.1 e, z.2 e)) fun z => by
    simp only [Ari_102.exists_bounded_integer_kernel_generators, eval_section_eq_edge_sum, Prod.ext_iff, forall_and, ite_zero_mul_ite_zero, mul_one])).trans
    (tensor_comparison_eval_section (A := fun e => Fin (n e) × Fin (n' e)) fun e => by simp)

protected theorem permutation_statistic_condition.family_comparison_of_pointwise {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type}
    [∀ i v, Fintype (X i v)] {S : ∀ i, (∀ v, X i v) → ℚ} {n : ι → E → ℕ}
    (h : ∀ i, permutation_statistic_condition en (S i) (n i)) : permutation_statistic_condition en (family_comparison_of_pointwise S) fun e => ∏ i, n i e :=
  ((tensor_comparison.family_comparison_of_pointwise h).trans (tensor_comparison.sub' (fun _ z e i => z i e) fun z => by
    simp only [family_comparison_of_pointwise, eval_section_eq_edge_sum, Fintype.prod_boole, funext_iff]
    exact if_congr forall_comm rfl rfl)).trans
    (tensor_comparison_eval_section (A := fun e => ∀ i, Fin (n i e)) fun e => by simp)

end Ari_102
