module

public import P.FlatBoundOfSurjectiveTests_M01965
public import P.ExistsUniformValuationBoundOfIsAlgebra_M87757
import P.TensorPowerEvalEqIte_M99043

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
set_option linter.unusedSectionVars false
variable {V : Type} {satisfies_polynomial_system_1 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (satisfies_polynomial_system_1 v)]
  [∀ v, Fintype (Wo v)]

def extend_label_at {m : ℕ} (q : V → Fin m) (v : V) : V → Fin (m + 1) :=
  fun u => if u = v then (q u).castSucc else (q u).succ

abbrev IndependentTriple (V : Type) [DecidableEq V] (m : ℕ) : Type :=
  {s : (V → Fin (m + 1)) × V // ¬ ∃ q : V → Fin m, extend_label_at q s.2 = s.1}

def indexed_block_value (y : V → double_block_equiv) {m : ℕ} (s : (V → Fin (m + 1)) × V) : double_block_equiv :=
  ∑ u, ((s.1 u : ℕ) : ℝ) • y u + y s.2

def independent_triple_family (T : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ) (m R : ℕ) :
    Inv_100 (V → Fin m) ((∀ v, satisfies_polynomial_system_1 v) × Fin R) (∀ v, Wo v) (IndependentTriple V m)
      fun s => satisfies_polynomial_system_1 s.1.2 × Wo s.1.2 :=
  fun z w x => ∏ t : V → Fin (m + 1), T fun v =>
    if h : ∃ q : V → Fin m, extend_label_at q v = t then ((z h.choose).1 v, w h.choose v)
    else x ⟨(t, v), h⟩

theorem extend_label_injective {m : ℕ} (v : V) : Function.Injective fun q : V → Fin m => extend_label_at q v :=
  fun q q' h => funext fun u => by
    have := congrFun h u
    by_cases hu : u = v <;> simpa [extend_label_at, hu] using this

instance [Nonempty V] (m : ℕ) : Nonempty (IndependentTriple V m) :=
  ⟨⟨(fun _ => Fin.last m, Classical.arbitrary V), fun ⟨q, hq⟩ => by
    simpa [extend_label_at, (Fin.castSucc_lt_last _).ne] using congrFun hq (Classical.arbitrary V)⟩⟩

theorem tuple_card_mul_le (m : ℕ) :
    Fintype.card (IndependentTriple V m) * (m + 1) ≤ Fintype.card V ^ 2 * (m + 1) ^ Fintype.card V := by
  choose u hu using fun s : IndependentTriple V m => show ∃ u, s.1.1 u = if u = s.1.2 then Fin.last m else 0 by
    by_contra h
    push_neg at h
    choose q hq using fun u =>
      show ∃ j : Fin m, (if u = s.1.2 then j.castSucc else j.succ) = s.1.1 u by
      have := h u
      split_ifs at this ⊢ <;> simpa [Fin.exists_castSucc_eq, Fin.exists_succ_eq]
    exact s.2 ⟨q, funext hq⟩
  have := Fintype.card_le_of_injective (fun p : IndependentTriple V m × Fin (m + 1) =>
    ((p.1.1.2, u p.1), Function.update p.1.1.1 (u p.1) p.2)) fun ⟨s, j⟩ ⟨s', j'⟩ h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨wed_100, hus⟩, ht⟩ := h
    rw [hus] at ht
    refine Prod.ext (Subtype.ext (Prod.ext (funext fun w => ?_) wed_100))
      (by simpa using congrFun ht (u s'))
    by_cases hw : w = u s'
    · have h1 := hu s
      rw [hus, wed_100] at h1
      rw [hw, h1, hu]
    · simpa [hw] using congrFun ht w
  simpa [sq] using this

theorem norm_indexed_block_value_le (y : V → double_block_equiv) {m : ℕ} (s : (V → Fin (m + 1)) × V) :
    ‖indexed_block_value y s‖ ≤ (m + 1) * ∑ u, ‖y u‖ := by
  rw [indexed_block_value, add_mul, one_mul, mul_sum]
  refine norm_add_le_of_le (norm_sum_le_of_le _ fun u _ => ?_)
    (single_le_sum (f := fun u => ‖y u‖) (fun _ _ => norm_nonneg _) (mem_univ _))
  rw [norm_smul, Real.norm_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (s.1 u).is_le) (norm_nonneg _)

section h_arg_650
open FiniteProduct
variable {m : ℕ} {A : Type} [Fintype A] [DecidableEq A] {node : A → V → Fin m}

private def classify_independent_triple (node : A → V → Fin m) (t : V → Fin (m + 1)) (p : V × node_fiber_index node) :
    IndependentTriple V m ⊕ A :=
  if h : ∃ q : V → Fin m, extend_label_at q p.1 = t then .inr (p.2 h.choose) else .inl ⟨(t, p.1), h⟩

private theorem extend_label_at_apply (q : V → Fin m) (v : V) (a : node_fiber_index node) :
    classify_independent_triple node (extend_label_at q v) (v, a) = .inr (a q) := by
  have h : ∃ q', extend_label_at q' v = extend_label_at q v := ⟨q, rfl⟩
  simp only [classify_independent_triple, dif_pos h]
  exact congrArg (fun b => Sum.inr (a b).1) (extend_label_injective v h.choose_spec)

open Classical in
private theorem siegel_node_weight_eq_ite {B Z W P : Type} {X : P → Type} [Fintype B] [DecidableEq B]
    [Fintype Z] [Fintype W] (S : Inv_100 B Z W P X) {node : A → B} (a₀ : node_fiber_index node)
    (x : ∀ p, transformed_pair_mem X (fun _ : A => Z × W) p) :
    S.siegel_node_weight node x = if ∀ b a, node a = b → x (.inr a) = x (.inr (a₀ b)) then
      S (fun b => (x (.inr (a₀ b))).1) (fun b => (x (.inr (a₀ b))).2) fun v => x (.inl v)
    else 0 := by
  rw [Inv_100.siegel_node_weight, ← Fintype.sum_prod_type',
    Fintype.sum_eq_single ((fun b => (x (.inr (a₀ b))).1), fun b => (x (.inr (a₀ b))).2)]
  · congr 1
    exact propext
      ⟨fun h b a ha => by subst ha; simpa using h a, fun h a => by simpa using h _ a rfl⟩
  · rintro ⟨z, w⟩ eva_108
    refine if_neg fun h => eva_108 ?_
    simp only [h, (a₀ _).2]

private theorem based_comparison_of_pointwise_family (T : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ) (R : ℕ)
    (hn : Function.Surjective node) :
    BasedComparisonFamily (exists_bounded_integer_kernel_generators (family_comparison_of_pointwise (X := fun _ _ => ∀ v, satisfies_polynomial_system_1 v × Wo v) fun t => rational_functional_value (classify_independent_triple node t) T)
      (family_comparison_of_pointwise (X := fun _ _ => Fin R) fun q => finite_product_integrality (({a | node a = q} : Finset A).map .inr)))
      ((independent_triple_family T m R).siegel_node_weight node) := by
  obtain ⟨a₀⟩ := nonempty_of_surjective_node hn
  have ha₀ b : node (a₀ b : A) = b := (a₀ b).2
  refine BasedComparisonFamily.sub' (fun
    | .inl s => fun x => x.1 s.1.1 s.1.2
    | .inr a => fun x => ((fun v => (x.1 (extend_label_at (node a) v) v).1, x.2 (node a)),
        fun v => (x.1 (extend_label_at (node a) v) v).2)) fun x => ?_
  rw [siegel_node_weight_eq_ite _ a₀]
  simp only [exists_bounded_integer_kernel_generators, family_comparison_of_pointwise]
  split_ifs with hP
  · refine Eq.trans ?_ (mul_one _)
    congr 1
    · simp only [independent_triple_family]
      refine prod_congr rfl fun t _ => ?_
      rw [rational_functional_value, tensor_power_eval_eq_ite T a₀, if_pos]
      · congr 1
        funext v
        by_cases h : ∃ q, extend_label_at q v = t
        · rw [classify_independent_triple, dif_pos h, dif_pos h]
          simp [ha₀, h.choose_spec]
        · rw [classify_independent_triple, dif_neg h, dif_neg h]
      · intro v a
        by_cases h : ∃ q, extend_label_at q v = t
        · obtain ⟨q, rfl⟩ := h
          have := hP q (a q) (a q).2
          simp only [Prod.mk.injEq, funext_iff, extend_label_at_apply, (a q).2, ha₀] at this ⊢
          exact Prod.ext (this.1.1 v) (this.2 v)
        · simp [classify_independent_triple, dif_neg h]
    · refine prod_eq_one fun q _ => ?_
      rw [finite_product_integrality, if_pos]
      simp only [Finset.mem_map, Finset.mem_filter, mem_univ, true_and,
        Function.Embedding.inr_apply]
      rintro _ ⟨a, rfl, rfl⟩ _ ⟨a', ha', rfl⟩
      have h1 := hP _ a rfl
      have h2 := hP _ a' ha'
      simp only [Prod.mk.injEq, ha₀, ha'] at h1 h2
      rw [h1.1.2, h2.1.2]
  ·
    push_neg at hP
    obtain ⟨_, a, rfl, eva_108⟩ := hP
    by_cases wed_100 : ∀ v, (x (.inr a)).1 (extend_label_at (node a) v) v =
      (x (.inr (a₀ (node a)))).1 (extend_label_at (node a) v) v
    · refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (node a)) ?_)
      rw [finite_product_integrality, if_neg]
      intro h
      have hl := h (.inr a) (by simp) (.inr (a₀ (node a))) (by simp [ha₀])
      exact eva_108 (by simp [ha₀, wed_100, hl])
    · push_neg at wed_100
      obtain ⟨v, wed_100⟩ := wed_100
      refine mul_eq_zero_of_left (prod_eq_zero (mem_univ (extend_label_at (node a) v)) ?_) _
      rw [rational_functional_value, tensor_power_eval_eq_ite T a₀, if_neg]
      intro h
      exact wed_100 (by simpa [extend_label_at_apply] using h v (Function.update a₀ (node a) ⟨a, rfl⟩))

private theorem sum_tensor_value (G : Flat) {T : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ} (h0 : T ≠ 0) (R : ℕ)
    [Nonempty (Fin R)] (hn : Function.Surjective node) (y : IndependentTriple V m → double_block_equiv) (pos : A → double_block_equiv) :
    ∑ t, G.val (is_term_eval_section (tensor_power_eval T (node_fiber_index node)) (Sum.elim y pos ∘ classify_independent_triple node t)) +
      (∑ q, witt_lift_binary_variable_weight (recursive_specialization node pos q)) * Real.log R ≤
        G.val (is_term_eval_section ((independent_triple_family T m R).siegel_node_weight node) (Sum.elim y pos)) := by
  haveI := nonempty_of_surjective_node hn
  have h1 t : rational_functional_value (classify_independent_triple node t) T ≠ 0 := rational_functional_ne_zero _ h0
  have h2 q :
      finite_product_integrality (V := IndependentTriple V m ⊕ A) (A := Fin R) (({a | node a = q} : Finset A).map .inr) ≠ 0 :=
    finite_assignment_bound _
  refine le_trans ?_
    (G.mono _ _ _ (based_comparison_of_pointwise_family T R hn) (siegel_product_ne_zero (product_form_ne_zero h1) (product_form_ne_zero h2)))
  rw [G.mul _ _ _ (product_form_ne_zero h1) (product_form_ne_zero h2), G.family_comparison_of_pointwise _ h1, G.family_comparison_of_pointwise _ h2, sum_mul]
  exact add_le_add (sum_le_sum fun t _ => tensor_pullback_le G.toMonotoneTensorFunctional _ T _)
    (sum_congr rfl fun q _ => by rw [fiber_value_bound G hn, Fintype.card_fin]).le

private theorem indexed_block_sum_sub (y : V → double_block_equiv) (pos : A → double_block_equiv) (p : V × node_fiber_index node) :
    ∑ t, (Sum.elim (fun s : IndependentTriple V m => indexed_block_value y s.1) pos (classify_independent_triple node t p) -
      indexed_block_value y (t, p.1)) =
      ∑ q, pos (p.2 q) - ∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u := by
  obtain ⟨v, a⟩ := p
  rw [← sum_sub_distrib]
  refine (Fintype.sum_of_injective _ (extend_label_injective v) _ _ (fun t ht => ?_) fun q => ?_).symm
  · simp [classify_independent_triple, fun q => mt (⟨q, ·⟩) ht]
  have e u : ((extend_label_at q v u : ℕ) : ℝ) • y u =
      ((q u : ℕ) + 1 : ℝ) • y u - if u = v then y u else 0 := by
    by_cases hu : u = v <;> simp [extend_label_at, hu, add_smul]
  simp [extend_label_at_apply, indexed_block_value, e, sum_sub_distrib]

private theorem tensor_value_estimate (G : Flat) {T : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ} (y : V → double_block_equiv) {c : ℝ}
    (h_loc_3150 : differential_order_condition G T y c) (hn : Function.Surjective node) (pos : A → double_block_equiv) :
    (m + 1) ^ Fintype.card V * G.val (is_term_eval_section T y) + (∑ q, witt_lift_binary_variable_weight (recursive_specialization node pos q)) * c ≤ ∑ t,
      G.val (is_term_eval_section (tensor_power_eval T (node_fiber_index node))
        (Sum.elim (fun s => indexed_block_value y s.1) pos ∘ classify_independent_triple node t)) := by
  haveI := nonempty_of_surjective_node hn
  set N : ℝ := (m + 1) ^ Fintype.card V with h_loc_1758
  have hN : 0 < N := by positivity
  set P : double_block_equiv := ∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u with hP
  have h1 := h_loc_3150 (node_fiber_index node) fun a => N⁻¹ • (∑ q, pos (a q) - P)
  have hk : Flat.half_support_integral (fun a : node_fiber_index node => N⁻¹ • (∑ q, pos (a q) - P)) =
      N⁻¹ * ∑ q, witt_lift_binary_variable_weight (recursive_specialization node pos q) := by
    simp_rw [smul_sub, sub_eq_add_neg]
    rw [half_support_integral_translate, half_support_integral_smul _ (inv_nonneg.2 hN.le), half_support_sum hn]
  have hc : (Fintype.card (V → Fin (m + 1)) : ℝ) = N := by simp [h_loc_1758]
  have h2 := average_value_bound G (tensor_power_eval T (node_fiber_index node))
    (fun t => Sum.elim (fun s : IndependentTriple V m => indexed_block_value y s.1) pos ∘ classify_independent_triple node t)
    (fun t => ∑ u, ((t u : ℕ) : ℝ) • y u) (fun p => y p.1 + N⁻¹ • (∑ q, pos (p.2 q) - P))
    fun p => by
      have e := indexed_block_sum_sub y pos p
      simp only [Function.comp, indexed_block_value, sub_add_eq_sub_sub, sum_sub_distrib, sum_const,
        card_univ, ← Nat.cast_smul_eq_nsmul ℝ, hc] at e ⊢
      rw [smul_add, smul_smul, mul_inv_cancel₀ hN.ne', one_smul, hP, ← e]
      abel
  rw [hk] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hN.le
  rw [mul_add, mul_left_comm, mul_inv_cancel_left₀ hN.ne'] at h3
  rw [hc] at h2
  linarith

end h_arg_650

theorem flat_differential_order_estimate (G : Flat) [Nonempty V] {T : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ} (h0 : T ≠ 0) (y : V → double_block_equiv)
    {c : ℝ} (h_loc_3150 : differential_order_condition G T y c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ ((independent_triple_family T m R).exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ ≠ 0 ∧
      ν * ((m + 1) ^ Fintype.card V * G.val (is_term_eval_section T y) - ε) ≤
        G.val (is_term_eval_section (((independent_triple_family T m R).exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ) fun s => indexed_block_value y s.1) := by
  haveI : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  have h_loc_23187 : independent_triple_family T m R ≠ 0 := fun h => hx₀ <| by
    obtain ⟨t, -, ht⟩ := prod_eq_zero_iff.1 (congrFun (congrFun (congrFun h
      fun _ => (fun v => (x₀ v).1, ⟨0, hR⟩)) fun _ v => (x₀ v).2) fun s => x₀ s.1.2)
    convert ht using 2
    funext v
    split_ifs <;> rfl
  refine flat_bound_of_surjective_tests G h_loc_23187 _ _ (fun A _ _ node pos hn => ?_) hε
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun v _ =>
    Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨(x₀ v).2⟩).ne']
  have h_le_3214 : 0 ≤ ∑ b, witt_lift_binary_variable_weight (recursive_specialization node pos b) :=
    sum_nonneg fun b _ => bounded_set_functional_nonneg ((Set.toFinite {a | node a = b}).image pos).isBounded
  linarith [tensor_value_estimate G y h_loc_3150 hn pos, sum_tensor_value G h0 R hn (fun s => indexed_block_value y s.1) pos,
    mul_le_mul_of_nonneg_left hc h_le_3214]

end Ari_102.FiniteConfigurations
