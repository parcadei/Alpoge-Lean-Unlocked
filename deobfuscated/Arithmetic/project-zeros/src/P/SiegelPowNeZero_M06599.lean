module

public import P.NonnegOfInvariantApproximation_M05191

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteCounting_1
variable {B Z W V A M Q : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A] [Fintype M]
  {T : Inv_100 B Z W V X}

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem siegel_pow_ne_zero (h0 : T ≠ 0) (n : ℕ) : T.exists_uniform_valuation_bound_of_is_algebraic n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  exact Function.ne_iff.2 ⟨_, Function.ne_iff.2 ⟨_, Function.ne_iff.2 ⟨_,
    prod_ne_zero_iff.2 fun _ _ => hx⟩⟩⟩

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
open Classical in
theorem family_estimate_eq_sum (T : Inv_100 B Z W V X) (node : A → B) (analytic_polynomial_bound_3 : B → Finset M)
    (u : B → Z × M → W) (θ : B → Z × M → ℚ) (x : ∀ p, transformed_pair_mem X (fun _ : A => M) p) :
    (T.extend_siegel_family node analytic_polynomial_bound_3).differential_family_estimate u θ x = ∑ m ∈ Fintype.piFinset analytic_polynomial_bound_3,
      if ∀ a, x (.inr a) = m (node a) then
      T.differential_family_estimate (fun b z => u b (z, m b)) (fun b z => θ b (z, m b)) fun v => x (.inl v) else 0 := by
  rw [Inv_100.differential_family_estimate, ← (Equiv.arrowProdEquivProdArrow B (fun _ => Z) (fun _ => M)).symm.sum_comp,
    Fintype.sum_prod_type, sum_comm]
  refine (sum_subset (subset_univ (Fintype.piFinset analytic_polynomial_bound_3)) fun m _ hm => ?_).symm.trans
    (sum_congr rfl fun m hm => ?_)
  · have : ¬ ∀ b, m b ∈ analytic_polynomial_bound_3 b := fun h => hm (Fintype.mem_piFinset.2 h)
    simp [Equiv.arrowProdEquivProdArrow, Inv_100.extend_siegel_family, this]
  · by_cases h : ∀ a, x (.inr a) = m (node a) <;>
      simp [Equiv.arrowProdEquivProdArrow, Inv_100.extend_siegel_family, Inv_100.differential_family_estimate, h, Fintype.mem_piFinset.1 hm]

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
theorem analytic_polynomial_set_nonempty {node : A → B} {analytic_polynomial_bound_3 : B → Finset M} {u : B → Z × M → W}
    {θ : B → Z × M → ℚ} (h : (T.extend_siegel_family node analytic_polynomial_bound_3).differential_family_estimate u θ ≠ 0) (b : B) : (analytic_polynomial_bound_3 b).Nonempty := by
  by_contra hb
  refine h (funext fun x => ?_)
  rw [family_estimate_eq_sum, Fintype.piFinset_eq_empty.2 ⟨b, not_nonempty_iff_eq_empty.1 hb⟩, sum_empty]
  rfl

omit [Fintype W] in
theorem tensor_condition_of_differential_bound (F : MonotoneTensorFunctional Q) (y : V → Q) (node : A → B) (pos : A → Q) {s G : ℝ}
    (hG : F.g (Sum.elim y pos) ≤ G)
    (h : ∀ u θ, T.differential_family_estimate u θ ≠ 0 → F.val (is_term_eval_section (T.differential_family_estimate u θ) y) ≤ s) :
    tensor_family_condition F T y node pos s fun _ => G := by
  classical
  intro M _ analytic_polynomial_bound_3 u θ h0
  have eva_108 := analytic_polynomial_set_nonempty h0
  have hS := funext (family_estimate_eq_sum T node analytic_polynomial_bound_3 u θ)
  simp only [← Finset.sum_fn] at hS
  rw [hS, ← sum_coe_sort] at h0 ⊢
  refine (F.bound_of_disjoint_prime_supports _ _ (fun m hm => (F.weighted_pullback_factorization Sum.inl _
    (T.differential_family_estimate (fun b z => u b (z, m.1 b)) (fun b z => θ b (z, m.1 b)))
    (fun p => p.rec (fun _ _ => 1) fun a x => if x = m.1 (node a) then 1 else 0) (fun _ x => x)
    (fun z => ?_) _).trans
    (h _ _ fun hc => hm (funext fun z => ?_))) h0).trans ?_
  · by_cases hc : ∀ a, z (.inr a) = m.1 (node a) <;>
      simp [hc, Fintype.prod_sum_type, Fintype.prod_boole]
  · simp [hc]
  · rw [Fintype.card_coe, Fintype.card_piFinset, Nat.cast_prod,
      Real.log_prod fun b _ => Nat.cast_ne_zero.2 (eva_108 b).card_pos.ne', mul_sum]
    exact add_le_add le_rfl
      (sum_le_sum fun b _ => mul_le_mul_of_nonneg_right hG (Real.log_natCast_nonneg _))

open Classical in
private def node_coefficient (node : A → B) (analytic_polynomial_bound_3 : B → Finset M) (u : B → Z × M → W)
    (θ : B → Z × M → ℚ) (z : B → Z) (w : B → W) :
    V ⊕ B → (∀ p, transformed_pair_mem X (fun _ : A => M) p) → ℚ
  | .inl _, _ => 1
  | .inr b, ξ => ∑ m ∈ analytic_polynomial_bound_3 b,
    if (∀ a, node a = b → ξ (.inr a) = m) ∧ u b (z b, m) = w b then θ b (z b, m) else 0

omit [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
private theorem extended_siegel_differential_apply (T : Inv_100 B Z W V X) (node : A → B) (analytic_polynomial_bound_3 : B → Finset M)
    (u : B → Z × M → W) (θ : B → Z × M → ℚ) (ξ : V ⊕ B → ∀ p, transformed_pair_mem X (fun _ : A => M) p) :
    push (Sum.map id node) ((T.extend_siegel_family node analytic_polynomial_bound_3).differential_family_estimate u θ) ξ = ∑ l : (B → Z) × (B → W),
      (∏ p, node_coefficient node analytic_polynomial_bound_3 u θ l.1 l.2 p (ξ p)) * T l.1 l.2 fun v => ξ (.inl v) (.inl v) := by
  classical
  rw [Ari_102.push, family_estimate_eq_sum]
  symm
  rw [Fintype.sum_prod_type]
  trans ∑ z : B → Z, ∑ m ∈ Fintype.piFinset analytic_polynomial_bound_3, if ∀ a, ξ (.inr (node a)) (.inr a) = m (node a)
    then (∏ b, θ b (z b, m b)) * T z (fun b => u b (z b, m b)) fun v => ξ (.inl v) (.inl v) else 0
  · refine sum_congr rfl fun z _ => ?_
    simp only [Fintype.prod_sum_type, node_coefficient, prod_const_one, one_mul, prod_univ_sum,
      Fintype.prod_ite_zero, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [Fintype.sum_eq_single (fun b => u b (z b, m b))
      fun w hw => ite_eq_right fun h => hw (funext fun b => (h b).2.symm)]
    exact if_congr ⟨fun h a => (h _).1 a rfl, fun h b => ⟨fun a ha => ha ▸ h a, rfl⟩⟩ rfl rfl
  · rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    by_cases h : ∀ a, ξ (.inr (node a)) (.inr a) = m (node a) <;> simp [h, Inv_100.differential_family_estimate]

theorem tensor_condition_of_node_factorization (F : MonotoneTensorFunctional Q) (y : V → Q) (node : A → B) (c : B → Q) {s : ℝ}
    (h : ∀ z w, F.val (is_term_eval_section (T z w) y) ≤ s) : tensor_family_condition F T y node (c ∘ node)
      (s + F.g (Sum.elim y c) * Real.log (Fintype.card ((B → Z) × (B → W)))) 0 := by
  intro M _ analytic_polynomial_bound_3 u θ h0
  set S : (B → Z) × (B → W) → (V ⊕ B → ∀ p, transformed_pair_mem X (fun _ : A => M) p) → ℚ := fun l ξ =>
    (∏ p, node_coefficient node analytic_polynomial_bound_3 u θ l.1 l.2 p (ξ p)) * T l.1 l.2 fun v => ξ (.inl v) (.inl v)
  have hp : Ari_102.push (Sum.map id node) ((T.extend_siegel_family node analytic_polynomial_bound_3).differential_family_estimate u θ) = ∑ l, S l := by
    funext ξ
    rw [extended_siegel_differential_apply, Finset.sum_apply]
  have e : Sum.elim y (c ∘ node) = Sum.elim y c ∘ Sum.map id node := by
    rw [Sum.elim_comp_map, Function.comp_id]
  rw [e, ← F.push' (Sum.map id node), hp]
  refine (F.bound_of_disjoint_prime_supports S _ (fun l _ => (F.weighted_pullback_factorization Sum.inl (S l) (T l.1 l.2)
    (node_coefficient node analytic_polynomial_bound_3 u θ l.1 l.2) (fun v h_arg_9937 => h_arg_9937 (.inl v)) (fun _ => rfl) _).trans (h _ _))
    (by rw [← hp]; exact push_ne_zero h0 _)).trans ?_
  simp

theorem eval_section_value_le_log_card_sum (F : MonotoneTensorFunctional Q) (S : (∀ v, X v) → ℚ) (y : V → Q) :
    F.val (is_term_eval_section S y) ≤ F.g y * ∑ v, Real.log (Fintype.card (X v)) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · rw [F.number_field_polynomial_of_local_data S y fun u => isEmptyElim u]
    exact mul_nonneg (F.g_nonneg_1 y) (sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
  · exact F.value_le_radius_mul_bound (is_term_eval_section S y).polynomial_weight_bounded (y v₀) (F.g_nonneg_1 y) fun v => F.dist_le_configuration_bound y v₀ v

theorem tensor_family_pow (F : MonotoneTensorFunctional Q) (T : Inv_100 B Z W V X) (y : V → Q) (c : B → Q) :
    ∃ C, 0 ≤ C ∧ ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      tensor_family_condition F (T.exists_uniform_valuation_bound_of_is_algebraic n) y node (c ∘ node) (n * C) 0 := by
  refine ⟨F.g y * ∑ v, Real.log (Fintype.card (X v)) +
    F.g (Sum.elim y c) * Real.log (Fintype.card ((B → Z) × (B → W))),
    add_nonneg (mul_nonneg (F.g_nonneg_1 y) (sum_nonneg fun _ _ => Real.log_natCast_nonneg _))
      (mul_nonneg (F.g_nonneg_1 _) (Real.log_natCast_nonneg _)), fun A _ _ node n => ?_⟩
  have hc : (Fintype.card ((B → Fin n → Z) × (B → Fin n → W)) : ℝ) =
      (Fintype.card ((B → Z) × (B → W)) : ℝ) ^ n := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  have hs : ∀ z w, F.val (is_term_eval_section (T.exists_uniform_valuation_bound_of_is_algebraic n z w) y) ≤ n * (F.g y * ∑ v, Real.log (Fintype.card (X v))) :=
    fun z w => (eval_section_value_le_log_card_sum F _ y).trans_eq (by
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_sum]
      ring)
  convert tensor_condition_of_node_factorization F y node c hs using 1
  rw [hc, Real.log_pow]
  ring

omit [Fintype W] in
theorem tensor_condition_interpolation {F : Flat} {y : V → double_block_equiv} {node : A → B} {pos pos' : A → double_block_equiv}
    {s s' τ : ℝ} {r r' : B → ℝ} (h : tensor_family_condition F.toMonotoneTensorFunctional T y node pos s r)
    (h' : tensor_family_condition F.toMonotoneTensorFunctional T y node pos' s' r') (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    tensor_family_condition F.toMonotoneTensorFunctional T y node (fun a => (1 - τ) • pos a + τ • pos' a) ((1 - τ) * s + τ * s')
      fun b => (1 - τ) * r b + τ * r' b := by
  intro M _ analytic_polynomial_bound_3 u θ h_loc_23187
  have e : Sum.elim y (fun a => (1 - τ) • pos a + τ • pos' a) =
      (1 - τ) • Sum.elim y pos + τ • Sum.elim y pos' := by
    funext p
    cases p <;> simp [← add_smul]
  rw [e]
  refine ((F.convex_on_evaluation ((T.extend_siegel_family node analytic_polynomial_bound_3).differential_family_estimate u θ)).2 (Set.mem_univ (Sum.elim y pos))
    (Set.mem_univ (Sum.elim y pos')) (sub_nonneg.2 h1) h0 (by ring)).trans ?_
  simp only [smul_eq_mul, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  linarith [mul_le_mul_of_nonneg_left (h _ _ _ _ h_loc_23187) (sub_nonneg.2 h1),
    mul_le_mul_of_nonneg_left (h' _ _ _ _ h_loc_23187) h0]

end Ari_102.FiniteConfigurations.FiniteCounting_1
