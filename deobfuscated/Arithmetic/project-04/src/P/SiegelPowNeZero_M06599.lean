module

public import P.NonnegOfInvariantApproximation_M05191

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteCounting_1
variable {B Z W V A M Q : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A] [Fintype M] {T : Inv_100 B Z W V X}

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem siegel_pow_ne_zero (h0 : T ≠ 0) (n : ℕ) : T.exists_uniform_valuation_bound_of_is_algebraic n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  intro h
  exact prod_ne_zero_iff.2 (fun _ _ => hx) (congrFun₃ h (fun b _ => z b) (fun b _ => w b) fun v _ => x v)

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
open Classical in
theorem family_estimate_eq_sum (T : Inv_100 B Z W V X) (node : A → B) (analytic_polynomial_bound_3 : B → Finset M) (u : B → Z × M → W)
    (θ : B → Z × M → ℚ) (x : ∀ p, transformed_pair_mem X (fun _ : A => M) p) :
    (T.extend_siegel_family node analytic_polynomial_bound_3).differential_family_estimate u θ x = ∑ m ∈ Fintype.piFinset analytic_polynomial_bound_3, if ∀ a, x (.inr a) = m (node a) then
      T.differential_family_estimate (fun b z => u b (z, m b)) (fun b z => θ b (z, m b)) fun v => x (.inl v) else 0 := by
  rw [Inv_100.differential_family_estimate, ← (Equiv.arrowProdEquivProdArrow B (fun _ => Z) fun _ => M).symm.sum_comp, Fintype.sum_prod_type,
    sum_comm, ← sum_subset (subset_univ (Fintype.piFinset analytic_polynomial_bound_3))]
  · refine sum_congr rfl fun m hm => ?_
    rw [Fintype.mem_piFinset] at hm
    by_cases hx : ∀ a, x (.inr a) = m (node a) <;> simp [Inv_100.extend_siegel_family, Inv_100.differential_family_estimate, hm, hx]
  · intro m _ hm
    rw [Fintype.mem_piFinset] at hm
    simp [Inv_100.extend_siegel_family, hm]

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
theorem analytic_polynomial_set_nonempty {node : A → B} {analytic_polynomial_bound_3 : B → Finset M} {u : B → Z × M → W} {θ : B → Z × M → ℚ}
    (h : (T.extend_siegel_family node analytic_polynomial_bound_3).differential_family_estimate u θ ≠ 0) (b : B) : (analytic_polynomial_bound_3 b).Nonempty := by
  by_contra hb
  refine h (funext fun x => ?_)
  rw [family_estimate_eq_sum, Fintype.piFinset_eq_empty.2 ⟨b, not_nonempty_iff_eq_empty.1 hb⟩, sum_empty, Pi.zero_apply]

omit [Fintype W] in
theorem tensor_condition_of_differential_bound (F : MonotoneTensorFunctional Q) (y : V → Q) (node : A → B) (pos : A → Q) {s G : ℝ}
    (hG : F.g (Sum.elim y pos) ≤ G) (h : ∀ u θ, T.differential_family_estimate u θ ≠ 0 → F.val (is_term_eval_section (T.differential_family_estimate u θ) y) ≤ s) :
    tensor_family_condition F T y node pos s fun _ => G := by
  classical
  intro M _ analytic_polynomial_bound_3 u θ h0
  let C : (B → M) → (∀ v, X v) → ℚ := fun m => T.differential_family_estimate (fun b z => u b (z, m b)) fun b z => θ b (z, m b)
  let S : Fintype.piFinset analytic_polynomial_bound_3 → (∀ p, transformed_pair_mem X (fun _ : A => M) p) → ℚ := fun m x =>
    if ∀ a, x (.inr a) = m.1 (node a) then C m fun v => x (.inl v) else 0
  have hsum : (T.extend_siegel_family node analytic_polynomial_bound_3).differential_family_estimate u θ = ∑ m, S m := funext fun x => by
    rw [family_estimate_eq_sum, Finset.sum_apply, ← sum_coe_sort]
  have h_loc_5629 : ∀ m, S m ≠ 0 → F.val (is_term_eval_section (S m) (Sum.elim y pos)) ≤ s := fun m hm => by
    have hC : C m ≠ 0 := fun hC => hm (funext fun x => by simp [S, hC])
    refine le_trans (F.weighted_pullback_factorization Sum.inl (S m) (C m)
      (fun p => match p with | .inl _ => fun _ => 1 | .inr a => fun μ => if μ = m.1 (node a) then 1 else 0)
      (fun _ a => a) (fun x => ?_) _) (h _ _ hC)
    simp [S, Fintype.prod_sum_type, Fintype.prod_boole]
  have hle := F.bound_of_disjoint_prime_supports S (Sum.elim y pos) h_loc_5629 (hsum ▸ h0)
  rw [← hsum, Fintype.card_coe, Fintype.card_piFinset, Nat.cast_prod, Real.log_prod fun b _ =>
    Nat.cast_ne_zero.2 (analytic_polynomial_set_nonempty h0 b).card_pos.ne'] at hle
  rw [← mul_sum]
  refine hle.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hG ?_))
  exact sum_nonneg fun b _ => Real.log_natCast_nonneg _

open Classical in
private def node_coefficient (node : A → B) (analytic_polynomial_bound_3 : B → Finset M) (u : B → Z × M → W) (θ : B → Z × M → ℚ) (z : B → Z)
    (w : B → W) : V ⊕ B → (∀ p, transformed_pair_mem X (fun _ : A => M) p) → ℚ
  | .inl _, _ => 1
  | .inr b, ξ => ∑ m ∈ analytic_polynomial_bound_3 b, if (∀ a, node a = b → ξ (.inr a) = m) ∧ u b (z b, m) = w b then θ b (z b, m) else 0

omit [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
private theorem extended_siegel_differential_apply (T : Inv_100 B Z W V X) (node : A → B) (analytic_polynomial_bound_3 : B → Finset M)
    (u : B → Z × M → W) (θ : B → Z × M → ℚ) (ξ : V ⊕ B → ∀ p, transformed_pair_mem X (fun _ : A => M) p) :
    push (Sum.map id node) ((T.extend_siegel_family node analytic_polynomial_bound_3).differential_family_estimate u θ) ξ = ∑ l : (B → Z) × (B → W),
      (∏ p, node_coefficient node analytic_polynomial_bound_3 u θ l.1 l.2 p (ξ p)) * T l.1 l.2 fun v => ξ (.inl v) (.inl v) := by
  classical
  simp only [push, family_estimate_eq_sum, Fintype.prod_sum_type, node_coefficient, prod_const_one, one_mul, prod_univ_sum,
    sum_mul, Fintype.prod_ite_zero, Sum.map_inl, Sum.map_inr, id]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  have hiff : ∀ (z : B → Z) (w : B → W),
      (∀ b, (∀ a, node a = b → ξ (.inr b) (.inr a) = m b) ∧ u b (z b, m b) = w b) ↔
        (∀ a, ξ (.inr (node a)) (.inr a) = m (node a)) ∧ (fun b => u b (z b, m b)) = w := fun z w => by
    rw [forall_and, funext_iff]
    exact and_congr_left' ⟨fun h a => h _ a rfl, fun h b a hab => hab ▸ h a⟩
  simp only [hiff, Fintype.sum_prod_type]
  by_cases hx : ∀ a, ξ (.inr (node a)) (.inr a) = m (node a) <;> simp [hx, Inv_100.differential_family_estimate]

theorem tensor_condition_of_node_factorization (F : MonotoneTensorFunctional Q) (y : V → Q) (node : A → B) (c : B → Q) {s : ℝ}
    (h : ∀ z w, F.val (is_term_eval_section (T z w) y) ≤ s) : tensor_family_condition F T y node (c ∘ node)
      (s + F.g (Sum.elim y c) * Real.log (Fintype.card ((B → Z) × (B → W)))) 0 := by
  intro M _ analytic_polynomial_bound_3 u θ h0
  have h_loc_5752 : Sum.elim y (c ∘ node) = Sum.elim y c ∘ Sum.map id node := by
    rw [Sum.elim_comp_map, Function.comp_id]
  let S : (B → Z) × (B → W) → (V ⊕ B → ∀ p, transformed_pair_mem X (fun _ : A => M) p) → ℚ := fun l ξ =>
    (∏ p, node_coefficient node analytic_polynomial_bound_3 u θ l.1 l.2 p (ξ p)) * T l.1 l.2 fun v => ξ (.inl v) (.inl v)
  have hsum : push (Sum.map id node) ((T.extend_siegel_family node analytic_polynomial_bound_3).differential_family_estimate u θ) = ∑ l, S l := funext fun ξ => by
    rw [extended_siegel_differential_apply, Finset.sum_apply]
  have h_loc_5629 : ∀ l, S l ≠ 0 → F.val (is_term_eval_section (S l) (Sum.elim y c)) ≤ s := fun l _ =>
    (F.weighted_pullback_factorization Sum.inl (S l) (T l.1 l.2) _ (fun v a => a (.inl v)) (fun _ => rfl) _).trans (h _ _)
  have hle := F.bound_of_disjoint_prime_supports S (Sum.elim y c) h_loc_5629 (hsum ▸ push_ne_zero h0 _)
  rw [← hsum, F.push', ← h_loc_5752] at hle
  simpa using hle

theorem eval_section_value_le_log_card_sum (F : MonotoneTensorFunctional Q) (S : (∀ v, X v) → ℚ) (y : V → Q) :
    F.val (is_term_eval_section S y) ≤ F.g y * ∑ v, Real.log (Fintype.card (X v)) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · simp [F.number_field_polynomial_of_local_data S y fun u => hV.elim u]
  · exact F.value_le_radius_mul_bound (IsCompatibleSplitIndex.polynomial_weight_bounded (is_term_eval_section S y)) (y v₀) (F.g_nonneg_1 y) (F.dist_le_configuration_bound y v₀)

theorem tensor_family_pow (F : MonotoneTensorFunctional Q) (T : Inv_100 B Z W V X) (y : V → Q) (c : B → Q) : ∃ C, 0 ≤ C ∧
    ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      tensor_family_condition F (T.exists_uniform_valuation_bound_of_is_algebraic n) y node (c ∘ node) (n * C) 0 := by
  refine ⟨F.g y * ∑ v, Real.log (Fintype.card (X v)) +
    F.g (Sum.elim y c) * Real.log (Fintype.card ((B → Z) × (B → W))), ?_, fun A _ _ node n => ?_⟩
  · exact add_nonneg (mul_nonneg (F.g_nonneg_1 _) (sum_nonneg fun _ _ => Real.log_natCast_nonneg _))
      (mul_nonneg (F.g_nonneg_1 _) (Real.log_natCast_nonneg _))
  · convert tensor_condition_of_node_factorization F y node c fun z w => eval_section_value_le_log_card_sum F (T.exists_uniform_valuation_bound_of_is_algebraic n z w) y using 1
    have hcard : Fintype.card ((B → Fin n → Z) × (B → Fin n → W)) = Fintype.card ((B → Z) × (B → W)) ^ n := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_pow, ← pow_mul, mul_comm]
    simp only [hcard, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_sum]
    ring

omit [Fintype W] in
theorem tensor_condition_interpolation {F : Flat} {y : V → double_block_equiv} {node : A → B} {pos pos' : A → double_block_equiv} {s s' τ : ℝ} {r r' : B → ℝ}
    (h : tensor_family_condition F.toMonotoneTensorFunctional T y node pos s r) (h' : tensor_family_condition F.toMonotoneTensorFunctional T y node pos' s' r') (h0 : 0 ≤ τ)
    (h1 : τ ≤ 1) : tensor_family_condition F.toMonotoneTensorFunctional T y node (fun a => (1 - τ) • pos a + τ • pos' a) ((1 - τ) * s + τ * s')
      fun b => (1 - τ) * r b + τ * r' b := by
  intro M _ analytic_polynomial_bound_3 u θ eva_108
  have hc := (F.convex_on_evaluation ((T.extend_siegel_family node analytic_polynomial_bound_3).differential_family_estimate u θ)).2 (Set.mem_univ (Sum.elim y pos))
    (Set.mem_univ (Sum.elim y pos')) (sub_nonneg.2 h1) h0 (sub_add_cancel 1 τ)
  have h_loc_5752 : (1 - τ) • Sum.elim y pos + τ • Sum.elim y pos' =
      Sum.elim y fun a => (1 - τ) • pos a + τ • pos' a := by
    funext p
    rcases p with v | a
    · simp [← add_smul]
    · simp
  have e1 := mul_le_mul_of_nonneg_left (h M analytic_polynomial_bound_3 u θ eva_108) (sub_nonneg.2 h1)
  have e2 := mul_le_mul_of_nonneg_left (h' M analytic_polynomial_bound_3 u θ eva_108) h0
  simp only [h_loc_5752, smul_eq_mul] at hc
  simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  linarith

end Ari_102.FiniteConfigurations.FiniteCounting_1
