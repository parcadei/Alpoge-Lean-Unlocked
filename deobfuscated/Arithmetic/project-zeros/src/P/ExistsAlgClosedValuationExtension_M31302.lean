module

public import P.AntitoneDataOfFiniteFiltration_M77489
public import P.ExpBoundOfBasedComparison_M03961

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSetFamilies
open Flat (half_support_integral)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}
  {A : Type} [Fintype A] [DecidableEq A] {k : A → double_block_equiv} {q : A} {ϖ L : ℝ}

structure AnchoredStrip (k : A → double_block_equiv) (q : A) (ϖ : ℝ) : Prop where
  box : ∀ a, -ϖ ≤ k a 0 ∧ k a 0 ≤ 0 ∧ 0 ≤ k a 1
  left : ∃ a, k a 0 = -ϖ
  right : k q 0 = 0

theorem AnchoredStrip.nonneg_of_invariant_approximation (h : AnchoredStrip k q ϖ) : 0 ≤ ϖ := by
  obtain ⟨a, -⟩ := h.left
  linarith [(h.box a).1, (h.box a).2.1]

private def hat (k : A → double_block_equiv) (ϖ : ℝ) : A ⊕ Fin 2 → double_block_equiv := Sum.elim k ![!₂[-ϖ, 0], 0]

private theorem half_support_hat_sub (h : AnchoredStrip k q ϖ) : half_support_integral (hat k ϖ) - half_support_integral k = ϖ / 2 - configuration_size k := by
  have hc := configuration_weight_pair k (a := -ϖ) (a' := 0) (d := 0)
    (fun i => by simpa using h.box i) h.left ⟨q, h.right⟩
  have e : (![!₂[-ϖ, -0], !₂[0, -0]] : Fin 2 → double_block_equiv) = ![!₂[-ϖ, 0], 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [e] at hc
  rw [hat, hc, ← weight_add_size_eq_integral]; ring

private def exists_alg_closed_valuation_extension (ξ : E → ℝ) (L : ℝ) (k : A → double_block_equiv) (ϖ : ℝ) (p : (Bool ⊕ E) × (A ⊕ Fin 2)) : double_block_equiv :=
  axis_configuration ξ L p.1 + hat k ϖ p.2

private def tendsto_centered_value_log (q : A) : Bool ⊕ E → (Bool ⊕ E) × (A ⊕ Fin 2)
  | .inl true => (.inl true, .inl q)
  | v => (v, .inr 1)

private theorem centered_value_fst (v : Bool ⊕ E) : (tendsto_centered_value_log q v).1 = v := by
  rcases v with ((_ | _) | _) <;> rfl

private theorem anchored_axis_shift (h : AnchoredStrip k q ϖ) (v : Bool ⊕ E) :
    exists_alg_closed_valuation_extension ξ L k ϖ (tendsto_centered_value_log q v) = axis_configuration ξ (L + k q 1) v := by
  rcases v with ((_ | _) | e) <;> ext i <;> fin_cases i <;>
    simp [exists_alg_closed_valuation_extension, tendsto_centered_value_log, hat, axis_configuration, h.right, add_comm]

private theorem valuation_extension_first_block : exists_alg_closed_valuation_extension ξ L k ϖ (.inl false, .inr 0) = !₂[-ϖ, 0] := by
  simp [exists_alg_closed_valuation_extension, hat, axis_configuration]

private theorem tensor_axis_evaluation (h : BoundedPermutationWeights T ξ Y Γ ρ) (G : Flat) (hk : AnchoredStrip k q ϖ) :
    weighted_flat_value G (eval2_pderiv_sum_smul_map T) (exists_alg_closed_valuation_extension ξ L k ϖ) (exp_bound_of_based_comparison (change_box_modulus T) {.inl true}ᶜ (change_box_modulus T (.inl false))) ≤
      G.val (is_term_eval_section (tensor_power_eval T A) fun p => axis_configuration ξ L p.1 + k p.2) +
        (ϖ / 2 - configuration_size k) * coordinate_influence T (.inl false) := by
  haveI : Nonempty A := ⟨q⟩
  haveI := nonempty_coeff_order_of_ne_zero h.ne
  letI := coefficient_mul_action h
  have hs := weighted_flat_value_translate G (eval2_pderiv_sum_smul_map T) (axis_configuration ξ L) (hat k ϖ) (B := {.inl true}ᶜ)
    (permutation_vertex_bound h) (fun v _ => permutation_weight_estimate h v) (Sum.elim (fun _ => -1) ξ) (by
      rintro (b | e) wed_100 (b' | e') hv' hle
      · obtain rfl : b = false := by simpa using wed_100
        obtain rfl : b' = false := by simpa using hv'
        exact le_rfl
      · obtain rfl : b = false := by simpa using wed_100
        exact change_box_modulus_le h e'
      · linarith [(h.range e).1, show ξ e ≤ -1 from hle]
      · exact change_box_modulus_mono h hle) (u := .inl false) (by simp)
  rw [show hat k ϖ ∘ Sum.inl = k from rfl, half_support_hat_sub hk, ← coordinate_influence_eq_functional] at hs
  refine hs.trans (add_le_add ?_ le_rfl)
  rw [weighted_flat_value_eq]
  refine weighted_flat_value_antitone G _ fun ⟨v, i⟩ => ?_
  rcases i with a | i
  · exact Or.inr ⟨(v, a), rfl, le_rfl⟩
  · left; simp [exp_bound_of_based_comparison]

private theorem centered_image_bound (hξ : ∀ e, 0 ≤ ξ e) (hk : AnchoredStrip k q ϖ) (hL : 0 ≤ L) :
    ϖ / 2 ≤ compact_chart_density_gluing (exists_alg_closed_valuation_extension ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (tendsto_centered_value_log q)) -
      compact_chart_density_gluing (exists_alg_closed_valuation_extension ξ L k ϖ) (univ.image (tendsto_centered_value_log q)) := by
  have hH : 0 ≤ L + k q 1 := by linarith [(hk.box q).2.2]
  have he := half_support_insert_bound (axis_configuration ξ (L + k q 1)) (u := .inl false) (v := .inl true) rfl rfl
    (by rintro ((_ | _) | e) <;> simp [axis_configuration, hξ, hH]) !₂[-ϖ, 0] (by simp [hk.nonneg_of_invariant_approximation, hH])
  rw [half_support_integral_right_triangle hH, abs_neg, abs_of_nonneg hk.nonneg_of_invariant_approximation, neg_sq] at he
  have h3 : L + k q 1 ≤ √((L + k q 1) ^ 2 + ϖ ^ 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
  refine le_trans (by linarith) (sub_le_sub
    (half_support_integral_le_chart_density (y' := fun o : Option (Bool ⊕ E) => o.elim !₂[-ϖ, 0] (axis_configuration ξ (L + k q 1))) fun
      | none => ⟨_, by simp, valuation_extension_first_block⟩
      | some v => ⟨tendsto_centered_value_log q v, by simp, anchored_axis_shift hk v⟩)
    (chart_density_le_half_support_integral (y' := axis_configuration ξ (L + k q 1)) fun p hp => ?_))
  obtain ⟨v, -, rfl⟩ := mem_image.1 hp
  exact subset_convexHull ℝ _ ⟨v, (anchored_axis_shift hk v).symm⟩

private theorem extended_axis_union_bound (hξ : ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y) (hY : 0 ≤ Y) (hk : AnchoredStrip k q ϖ) (hL : 0 < L) :
    configuration_weight_1 k - k q 1 - half_support_integral k * (Y / L) ^ 2 - half_support_integral k * (ϖ / L) ≤
      compact_chart_density_gluing (exists_alg_closed_valuation_extension ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
              ({(.inl false, .inr 0)} ∪ univ.image (tendsto_centered_value_log q))) -
        compact_chart_density_gluing (exists_alg_closed_valuation_extension ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (tendsto_centered_value_log q)) := by
  haveI : Nonempty A := ⟨q⟩
  have hϖ := hk.nonneg_of_invariant_approximation
  have hV := half_support_integral_nonneg k
  have hq := (hk.box q).2.2
  have hH : 0 < L + k q 1 := by linarith
  obtain ⟨base, hbase⟩ : ∃ b : Bool ⊕ E → double_block_equiv,
      b = Function.update (axis_configuration ξ (L + k q 1)) (.inl true) !₂[-ϖ, 0] := ⟨_, rfl⟩
  have ht := half_support_small_insert base (fun a => k a + -k q) (δ := half_support_integral k) hH hϖ hY (by
      rintro ((_ | _) | e) <;> simp [hbase, axis_configuration, hϖ, hY]
      · linarith
      · constructor <;> linarith [hξ e]) ⟨q, add_neg_cancel _⟩ fun a =>
    ⟨by simp [(hk.box a).2.1, hk.right], by
      rw [← sub_eq_add_neg, ← dist_eq_norm, half_support_integral_eq_range]
      exact dist_le_set_bound (Set.finite_range k).isBounded ⟨a, rfl⟩ ⟨q, rfl⟩⟩
  have g1 : half_support_integral k * (Y / (L + k q 1)) ^ 2 ≤ half_support_integral k * (Y / L) ^ 2 := by gcongr; linarith
  have g2 : half_support_integral k * (ϖ / (L + k q 1)) ≤ half_support_integral k * (ϖ / L) := by gcongr; linarith
  rw [configuration_weight_translate k (-k q), PiLp.neg_apply] at ht
  refine le_trans (by linarith) (sub_le_sub
    (half_support_integral_le_chart_density (y' := Sum.elim base fun i => !₂[0, L + k q 1] + (k i + -k q)) fun i => ?_)
    (chart_density_le_half_support_integral (y' := fun o : Option (Bool ⊕ E) => o.elim !₂[0, L + k q 1] base) fun p hp =>
      subset_convexHull ℝ _ ?_))
  · rcases i with ((_ | _) | e) | a
    · exact ⟨tendsto_centered_value_log q (.inl false), by simp, by simp [anchored_axis_shift hk, hbase]⟩
    · exact ⟨(.inl false, .inr 0), by simp, by simp [valuation_extension_first_block, hbase]⟩
    · exact ⟨tendsto_centered_value_log q (.inr e), by simp, by simp [anchored_axis_shift hk, hbase]⟩
    · refine ⟨(.inl true, .inl a), by simp, ?_⟩
      ext i; fin_cases i <;> simp [exists_alg_closed_valuation_extension, hat, axis_configuration, hk.right] <;> ring
  · rcases mem_union.1 hp with hp | hp
    · rw [mem_singleton.1 hp, valuation_extension_first_block]; exact ⟨some (.inl true), by simp [hbase]⟩
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
      rw [anchored_axis_shift hk]
      rcases v with ((_ | _) | e)
      · exact ⟨some (.inl false), by simp [hbase]⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some (.inr e), by simp [hbase]⟩

private theorem support_integral_error_bound (h : BoundedPermutationWeights T ξ Y Γ ρ) (G : Flat) (hk : AnchoredStrip k q ϖ)
    (hL : 0 < L) :
    G.val (is_term_eval_section T (axis_configuration ξ (L + k q 1))) + ϖ / 2 * coordinate_influence T (.inl false) +
        (configuration_weight_1 k - k q 1 - half_support_integral k * (Y / L) ^ 2 - half_support_integral k * (ϖ / L)) * coordinate_influence T (.inl true) ≤
      weighted_flat_value G (eval2_pderiv_sum_smul_map T) (exists_alg_closed_valuation_extension ξ L k ϖ) (exp_bound_of_based_comparison (change_box_modulus T) {.inl true}ᶜ (change_box_modulus T (.inl false))) := by
  haveI := nonempty_coeff_order_of_ne_zero h.ne
  letI := coefficient_mul_action h
  obtain ⟨κ, hκ⟩ : ∃ κ : (Bool ⊕ E) × (A ⊕ Fin 2) → Setoid (coefficient_order_condition T), κ = fun p =>
      if p ∈ univ.image (tendsto_centered_value_log q) then exp_bound_of_based_comparison (change_box_modulus T) {.inl true}ᶜ (change_box_modulus T (.inl false)) p else ⊤ :=
    ⟨_, rfl⟩
  have h_loc_18710 : ∀ v, κ (tendsto_centered_value_log q v) = change_box_modulus T v := fun v => by
    simp only [hκ]; rw [if_pos (mem_image_of_mem _ (mem_univ v))]
    rcases v with ((_ | _) | e) <;> simp [exp_bound_of_based_comparison, tendsto_centered_value_log, change_box_modulus_le h]
  have h_le_4833 : ∀ p ∉ univ.image (tendsto_centered_value_log q), κ p = ⊤ := fun p hp => by simp only [hκ]; exact if_neg hp
  have hinv : ∀ p, invariant_setoid_1 Γ (κ p) := fun p => by
    by_cases hp : p ∈ univ.image (tendsto_centered_value_log q)
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp; rw [h_loc_18710]; exact permutation_vertex_bound h v
    · rw [h_le_4833 p hp]; exact invariant_setoid_top
  have hsep : ∀ x x', (∀ p, κ p x x') → x = x' := fun x x' hx => coefficient_order_ext fun v => by
    have := hx (tendsto_centered_value_log q v); rwa [h_loc_18710] at this
  have s0 : G.val (is_term_eval_section T (axis_configuration ξ (L + k q 1))) ≤ weighted_flat_value G (eval2_pderiv_sum_smul_map T) (exists_alg_closed_valuation_extension ξ L k ϖ) κ := by
    rw [flat_value_change_box]
    exact weighted_flat_value_antitone G _ fun v => Or.inr ⟨tendsto_centered_value_log q v, anchored_axis_shift hk v, (h_loc_18710 v).le⟩
  have s1 := invariant_weight_update_bound G (exists_alg_closed_valuation_extension ξ L k ϖ) (coordinate_factor_smul h) (lower_left_entry_nonzero h.ne) hinv hsep
    (permutation_vertex_bound h (.inl false)) (permutation_weight_estimate h (.inl false)) h_le_4833 (u := tendsto_centered_value_log q (.inl false))
    (mem_image_of_mem _ (mem_univ _)) (h_loc_18710 _).le {(.inl false, .inr 0)}
  have s2 := invariant_weight_update_bound G (exists_alg_closed_valuation_extension ξ L k ϖ) (coordinate_factor_smul h) (lower_left_entry_nonzero h.ne)
    (invariant_setoid_1.group_condition_finset_update hinv (permutation_vertex_bound h (.inl false)) {(.inl false, .inr 0)})
    (fun x x' hx => hsep x x' fun p =>
      setoid_update_le κ {(.inl false, .inr 0)} (change_box_modulus T (.inl false)) p (hx p))
    (permutation_vertex_bound h (.inl true)) (permutation_weight_estimate h (.inl true))
    (S := {(.inl false, .inr 0)} ∪ univ.image (tendsto_centered_value_log q))
    (fun p hp => by
      rw [finset_update_of_not_mem _ _ fun h' => hp (mem_union_left _ h')]
      exact h_le_4833 p fun h' => hp (mem_union_right _ h'))
    (u := tendsto_centered_value_log q (.inl true)) (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
    (by rw [finset_update_of_not_mem _ _ (by simp [tendsto_centered_value_log])]; exact (h_loc_18710 _).le)
    (univ.image fun a => (.inl true, .inl a))
  have c1 := centered_image_bound (fun e => (h.range e).1) hk hL.le
  have c2 := extended_axis_union_bound h.range h.scale_y_nonneg_1 hk hL
  rw [← coordinate_influence_eq_functional] at s1 s2
  have m1 := mul_le_mul_of_nonneg_right c1 (coordinate_influence_nonneg T (.inl false))
  have dot_product_singleton_words := mul_le_mul_of_nonneg_right c2 (coordinate_influence_nonneg T (.inl true))
  refine le_trans (by linarith)
    (s2.trans (weighted_flat_value_antitone_1 G _ _ fun p => le_setoid_finset_update (le_setoid_finset_update ?_ fun h' => ?_) fun h' => ?_))
  · simp only [hκ]; split_ifs; exacts [le_rfl, le_top]
  · rw [mem_singleton.1 h']; simp [exp_bound_of_based_comparison]
  · obtain ⟨a, -, rfl⟩ := mem_image.1 h'; exact le_rfl

theorem support_integral_estimate (h : BoundedPermutationWeights T ξ Y Γ ρ) (G : Flat) (hk : AnchoredStrip k q ϖ) (hL : 0 < L) :
    G.val (is_term_eval_section T (axis_configuration ξ (L + k q 1))) + configuration_size k * coordinate_influence T (.inl false) +
        (configuration_weight_1 k - k q 1 - half_support_integral k * (Y / L) ^ 2 - half_support_integral k * (ϖ / L)) * coordinate_influence T (.inl true) ≤
      G.val (is_term_eval_section (tensor_power_eval T A) fun p => axis_configuration ξ L p.1 + k p.2) := by
  linarith [tensor_axis_evaluation h G hk (L := L), support_integral_error_bound h G hk hL]

end Ari_102.FiniteConfigurations.FiniteSetFamilies
