module

public import P.AntitoneDataOfFiniteFiltration_M77489
public import P.ExpBoundOfBasedComparison_M03961

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSetFamilies
open Flat (half_support_integral)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}
  {A : Type} [Fintype A] [DecidableEq A] {k : A → double_block_equiv} {q : A} {ϖ L : ℝ}

structure AnchoredStrip (k : A → double_block_equiv) (q : A) (ϖ : ℝ) : Prop where
  box : ∀ a, -ϖ ≤ k a 0 ∧ k a 0 ≤ 0 ∧ 0 ≤ k a 1
  left : ∃ a, k a 0 = -ϖ
  right : k q 0 = 0

theorem AnchoredStrip.nonneg_of_invariant_approximation (h : AnchoredStrip k q ϖ) : 0 ≤ ϖ := by linarith [(h.box q).1, h.right]

private def hat (k : A → double_block_equiv) (ϖ : ℝ) : A ⊕ Fin 2 → double_block_equiv := Sum.elim k ![!₂[-ϖ, 0], 0]

private theorem half_support_hat_sub (h : AnchoredStrip k q ϖ) : half_support_integral (hat k ϖ) - half_support_integral k = ϖ / 2 - configuration_size k := by
  have h1 := configuration_weight_pair k (a := -ϖ) (a' := 0) (d := 0) (by simpa using h.box) h.left ⟨q, h.right⟩
  have h0 : (!₂[0, 0] : double_block_equiv) = 0 := by ext i; fin_cases i <;> rfl
  rw [neg_zero, h0] at h1
  rw [hat, h1, ← weight_add_size_eq_integral]
  ring

private def exists_alg_closed_valuation_extension (ξ : E → ℝ) (L : ℝ) (k : A → double_block_equiv) (ϖ : ℝ) (p : (Bool ⊕ E) × (A ⊕ Fin 2)) : double_block_equiv :=
  axis_configuration ξ L p.1 + hat k ϖ p.2

private def tendsto_centered_value_log (q : A) : Bool ⊕ E → (Bool ⊕ E) × (A ⊕ Fin 2)
  | .inl true => (.inl true, .inl q)
  | v => (v, .inr 1)

private theorem centered_value_fst (v : Bool ⊕ E) : (tendsto_centered_value_log q v).1 = v := by rcases v with (_ | _) | e <;> rfl

private theorem anchored_axis_shift (h : AnchoredStrip k q ϖ) (v : Bool ⊕ E) :
    exists_alg_closed_valuation_extension ξ L k ϖ (tendsto_centered_value_log q v) = axis_configuration ξ (L + k q 1) v := by
  rcases v with (_ | _) | e
  · exact add_zero _
  · ext i
    fin_cases i <;> simp [exists_alg_closed_valuation_extension, tendsto_centered_value_log, hat, axis_configuration, h.right]
  · exact add_zero _

private theorem valuation_extension_first_block : exists_alg_closed_valuation_extension ξ L k ϖ (.inl false, .inr 0) = !₂[-ϖ, 0] := zero_add _

private theorem tensor_axis_evaluation (h : BoundedPermutationWeights T ξ Y Γ ρ) (G : Flat) (hk : AnchoredStrip k q ϖ) :
    weighted_flat_value G (eval2_pderiv_sum_smul_map T) (exists_alg_closed_valuation_extension ξ L k ϖ) (exp_bound_of_based_comparison (change_box_modulus T) {.inl true}ᶜ (change_box_modulus T (.inl false))) ≤
      G.val (is_term_eval_section (tensor_power_eval T A) fun p => axis_configuration ξ L p.1 + k p.2) + (ϖ / 2 - configuration_size k) * coordinate_influence T (.inl false) := by
  let := coefficient_mul_action h
  have := nonempty_coeff_order_of_ne_zero h.ne
  have : Nonempty A := ⟨q⟩
  have chain := weighted_flat_value_translate (Γ := Γ) G (eval2_pderiv_sum_smul_map T) (axis_configuration ξ L) (hat k ϖ) (B := {.inl true}ᶜ) (permutation_vertex_bound h)
    (fun v _ => permutation_weight_estimate h v) (Sum.elim (fun _ => -1) ξ) (u := .inl false) ?_ (by simp)
  · have start : weighted_flat_value G (eval2_pderiv_sum_smul_map T) (exists_alg_closed_valuation_extension ξ L k ϖ) (exp_bound_of_based_comparison (change_box_modulus T) {.inl true}ᶜ ⊤) ≤
        weighted_flat_value G (eval2_pderiv_sum_smul_map T) (fun p : (Bool ⊕ E) × A => axis_configuration ξ L p.1 + k p.2) fun p => change_box_modulus T p.1 := by
      refine weighted_flat_value_antitone G _ ?_
      rintro ⟨v, a | c⟩
      exacts [.inr ⟨(v, a), rfl, le_rfl⟩, .inl (by simp [exp_bound_of_based_comparison])]
    rw [weighted_flat_value_eq, ← half_support_hat_sub hk, coordinate_influence_eq_functional]
    exact chain.trans (add_le_add_left start _)
  · rintro ((_ | _) | e) wed_100 ((_ | _) | e') hv' hle
    any_goals exact absurd (mem_singleton_self _) (mem_compl.1 wed_100)
    any_goals exact absurd (mem_singleton_self _) (mem_compl.1 hv')
    exacts [le_rfl, change_box_modulus_le h e', absurd ((h.range e).1.trans hle) (by norm_num), change_box_modulus_mono h hle]

private theorem centered_image_bound (hξ : ∀ e, 0 ≤ ξ e) (hk : AnchoredStrip k q ϖ) (hL : 0 ≤ L) :
    ϖ / 2 ≤ compact_chart_density_gluing (exists_alg_closed_valuation_extension ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (tendsto_centered_value_log q)) -
      compact_chart_density_gluing (exists_alg_closed_valuation_extension ξ L k ϖ) (univ.image (tendsto_centered_value_log q)) := by
  have hH : 0 ≤ L + k q 1 := add_nonneg hL (hk.box q).2.2
  have edge := half_support_insert_bound (axis_configuration ξ (L + k q 1)) (u := .inl false) (v := .inl true) rfl rfl
    (by rintro ((_ | _) | e) <;> simp [axis_configuration, hH, hξ]) !₂[-ϖ, 0] (by simp [hH, hk.nonneg_of_invariant_approximation])
  have h1 : compact_chart_density_gluing (exists_alg_closed_valuation_extension ξ L k ϖ) (univ.image (tendsto_centered_value_log q)) ≤ half_support_integral (axis_configuration ξ (L + k q 1)) := chart_density_le_half_support_integral fun p hp => by
    obtain ⟨v, -, rfl⟩ := mem_image.1 hp
    exact subset_convexHull ℝ _ ⟨v, (anchored_axis_shift hk v).symm⟩
  have h2 : half_support_integral (fun o : Option (Bool ⊕ E) => o.elim !₂[-ϖ, 0] (axis_configuration ξ (L + k q 1))) ≤
      compact_chart_density_gluing (exists_alg_closed_valuation_extension ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (tendsto_centered_value_log q)) := half_support_integral_le_chart_density fun o => by
    rcases o with _ | v
    exacts [⟨_, by simp, valuation_extension_first_block⟩, ⟨tendsto_centered_value_log q v, by simp, anchored_axis_shift hk v⟩]
  have h3 : L + k q 1 ≤ √((L + k q 1) ^ 2 + (-ϖ) ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [half_support_integral_right_triangle hH, abs_neg, abs_of_nonneg hk.nonneg_of_invariant_approximation] at edge
  linarith

private theorem extended_axis_union_bound (hξ : ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y) (hY : 0 ≤ Y) (hk : AnchoredStrip k q ϖ) (hL : 0 < L) :
    configuration_weight_1 k - k q 1 - half_support_integral k * (Y / L) ^ 2 - half_support_integral k * (ϖ / L) ≤
      compact_chart_density_gluing (exists_alg_closed_valuation_extension ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
              ({(.inl false, .inr 0)} ∪ univ.image (tendsto_centered_value_log q))) -
        compact_chart_density_gluing (exists_alg_closed_valuation_extension ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (tendsto_centered_value_log q)) := by
  have : Nonempty A := ⟨q⟩
  have h_le_1965 : L ≤ L + k q 1 := le_add_of_nonneg_right (hk.box q).2.2
  let base : Bool ⊕ E → double_block_equiv := Function.update (axis_configuration ξ (L + k q 1)) (.inl true) !₂[-ϖ, 0]
  have hϖ := hk.nonneg_of_invariant_approximation
  have h_loc_11991 : ∀ e, -ϖ ≤ ξ e := fun e => (neg_nonpos.2 hϖ).trans (hξ e).1
  have top := half_support_small_insert base (fun a => k a + -k q) (δ := half_support_integral k) (hL.trans_le h_le_1965) hϖ hY
    (by rintro ((_ | _) | e) <;> simp [base, axis_configuration, hϖ, hY, hξ, h_loc_11991, (neg_nonpos.2 hϖ).trans hY])
    ⟨q, add_neg_cancel _⟩ fun a => ⟨by simpa [hk.right] using (hk.box a).2.1, by
      rw [← sub_eq_add_neg, ← dist_eq_norm, half_support_integral_eq_range]
      exact dist_le_set_bound (Set.finite_range k).isBounded ⟨a, rfl⟩ ⟨q, rfl⟩⟩
  have h1 : compact_chart_density_gluing (exists_alg_closed_valuation_extension ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (tendsto_centered_value_log q)) ≤
      half_support_integral fun o : Option (Bool ⊕ E) => o.elim !₂[0, L + k q 1] base := chart_density_le_half_support_integral fun p hp => by
    refine subset_convexHull ℝ _ ?_
    rcases mem_union.1 hp with hp | hp
    · exact ⟨some (.inl true), by rw [mem_singleton.1 hp, valuation_extension_first_block]; simp [base]⟩
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
      rw [anchored_axis_shift hk]
      by_cases wed_100 : v = .inl true
      exacts [⟨none, by rw [wed_100]; rfl⟩, ⟨some v, Function.update_of_ne wed_100 ..⟩]
  have h2 : half_support_integral (Sum.elim base fun a => !₂[0, L + k q 1] + (k a + -k q)) ≤
      compact_chart_density_gluing (exists_alg_closed_valuation_extension ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
        ({(.inl false, .inr 0)} ∪ univ.image (tendsto_centered_value_log q))) := half_support_integral_le_chart_density fun i => by
    rcases i with v | a
    · by_cases wed_100 : v = .inl true
      · exact ⟨(.inl false, .inr 0), by simp, by rw [valuation_extension_first_block, wed_100]; simp [base]⟩
      · exact ⟨tendsto_centered_value_log q v, by simp, (anchored_axis_shift hk v).trans (Function.update_of_ne wed_100 ..).symm⟩
    · refine ⟨(.inl true, .inl a), by simp, ?_⟩
      ext i
      fin_cases i <;> simp [exists_alg_closed_valuation_extension, hat, axis_configuration, hk.right]
      ring
  have hV := half_support_integral_nonneg k
  have hH := hL.trans_le h_le_1965
  have e1 : half_support_integral k * (Y / (L + k q 1)) ^ 2 ≤ half_support_integral k * (Y / L) ^ 2 := by gcongr
  have e2 : half_support_integral k * (ϖ / (L + k q 1)) ≤ half_support_integral k * (ϖ / L) := by gcongr
  rw [configuration_weight_translate, PiLp.neg_apply] at top
  linarith

private theorem support_integral_error_bound (h : BoundedPermutationWeights T ξ Y Γ ρ) (G : Flat) (hk : AnchoredStrip k q ϖ) (hL : 0 < L) :
    G.val (is_term_eval_section T (axis_configuration ξ (L + k q 1))) + ϖ / 2 * coordinate_influence T (.inl false) +
        (configuration_weight_1 k - k q 1 - half_support_integral k * (Y / L) ^ 2 - half_support_integral k * (ϖ / L)) * coordinate_influence T (.inl true) ≤
      weighted_flat_value G (eval2_pderiv_sum_smul_map T) (exists_alg_closed_valuation_extension ξ L k ϖ) (exp_bound_of_based_comparison (change_box_modulus T) {.inl true}ᶜ (change_box_modulus T (.inl false))) := by
  let := coefficient_mul_action h
  let S : Finset ((Bool ⊕ E) × (A ⊕ Fin 2)) := univ.image (tendsto_centered_value_log q)
  have hS : ∀ v, tendsto_centered_value_log q v ∈ S := fun v => mem_image_of_mem _ (mem_univ v)
  let κ : (Bool ⊕ E) × (A ⊕ Fin 2) → Setoid (coefficient_order_condition T) := fun p => if p ∈ S then change_box_modulus T p.1 else ⊤
  have hκ : ∀ v, κ (tendsto_centered_value_log q v) = change_box_modulus T v := fun v => (ite_eq_left (hS v)).trans (by rw [centered_value_fst])
  have hinv : ∀ p, invariant_setoid_1 Γ (κ p) := fun p => by
    simp only [κ]
    split_ifs
    exacts [permutation_vertex_bound h _, invariant_setoid_top]
  have hsep : ∀ x x', (∀ p, κ p x x') → x = x' := fun x x' hx => coefficient_order_ext fun v => hκ v ▸ hx (tendsto_centered_value_log q v)
  have start : weighted_flat_value G (eval2_pderiv_sum_smul_map T) (axis_configuration ξ (L + k q 1)) (change_box_modulus T) ≤ weighted_flat_value G (eval2_pderiv_sum_smul_map T) (exists_alg_closed_valuation_extension ξ L k ϖ) κ :=
    weighted_flat_value_antitone G _ fun v => .inr ⟨tendsto_centered_value_log q v, anchored_axis_shift hk v, (hκ v).le⟩
  have corner := invariant_weight_update_bound G (exists_alg_closed_valuation_extension ξ L k ϖ) (coordinate_factor_smul h) (lower_left_entry_nonzero h.ne) hinv hsep
    (permutation_vertex_bound h (.inl false)) (permutation_weight_estimate h _) (S := S) (fun p hp => ite_eq_right hp) (hS _) (hκ _).le
    {(.inl false, .inr 0)}
  set κ' := group_condition_finset_update κ {(.inl false, .inr 0)} (change_box_modulus T (.inl false))
  have top := invariant_weight_update_bound G (exists_alg_closed_valuation_extension ξ L k ϖ) (κ := κ') (coordinate_factor_smul h) (lower_left_entry_nonzero h.ne)
    (invariant_setoid_1.group_condition_finset_update hinv (permutation_vertex_bound h _) _) (fun x x' hx => hsep x x' fun p => setoid_update_le κ _ _ p (hx p))
    (permutation_vertex_bound h (.inl true)) (permutation_weight_estimate h _) (S := {(.inl false, .inr 0)} ∪ S)
    (fun p hp => by
      rw [mem_union, not_or] at hp
      exact (finset_update_of_not_mem κ _ hp.1).trans (ite_eq_right hp.2))
    (mem_union_right _ (hS _)) ((setoid_update_le ..).trans (hκ _).le) (univ.image fun a => (.inl true, .inl a))
  have drop := weighted_flat_value_antitone_1 G (eval2_pderiv_sum_smul_map T) (exists_alg_closed_valuation_extension ξ L k ϖ) (κ := exp_bound_of_based_comparison (change_box_modulus T) {.inl true}ᶜ (change_box_modulus T (.inl false)))
    (κ' := group_condition_finset_update κ' (univ.image fun a => (.inl true, .inl a)) (change_box_modulus T (.inl true))) fun p => by
      refine le_setoid_finset_update (le_setoid_finset_update ?_ fun hp => ?_) fun hp => ?_
      · by_cases hp : p ∈ S
        · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
          rw [hκ]
          rcases v with (_ | _) | e <;> simp [exp_bound_of_based_comparison, tendsto_centered_value_log, change_box_modulus_le h]
        · exact le_top.trans (ite_eq_right hp).ge
      · simp [mem_singleton.1 hp, exp_bound_of_based_comparison]
      · obtain ⟨a, -, rfl⟩ := mem_image.1 hp
        exact le_rfl
  rw [← coordinate_influence_eq_functional] at corner top
  rw [flat_value_change_box]
  linarith [mul_le_mul_of_nonneg_right (centered_image_bound (fun e => (h.range e).1) hk hL.le) (coordinate_influence_nonneg T (.inl false)),
    mul_le_mul_of_nonneg_right (extended_axis_union_bound h.range h.scale_y_nonneg_1 hk hL) (coordinate_influence_nonneg T (.inl true))]

theorem support_integral_estimate (h : BoundedPermutationWeights T ξ Y Γ ρ) (G : Flat) (hk : AnchoredStrip k q ϖ) (hL : 0 < L) :
    G.val (is_term_eval_section T (axis_configuration ξ (L + k q 1))) + configuration_size k * coordinate_influence T (.inl false) +
        (configuration_weight_1 k - k q 1 - half_support_integral k * (Y / L) ^ 2 - half_support_integral k * (ϖ / L)) * coordinate_influence T (.inl true) ≤
      G.val (is_term_eval_section (tensor_power_eval T A) fun p => axis_configuration ξ L p.1 + k p.2) := by
  linarith [tensor_axis_evaluation (L := L) h G hk, support_integral_error_bound h G hk hL]

end Ari_102.FiniteConfigurations.FiniteSetFamilies
