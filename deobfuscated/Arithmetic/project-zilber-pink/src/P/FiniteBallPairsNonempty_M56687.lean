module

public import P.DoubleBlockIndexInjective_M66062
public import P.IntegralAmplifiedFamily_M19850

@[expose] public section

open Finset Filter Topology

namespace Ari_102

open finite_index_family_2

namespace Liouville

section
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {pos : Λ → double_block_equiv} {e : MarkedLabel → Λ}

open Classical in
noncomputable def finite_ball_pairs_1 (e : MarkedLabel → Λ) : Finset (Λ × Λ) := {z | z.1 ≠ z.2 ∧ marked_pair_condition e z.1 z.2}

theorem mem_finite_ball_pairs_iff {p q : Λ} : (p, q) ∈ finite_ball_pairs_1 e ↔ p ≠ q ∧ marked_pair_condition e p q := by
  simp [finite_ball_pairs_1]

theorem finite_ball_pairs_nonempty (he : ∀ l, pos (e l) = double_block_index l) : (finite_ball_pairs_1 e).Nonempty := by
  refine ⟨(e (0, true), e (1, true)), mem_finite_ball_pairs_iff.2 ⟨fun h => ?_, double_block_pair_relation he true true⟩⟩
  have := double_block_index_injective ((he (0, true)).symm.trans ((congrArg pos h).trans (he (1, true))))
  simp at this

theorem integral_configuration_estimate (he : ∀ l, pos (e l) = double_block_index l) (Q : Type) [Fintype Q] [DecidableEq
    Q] [Nonempty Q]
    {X Y : Λ → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (Y p)] {x : (∀ p, X p) → ℚ} {b : (∀ p, Y p)
        → ℚ}
    (hx : Integral x ∧ x ≠ 0) (hb : Integral b ∧ b ≠ 0) {ι : Type} {A : ι → Λ → Type} [∀ i p,
        Fintype (A i p)]
    (ℓ : ∀ i, (∀ p, A i p) → ℚ) (a : ℝ) (ρ : ι → ℝ)
    (eval_weighted_homogeneous_smul_1 : ∀ f : MonotoneTensorFunctional Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ z ∈ finite_ball_pairs_1 e, f.d z.1 z.2 ≤ s * dist (pos z.1)
        (pos z.2)) ∧
      ∀ i, ℓ i ≠ 0 → a * f.val (is_term_eval_section (ℓ i) id) + ρ i * s ≤ f.val (is_term_eval_section b id))
    (h : ∀ f : MonotoneTensorFunctional Λ, f.integral_growth_condition_1 → (∀ p q, marked_pair_condition e p q → f.d p q ≤ dist (pos p) (pos q)) →
      (∀ i, ℓ i ≠ 0 → a * f.val (is_term_eval_section (ℓ i) id) + ρ i ≤ f.val (is_term_eval_section b id)) →
      (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) ≤ f.val (is_term_eval_section x id) +
          f.val (is_term_eval_section b id)) :
    tensor_growth_comparison GrowthScale.finite_bound_of_height_and_encoding (push e (marked_label_weight_1 Q)) (exists_bounded_integer_kernel_generators x b) := by
  haveI : Nonempty Λ := ⟨e (0, true)⟩
  refine tensor_growth_comparison.eventually_exists_subexp_index_1 (hx.1.exists_bounded_integer_kernel_generators hb.1) (siegel_product_ne_zero hx.2 hb.2) fun f hf => ?_
  rw [f.push', Function.id_comp, f.mul x b id hx.2 hb.2]
  refine (label_weight_log_bound f e Q).trans ?_
  obtain ⟨s, hs, hd, wed_100⟩ := eval_weighted_homogeneous_smul_1 f
  have hd' : ∀ p q, marked_pair_condition e p q → f.d p q ≤ s * dist (pos p) (pos q) := fun p q hpq => by
    rcases eq_or_ne p q with rfl | eva_108
    · simp [f.dist_self_1]
    · exact hd (p, q) (mem_finite_ball_pairs_iff.2 ⟨eva_108, hpq⟩)
  have hL : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  rcases hs.eq_or_lt with rfl | hs0
  · nlinarith [sum_pair_dist_le_of_lipschitz he f le_rfl hd', f.nonneg_of_invariant_approximation (is_term_eval_section x id), f.nonneg_of_invariant_approximation (is_term_eval_section b id)]
  have hsi : 0 ≤ s⁻¹ := inv_nonneg.2 hs
  have key := h _ (hf.eval_weighted_homogeneous_scale _ hsi)
    (fun p q hpq => by rw [MonotoneTensorFunctional.scaled_distance_eq, inv_mul_le_iff₀ hs0]; exact hd' p q hpq)
    fun i hi => by
      simp only [MonotoneTensorFunctional.weighted_scale_apply]
      linarith [mul_le_mul_of_nonneg_left (wed_100 i hi) hsi, mul_inv_cancel_right₀ hs0.ne' (ρ i)]
  simp only [MonotoneTensorFunctional.scaled_distance_eq, MonotoneTensorFunctional.weighted_scale_apply, ← mul_sum] at key
  refine le_of_mul_le_mul_left ?_ (inv_pos.2 hs0)
  linarith

end

theorem exists_nat_log_in_interval {y : ℝ} (hy : 0 < y) : ∃ w : ℕ, 2 ≤ w ∧ y ≤ Real.log w ∧ Real.log w ≤ y + 1 :=
    by
  have h1 : 1 < Real.exp y := by simpa using Real.exp_lt_exp.2 hy
  have hc := Nat.le_ceil (Real.exp y)
  have hc' : (⌈Real.exp y⌉₊ : ℝ) < Real.exp y + 1 := Nat.ceil_lt_add_one (Real.exp_pos y).le
  have hw : 0 < (⌈Real.exp y⌉₊ : ℝ) := by linarith
  refine ⟨⌈Real.exp y⌉₊, ?_, (Real.le_log_iff_exp_le hw).2 hc, ?_⟩
  · have : (1 : ℝ) < ⌈Real.exp y⌉₊ := by linarith
    exact Nat.succ_le_of_lt (by exact_mod_cast this)
  · rw [Real.log_le_iff_le_exp hw, Real.exp_add]
    nlinarith [Real.add_one_le_exp 1]

theorem exists_scale_and_small_parameter {ι : Type} [Fintype ι] (l : ι → IsCompatibleSplitIndex double_block_equiv) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 <
    κ) :
    ∃ κ' > 0, 4 * κ' ≤ κ ∧ ∀ i, 4 * (κ' * (l i).compatible_split_index_weight) ≤ δ := by
  have hn : ∀ i, 0 ≤ (l i).compatible_split_index_weight := fun i => sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have hS : 0 < 4 * (∑ i, (l i).compatible_split_index_weight + 1) := by linarith [sum_nonneg fun i (_ : i ∈ univ) => hn i]
  obtain ⟨m, hm0, hm1, par_101⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ κ / 4 ∧ m * (4 * (∑ i, (l i).compatible_split_index_weight + 1)) ≤ δ :=
    ⟨_, by positivity, min_le_left _ _, (le_div_iff₀ hS).1 (min_le_right _ _)⟩
  refine ⟨m, hm0, by linarith, fun i => ?_⟩
  linarith [mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hn j) (mem_univ i)) hm0.le]

theorem flat_configuration_approximation (F : Flat) (hF : F.integral_growth_condition_1) (hF' : F.finsupp_integer_weight_compatibility) {ι : Type} [Fintype ι]
    [DecidableEq ι]
    (l : ι → IsCompatibleSplitIndex double_block_equiv) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1) {i₀ : ι} (h₀ : (l i₀).T ≠ 0) [Subsingleton (l
        i₀).V]
    {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → double_block_equiv) (e : MarkedLabel → Λ) (π : double_block_equiv → Λ) (ϱ :
        ℕ) (B : ℝ),
      (∀ l, pos (e l) = double_block_index l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧ 0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : IsCompatibleSplitIndex double_block_equiv) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.compatible_split_index_weight ≤ N
          →
        (∀ G : Flat, G.integral_growth_condition_1 → G.finsupp_integer_weight_compatibility → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧ Integral b ∧
          tensor_growth_comparison GrowthScale.finite_bound_of_height_and_encoding (push e (marked_label_weight_1 (Fin w))) (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧ (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (is_term_eval_section b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  obtain ⟨κ', hκ', h_le_6026, h_le_6975⟩ := exists_scale_and_small_parameter l hδ hκ
  obtain ⟨γ, hγ, hcases⟩ := marked_label_uniform_estimate F l hl hκ' h_le_6975
  obtain ⟨Λ, _, _, pos, e, π, hpos, he, hπ⟩ := exists_finite_marked_net hκ'
  haveI : Nonempty Λ := ⟨e (0, true)⟩
  obtain ⟨ℓ, h_loc_12333, h_ne_zero_134, h_ne_zero_144⟩ : ∃ ℓ : ∀ i, (Λ → ∀ v, (l i).X v) → ℚ, (∀ i, Integral (ℓ i)) ∧
      (∀ i, (l i).T ≠ 0 → ℓ i ≠ 0) ∧
      ∀ (G : MonotoneTensorFunctional Λ) i, G.val (is_term_eval_section (ℓ i) id) = G.val (is_term_eval_section (l i).T (π ∘ (l i).y)) := by
    choose q hq h_loc_17165 using fun i => exists_bounded_integral_multiplier (l i).T
    have hq' : ∀ i, (q i : ℚ) ≠ 0 := fun i => by exact_mod_cast (hq i).ne'
    refine ⟨fun i => push (π ∘ (l i).y) ((q i : ℚ) • (l i).T), fun i => (h_loc_17165 i).push _,
      fun i hi => push_ne_zero (smul_ne_zero (hq' i) hi) _, fun G i => ?_⟩
    rw [G.push', Function.id_comp, G.smul (hq' i)]
  have h_loc_2035 : ∀ i, (F.exi_108 pos).val (is_term_eval_section (ℓ i) id) = F.val (is_term_eval_section (l i).T (pos ∘ π ∘ (l i).y)) :=
    fun i => h_ne_zero_144 _ i
  obtain ⟨c, hc, h_mem_2340⟩ := exists_uniform_amplification_constant (F.exi_108 pos)
    (finite_ball_pairs_nonempty he) (len := fun z => dist (pos z.1) (pos z.2))
    (fun z hz => dist_pos.2 (hpos.ne (mem_finite_ball_pairs_iff.1 hz).1))
    (fun z _ => by rw [MonotoneTensorFunctional.pullback_distance, F.distance_eq_dist])
    h_loc_12333 (h_ne_zero_134 i₀ h₀)
  obtain ⟨ϱ, h_loc_1054⟩ := exists_nat_gt (2 * c / κ)
  have h_loc_18401 : (0 : ℝ) < ϱ := (div_nonneg (by linarith) hκ.le).trans_lt h_loc_1054
  have h_lt_960 : 2 * c < ϱ * κ := (div_lt_iff₀ hκ).1 h_loc_1054
  obtain ⟨M, h_le_5627⟩ := Finite.exists_le fun i => F.val (is_term_eval_section (l i).T (pos ∘ π ∘ (l i).y))
  have first_period_eq : 0 ≤ M := (F.nonneg_of_invariant_approximation _).trans (h_le_5627 i₀)
  set α : ℝ := 4 * ϱ / δ + 1 with hα
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  set t := ϱ / γ + ϱ + α * M with ht
  have h_le_6707 : 0 ≤ (ϱ : ℝ) / γ := by positivity
  have exc_101 : 0 < t := by rw [ht]; linarith [mul_nonneg hα0 first_period_eq]
  have h_le_8713 : 0 ≤ c * (32 * (t + 1) + α + 1) := mul_nonneg hc (by linarith)
  refine ⟨Λ, inferInstance, inferInstance, pos, e, π, ϱ,
    ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1), he,
    fun p hp => (hπ p hp).1.trans (by linarith), by exact_mod_cast h_loc_18401, by linarith, ?_⟩
  intro x N v hxI hx0 hxy hN h_loc_6434 wed_100
  have lie_103 : 0 ≤ N := by linarith
  have h_le_8635 : v ≤ N := (wed_100 F hF hF' fun i => by linarith).trans <| by
    simpa using F.value_le_radius_mul_bound (x.polynomial_weight_bounded.mono h_loc_6434) 0 zero_le_one fun u => by
      rw [F.distance_eq_dist, dist_zero_left]; exact hxy u
  obtain ⟨w, exists_norm_reduction, hwl, hwu⟩ := exists_nat_log_in_interval (mul_pos exc_101 (by linarith : 0 < N))
  have h_loc_4764 : t * N = ϱ * N / γ + ϱ * N + α * M * N := by rw [ht]; ring
  have h_le_7830 : (ϱ : ℝ) * N ≤ γ * Real.log w := by
    have h1 : (ϱ : ℝ) * N / γ ≤ Real.log w := by
      linarith [mul_nonneg (mul_nonneg hα0 first_period_eq) lie_103, mul_nonneg h_loc_18401.le lie_103]
    linarith [(div_le_iff₀ hγ).1 h1]
  set u := max 0 (v - 2 * κ' * N) with hu
  have hu1 : v - 2 * κ' * N ≤ u := hu ▸ le_max_right _ _
  have h_le_6093 : (ϱ : ℝ) * u ≤ ϱ * N :=
    mul_le_mul_of_nonneg_left (hu ▸ max_le lie_103 (by linarith [mul_nonneg hκ'.le lie_103])) h_loc_18401.le
  obtain ⟨a, harnack_imaginary_part, polynomial_differentiation⟩ : ∃ a : ℕ, 4 * ϱ * N ≤ a * δ ∧ (a : ℝ) ≤ α * N := by
    refine ⟨⌈4 * ϱ * N / δ⌉₊, (div_le_iff₀ hδ).1 (Nat.le_ceil _), ?_⟩
    have : α * N = 4 * ϱ * N / δ + N := by rw [hα]; ring
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 4 * ϱ * N / δ)]
  set Γ := 32 * Real.log w - ϱ * u with hΓ
  obtain ⟨Y, _, b, h_loc_14671, analytic_polynomial_condition_of_special_linear, h_loc_2453, hbz, hbF, hbs⟩ := h_mem_2340 a Γ fun i => by
    rw [h_loc_2035]
    linarith [mul_le_mul polynomial_differentiation (h_le_5627 i) (F.nonneg_of_invariant_approximation _) (mul_nonneg hα0 lie_103),
      div_nonneg (mul_nonneg h_loc_18401.le lie_103) hγ.le,
      mul_nonneg (mul_nonneg hα0 first_period_eq) lie_103, mul_nonneg h_loc_18401.le lie_103]
  have hB : c * (Γ + a + 1) ≤ (ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1)) * N := by
    have := mul_le_mul_of_nonneg_left (show Γ + a + 1 ≤ (32 * (t + 1) + α + 1) * N by
      linarith [mul_nonneg h_loc_18401.le (hu ▸ le_max_left _ _ : (0 : ℝ) ≤ u)]) hc
    linarith [mul_nonneg (add_nonneg (by positivity : (0 : ℝ) ≤ ϱ * Fintype.card Λ) exc_101.le) lie_103]
  haveI : Nonempty (Fin w) := ⟨⟨0, by omega⟩⟩
  refine ⟨w, Y, inferInstance, b, exists_norm_reduction, h_loc_14671, integral_configuration_estimate he (Fin w)
    ⟨(hxI.push _).exists_uniform_valuation_bound_of_is_algebraic _, siegel_pow_ne_zero (push_ne_zero hx0 _) _⟩ ⟨h_loc_14671, analytic_polynomial_condition_of_special_linear⟩ ℓ a
    _ hbs fun f hf hd h_arg_4163 => ?_, h_loc_2453.trans hB, fun z => (hbz z).trans (Real.exp_le_exp.2 hB),
    by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ ϱ * Fintype.card Λ) lie_103,
      mul_nonneg h_le_8713 lie_103], ?_⟩
  · rw [Fintype.card_fin, f.pow, f.push', Function.id_comp]
    have hax := sum_pair_dist_le_of_lipschitz he f zero_le_one (by simpa using hd)
    have hb := h_arg_4163 i₀ (h_ne_zero_134 i₀ h₀)
    rw [h_loc_2035, F.number_field_polynomial_of_local_data _ _ fun u v => by rw [Subsingleton.elim u v]] at hb
    have hx := mul_nonneg h_loc_18401.le (f.nonneg_of_invariant_approximation (is_term_eval_section x.T (π ∘ x.y)))
    have h_loc_8978 : Γ ≤ f.val (is_term_eval_section b id) := by
      linarith [mul_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a) (f.nonneg_of_invariant_approximation (is_term_eval_section (ℓ i₀) id))]
    rcases hcases Λ pos e π he hπ x N v hxy h_loc_6434 wed_100 f hf hd with h1 | ⟨i, hi⟩ | h3
    · linarith [mul_le_mul_of_nonneg_right h1 (Real.log_natCast_nonneg w)]
    · have hTi : (l i).T ≠ 0 := fun h => by rw [h, f.zero, F.zero] at hi; linarith
      have hi' := h_arg_4163 i (h_ne_zero_134 i hTi)
      rw [h_ne_zero_144, h_loc_2035] at hi'
      linarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg a : (0 : ℝ) ≤ a),
        mul_le_mul_of_nonneg_right hax (Real.log_natCast_nonneg w)]
    · linarith [mul_le_mul_of_nonneg_left (hu ▸ max_le (f.nonneg_of_invariant_approximation _) h3 : u ≤ _) h_loc_18401.le,
        mul_le_mul_of_nonneg_right hax (Real.log_natCast_nonneg w)]
  · rw [MonotoneTensorFunctional.pullback_val_eval, Function.comp_id] at hbF
    linarith [mul_le_mul_of_nonneg_left hu1 h_loc_18401.le, mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith : κ' ≤ κ / 4) h_loc_18401.le) lie_103,
      le_mul_of_one_le_right (mul_nonneg h_loc_18401.le hκ.le) hN]

end Liouville

end Ari_102
