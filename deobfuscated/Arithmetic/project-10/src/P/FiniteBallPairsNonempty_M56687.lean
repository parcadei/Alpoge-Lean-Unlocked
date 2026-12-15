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

theorem mem_finite_ball_pairs_iff {p q : Λ} : (p, q) ∈ finite_ball_pairs_1 e ↔ p ≠ q ∧ marked_pair_condition e p q := by simp [finite_ball_pairs_1]

theorem finite_ball_pairs_nonempty (he : ∀ l, pos (e l) = double_block_index l) : (finite_ball_pairs_1 e).Nonempty := by
  refine ⟨(e (0, true), e (1, true)), mem_finite_ball_pairs_iff.2 ⟨fun h => ?_, double_block_pair_relation he _ _⟩⟩
  simpa using double_block_index_injective ((he _).symm.trans ((congrArg pos h).trans (he _)))

theorem integral_configuration_estimate (he : ∀ l, pos (e l) = double_block_index l) (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {X Y : Λ → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (Y p)] {x : (∀ p, X p) → ℚ} {b : (∀ p, Y p) → ℚ}
    (hx : Integral x ∧ x ≠ 0) (hb : Integral b ∧ b ≠ 0) {ι : Type} {A : ι → Λ → Type} [∀ i p, Fintype (A i p)]
    (ℓ : ∀ i, (∀ p, A i p) → ℚ) (a : ℝ) (ρ : ι → ℝ)
    (eval_weighted_homogeneous_smul_1 : ∀ f : MonotoneTensorFunctional Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ z ∈ finite_ball_pairs_1 e, f.d z.1 z.2 ≤ s * dist (pos z.1) (pos z.2)) ∧
      ∀ i, ℓ i ≠ 0 → a * f.val (is_term_eval_section (ℓ i) id) + ρ i * s ≤ f.val (is_term_eval_section b id))
    (h : ∀ f : MonotoneTensorFunctional Λ, f.integral_growth_condition_1 → (∀ p q, marked_pair_condition e p q → f.d p q ≤ dist (pos p) (pos q)) →
      (∀ i, ℓ i ≠ 0 → a * f.val (is_term_eval_section (ℓ i) id) + ρ i ≤ f.val (is_term_eval_section b id)) →
      (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) ≤ f.val (is_term_eval_section x id) + f.val (is_term_eval_section b id)) :
    tensor_growth_comparison GrowthScale.finite_bound_of_height_and_encoding (push e (marked_label_weight_1 Q)) (exists_bounded_integer_kernel_generators x b) := by
  have : Nonempty Λ := ⟨e (0, true)⟩
  refine tensor_growth_comparison.eventually_exists_subexp_index_1 (hx.1.exists_bounded_integer_kernel_generators hb.1) (siegel_product_ne_zero hx.2 hb.2) fun f hf => ?_
  rw [f.push', f.mul _ _ _ hx.2 hb.2]
  refine (label_weight_log_bound f e Q).trans ?_
  obtain ⟨s, hs, hd, com_102⟩ := eval_weighted_homogeneous_smul_1 f
  have hd' : ∀ p q, marked_pair_condition e p q → f.d p q ≤ s * dist (pos p) (pos q) := fun p q hpq => by
    by_cases hp : p = q
    · rw [hp, f.dist_self_1, dist_self, mul_zero]
    · exact hd (p, q) (mem_finite_ball_pairs_iff.2 ⟨hp, hpq⟩)
  rcases hs.eq_or_lt with rfl | hs
  · have h1 := mul_le_mul_of_nonneg_right (sum_pair_dist_le_of_lipschitz he f le_rfl hd') (Real.log_natCast_nonneg (Fintype.card Q))
    linarith [f.nonneg_of_invariant_approximation (is_term_eval_section x id), f.nonneg_of_invariant_approximation (is_term_eval_section b id)]
  have h1 := h (f.eval_weighted_homogeneous_scale s⁻¹ (inv_nonneg.2 hs.le)) (MonotoneTensorFunctional.dist_le_of_observable_family_close.eval_weighted_homogeneous_scale hf _ _)
    (fun p q hpq => by rw [MonotoneTensorFunctional.scaled_distance_eq, inv_mul_le_iff₀ hs]; exact hd' p q hpq) fun i hi => by
      rw [MonotoneTensorFunctional.weighted_scale_apply, MonotoneTensorFunctional.weighted_scale_apply, le_inv_mul_iff₀ hs]
      refine le_trans (le_of_eq ?_) (com_102 i hi)
      field_simp
  simp only [MonotoneTensorFunctional.weighted_scale_apply, MonotoneTensorFunctional.scaled_distance_eq, ← mul_sum, ← mul_add, mul_assoc] at h1
  exact le_of_mul_le_mul_left h1 (inv_pos.2 hs)

end

theorem exists_nat_log_in_interval {y : ℝ} (hy : 0 < y) : ∃ w : ℕ, 2 ≤ w ∧ y ≤ Real.log w ∧ Real.log w ≤ y + 1 := by
  have h1 := Real.one_lt_exp_iff.2 hy
  have h2 := Nat.le_ceil (Real.exp y)
  refine ⟨⌈Real.exp y⌉₊, Nat.one_lt_cast.1 (h1.trans_le h2), (Real.le_log_iff_exp_le (by linarith)).2 h2,
    (Real.log_le_iff_le_exp (by linarith)).2 ((Nat.ceil_lt_add_one (by linarith)).le.trans ?_)⟩
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp 1]

theorem exists_scale_and_small_parameter {ι : Type} [Fintype ι] (l : ι → IsCompatibleSplitIndex double_block_equiv) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ κ' > 0, 4 * κ' ≤ κ ∧ ∀ i, 4 * (κ' * (l i).compatible_split_index_weight) ≤ δ := by
  have h0 : ∀ i, 0 ≤ (l i).compatible_split_index_weight := fun i => (l i).polynomial_weight_bounded.nonneg_of_invariant_approximation
  have hS : 0 ≤ ∑ i, (l i).compatible_split_index_weight := sum_nonneg fun i _ => h0 i
  refine ⟨min (κ / 4) (δ / (4 * (∑ i, (l i).compatible_split_index_weight + 1))), by positivity,
    (le_div_iff₀' four_pos).1 (min_le_left ..), fun i => ?_⟩
  have h1 := (le_div_iff₀ (by positivity)).1 (min_le_right (κ / 4) (δ / (4 * (∑ i, (l i).compatible_split_index_weight + 1))))
  have h2 : 0 ≤ min (κ / 4) (δ / (4 * (∑ i, (l i).compatible_split_index_weight + 1))) := by positivity
  have h3 := mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => h0 i) (mem_univ i)) h2
  linarith

theorem flat_configuration_approximation (F : Flat) (hF : F.integral_growth_condition_1) (hF' : F.finsupp_integer_weight_compatibility) {ι : Type} [Fintype ι] [DecidableEq ι]
    (l : ι → IsCompatibleSplitIndex double_block_equiv) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1) {i₀ : ι} (h₀ : (l i₀).T ≠ 0) [Subsingleton (l i₀).V]
    {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → double_block_equiv) (e : MarkedLabel → Λ) (π : double_block_equiv → Λ) (ϱ : ℕ) (B : ℝ),
      (∀ l, pos (e l) = double_block_index l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧ 0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : IsCompatibleSplitIndex double_block_equiv) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.compatible_split_index_weight ≤ N →
        (∀ G : Flat, G.integral_growth_condition_1 → G.finsupp_integer_weight_compatibility → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧ Integral b ∧
          tensor_growth_comparison GrowthScale.finite_bound_of_height_and_encoding (push e (marked_label_weight_1 (Fin w))) (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧ (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (is_term_eval_section b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  obtain ⟨κ', hκ', h_le_6026, h_le_6975⟩ := exists_scale_and_small_parameter l hδ hκ
  obtain ⟨γ, hγ, hcases⟩ := marked_label_uniform_estimate F l hl hκ' h_le_6975
  obtain ⟨Λ, _, _, pos, e, π, hpos, he, hπ⟩ := exists_finite_marked_net hκ'
  have : Nonempty Λ := ⟨e (0, true)⟩
  choose q hq hint using fun i => exists_bounded_integral_multiplier (l i).T
  have hq' : ∀ i, (q i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hq i).ne'
  set ℓ : ∀ i, (Λ → ∀ v, (l i).X v) → ℚ := fun i => push (π ∘ (l i).y) ((q i : ℚ) • (l i).T)
  have hℓ : ∀ (f : MonotoneTensorFunctional Λ) i, f.val (is_term_eval_section (ℓ i) id) = f.val (is_term_eval_section (l i).T (π ∘ (l i).y)) := fun f i =>
    (f.push' _ _ _).trans (f.smul (hq' i) _ _)
  have h_ne_zero_938 : ℓ i₀ ≠ 0 := push_ne_zero (smul_ne_zero (hq' i₀) h₀) _
  have h_loc_3038 : ∀ f : MonotoneTensorFunctional Λ, f.val (is_term_eval_section (ℓ i₀) id) = 0 := fun f =>
    (hℓ f i₀).trans (f.number_field_polynomial_of_local_data _ _ fun u v => by rw [Subsingleton.elim u v])
  obtain ⟨c, hc, h_mem_2340⟩ := exists_uniform_amplification_constant (A := fun i _ => ∀ v, (l i).X v) (E := finite_ball_pairs_1 e)
    (len := fun z => dist (pos z.1) (pos z.2)) (ℓ := ℓ) (F.exi_108 pos) (finite_ball_pairs_nonempty he)
    (fun z hz => dist_pos.2 (hpos.ne (mem_finite_ball_pairs_iff.1 hz).1)) (fun z _ => by rw [MonotoneTensorFunctional.pullback_distance, F.distance_eq_dist])
    (fun i => (hint i).push _) h_ne_zero_938
  obtain ⟨ϱ, h_loc_1054⟩ := exists_nat_gt (2 * c / κ)
  have h_loc_18401 : (0 : ℝ) < ϱ := lt_of_le_of_lt (by positivity) h_loc_1054
  rw [div_lt_iff₀ hκ] at h_loc_1054
  set M := ∑ i, (F.exi_108 pos).val (is_term_eval_section (ℓ i) id)
  have hM : ∀ i, (F.exi_108 pos).val (is_term_eval_section (ℓ i) id) ≤ M := fun i =>
    single_le_sum (f := fun i => (F.exi_108 pos).val (is_term_eval_section (ℓ i) id)) (fun i _ => MonotoneTensorFunctional.nonneg_of_invariant_approximation _ _) (mem_univ i)
  have first_period_eq : 0 ≤ M := (MonotoneTensorFunctional.nonneg_of_invariant_approximation _ _).trans (hM i₀)
  set α := 4 * ϱ / δ + 1 with hα
  have hα0 : 0 < α := by positivity
  set t := ϱ / γ + ϱ + α * M with ht
  have exc_101 : 0 < t := by positivity
  have hB₁ : (0 : ℝ) ≤ ϱ * Fintype.card Λ := by positivity
  have hB₂ : 0 ≤ c * (32 * (t + 1) + α + 1) := by positivity
  refine ⟨Λ, inferInstance, inferInstance, pos, e, π, ϱ, ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1),
    he, fun p hp => (hπ p hp).1.trans (by linarith), Nat.cast_pos.1 h_loc_18401, by linarith,
    fun x N v hx hx0 hy hN h_loc_6434 wed_100 => ?_⟩
  have lie_103 : 0 < N := by linarith
  obtain ⟨w, hw, hw₁, hw₂⟩ := exists_nat_log_in_interval (mul_pos exc_101 lie_103)
  have h_le_1864 : 0 ≤ 2 * κ' * N := by positivity
  have h_le_8635 : v ≤ N := by
    have := F.value_le_radius_mul_bound (x.polynomial_weight_bounded.mono h_loc_6434) 0 zero_le_one fun u => by simpa [F.distance_eq_dist] using hy u
    linarith [wed_100 F hF hF' fun i => by linarith]
  obtain ⟨u, hu0, huv, h_loc_12846, hu⟩ : ∃ u, 0 ≤ u ∧ v - 2 * κ' * N ≤ u ∧ u ≤ N ∧
      ∀ r, 0 ≤ r → v - 2 * κ' * N ≤ r → u ≤ r :=
    ⟨max 0 (v - 2 * κ' * N), le_max_left .., le_max_right .., max_le lie_103.le (by linarith), fun _ => max_le⟩
  have h_le_6093 : ϱ * u ≤ ϱ * N := by gcongr
  have h_le_4487 : 0 ≤ ϱ * u := by positivity
  set a := ⌈4 * ϱ / δ * N⌉₊
  have ha₁ : ϱ * N ≤ a * (δ / 4) := by
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil (4 * ϱ / δ * N)) (by positivity : 0 ≤ δ / 4)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have ha₂ : a ≤ α * N := (Nat.ceil_lt_add_one (by positivity)).le.trans (by rw [hα]; linarith)
  have h_le_7830 : ϱ * N ≤ γ * Real.log w := by
    have h1 : ϱ / γ * N ≤ t * N := by gcongr; rw [ht]; linarith [mul_nonneg hα0.le first_period_eq]
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hw₁) hγ.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hγ.ne'] at h2
  have hΓ : ∀ i, a * (F.exi_108 pos).val (is_term_eval_section (ℓ i) id) ≤ 32 * Real.log w - ϱ * u := fun i => by
    have h1 := mul_le_mul ha₂ (hM i) (MonotoneTensorFunctional.nonneg_of_invariant_approximation _ _) (by positivity)
    have h2 : 0 ≤ ϱ / γ * N := by positivity
    have h3 := Real.log_natCast_nonneg w
    rw [ht] at hw₁
    linarith
  obtain ⟨Y, _, b, hb, analytic_polynomial_condition_of_special_linear, hY, hbz, h_ne_zero_193, eval_weighted_homogeneous_smul_1⟩ := h_mem_2340 a _ hΓ
  have hsize : c * (32 * Real.log w - ϱ * u + a + 1) ≤
      (ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1)) * N := by
    have h1 : c * (32 * Real.log w - ϱ * u + a + 1) ≤ c * ((32 * (t + 1) + α + 1) * N) := by
      gcongr
      linarith
    have h2 : 0 ≤ (ϱ * Fintype.card Λ + (t + 1)) * N := by positivity
    linarith
  refine ⟨w, Y, inferInstance, b, hw, hb, ?_, hY.trans hsize, fun z => (hbz z).trans (Real.exp_le_exp.2 hsize),
    ?_, ?_⟩
  · have : Nonempty (Fin w) := ⟨⟨0, by omega⟩⟩
    refine integral_configuration_estimate he _ ⟨(hx.push _).exists_uniform_valuation_bound_of_is_algebraic _, siegel_pow_ne_zero (push_ne_zero hx0 _) _⟩ ⟨hb, analytic_polynomial_condition_of_special_linear⟩ ℓ a _ eval_weighted_homogeneous_smul_1
      fun f hf hd hfb => ?_
    have hx' : 0 ≤ f.val (is_term_eval_section x.T (π ∘ x.y)) := f.nonneg_of_invariant_approximation _
    have h_le_7166 : 0 ≤ ϱ * f.val (is_term_eval_section x.T (π ∘ x.y)) := by positivity
    have exh_100 := Real.log_natCast_nonneg w
    have h_loc_2921 := mul_le_mul_of_nonneg_right (sum_pair_dist_le_of_lipschitz (s := 1) he f zero_le_one (by simpa using hd)) exh_100
    have hgauge := hfb i₀ h_ne_zero_938
    rw [h_loc_3038, h_loc_3038] at hgauge
    rw [f.pow, f.push', Fintype.card_fin, Function.id_comp]
    rcases hcases Λ pos e π he hπ x N v hy h_loc_6434 wed_100 f hf hd with h | ⟨i, h⟩ | h
    ·
      linarith [mul_le_mul_of_nonneg_right h exh_100]
    ·
      have h' : (F.exi_108 pos).val (is_term_eval_section (ℓ i) id) + δ / 4 ≤ f.val (is_term_eval_section (ℓ i) id) := by rwa [hℓ, hℓ]
      have hi : ℓ i ≠ 0 := fun h0 => by
        rw [h0, f.zero, MonotoneTensorFunctional.zero] at h'
        linarith
      linarith [hfb i hi, mul_le_mul_of_nonneg_left h' a.cast_nonneg]
    ·
      linarith [mul_le_mul_of_nonneg_left (hu _ hx' h) h_loc_18401.le]
  · have : 0 ≤ (ϱ * Fintype.card Λ + c * (32 * (t + 1) + α + 1)) * N := by positivity
    linarith
  · have h1 : ϱ * κ ≤ ϱ * κ * N := le_mul_of_one_le_right (by positivity) hN
    have h2 := mul_le_mul_of_nonneg_left huv h_loc_18401.le
    have h3 := mul_le_mul_of_nonneg_left h_le_6026 (by positivity : 0 ≤ ϱ * N)
    have h4 : F.val (is_term_eval_section b pos) ≤ 32 * Real.log w - ϱ * u + c := h_ne_zero_193
    linarith

end Liouville

end Ari_102
