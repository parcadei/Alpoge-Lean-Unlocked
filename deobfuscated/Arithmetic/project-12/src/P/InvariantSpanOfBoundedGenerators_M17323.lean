module

public import P.EvalWeightedHomogeneousScale_M22195
import P.TendstoNormalizedShift_M09881
import P.EventuallyOneLeScale_M11041

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.number_field_zeta_condition
open MetricCone Con_101 NumberFieldApproximationData

namespace ResidueDerivationData
variable {R : UltrafilterScale} {S : ResidueDerivationData R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.IteratedIdealBounds}

theorem exists_term_of_positive_radius (x : S.X) (β : ℝ) {ϱ : ℝ} (h_loc_1054 : 0 < ϱ) : ∃ T, S.IsTerm T ∧
    (S.exists_map_of_aeval_eq_zero_iff x).step (β + 2 * ϱ) ≤ S.exists_multiple_of_eigenvalue_mem T ∧ S.exists_multiple_of_eigenvalue_mem T ≤ (S.exists_map_of_aeval_eq_zero_iff x).step (β - ϱ) ∧
    ∀ z, S.valuation_estimate_of_local_coordinates.Top (P₀ R) z → S.point_pair_value x z = S.D x →
      -(isi_100 z * √(val ((S.exists_map_of_aeval_eq_zero_iff x).step (β - ϱ)) - val ((S.exists_map_of_aeval_eq_zero_iff x).step (β + 2 * ϱ)))) ≤ S.subspace_weight z T := by
  lift ϱ to ℝ≥0 using h_loc_1054.le
  obtain ⟨y, rep, least⟩ := S.exists_integral_quadratic_vector x
  obtain ⟨ρ, scaled_pair_sum, -⟩ := rep.1.range
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℤ, ∀ i, |(a i : ℝ) - β * S.lam i| ≤ 1 :=
    ⟨fun i => ⌈β * S.lam i⌉, fun i => abs_le.2 ⟨by linarith [Int.le_ceil (β * S.lam i)],
      by linarith [Int.ceil_lt_add_one (β * S.lam i)]⟩⟩
  obtain ⟨k, pos, hk⟩ : ∃ k : ℕ → ℕ, (∀ i, 0 < k i) ∧ ∀ i, ϱ * S.lam i ≤ (k i : ℝ) ∧ (k i : ℝ) ≤ ϱ * S.lam i + 1 :=
    ⟨fun i => ⌊(ϱ : ℝ) * S.lam i⌋₊ + 1, fun _ => Nat.succ_pos _, fun i => by
      push_cast
      exact ⟨(Nat.lt_floor_add_one _).le, add_le_add (Nat.floor_le (by positivity)) le_rfl⟩⟩
  have hk' : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1 := fun i => abs_le.2 ⟨by linarith [(hk i).1], by linarith [(hk i).2]⟩
  have high := rep.step_le_initial_term (tendsto_normalized_shift ha) (sub_le_self β h_loc_1054.le)
  have low := rep.filtration_step_le_component_sum (β := β + 2 * ϱ) (b := fun i => a i + k i)
    (by simpa only [add_div] using (tendsto_normalized_shift ha).add (tendsto_normalized_shift hk')) (by linarith)
  obtain ⟨summand_witt_lift, hm, eq_zero_of_mem_kernel⟩ := exists_limit_lift_of_minimal_height (k := k) (c := 2 * ϱ + 3) rep least a
    (S.eventually_one_le_scale_1.mono fun i hi => by push_cast; linarith [(hk i).2])
  choose j hj hj' exists_integral_tuple_of_valuation_bounds using fun i => exists_step_degree_le (a i) (k i) (rep.1.fin i) (scaled_pair_sum i) (pos i)
  have word := fun i => (rep.1.fin i).2 (j i)
  obtain ⟨tm, height⟩ := term_height_lower_bound hm.1 h_loc_1054 word fun i =>
    (mul_le_mul_of_nonneg_right (hk i).1 (neg_nonneg.2 (S.d.nonpos _ (word i)))).trans (exists_integral_tuple_of_valuation_bounds i)
  refine ⟨_, tm, low.trans (OrderHomClass.mono S.exists_multiple_of_eigenvalue_mem fun i => (y i).anti (by exact_mod_cast hj' i)),
    (OrderHomClass.mono S.exists_multiple_of_eigenvalue_mem fun i => (y i).anti (by exact_mod_cast (hj i).le)).trans high, fun z top e => ?_⟩
  have mab_100 := (rounded_step_is_term hm (fun i => ⟨hj i, hj' i⟩) hk' tm).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (sub_le_sub (val_mono high) (val_mono low))) h_loc_1054.le)
  have exists_eval_growth_lipschitz := (point_pair_sub_le summand_witt_lift _ z).trans (mul_le_mul_of_nonneg_right mab_100 dist_nonneg)
  rw [point_pair_value_smul_left] at exists_eval_growth_lipschitz
  refine le_of_mul_le_mul_left ?_ h_loc_1054
  rw [subspace_weight]
  linarith [eq_zero_of_mem_kernel z top e]

private theorem IsTerm.subspace_weight_nonpos (h : S.IsTerm T) (top : S.valuation_estimate_of_local_coordinates.Top (P₀ R) z) : S.subspace_weight z T ≤ 0 := by
  have le : S.point_pair_value (S.is_algebraic_of_mem_adjoin_1 T) z ≤ S.D (S.is_algebraic_of_mem_adjoin_1 T) := top _
  rw [subspace_weight]
  linarith [h.lift_weight_le_neg_coefficient_bound]

private theorem IsTerm.neg_norm_le_coefficient_bound (h : S.IsTerm T) (z : S.X) : S.subspace_weight z T - isi_100 z ≤ S.coefficient_bound_of_algebraic_independence T := by
  have one : dist (S.is_algebraic_of_mem_adjoin_1 T) 0 ≤ 1 := by
    refine (initial_map_preserves_cone_pairing.isi_100 _).ge.trans (h.initial_term_lift_eq ▸ (Mri_100.size_le_of_bounded_filtration prime_measure_mass_one _).trans ?_)
    exact (sq_le_one_iff₀ (matrix_norm_nonneg _)).1 ((Mri_100.sq_eq_val _).trans_le ((Mri_100.val_le_total _).trans_eq prime_measure_mass_one))
  have zero : S.point_pair_value 0 z = 0 := by simpa only [MetricConeWithPairing.zero_smul', NNReal.coe_zero, zero_mul] using point_pair_value_smul_left 0 0 z
  have exists_eval_growth_lipschitz := (point_pair_sub_le (S.is_algebraic_of_mem_adjoin_1 T) 0 z).trans (mul_le_of_le_one_left dist_nonneg one)
  rw [subspace_weight]
  linarith

private theorem exists_term_representative {T : ℕ → S.IteratedIdealBounds} (tm : ∀ n, S.IsTerm (T n)) {s : S.prime_measure_space}
    (lim : Tendsto (fun n => is_term_conditional_prod (S.exists_multiple_of_eigenvalue_mem (T n)) s) atTop (𝓝 0)) {C : ℝ} (bdd : ∀ n, -C ≤ S.coefficient_bound_of_algebraic_independence (T n)) :
    ∃ V, S.IsTerm V ∧ S.exists_multiple_of_eigenvalue_mem V = s ∧ ∀ δ, Tendsto (fun n => S.coefficient_bound_of_algebraic_independence (T n)) atTop (𝓝 δ) → S.coefficient_bound_of_algebraic_independence V = δ := by
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m, top, hm⟩ := exists_weighted_local_family R.U R.hU (fun n i =>
      dist (S.coefficient_bound_of_algebraic_independence (T n)) (S.d.deg (T n i) / (S.lam i * R.J i)) ≤ 1 / ((n : ℝ) + 1) ∧
      is_term_conditional_prod (T n i) (S.differential_elimination_bound s i) ≤ is_term_conditional_prod (S.exists_multiple_of_eigenvalue_mem (T n)) s + 1 / ((n : ℝ) + 1)) fun n => by
    have pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have mab_100 := S.exists_adic_ultraproduct_field.tendsto_controlled_product_1 (T n) (S.differential_elimination_bound s)
    rw [S.eigenvalue_multiple_right_inverse] at mab_100
    exact ((Metric.tendsto_nhds.1 (tm n).tendsto_normalized_degree _ pos).mono fun i hi => (dist_comm _ _).trans_le hi.le).and
      (mab_100.eventually_le_const (lt_add_of_pos_right _ pos))
  replace hm := hm.mono fun i hi => hi _ le_rfl
  have h_loc_22275 : S.IsTerm fun i => T (m i) i := by
    refine ⟨fun i => (tm _).word i, C + 1, ?_⟩
    filter_upwards [hm, S.eventually_one_le_scale_1, RealScaleEstimates.eventually_one_le_scale R] with i hi h₁ h₂
    have one : 1 / ((m i : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    rw [← neg_mul, ← le_div_iff₀ (by positivity)]
    linarith [(abs_le.1 hi.1).2, bdd (m i)]
  refine ⟨_, h_loc_22275, ?_, fun δ hδ => tendsto_nhds_unique h_loc_22275.tendsto_normalized_degree ((hδ.comp top).congr_dist ?_)⟩
  · refine (eq_of_rel_add_rel_eq_zero (tendsto_nhds_unique (S.exists_adic_ultraproduct_field.tendsto_controlled_product_1 _ (S.differential_elimination_bound s)) ?_)).trans (S.eigenvalue_multiple_right_inverse s)
    exact squeeze_zero' (.of_forall fun _ => controlled_product_nonneg_1 _ _) (hm.mono fun _ hi => hi.2)
      (by simpa only [add_zero, Function.comp_def] using (lim.add small).comp top)
  · exact squeeze_zero' (.of_forall fun _ => dist_nonneg) (hm.mono fun _ hi => hi.1) (small.comp top)

theorem invariant_span_of_bounded_generators (x : S.X) {β : ℝ} (hc : ContinuousAt (fun c => val ((S.exists_map_of_aeval_eq_zero_iff x).step c)) β) {z₀ : S.X}
    (h₀ : S.valuation_estimate_of_local_coordinates.Top (P₀ R) z₀) (e₀ : S.point_pair_value x z₀ = S.D x) : ∃ T, S.exists_multiple_of_eigenvalue_mem T = (S.exists_map_of_aeval_eq_zero_iff x).step β ∧
    ∀ z, S.valuation_estimate_of_local_coordinates.Top (P₀ R) z → S.point_pair_value x z = S.D x → S.ultrafilter_bounded z T := by
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose T tm low high bound using fun n => exists_term_of_positive_radius x β (pos n)
  set ε : ℕ → ℝ := fun n =>
    val ((S.exists_map_of_aeval_eq_zero_iff x).step (β - 1 / ((n : ℝ) + 1))) - val ((S.exists_map_of_aeval_eq_zero_iff x).step (β + 2 * (1 / ((n : ℝ) + 1))))
  have hε : Tendsto ε atTop (𝓝 0) := by
    have left := hc.tendsto.comp (by simpa only [sub_zero] using small.const_sub β)
    have right := hc.tendsto.comp (by simpa only [mul_zero, add_zero] using (small.const_mul 2).const_add β)
    simpa only [sub_self, Function.comp_def] using left.sub right
  have mab_100 : ∀ n, is_term_conditional_prod (S.exists_multiple_of_eigenvalue_mem (T n)) ((S.exists_map_of_aeval_eq_zero_iff x).step β) ≤ ε n := fun n =>
    sub_le_sub (val_mono (sup_le (high n) ((S.exists_map_of_aeval_eq_zero_iff x).anti (by linarith [pos n]))))
      (val_mono (le_inf (low n) ((S.exists_map_of_aeval_eq_zero_iff x).anti (by linarith [pos n]))))
  have one : ∀ n, √(ε n) ≤ 1 := fun n => Real.sqrt_le_one.2
    ((sub_le_self _ (Mri_100.padic_val_rat_nonneg_of_abs_le_one _)).trans ((Mri_100.val_le_total _).trans_eq prime_measure_mass_one))
  obtain ⟨V, h_loc_22275, cls, deg⟩ := exists_term_representative tm (squeeze_zero (fun _ => controlled_product_nonneg_1 _ _) mab_100 hε)
    (C := 2 * isi_100 z₀) fun n => by
      linarith [(tm n).neg_norm_le_coefficient_bound z₀, bound n z₀ h₀ e₀, mul_le_of_le_one_right (dist_nonneg : 0 ≤ isi_100 z₀) (one n)]
  refine ⟨V, cls, fun z top e => ⟨h_loc_22275, ?_⟩⟩
  have root : Tendsto (fun n => √(ε n)) atTop (𝓝 0) := by simpa only [Real.sqrt_zero] using hε.sqrt
  have psi : Tendsto (fun n => S.subspace_weight z (T n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [mul_zero, neg_zero] using (root.const_mul (isi_100 z)).neg)
      tendsto_const_nhds (fun n => bound n z top e) fun n => (tm n).subspace_weight_nonpos top
  have modular_matrix_entry : Tendsto (fun n => S.point_pair_value (S.is_algebraic_of_mem_adjoin_1 (T n)) z) atTop (𝓝 (S.point_pair_value (S.is_algebraic_of_mem_adjoin_1 V) z)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa only [zero_mul] using root.mul_const (isi_100 z)))
    have close : dist (S.is_algebraic_of_mem_adjoin_1 (T n)) (S.is_algebraic_of_mem_adjoin_1 V) ≤ √(ε n) :=
      Real.le_sqrt_of_sq_le (((tm n).dist_lift_le_indicator_dist h_loc_22275).trans (cls ▸ mab_100 n))
    have := mul_le_mul_of_nonneg_right close (dist_nonneg : 0 ≤ isi_100 z)
    exact abs_sub_le_iff.2 ⟨(point_pair_sub_le _ _ z).trans this, (point_pair_sub_le _ _ z).trans (dist_comm (S.is_algebraic_of_mem_adjoin_1 V) _ ▸ this)⟩
  rw [subspace_weight, deg _ (by simpa only [subspace_weight, add_sub_cancel_right] using psi.sub modular_matrix_entry), zero_sub, neg_add_cancel]

end ResidueDerivationData
end Ari_102.number_field_zeta_condition
