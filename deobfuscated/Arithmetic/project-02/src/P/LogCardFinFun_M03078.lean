module

public import P.ExpansionSumOverChoices_M22577
public import P.GeodesicDistSqLe_M73630
public import P.ExistsUniformSeparation_M97588
public import P.ExistsBoundAfterMatrixMap_M73617
import P.ExistsBalancedAffineRescaling_M30563

@[expose] public section

open Finset Filter Topology

namespace Ari_102

namespace finite_index_family_2
variable {Q : Type} [Fintype Q] [DecidableEq Q]

private theorem evaluation_distance_bound {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : MonotoneTensorFunctional P) (T : (V → A) → ℚ)
    (y y' : V → P) : F.val (is_term_eval_section T y') ≤ F.val (is_term_eval_section T y) + Real.log (Fintype.card A) * ∑ v, F.d (y v) (y' v) := by
  rw [mul_sum]
  exact F.eval_section_le_log_card_sum T y y' (fun _ => univ) fun _ _ _ => mem_univ _

private theorem val_eval_section_le_1 {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : MonotoneTensorFunctional P) (T : (V → A) → ℚ)
    (z : P) (y : V → P) {t : ℝ} (ht : ∀ v, F.d z (y v) ≤ t) :
    F.val (is_term_eval_section T y) ≤ Real.log (Fintype.card A) * (Fintype.card V * t) := by
  have h := evaluation_distance_bound F T (fun _ => z) y
  rw [F.number_field_polynomial_of_local_data T (fun _ => z) fun _ _ => rfl, zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _))
  simpa using sum_le_card_nsmul univ _ t fun v _ => ht v

omit [DecidableEq Q] in
private theorem log_card_fin_fun (ι : Type) [Fintype ι] [DecidableEq ι] :
    Real.log (Fintype.card (ι → Q)) = Fintype.card ι * Real.log (Fintype.card Q) := by
  rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow]

private theorem tensor_section_vanishing {P : Type} (F : MonotoneTensorFunctional P) (L : Fin 3 → (MarkedLabel → Q) → ℚ) {k : ℕ} (τ : Fin 3 → ℕ)
    (M : Finset (Fin k)) (z : P) (y : MarkedLabel → P) {t : ℝ} (ht : ∀ l, F.d z (y l) ≤ t)
    (h0 : (fun x : MarkedLabel → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * com_108 L k τ M x) ≠ 0) :
    F.val (is_term_eval_section (fun x : MarkedLabel → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * com_108 L k τ M x) y) ≤
      #M * F.val (is_term_eval_section (L 0) y) + (k - #M) * (4 * t * Real.log (Fintype.card Q)) := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  have hL : ∀ _ : M, L 0 ≠ 0 := fun i h => prod_ne_zero_iff.1 (left_ne_zero_of_mul hx₀) i i.2 (by rw [h]; rfl)
  let R : (MarkedLabel → {i // i ∉ M} → Q) → ℚ := fun u => com_108 L k τ M fun l i => if h : i ∈ M then x₀ l i else u l ⟨i, h⟩
  have hres : BasedComparisonFamily (fun x : MarkedLabel → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * com_108 L k τ M x)
      (exists_bounded_integer_kernel_generators (family_comparison_of_pointwise (X := fun (_ : M) (_ : MarkedLabel) => Q) fun _ => L 0) R) :=
    BasedComparisonFamily.sub' (fun _ a => (fun i => a i, fun i => a i)) fun x => by
      rw [← prod_coe_sort M, comap_congr L τ M (z' := fun l i => if i ∈ M then x₀ l i else x l i)
        fun l i hi => (ite_eq_right hi).symm]
      rfl
  refine (F.exists_residue_specialization hres y).trans ((F.mat_101 _ _ y).trans (add_le_add (le_of_eq ?_) ?_))
  · rw [F.family_comparison_of_pointwise _ hL, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  · refine (val_eval_section_le_1 F R z y ht).trans_eq ?_
    have hk : #M ≤ k := by simpa using card_le_univ M
    rw [log_card_fin_fun, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Nat.cast_sub hk]
    simp only [MarkedLabel, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    ring

theorem tensor_section_bound {P : Type} (F : MonotoneTensorFunctional P) (L : Fin 3 → (MarkedLabel → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) {μ : ℕ}
    (hμ : μ ≤ τ 0) (hk : μ ≤ k) (z : P) (y w : MarkedLabel → P) {t : ℝ} (ht : ∀ l, F.d z (y l) ≤ t) :
    F.val (is_term_eval_section (prime_bound_finset_combination L k τ) y) ≤ μ * (F.val (is_term_eval_section (L 0) w) + Real.log (Fintype.card Q) * ∑ l, F.d (w l) (y l)) +
      (k - μ) * (4 * t * Real.log (Fintype.card Q)) + 4 * t * Real.log (k.choose μ) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hC := Real.log_natCast_nonneg (k.choose μ)
  have exc_101 : 0 ≤ t := (F.degree_nonneg_of_frame ..).trans (ht default)
  have hg : F.g y ≤ 4 * t := (F.configuration_bound_le_sum y z).trans (by simpa using sum_le_card_nsmul univ _ t fun l _ => ht l)
  have hsum : prime_bound_finset_combination L k τ = ∑ M : powersetCard μ (univ : Finset (Fin k)),
      fun x : MarkedLabel → Fin k → Q => (∏ i ∈ M.1, L 0 fun l => x l i) * com_108 L k τ M x := funext fun x => by
    rw [product_comap_sum_formula L τ hμ, Finset.sum_apply, ← sum_coe_sort]
  by_cases h0 : prime_bound_finset_combination L k τ = 0
  · have hd : 0 ≤ ∑ l, F.d (w l) (y l) := sum_nonneg fun _ _ => F.degree_nonneg_of_frame ..
    have wed_100 := F.nonneg_of_invariant_approximation (is_term_eval_section (L 0) w)
    have hk' : (0 : ℝ) ≤ k - μ := sub_nonneg.2 (by exact_mod_cast hk)
    rw [h0, F.zero]
    positivity
  rw [hsum] at h0 ⊢
  refine (F.bound_of_disjoint_prime_supports _ y (fun M hM => ?_) h0).trans (add_le_add le_rfl ?_)
  · have h := tensor_section_vanishing F L τ M.1 z y ht hM
    rw [(mem_powersetCard.1 M.2).2] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (evaluation_distance_bound F (L 0) w y) μ.cast_nonneg) le_rfl)
  · rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right hg hC

private theorem geodesic_tensor_case_analysis {P : Type} (G : GeodesicTensorFunctional P) {g k : ℕ} (hg : 0 < g) (L : Fin 3 → (MarkedLabel → Q) → ℚ)
    (τ : IntegralityAndDegreeGrowthBounds g k) (μ : EquivariantResidueModel g → ℕ) (hμ : ∀ s, μ s ≤ τ s 0) (z : EquivariantResidueModel g → P) (Φ : PairedFrameCondition g → P)
    (c : EquivariantResidueModel g → MarkedLabel → P) (y : Moc_101 g → P) {σ ε : ℝ} (hσ : ∀ s, G.val (is_term_eval_section (L 0) (c s)) ≤ σ)
    (matrix_commutator_sum_identity : ∀ s l, G.d (z s) (Φ (marked_residue_condition s l)) ≤ 1 / g)
    (h_arg_169 : ∑ s, ∑ l, G.d (G.exists_iterate_stable_prime_subset (z s) (c s l) (1 / g)) (Φ (marked_residue_condition s l)) ≤ ε * g)
    (product_index_transfer : ∀ e, G.d (Φ (measure_condition_of_local_transfer e)) (y e) ≤ ε) :
    G.val (is_term_eval_section (bal_100 L τ) y) ≤
      ((∑ s, (μ s : ℝ)) * σ + (k * (g : ℝ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / g + 5 * ε * k * g * Real.log (Fintype.card Q) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hk : ∀ s, μ s ≤ k := fun s => (hμ s).trans (τ s 0).is_le
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hr : 1 / (g : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).2 hg1⟩
  have hw : ∀ s, G.val (is_term_eval_section (L 0) fun l => G.exists_iterate_stable_prime_subset (z s) (c s l) (1 / g)) ≤ 1 / g * σ := fun s => by
    have h := G.hol_100 (L 0) (fun _ => z s) (c s) _ hr fun l => G.dist_interpolate_2 (z s) (c s l) _ hr
    rw [G.number_field_polynomial_of_local_data (L 0) (fun _ => z s) fun _ _ => rfl, mul_zero, zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hσ s) hr.1)
  have h_loc_16293 : ∀ s, G.val (is_term_eval_section (prime_bound_finset_combination L k fun c => τ s c) (Φ ∘ marked_residue_condition s)) ≤
      (μ s * σ + (k - μ s) * (4 * Real.log (Fintype.card Q)) + 4 * Real.log (k.choose (μ s))) / g +
        k * Real.log (Fintype.card Q) * ∑ l, G.d (G.exists_iterate_stable_prime_subset (z s) (c s l) (1 / g)) (Φ (marked_residue_condition s l)) := fun s => by
    have h := tensor_section_bound G.toMonotoneTensorFunctional L k (fun c => τ s c) (hμ s) (hk s) (z s) (Φ ∘ marked_residue_condition s)
      (fun l => G.exists_iterate_stable_prime_subset (z s) (c s l) (1 / g)) (matrix_commutator_sum_identity s)
    have h1 := mul_le_mul_of_nonneg_left (hw s) (μ s).cast_nonneg
    have h2 := mul_le_mul_of_nonneg_right (show (μ s : ℝ) ≤ k by exact_mod_cast hk s)
      (mul_nonneg hQ (sum_nonneg (s := univ) fun l _ => G.degree_nonneg_of_frame (G.exists_iterate_stable_prime_subset (z s) (c s l) (1 / g)) (Φ (marked_residue_condition s l))))
    simp only [Function.comp] at h ⊢
    rw [div_eq_mul_one_div]
    linarith
  have h_loc_9913 := (evaluation_value_le_sum G.toMonotoneTensorFunctional _ Φ).trans (sum_le_sum fun s _ => h_loc_16293 s)
  rw [sum_add_distrib, ← sum_div, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, ← mul_sum,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, mul_comm _ (k : ℝ)] at h_loc_9913
  have h_loc_5964 : ∑ e, G.d (Φ (measure_condition_of_local_transfer e)) (y e) ≤ 4 * g * ε := by
    refine (sum_le_card_nsmul univ _ ε fun e _ => product_index_transfer e).trans_eq ?_
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    ring
  have homogeneous_component_mem_move := evaluation_distance_bound G.toMonotoneTensorFunctional (bal_100 L τ) (Φ ∘ measure_condition_of_local_transfer) y
  rw [log_card_fin_fun, Fintype.card_fin] at homogeneous_component_mem_move
  have h_le_6249 : 0 ≤ k * Real.log (Fintype.card Q) := by positivity
  have h1 := mul_le_mul_of_nonneg_left h_arg_169 h_le_6249
  have h2 := mul_le_mul_of_nonneg_left h_loc_5964 h_le_6249
  unfold bal_100 at homogeneous_component_mem_move ⊢
  simp only [Function.comp] at homogeneous_component_mem_move h_loc_9913
  linarith

theorem eventually_residue_multiplicity_bound {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ q : ℕ, ∀ (h k : ℕ), 0 < h →
    ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (MarkedLabel → Q) → ℚ) (τ : IntegralityAndDegreeGrowthBounds (2 * m * h) k)
      (μ : EquivariantResidueModel (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : MonotoneTensorFunctional (FiniteSetWithZeroAndFinset m)) (σ : ℝ), finite_ball_distance_condition F.d →
      (∀ α, F.val (is_term_eval_section (L 0) (target α)) ≤ σ) →
      F.val (is_term_eval_section (bal_100 L τ) fun e => split_weight_coordinates (rescale_ultrascale e)) + h * k * q * Real.log (Fintype.card Q) * ball_distance_bound F.d ≤
        ((∑ s, (μ s : ℝ)) * σ + (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
          4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
        (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q) := by
  filter_upwards [eventually_exists_metric_map (show 0 < ε / 5 by positivity), eventually_gt_atTop 0] with m ⟨κ, hκ, h_arg_169⟩ hm
  obtain ⟨γ, hγ, h_arg_8270⟩ :=
    exists_uniform_separation ball_block_equiv 2 κ two_pos hκ (idempotent_glue_mul m) (PrimeIdealModel.ball_block_equiv_corners hm) PrimeIdealModel.abs_ball_block_equiv_le
  refine ⟨⌈32 * m / γ⌉₊, fun h k hh Q _ _ L τ μ hμ F σ hd hσ => ?_⟩
  have hq : 32 * m ≤ ⌈32 * m / γ⌉₊ * γ := (div_le_iff₀ hγ).1 (Nat.le_ceil _)
  generalize ⌈32 * m / γ⌉₊ = q at hq ⊢
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hg : 0 < 2 * m * h := by positivity
  by_cases hdiag : ball_distance_bound F.d < 8 * √2 - γ
  ·
    have h_loc_1657 := val_eval_section_le_1 F (bal_100 L τ) (PrimeIdealModel.exists_balanced_affine_rescaling m) (fun e => split_weight_coordinates (rescale_ultrascale e))
      fun _ => PrimeIdealModel.dist_center_le_four hm hd _
    rw [log_card_fin_fun] at h_loc_1657
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h_loc_1657
    have h_le_6533 : 0 ≤ σ := (F.nonneg_of_invariant_approximation _).trans (hσ fun _ => ⟨0, by omega⟩)
    have hk : ∑ s, (μ s : ℝ) ≤ k * (2 * m * h : ℕ) ^ 2 := by
      refine (sum_le_card_nsmul univ _ (k : ℝ) fun s _ => ?_).trans_eq ?_
      · exact_mod_cast (hμ s).trans (τ s 0).is_le
      · rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_comm]
    have hC : 0 ≤ ∑ s, Real.log (k.choose (μ s)) := sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    have hk' := sub_nonneg.2 hk
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have h1 := mul_le_mul_of_nonneg_left hdiag.le (show 0 ≤ h * k * q * Real.log (Fintype.card Q) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hq (show 0 ≤ h * k * Real.log (Fintype.card Q) by positivity)
    have h3 : 0 ≤ ε * k * (2 * m * h : ℕ) * Real.log (Fintype.card Q) := by positivity
    push_cast at h_loc_1657
    linarith
  · obtain ⟨P, G, ι, rfl⟩ := F.exists_bounded_galois_extension
    simp only [ball_distance_bound, MonotoneTensorFunctional.pullback_distance, not_lt] at hdiag
    obtain ⟨Φ, hlip, h_loc_19040⟩ := h_arg_8270 G ι (fun p p' hp => by simpa using hd p p' hp) (by linarith)
    obtain ⟨h₁, h₂⟩ := h_arg_169 h hh G ι Φ hlip h_loc_19040
    have com_102 := geodesic_tensor_case_analysis G hg L τ μ hμ (fun s => Φ (residue_block_equiv_1 s)) (fun e => Φ (block_equiv_of_measure e))
      (fun s l => ι (target (one_le_valuation_of_integral_ratios s) l)) (fun e => ι (split_weight_coordinates (rescale_ultrascale e))) (fun s => hσ (one_le_valuation_of_integral_ratios s))
      (fun s l => (hlip _ _ (PrimeIdealModel.abs_residue_block_le_two s) (PrimeIdealModel.abs_frame_block_le_two _)).trans_eq (PrimeIdealModel.abs_marked_residue s l)) h₁ h₂
    have h1 := mul_le_mul_of_nonneg_left (PrimeIdealModel.tensor_metric_bound hm _ hd)
      (show 0 ≤ h * k * q * Real.log (Fintype.card Q) by positivity)
    refine (add_le_add com_102 h1).trans_eq ?_
    ring

end finite_index_family_2

end Ari_102
