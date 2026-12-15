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

private theorem evaluation_distance_bound {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : MonotoneTensorFunctional P)
    (T : (V → A) → ℚ) (y y' : V → P) :
    F.val (is_term_eval_section T y') ≤ F.val (is_term_eval_section T y) + Real.log (Fintype.card A) * ∑ v, F.d (y v) (y' v) := by
  have h := F.eval_section_le_log_card_sum T y y' (fun _ => univ) fun _ _ _ => mem_univ _
  simpa [← mul_sum] using h

private theorem val_eval_section_le_1 {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : MonotoneTensorFunctional P)
    (T : (V → A) → ℚ) (z : P) (y : V → P) {t : ℝ} (ht : ∀ v, F.d z (y v) ≤ t) :
    F.val (is_term_eval_section T y) ≤ Real.log (Fintype.card A) * (Fintype.card V * t) := by
  have h := evaluation_distance_bound F T (fun _ => z) y
  rw [F.number_field_polynomial_of_local_data T (fun _ => z) fun _ _ => rfl, zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _))
  simpa using sum_le_card_nsmul univ _ t fun v _ => ht v

omit [DecidableEq Q] in
private theorem log_card_fin_fun (ι : Type) [Fintype ι] [DecidableEq ι] :
    Real.log (Fintype.card (ι → Q)) = Fintype.card ι * Real.log (Fintype.card Q) := by
  rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow]

private theorem tensor_section_vanishing {P : Type} (F : MonotoneTensorFunctional P) (L : Fin 3 → (MarkedLabel → Q) → ℚ) {k : ℕ}
    (τ : Fin 3 → ℕ) (M : Finset (Fin k)) (z : P) (y : MarkedLabel → P) {t : ℝ} (ht : ∀ l, F.d z (y l) ≤ t)
    (h0 : (fun x : MarkedLabel → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * com_108 L k τ M x) ≠ 0) :
    F.val (is_term_eval_section (fun x : MarkedLabel → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * com_108 L k τ M x) y) ≤
      #M * F.val (is_term_eval_section (L 0) y) + (k - #M) * (4 * t * Real.log (Fintype.card Q)) := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  let R : (MarkedLabel → ↥Mᶜ → Q) → ℚ := fun u =>
    com_108 L k τ M fun l i => if hi : i ∈ M then x₀ l i else u l ⟨i, mem_compl.2 hi⟩
  have hR := val_eval_section_le_1 F R z y ht
  simp only [log_card_fin_fun, Fintype.card_coe, card_compl, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_bool] at hR
  push_cast [Nat.cast_sub (by simpa using M.card_le_univ : #M ≤ k)] at hR
  calc _ ≤ F.val (is_term_eval_section (exists_bounded_integer_kernel_generators (family_comparison_of_pointwise fun _ : ↥M => L 0) R) y) :=
        F.exists_residue_specialization (BasedComparisonFamily.sub' (fun _ x => (fun i : ↥M => x i, fun i : ↥Mᶜ => x i)) fun x => by
          simp only [exists_bounded_integer_kernel_generators, family_comparison_of_pointwise, R]
          congr 1
          · exact (prod_coe_sort M fun i => L 0 fun l => x l i).symm
          · exact comap_congr L τ M fun l i hi => by rw [dite_eq_right hi]) y
    _ ≤ _ := F.mat_101 _ _ y
    _ ≤ _ := by
      rw [F.family_comparison_of_pointwise _ (fun i hz => hx₀ (by
        show _ * _ = 0; rw [prod_eq_zero i.prop (by rw [hz]; rfl), zero_mul])) y, sum_const,
        card_univ, Fintype.card_coe, nsmul_eq_mul]
      linarith

theorem tensor_section_bound {P : Type} (F : MonotoneTensorFunctional P) (L : Fin 3 → (MarkedLabel → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ)
    {μ : ℕ} (hμ : μ ≤ τ 0) (hk : μ ≤ k) (z : P) (y w : MarkedLabel → P) {t : ℝ}
    (ht : ∀ l, F.d z (y l) ≤ t) :
    F.val (is_term_eval_section (prime_bound_finset_combination L k τ) y) ≤
      μ * (F.val (is_term_eval_section (L 0) w) + Real.log (Fintype.card Q) * ∑ l, F.d (w l) (y l)) +
      (k - μ) * (4 * t * Real.log (Fintype.card Q)) + 4 * t * Real.log (k.choose μ) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have exc_101 : 0 ≤ t := (F.degree_nonneg_of_frame _ _).trans (ht (0, true))
  have hc := Real.log_natCast_nonneg (k.choose μ)
  have hsum : F.g y ≤ 4 * t := (F.configuration_bound_le_sum y z).trans <| by
    simpa using sum_le_card_nsmul univ _ t fun l _ => ht l
  by_cases h0 : prime_bound_finset_combination L k τ = 0
  · rw [h0, F.zero]
    have := mul_nonneg (Nat.cast_nonneg μ) (add_nonneg (F.nonneg_of_invariant_approximation (is_term_eval_section (L 0) w))
      (mul_nonneg hQ (sum_nonneg fun l (_ : l ∈ univ) => F.degree_nonneg_of_frame (w l) (y l))))
    have := mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 hk)) (mul_nonneg exc_101 hQ)
    nlinarith
  rw [(funext (product_comap_sum_formula L τ hμ)).trans (sum_fn _ _).symm,
    ← sum_coe_sort (powersetCard μ univ)] at h0 ⊢
  refine (F.bound_of_disjoint_prime_supports _ y (s := μ * (F.val (is_term_eval_section (L 0) w) + Real.log (Fintype.card Q) *
    ∑ l, F.d (w l) (y l)) + (k - μ) * (4 * t * Real.log (Fintype.card Q)))
    (fun M hM => ?_) h0).trans ?_
  · have h1 := tensor_section_vanishing F L τ M.1 z y ht hM
    rw [(mem_powersetCard.1 M.2).2] at h1
    have := mul_le_mul_of_nonneg_left (evaluation_distance_bound F (L 0) w y) (Nat.cast_nonneg μ)
    linarith
  · simp only [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
    have := mul_le_mul_of_nonneg_right hsum hc
    linarith

private theorem geodesic_tensor_case_analysis {P : Type} (G : GeodesicTensorFunctional P) {g k : ℕ} (hg : 0 < g)
    (L : Fin 3 → (MarkedLabel → Q) → ℚ) (τ : IntegralityAndDegreeGrowthBounds g k) (μ : EquivariantResidueModel g → ℕ) (hμ : ∀ s, μ s ≤ τ s 0)
    (z : EquivariantResidueModel g → P) (Φ : PairedFrameCondition g → P)
    (c : EquivariantResidueModel g → MarkedLabel → P) (y : Moc_101 g → P) {σ ε : ℝ} (hσ : ∀ s, G.val (is_term_eval_section (L 0) (c s)) ≤ σ)
    (matrix_commutator_sum_identity : ∀ s l, G.d (z s) (Φ (marked_residue_condition s l)) ≤ 1 / g)
    (h_arg_169 : ∑ s, ∑ l, G.d (G.exists_iterate_stable_prime_subset (z s) (c s l) (1 / g)) (Φ (marked_residue_condition s l)) ≤ ε * g)
    (product_index_transfer : ∀ e, G.d (Φ (measure_condition_of_local_transfer e)) (y e) ≤ ε) :
    G.val (is_term_eval_section (bal_100 L τ) y) ≤
      ((∑ s, (μ s : ℝ)) * σ + (k * (g : ℝ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / g + 5 * ε * k * g * Real.log (Fintype.card Q) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hr : (1 / g : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hg').2 (by exact_mod_cast hg)⟩
  have h_loc_16293 : ∀ s, G.val (is_term_eval_section (prime_bound_finset_combination L k fun c => (τ s c : ℕ)) (Φ ∘ marked_residue_condition s)) ≤
      μ s * σ * (1 / g) + k * Real.log (Fintype.card Q) *
        ∑ l, G.d (G.exists_iterate_stable_prime_subset (z s) (c s l) (1 / g)) (Φ (marked_residue_condition s l)) +
      (k - μ s) * (4 * (1 / g) * Real.log (Fintype.card Q)) +
        4 * (1 / g) * Real.log (k.choose (μ s)) := by
    intro s
    have hk : μ s ≤ k := (hμ s).trans (τ s 0).is_le
    have h := tensor_section_bound G.toMonotoneTensorFunctional L k (fun c => τ s c) (hμ s) hk (z s) (Φ ∘ marked_residue_condition s)
      (fun l => G.exists_iterate_stable_prime_subset (z s) (c s l) (1 / g)) fun l => matrix_commutator_sum_identity s l
    have wed_100 := G.toMonotoneTensorFunctional.hol_100 (L 0) (fun _ => z s) (c s) (fun l => G.exists_iterate_stable_prime_subset (z s) (c s l) (1 / g)) hr
      fun l => G.dist_interpolate_2 _ _ _ hr
    rw [G.number_field_polynomial_of_local_data (L 0) (fun _ => z s) fun _ _ => rfl] at wed_100
    have e1 := mul_le_mul_of_nonneg_left wed_100 (Nat.cast_nonneg (μ s))
    have e2 := mul_le_mul_of_nonneg_left (hσ s) (by positivity : (0 : ℝ) ≤ μ s * (1 / g))
    have spe_100 := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk : (μ s : ℝ) ≤ k)
      (mul_nonneg hQ (sum_nonneg fun l _ => G.degree_nonneg_of_frame _ _ :
        0 ≤ ∑ l, G.d (G.exists_iterate_stable_prime_subset (z s) (c s l) (1 / g)) (Φ (marked_residue_condition s l))))
    simp only [Function.comp_apply] at h
    linarith
  have hΦ := evaluation_distance_bound G.toMonotoneTensorFunctional (bal_100 L τ) (Φ ∘ measure_condition_of_local_transfer) y
  rw [log_card_fin_fun, Fintype.card_fin] at hΦ
  have h_loc_5964 := sum_le_card_nsmul univ (fun e => G.d ((Φ ∘ measure_condition_of_local_transfer) e) (y e)) ε fun e _ => product_index_transfer e
  have h_le_8438 : G.val (is_term_eval_section (bal_100 L τ) (Φ ∘ measure_condition_of_local_transfer)) ≤
      ∑ s, G.val (is_term_eval_section (prime_bound_finset_combination L k fun c => (τ s c : ℕ)) (Φ ∘ marked_residue_condition s)) := evaluation_value_le_sum _ _ _
  have hsum := sum_le_sum fun s (_ : s ∈ univ) => h_loc_16293 s
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
    nsmul_eq_mul] at hsum h_loc_5964
  push_cast at hsum h_loc_5964
  have hk := mul_le_mul_of_nonneg_left h_loc_5964 (mul_nonneg (Nat.cast_nonneg k) hQ)
  have hs := mul_le_mul_of_nonneg_left h_arg_169 (mul_nonneg (Nat.cast_nonneg k) hQ)
  rw [div_eq_mul_one_div _ (g : ℝ)]
  linarith

theorem eventually_residue_multiplicity_bound {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ q : ℕ, ∀ (h k : ℕ), 0 < h →
    ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (MarkedLabel → Q) → ℚ) (τ : IntegralityAndDegreeGrowthBounds (2 * m * h) k)
      (μ : EquivariantResidueModel (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : MonotoneTensorFunctional (FiniteSetWithZeroAndFinset m)) (σ : ℝ), finite_ball_distance_condition F.d →
      (∀ α, F.val (is_term_eval_section (L 0) (target α)) ≤ σ) →
      F.val (is_term_eval_section (bal_100 L τ) fun e => split_weight_coordinates (rescale_ultrascale e)) +
          h * k * q * Real.log (Fintype.card Q) * ball_distance_bound F.d ≤
        ((∑ s, (μ s : ℝ)) * σ +
          (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
          4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
        (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q) := by
  filter_upwards [eventually_exists_metric_map (ε := ε / 5) (by positivity), eventually_gt_atTop 0] with m hs hm
  obtain ⟨κ, hκ, hs⟩ := hs
  obtain ⟨γ, hγ, hr⟩ := exists_uniform_separation (ball_block_equiv (m := m)) 2 κ two_pos hκ (idempotent_glue_mul m)
    (PrimeIdealModel.ball_block_equiv_corners hm) PrimeIdealModel.abs_ball_block_equiv_le
  refine ⟨⌈32 * m / γ⌉₊, fun h k hh Q _ _ L τ μ hμ F σ hd hσ => ?_⟩
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hg : 0 < 2 * m * h := by positivity
  have hq : 32 * (m : ℝ) ≤ ⌈32 * m / γ⌉₊ * γ := (div_le_iff₀ hγ).1 (Nat.le_ceil _)
  have h_le_6533 : 0 ≤ σ := (F.nonneg_of_invariant_approximation _).trans (hσ fun _ => ⟨0, by omega⟩)
  have h_le_7841 : ∀ s, (μ s : ℝ) ≤ k := fun s => by exact_mod_cast (hμ s).trans (τ s 0).is_le
  have h_le_5788 : (0 : ℝ) ≤ h * k * ⌈32 * m / γ⌉₊ * Real.log (Fintype.card Q) :=
    mul_nonneg (by positivity) hQ
  by_cases hlt : ball_distance_bound F.d < 8 * √2 - γ
  · have wed_100 := val_eval_section_le_1 F (bal_100 L τ) (PrimeIdealModel.exists_balanced_affine_rescaling m) (fun e => split_weight_coordinates (rescale_ultrascale e)) (t := 4)
      fun e => PrimeIdealModel.dist_center_le_four hm hd _
    have h1 := sum_le_card_nsmul univ (fun s => (μ s : ℝ)) k fun s _ => h_le_7841 s
    simp only [Fintype.card_fun, Nat.cast_pow, Real.log_pow, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_bool, card_univ, nsmul_eq_mul] at wed_100 h1
    refine le_add_of_nonneg_of_le (div_nonneg ?_ (Nat.cast_nonneg _)) ?_
    · have := sum_nonneg fun s (_ : s ∈ univ) => Real.log_natCast_nonneg (k.choose (μ s))
      have := mul_nonneg (sum_nonneg fun s _ => Nat.cast_nonneg (μ s) : 0 ≤ ∑ s, (μ s : ℝ)) h_le_6533
      push_cast at *
      nlinarith
    have := mul_le_mul_of_nonneg_left hlt.le h_le_5788
    have := mul_le_mul_of_nonneg_left hq (mul_nonneg (by positivity) hQ :
      (0 : ℝ) ≤ h * k * Real.log (Fintype.card Q))
    have : 0 ≤ ε * k * (2 * m * h : ℕ) * Real.log (Fintype.card Q) := mul_nonneg (by positivity) hQ
    push_cast at *
    linarith
  · obtain ⟨P', G, i, rfl⟩ := F.exists_bounded_galois_extension
    obtain ⟨Φ, hlip, h_loc_19040⟩ := hr G i (fun p q hpq => by simpa using hd p q hpq)
      (by simp only [not_lt, ball_distance_bound, MonotoneTensorFunctional.pullback_distance] at hlt; linarith)
    obtain ⟨hst, product_index_transfer⟩ := hs h hh G i Φ hlip h_loc_19040
    exact (add_le_add (geodesic_tensor_case_analysis G hg L τ μ hμ (fun s => Φ (residue_block_equiv_1 s)) (fun j => Φ (block_equiv_of_measure j))
      (fun s l => i (target (one_le_valuation_of_integral_ratios s) l)) (fun e => i (split_weight_coordinates (rescale_ultrascale e))) (fun s => hσ (one_le_valuation_of_integral_ratios s))
      (fun s l => (hlip _ _ (PrimeIdealModel.abs_residue_block_le_two s) (PrimeIdealModel.abs_frame_block_le_two _)).trans
        (PrimeIdealModel.abs_marked_residue s l).le) hst product_index_transfer)
      (mul_le_mul_of_nonneg_left (PrimeIdealModel.tensor_metric_bound hm _ hd) h_le_5788)).trans_eq (by ring)

end finite_index_family_2

end Ari_102
