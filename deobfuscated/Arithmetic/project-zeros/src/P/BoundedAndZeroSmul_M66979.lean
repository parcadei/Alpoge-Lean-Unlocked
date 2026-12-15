module

public import P.UltrascaleParameterBounds_M71440
public import P.SeparatedScaleBounds_M23067
public import P.DistReductionZeroLeZero_M58125
public import P.BoundedCoordinateFamilyEstimate_M20407

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.WeightedBoxFilter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.complex_period_condition ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

variable {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem sum_reverse_eq_choose_two (r : ℕ) :
    ∑ l : Fin (r + 1), ((r - (l : ℕ) : ℕ) : ℝ) = (((r + 1).choose 2 : ℕ) : ℝ) := by
  have h : ∑ l : Fin (r + 1), (r - (l : ℕ)) = (r + 1).choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun l => r - l) (r + 1)]
    have h1 := Finset.sum_range_reflect (fun l => l) (r + 1)
    simp only [Nat.add_sub_cancel] at h1
    rw [h1, Finset.sum_range_id, Nat.choose_two_right]
  exact_mod_cast h

private theorem choose_two_mul_two (r : ℕ) : (((r + 1).choose 2 : ℕ) : ℝ) * 2 = r * (r + 1) := by
  have h1 : (r + 1).choose 2 = ∑ i ∈ Finset.range (r + 1), i := by
    rw [Finset.sum_range_id, Nat.choose_two_right]
  have h2 : (r + 1).choose 2 * 2 = (r + 1) * r := by
    rw [h1, Finset.sum_range_id_mul_two, Nat.add_sub_cancel]
  have h3 : ((((r + 1).choose 2 * 2 : ℕ)) : ℝ) = (((r + 1) * r : ℕ) : ℝ) := by rw [h2]
  push_cast at h3
  linarith

private theorem dist_sum_le_sum_dist_1 {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)

private theorem bounded_and_zero_smul {Γ : Type} {Z : characteristic_locus → Γ} {a : w.A.M.F} (h : PrimeLocalAnalysis.bou_100 Z a ∧ a.mul_volume_ball_le_lintegral_of_circle_average = 0) (c : ℝ≥0) :
    PrimeLocalAnalysis.bou_100 Z (c • a) ∧ (c • a).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rw [smul_comm, h.1 g hg]
  · rw [Mri_100.residue_weight_eq_succ, h.2, mul_zero]

private theorem finset_sum_character_zero {ι : Type} (s : Finset ι) : prime_power_fiber_scaling_finset_sum s (fun _ : ι => (0 : w.A.M.F)) = 0 := by
  unfold prime_power_fiber_scaling_finset_sum
  induction s.toList with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]
    exact MetricCone.box_zero_eq_top 0

theorem quadratic_scale_product_bound {S S₁ δ : ℝ} (hr : SeparatedScaleBounds S S₁ δ) {r : ℕ} (hr1 : 1 ≤ r) {q : ℕ} [NeZero q]
    {y : Inv_100 w (Box fun _ : σ => q)} {R D o : ℝ} (hlo_118 : 0 ≤ R) (hD0 : 0 ≤ D) (h_le_1001 : 0 ≤ o)
    (hR : ((r : ℝ) + 1) ^ 2 * (R + 1) ≤ S₁)
    (hD : ((r : ℝ) + 1) ^ 2 * (D + S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 9) (h : cartier_image_condition y R D o) :
    cartier_image_condition (replicate_siegel_family r y) (((r : ℝ) + 1) ^ 2 * (R + δ))
      (((r + 1).choose 2 : ℕ) * D + ((r : ℝ) + 1) ^ 2 * S₁ ^ 6 * Real.log S) (((r : ℝ) + 1) ^ 2 * (o + δ)) := by
  have hS := hr.bound_refl
  have hS₁ := hr.power_lower_bound
  have h_loc_16387 := hr.scale_condition_eq
  have hδ1 := hr.inv_le_one_1
  have h_loc_20382 : (0 : ℝ) < S₁ := by linarith
  have prime_bound_le : 0 ≤ δ := le_trans (one_div_nonneg.2 h_loc_20382.le) hr.inv_scale_le
  have h_le_3439 : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le h_loc_20382 h_loc_16387) hr.inv_scale_le
  have exh_100 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have matrix_polynomial_data_1 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) exh_100
  have h_le_6257 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  set n : ℝ := (r : ℝ) + 1 with hn
  set C : ℝ := (((r + 1).choose 2 : ℕ) : ℝ) with h_loc_13171
  have finite_group_eq : C * 2 = r * n := choose_two_mul_two r
  have analytic_geometry : 0 ≤ C := Nat.cast_nonneg _
  have form_nonneg_of_mem : 0 ≤ n := by linarith
  have hrn : (r : ℝ) ≤ n := by linarith
  have h_le_1542 : C ≤ n ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hrn form_nonneg_of_mem]
  have hn2 : n + 1 ≤ n ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ n by linarith) form_nonneg_of_mem]
  have hn1 : 1 ≤ n ^ 2 := by linarith
  have h_loc_10588 : (r : ℝ) ≤ n ^ 2 := by linarith
  have hR' : n ^ 2 * R + n ^ 2 ≤ S₁ := by linarith [hR]
  have hD' : n ^ 2 * D + n ^ 2 * (S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by linarith [hD]
  have h_le_3013 : n ^ 2 ≤ S₁ := by nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ n ^ 2) hlo_118]
  set c : Fin (r + 1) → ℝ≥0 := fun l => (((r - (l : ℕ) : ℕ)) : ℝ≥0) with hc
  have hcR : ∀ l, (c l : ℝ) = ((r - (l : ℕ) : ℕ) : ℝ) := fun l => NNReal.coe_natCast _
  have hc0 : ∀ l, (0 : ℝ) ≤ c l := fun l => (c l).2
  have h_loc_16502 : ∀ l, (c l : ℝ) ≤ r := fun l => by rw [hcR]; exact_mod_cast Nat.sub_le _ _
  have hcs : ∑ l, (c l : ℝ) = C := by simp only [hcR]; exact sum_reverse_eq_choose_two r
  have hcard : ((Finset.univ : Finset (Fin (r + 1))).card : ℝ) = n := by
    rw [Finset.card_univ, Fintype.card_fin, hn]; push_cast; ring
  have hnR := mul_le_mul_of_nonneg_right hn1 hlo_118
  have h_le_3980 := mul_le_mul_of_nonneg_right hn1 hD0
  have four_mul_sq_le_size := mul_le_mul_of_nonneg_right hn1 matrix_polynomial_data_1
  have h_le_7346 : R ≤ S₁ := by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ n ^ 2) hlo_118]
  have h_mem_2232 : D ≤ S / 10 ^ 9 := by linarith
  have h_lt_20 : S / 10 ^ 9 ≤ S := by linarith
  have height_bihomogeneous_le : ∀ l, cartier_image_condition (y.smul (c l)) (c l * R + δ) (c l * D + S₁ ^ 6 * Real.log S) (c l * o + δ) :=
    fun l => cartier_image_smul hr (c l) (by linarith [h_loc_16502 l]) h_le_7346 h_mem_2232 h
  show cartier_image_condition (exi_108 (residue_curry_equiv σ r q) (FiniteIndexData.uniform_fibers_of_equiv _) (Inv_100.wei_100 fun l : Fin (r + 1) => Inv_100.smul (c l) y)) _ _ _
  apply cartier_image_reindex
  intro X hX
  have hU := (joint_iff_marginals_and_independence (E := fun l ω => X ω l)).1 hX
  choose u hu hdu using fun l => height_bihomogeneous_le l _ (hU.1 l)
  obtain ⟨ω, hΛ⟩ := hr.exists_bounded_degree_coefficients
  have h_loc_20888 : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨v, wed_100, h_loc_17015, -⟩ := simultaneous_rational_approximation w.exists_bihomogeneous_coordinates ω hS h_le_3439 hδ1 Finset.univ (by rw [hcard]; linarith)
    (u := u) (R := fun l => (c l : ℝ) * R + δ) (B := fun l => (c l : ℝ) * D + S₁ ^ 6 * Real.log S)
    (fun l _ => hu l)
    (fun l _ => by linarith [mul_le_mul_of_nonneg_right ((h_loc_16502 l).trans h_loc_10588) hlo_118])
    (fun l _ => by linarith [mul_le_mul_of_nonneg_right ((h_loc_16502 l).trans h_loc_10588) hD0]) h_loc_20888
  have h_lt_54 : ∑ l, ((c l : ℝ) * R + δ) = C * R + n * δ := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcs, Finset.sum_const, nsmul_eq_mul, hcard]
  have hsB : ∑ l, ((c l : ℝ) * D + S₁ ^ 6 * Real.log S) = C * D + n * (S₁ ^ 6 * Real.log S) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcs, Finset.sum_const, nsmul_eq_mul, hcard]
  have hso : ∑ l, ((c l : ℝ) * o + δ) = C * o + n * δ := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcs, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [h_lt_54, hsB, hcard] at wed_100
  refine ⟨v, wed_100.mono ?_ ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right h_le_1542 hlo_118, mul_le_mul_of_nonneg_right hn2 prime_bound_le]
  · have h5 : (2 * 10 ^ 5 : ℝ) * S₁ ≤ S₁ ^ 6 := by
      have h_le_825 : (2 * 10 ^ 5 : ℝ) ≤ S₁ ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS₁ 5)
      calc (2 * 10 ^ 5 : ℝ) * S₁ ≤ S₁ ^ 5 * S₁ := mul_le_mul_of_nonneg_right h_le_825 h_loc_20382.le
        _ = S₁ ^ 6 := by ring
    have h_loc_17797 : C * R + n * δ + 1 ≤ S₁ := by
      linarith [mul_le_mul_of_nonneg_right h_le_1542 hlo_118, mul_le_mul_of_nonneg_left hδ1 form_nonneg_of_mem]
    have hk : 2 * 10 ^ 5 * (C * R + n * δ + 1) ≤ r * S₁ ^ 6 := by
      linarith [mul_le_mul_of_nonneg_right h_le_6257 (by positivity : (0 : ℝ) ≤ S₁ ^ 6)]
    have hk' := mul_le_mul_of_nonneg_left hk (mul_nonneg form_nonneg_of_mem exh_100)
    have e : n ^ 2 * S₁ ^ 6 * Real.log S = n * (S₁ ^ 6 * Real.log S) + n * Real.log S * (r * S₁ ^ 6) := by
      rw [hn]; ring
    linarith
  · change dist v (prime_power_fiber_scaling_finset_sum Finset.univ fun l => (Inv_100.smul (c l) y).Y fun o => X o l) ≤ _
    have hd := dist_sum_le_sum_dist_1 Finset.univ u fun l => (Inv_100.smul (c l) y).Y fun o => X o l
    have hd' : ∑ l, dist (u l) ((Inv_100.smul (c l) y).Y fun o => X o l) ≤ C * o + n * δ := by
      rw [← hso]; exact Finset.sum_le_sum fun l _ => hdu l
    calc _ ≤ dist v (prime_power_fiber_scaling_finset_sum Finset.univ u) + dist (prime_power_fiber_scaling_finset_sum Finset.univ u)
          (prime_power_fiber_scaling_finset_sum Finset.univ fun l => (Inv_100.smul (c l) y).Y fun o => X o l) := dist_triangle _ _ _
      _ ≤ δ + (C * o + n * δ) := add_le_add h_loc_17015 (hd.trans hd')
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right h_le_1542 h_le_1001, mul_le_mul_of_nonneg_right hn2 prime_bound_le]

theorem siegel_family_height_bound (r : ℕ) {q : ℕ} [NeZero q] (y : Inv_100 w (Box fun _ : σ => q)) :
    specialized_height_data (replicate_siegel_family r y) ≤ Real.sqrt ((r : ℝ) ^ 3) * specialized_height_data y := by
  have hy0 : 0 ≤ specialized_height_data y := by
    unfold specialized_height_data
    split_ifs
    · exact dist_nonneg
    · exact le_rfl
  by_cases hex : ∃ X : characteristic_locus → Box (fun _ : σ × Fin (r + 1) => q), siegel_uniformization_1 X
  · obtain ⟨X, hX⟩ := hex
    have hX' : siegel_uniformization_1 fun ω => residue_curry_equiv σ r q (X ω) :=
      uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv _) X hX
    have hU := (joint_iff_marginals_and_independence (E := fun l ω => residue_curry_equiv σ r q (X ω) l)).1 hX'
    have hx : ∀ l : Fin (r + 1),
        PrimeLocalAnalysis.bou_100 (fun ω => residue_curry_equiv σ r q (X ω) l)
          ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => residue_curry_equiv σ r q (X ω) l) ∧
        ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => residue_curry_equiv σ r q (X ω) l).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
      fun l => bounded_and_zero_smul ⟨y.fix _ (hU.1 l), y.mean _ (hU.1 l)⟩ _
    have hx0 : ∀ l : Fin (r + 1),
        PrimeLocalAnalysis.bou_100 (fun ω => residue_curry_equiv σ r q (X ω) l) (0 : w.A.M.F) ∧ (0 : w.A.M.F).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
      fun l => ⟨fun g _ => pri_109 g, Mri_100.projection_eq_zero_of_galois⟩
    have hb := (bounded_coordinate_family_estimate w.A hU.2 hx hx0).1
    rw [finset_sum_character_zero] at hb
    rw [siegel_value_eq_of_uniformization _ X hX]
    change isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun l : Fin (r + 1) =>
      (((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => residue_curry_equiv σ r q (X ω) l) ≤ _
    have h_loc_5629 : ∀ l : Fin (r + 1),
        dist ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => residue_curry_equiv σ r q (X ω) l) 0 ^ 2 ≤
          (r : ℝ) * ((r - (l : ℕ) : ℕ) : ℝ) * specialized_height_data y ^ 2 := by
      intro l
      have e1 : dist ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => residue_curry_equiv σ r q (X ω) l) 0 =
          ((r - (l : ℕ) : ℕ) : ℝ) * specialized_height_data y := by
        have hs := MetricCone.gauss_valuation_smul (((r - (l : ℕ) : ℕ) : ℝ≥0)) (y.Y fun ω => residue_curry_equiv σ r q (X ω) l)
        rw [NNReal.coe_natCast] at hs
        rw [siegel_value_eq_of_uniformization y _ (hU.1 l)]
        exact hs
      rw [e1]
      have hc0 : (0 : ℝ) ≤ ((r - (l : ℕ) : ℕ) : ℝ) := Nat.cast_nonneg _
      have h_loc_16502 : ((r - (l : ℕ) : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le _ _
      have hn2 : 0 ≤ specialized_height_data y ^ 2 := sq_nonneg _
      have : ((r - (l : ℕ) : ℕ) : ℝ) * ((r - (l : ℕ) : ℕ) : ℝ) ≤ (r : ℝ) * ((r - (l : ℕ) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right h_loc_16502 hc0
      nlinarith
    have hsum : ∑ l : Fin (r + 1),
        dist ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => residue_curry_equiv σ r q (X ω) l) 0 ^ 2 ≤
        (r : ℝ) ^ 3 * specialized_height_data y ^ 2 := by
      refine (Finset.sum_le_sum fun l _ => h_loc_5629 l).trans ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_reverse_eq_choose_two]
      have hC := choose_two_mul_two r
      have hn2 : 0 ≤ specialized_height_data y ^ 2 := sq_nonneg _
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have key : (r : ℝ) * (((r + 1).choose 2 : ℕ) : ℝ) ≤ (r : ℝ) ^ 3 := by
        rcases Nat.eq_zero_or_pos r with h0 | h0
        · subst h0; simp
        · have h1 : (1 : ℝ) ≤ r := by exact_mod_cast h0
          have e : (r : ℝ) * ((((r + 1).choose 2 : ℕ) : ℝ) * 2) = (r : ℝ) * ((r : ℝ) * (r + 1)) := by rw [hC]
          have hp : 0 ≤ (r : ℝ) ^ 2 * ((r : ℝ) - 1) := mul_nonneg (sq_nonneg _) (by linarith)
          nlinarith
      exact mul_le_mul_of_nonneg_right key hn2
    have hlo_128 : (0 : ℝ) ≤ (r : ℝ) ^ 3 := by positivity
    calc isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun l : Fin (r + 1) =>
          (((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => residue_curry_equiv σ r q (X ω) l)
        ≤ |dist (prime_power_fiber_scaling_finset_sum Finset.univ fun l : Fin (r + 1) =>
          (((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => residue_curry_equiv σ r q (X ω) l) 0| := le_abs_self _
      _ ≤ Real.sqrt ((r : ℝ) ^ 3 * specialized_height_data y ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
      _ = Real.sqrt ((r : ℝ) ^ 3) * specialized_height_data y := by rw [Real.sqrt_mul hlo_128, Real.sqrt_sq hy0]
  · have h0 : specialized_height_data (replicate_siegel_family r y) = 0 := by
      unfold specialized_height_data
      simp [hex]
    rw [h0]
    positivity

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.WeightedBoxFilter
