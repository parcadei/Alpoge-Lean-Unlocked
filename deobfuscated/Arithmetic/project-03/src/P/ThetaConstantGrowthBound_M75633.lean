module
public import P.PeriodDomainNormBound_M48034
public import P.ExistsThetaValueNormGeHalf_M92465
public import P.TorusApproximationInjective_M74848
public import P.ExistsFiniteRationalPolynomialFamily_M78373
public import P.LocalizedIndicatorWeightSubEq_M51492

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

private theorem period_degree_of_surjection {M d : ℕ} {G F : polynomial_index_space_1 g} (hG : G ∈ rational_polynomial_subalgebra g M)
    (Γ : SmoothDomainSurjection g M) (hΓ : Γ.torus_approximation_of_linear_maps G = F) (hF : period_degree_condition d F) : period_degree_condition d G := by
  obtain ⟨D, H, hH, rfl⟩ := finite_level_condition_holds g M G hG
  set H' : ℕ → polynomial_index_space_1 g := fun e => if e < D then H e else 0 with h_le_7456
  have h_loc_12427 : ∀ e, period_degree_condition e (H' e) := fun e => by
    by_cases he : e < D
    · simpa [h_le_7456, he] using (hH e).2
    · simpa [h_le_7456, he] using period_degree_zero (g := g) e
  have hsum : ∑ e ∈ Finset.range D, H e = ∑ e ∈ Finset.range (max D (d + 1)), H' e := by
    rw [← Finset.sum_range_add_sum_Ico _ (le_max_left D (d + 1)),
      Finset.sum_eq_zero (s := Finset.Ico D _) fun e he => by
        simp [h_le_7456, not_lt.2 (Finset.mem_Ico.1 he).1], add_zero]
    exact Finset.sum_congr rfl fun e he => by simp [h_le_7456, Finset.mem_range.1 he]
  set K : ℕ → polynomial_index_space_1 g := fun e => Γ.torus_approximation_of_linear_maps (H' e) + (-1 : ℂ) • (if e = d then F else 0) with hK
  have hKf : ∀ e, period_degree_condition e (K e) := fun e => by
    refine (Γ.period_degree_transform (h_loc_12427 e)).add (period_degree_condition.smul ?_ _)
    split_ifs with h
    · subst h
      exact hF
    · exact period_degree_zero e
  have h_mem_2096 : ∑ e ∈ Finset.range (max D (d + 1)), K e = 0 := by
    have hd : d ∈ Finset.range (max D (d + 1)) := Finset.mem_range.2 (lt_max_of_lt_right (Nat.lt_succ_self d))
    simp only [hK, Finset.sum_add_distrib, ← map_sum, ← hsum, hΓ, neg_one_smul]
    rw [Finset.sum_neg_distrib, Finset.sum_ite_eq']
    simp [hd]
  have hK0 := homogeneous_components_eq_zero hKf h_mem_2096
  rw [hsum, Finset.sum_eq_single d]
  · exact h_loc_12427 d
  · intro e he hed
    apply Γ.torus_approximation_injective
    have h0 := hK0 e (Finset.mem_range.1 he)
    simpa [hK, hed] using h0
  · intro hd
    exact absurd (Finset.mem_range.2 (lt_max_of_lt_right (Nat.lt_succ_self d))) hd

private theorem exists_period_norm_bound {M d : ℕ} {G : polynomial_index_space_1 g} (hG : G ∈ level_polynomial_algebra g M)
    (hd : period_degree_condition d G) {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : complex_coordinate_domain g,
      period_matrix_bound_1 c (matrix_of_coordinates y.1) → ‖G.1 y‖ ≤ K * ‖y.1 none‖ ^ d := by
  obtain ⟨C, D, hC⟩ := norm_le_polynomial_on_period_domain hG hc
  obtain ⟨f, hf⟩ := hd
  refine ⟨max C 0 * 2 ^ D, by positivity, fun y hy => ?_⟩
  obtain ⟨z, h_lt_6, coordinate_height_bound_one⟩ := exists_siegel_lift_with_value hy.1 1
  have h1 := hC z (h_lt_6 ▸ hy)
  rw [hf z, coordinate_height_bound_one, h_lt_6, one_pow, one_mul, norm_one] at h1
  rw [hf y, norm_mul, norm_pow, mul_comm]
  gcongr
  calc ‖f (matrix_of_coordinates y.1)‖ ≤ C * (1 + 1) ^ D := h1
    _ ≤ max C 0 * 2 ^ D := by
      norm_num

theorem theta_constant_growth_bound {g M : ℕ} {c : ℝ} (hL : finite_size_condition g c M) :
    ∀ (d : ℕ) (F : polynomial_index_space_1 g), F ∈ rational_polynomial_subalgebra g M → period_degree_condition d F →
      ∃ C : ℝ, ∀ x : complex_coordinate_domain g, ‖F.1 x‖ ≤ C * ‖fun a => (theta_constant M a).1 x‖ ^ d := by
  have hc := hL.pos_of_finite_size
  have hM := hL.localized_indicator_weight_sub_eq
  have hA := hL.matrix_bound_of_finite_size
  intro d F hF h_diff_80
  set c₀ : ℝ := 1 / 2 with h_arg_10403
  have hc₀ : 0 < c₀ := by norm_num [h_arg_10403]
  obtain ⟨S, hSR, hS⟩ := exists_common_torus_approximation hF
  have hK : ∀ G ∈ S, ∃ K : ℝ, 0 ≤ K ∧ (period_degree_condition d G → ∀ y : complex_coordinate_domain g,
      period_matrix_bound_1 c (matrix_of_coordinates y.1) → ‖G.1 y‖ ≤ K * ‖y.1 none‖ ^ d) := by
    intro G hG
    by_cases hd : period_degree_condition d G
    · obtain ⟨K, hK0, hK⟩ :=
        exists_period_norm_bound (rational_polynomial_subalgebra_le g M (hSR G hG)) hd hc
      exact ⟨K, hK0, fun _ => hK⟩
    · exact ⟨0, le_rfl, fun h => absurd h hd⟩
  choose K hK0 hK using hK
  have h_loc_544 : 0 ≤ ∑ G ∈ S.attach, K G.1 G.2 := Finset.sum_nonneg fun G _ => hK0 G.1 G.2
  refine ⟨(∑ G ∈ S.attach, K G.1 G.2) * c₀⁻¹ ^ d, fun x => ?_⟩
  obtain ⟨Γ, hΓ⟩ := hL.matrix_size_of_le le_rfl (matrix_of_coordinates x.1) x.2
  obtain ⟨G, h_le_6322, h_loc_23403⟩ := hS Γ
  have h_loc_19712 := period_degree_of_surjection (hSR G h_le_6322) Γ h_loc_23403 h_diff_80
  let x' : complex_coordinate_domain g := ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  have hx' : matrix_of_coordinates x'.1 = Γ.act (matrix_of_coordinates x.1) := Γ.matrix_symmetry x
  have h_ne_zero_818 : F.1 x = G.1 x' := by
    rw [← h_loc_23403]
    rfl
  have hb := hK G h_le_6322 h_loc_19712 x' (hx' ▸ hΓ)
  obtain ⟨a, ha⟩ := exists_theta_value_norm_ge_half_1 hM hA _ hΓ
  have hn : ‖fun a => (theta_constant M a).1 x'‖ = ‖fun a => (theta_constant M a).1 x‖ := Γ.theta_norm_invariant x
  have hκ : ‖x'.1 none‖ ≤ c₀⁻¹ * ‖fun a => (theta_constant M a).1 x‖ := by
    have h1 : ‖(theta_constant M a).1 x'‖ ≤ ‖fun a => (theta_constant M a).1 x'‖ :=
      norm_le_pi_norm (fun a => (theta_constant M a).1 x') a
    rw [theta_coordinate_apply, norm_mul, hx', hn] at h1
    rw [le_inv_mul_iff₀ hc₀]
    calc c₀ * ‖x'.1 none‖ ≤ ‖theta_value_at_level M (Γ.act (matrix_of_coordinates x.1)) a‖ * ‖x'.1 none‖ := by gcongr
      _ ≤ _ := by rw [mul_comm]; exact h1
  have hKG : K G h_le_6322 ≤ ∑ G ∈ S.attach, K G.1 G.2 :=
    Finset.single_le_sum (f := fun G : S => K G.1 G.2) (fun G _ => hK0 G.1 G.2) (Finset.mem_attach S ⟨G, h_le_6322⟩)
  rw [h_ne_zero_818]
  calc ‖G.1 x'‖ ≤ K G h_le_6322 * ‖x'.1 none‖ ^ d := hb
    _ ≤ (∑ G ∈ S.attach, K G.1 G.2) * (c₀⁻¹ * ‖fun a => (theta_constant M a).1 x‖) ^ d := by gcongr
    _ = _ := by rw [mul_pow, mul_assoc]

theorem norm_le_theta_norm_pow (h : complex_matrix_condition) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    ∀ (d : ℕ) (F : polynomial_index_space_1 g), F ∈ rational_polynomial_subalgebra g M → period_degree_condition d F →
      ∃ C : ℝ, ∀ x : complex_coordinate_domain g, ‖F.1 x‖ ≤ C * ‖fun a => (theta_constant M a).1 x‖ ^ d := by
  obtain ⟨c, M₀, h_loc_3537⟩ := eventually_finite_size_of_matrix_condition h g
  exact ⟨M₀, fun M h_loc_10984 hM h4 => theta_constant_growth_bound (h_loc_3537 M h_loc_10984 hM h4)⟩

end w_arith.AbelianHeights_1
