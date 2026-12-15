module
public import P.ThetaConstantGrowthBound_M75633
public import P.TorusApproximationInjective_M74848
public import P.LocalizedIndicatorWeightSubEq_M51492

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

private theorem period_degree_of_torus_transform {M d : ℕ} {G F : polynomial_index_space_1 g} (hG : G ∈ rational_polynomial_subalgebra g M)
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

private theorem period_degree_of_mem_monomial_span {M d : ℕ} {G : polynomial_index_space_1 g} (hG : G ∈ bounded_monomial_span g M d) :
    period_degree_condition d G := by
  induction hG using Submodule.span_induction with
  | mem x hx => exact hx.2
  | zero => exact period_degree_zero d
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.smul a

private theorem norm_bound_of_mem_monomial_span {M d : ℕ}
    (hb : ∀ F : polynomial_index_space_1 g, F ∈ rational_polynomial_subalgebra g M → period_degree_condition d F →
      ∃ C : ℝ, ∀ x : complex_coordinate_domain g, ‖F.1 x‖ ≤ C * ‖fun a => (theta_constant M a).1 x‖ ^ d)
    {G : polynomial_index_space_1 g} (hG : G ∈ bounded_monomial_span g M d) :
    ∃ C : ℝ, ∀ x : complex_coordinate_domain g, ‖G.1 x‖ ≤ C * ‖fun a => (theta_constant M a).1 x‖ ^ d := by
  induction hG using Submodule.span_induction with
  | mem F hF => exact hb F hF.1 hF.2
  | zero => exact ⟨0, fun x => by
      rw [show (0 : polynomial_index_space_1 g).1 x = 0 from rfl, norm_zero, zero_mul]⟩
  | add F G _ _ hF hG =>
    obtain ⟨C, hC⟩ := hF
    obtain ⟨D, hD⟩ := hG
    refine ⟨C + D, fun x => ?_⟩
    show ‖F.1 x + G.1 x‖ ≤ _
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC x) (hD x))
  | smul a F _ hF =>
    obtain ⟨C, hC⟩ := hF
    refine ⟨‖a‖ * C, fun x => ?_⟩
    show ‖a * F.1 x‖ ≤ _
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg a)

private theorem exists_representatives_in_monomial_span {M d : ℕ} {F : polynomial_index_space_1 g}
    (hF : F ∈ bounded_monomial_span g M d) : ∃ T : Finset (polynomial_index_space_1 g), (∀ G ∈ T, G ∈ bounded_monomial_span g M d) ∧
      ∀ Γ : SmoothDomainSurjection g M, ∃ G ∈ T, Γ.torus_approximation_of_linear_maps G = F := by
  classical
  obtain ⟨n, a, P, rfl⟩ := Submodule.mem_span_set'.1 hF
  have hS : ∀ i, ∃ S : Finset (polynomial_index_space_1 g), (∀ G ∈ S, G ∈ bounded_monomial_span g M d) ∧
      ∀ Γ : SmoothDomainSurjection g M, ∃ G ∈ S, Γ.torus_approximation_of_linear_maps G = (P i).1 := by
    intro i
    obtain ⟨hPR, h_loc_13041⟩ := (P i).2
    obtain ⟨S, hSR, hS⟩ := exists_common_torus_approximation hPR
    refine ⟨S.filter fun G => period_degree_condition d G, fun G hG => ?_, fun Γ => ?_⟩
    · obtain ⟨h_le_6322, h_loc_19712⟩ := Finset.mem_filter.1 hG
      exact Submodule.subset_span ⟨hSR G h_le_6322, h_loc_19712⟩
    · obtain ⟨G, h_le_6322, h_loc_23403⟩ := hS Γ
      exact ⟨G, Finset.mem_filter.2 ⟨h_le_6322, period_degree_of_torus_transform (hSR G h_le_6322) Γ h_loc_23403 h_loc_13041⟩, h_loc_23403⟩
  choose S h_arg_6507 hS using hS
  refine ⟨(Fintype.piFinset S).image fun G => ∑ i, a i • G i, fun G hG => ?_, fun Γ => ?_⟩
  · obtain ⟨G', hG', rfl⟩ := Finset.mem_image.1 hG
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h_arg_6507 i _ (Fintype.mem_piFinset.1 hG' i))
  · choose G h_le_6322 h_loc_23403 using fun i => hS i Γ
    refine ⟨∑ i, a i • G i, Finset.mem_image.2 ⟨G, Fintype.mem_piFinset.2 h_le_6322, rfl⟩, ?_⟩
    simp only [map_sum, map_smul, h_loc_23403]

theorem exists_normalized_period_preimage {g M : ℕ} {c : ℝ} (hL : finite_size_condition g c M) :
    ∀ (d : ℕ) (F : polynomial_index_space_1 g), F ∈ bounded_monomial_span g M d → F ≠ 0 →
      ∃ (Γ : SmoothDomainSurjection g M) (G : polynomial_index_space_1 g) (x₀ : complex_coordinate_domain g) (S : ℝ),
        G ∈ bounded_monomial_span g M d ∧ Γ.torus_approximation_of_linear_maps G = F ∧ x₀.1 none = 1 ∧ period_matrix_bound_1 c (matrix_of_coordinates x₀.1) ∧ G.1 x₀ ≠ 0 ∧
        S / 2 * ‖fun a => (theta_constant M a).1 x₀‖ ^ d ≤ ‖G.1 x₀‖ ∧
        ∀ y : complex_coordinate_domain g, ‖G.1 y‖ ≤ S * ‖fun a => (theta_constant M a).1 y‖ ^ d := by
  classical
  intro d F hF hF0
  have h_loc_10644 : complex_matrix_bound_2 g M c := hL.matrix_size_of_le le_rfl
  have hden : ∀ x : complex_coordinate_domain g, 0 ≤ ‖fun a => (theta_constant M a).1 x‖ ^ d := fun x => by positivity
  have h_loc_12721 : ∀ G ∈ bounded_monomial_span g M d, BddAbove (Set.range fun x : complex_coordinate_domain g =>
      ‖G.1 x‖ / ‖fun a => (theta_constant M a).1 x‖ ^ d) ∧ ∀ x : complex_coordinate_domain g,
      ‖G.1 x‖ = ‖G.1 x‖ / ‖fun a => (theta_constant M a).1 x‖ ^ d * ‖fun a => (theta_constant M a).1 x‖ ^ d := by
    intro G hG
    obtain ⟨C, hC⟩ := norm_bound_of_mem_monomial_span (theta_constant_growth_bound hL d) hG
    refine ⟨⟨max C 0, ?_⟩, fun x => ?_⟩
    · rintro _ ⟨x, rfl⟩
      dsimp only
      rcases (hden x).eq_or_lt with hx | hx
      · rw [← hx, div_zero]
        exact le_max_right _ _
      · exact (div_le_iff₀ hx).2 ((hC x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le))
    · rcases (hden x).eq_or_lt with hx | hx
      · have h1 := hC x
        rw [← hx, mul_zero] at h1
        rw [← hx, mul_zero]
        exact le_antisymm h1 (norm_nonneg _)
      · rw [div_mul_cancel₀ _ hx.ne']
  let s : polynomial_index_space_1 g → ℝ := fun G => ⨆ x : complex_coordinate_domain g, ‖G.1 x‖ / ‖fun a => (theta_constant M a).1 x‖ ^ d
  have hs : ∀ G ∈ bounded_monomial_span g M d, ∀ x : complex_coordinate_domain g,
      ‖G.1 x‖ ≤ s G * ‖fun a => (theta_constant M a).1 x‖ ^ d :=
    fun G hG x => ((h_loc_12721 G hG).2 x).trans_le
      (mul_le_mul_of_nonneg_right (le_ciSup (h_loc_12721 G hG).1 x) (hden x))
  obtain ⟨T, h_loc_7270, hT⟩ := exists_representatives_in_monomial_span hF
  set T' := T.filter fun G => ∃ Γ : SmoothDomainSurjection g M, Γ.torus_approximation_of_linear_maps G = F with hT'
  have hmem : ∀ (Γ : SmoothDomainSurjection g M) (G : polynomial_index_space_1 g), G ∈ T → Γ.torus_approximation_of_linear_maps G = F → G ∈ T' :=
    fun Γ G hG h_loc_23403 => Finset.mem_filter.2 ⟨hG, Γ, h_loc_23403⟩
  obtain ⟨t, ht⟩ := siegel_coordinates_nonempty (g := g)
  let x₁ : complex_coordinate_domain g := ⟨fun o => o.elim 0 t, ht⟩
  have : Nonempty (complex_coordinate_domain g) := ⟨x₁⟩
  obtain ⟨Γ₀, -⟩ := h_loc_10644 (matrix_of_coordinates x₁.1) x₁.2
  obtain ⟨G₀, h_arg_14095, h_arg_12130⟩ := hT Γ₀
  have eva_108 : T'.Nonempty := ⟨G₀, hmem Γ₀ G₀ h_arg_14095 h_arg_12130⟩
  obtain ⟨G₁, hG₁, hS⟩ := Finset.exists_mem_eq_sup' eva_108 s
  set S := T'.sup' eva_108 s with h_loc_17124
  have hle : ∀ G ∈ T', s G ≤ S := fun G hG => Finset.le_sup' s hG
  obtain ⟨y₀, hy₀⟩ : ∃ y : complex_coordinate_domain g, G₀.1 y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hF0
    have h0 : G₀ = 0 := Subtype.ext (funext fun y => (hcon y).trans rfl)
    rw [← h_arg_12130, h0, map_zero]
  have h_lt_1189 : 0 < S := by
    have h_loc_12084 := h_loc_7270 G₀ h_arg_14095
    have hpos : 0 < ‖G₀.1 y₀‖ := norm_pos_iff.2 hy₀
    have has_matrix_derivative_at_ratio : 0 < ‖fun a => (theta_constant M a).1 y₀‖ ^ d := by
      refine (hden y₀).lt_of_ne fun h0 => hpos.ne' ?_
      rw [(h_loc_12721 G₀ h_loc_12084).2 y₀, ← h0, mul_zero]
    calc 0 < ‖G₀.1 y₀‖ / ‖fun a => (theta_constant M a).1 y₀‖ ^ d := div_pos hpos has_matrix_derivative_at_ratio
      _ ≤ s G₀ := le_ciSup (h_loc_12721 G₀ h_loc_12084).1 y₀
      _ ≤ S := hle G₀ (hmem Γ₀ G₀ h_arg_14095 h_arg_12130)
  obtain ⟨y, hy⟩ : ∃ y : complex_coordinate_domain g, S / 2 < ‖G₁.1 y‖ / ‖fun a => (theta_constant M a).1 y‖ ^ d :=
    exists_lt_of_lt_ciSup (show S / 2 < s G₁ by rw [← hS]; exact half_lt_self h_lt_1189)
  obtain ⟨Γ₁, h_arg_7697⟩ := (Finset.mem_filter.1 hG₁).2
  have h_loc_13848 := h_loc_7270 G₁ (Finset.mem_filter.1 hG₁).1
  have hy2 : S / 2 * ‖fun a => (theta_constant M a).1 y‖ ^ d ≤ ‖G₁.1 y‖ :=
    (mul_le_mul_of_nonneg_right hy.le (hden y)).trans_eq ((h_loc_12721 G₁ h_loc_13848).2 y).symm
  have hy1 : G₁.1 y ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_div] at hy
    linarith
  obtain ⟨Γ', h_loc_25132⟩ := h_loc_10644 (matrix_of_coordinates y.1) y.2
  obtain ⟨G, h_loc_5913, h_loc_23403⟩ := hT (Γ'.combine_domain_surjections Γ₁)
  have h_loc_7617 : Γ'.torus_approximation_of_linear_maps G = G₁ :=
    Γ₁.torus_approximation_injective (by rw [← SmoothDomainSurjection.torus_transform_comp, h_loc_23403, h_arg_7697])
  have h_le_3485 := h_loc_7270 G h_loc_5913
  obtain ⟨f, hf⟩ := period_degree_of_mem_monomial_span h_le_3485
  let y' : complex_coordinate_domain g := ⟨Γ'.map y.1, Γ'.mapsTo y.2⟩
  have h_loc_20417 : matrix_of_coordinates y'.1 = Γ'.act (matrix_of_coordinates y.1) := Γ'.matrix_symmetry y
  obtain ⟨x₀, h_arg_10531, h_arg_9899⟩ := exists_siegel_lift_with_value (τ := matrix_of_coordinates y'.1) y'.2 1
  have h_loc_7876 : G.1 y' = G₁.1 y := by
    rw [← h_loc_7617]
    rfl
  have hθ : (fun a => (theta_constant M a).1 y') = y'.1 none • fun a => (theta_constant M a).1 x₀ := by
    funext a
    rw [Pi.smul_apply, smul_eq_mul, theta_coordinate_apply, theta_coordinate_apply, h_arg_10531, h_arg_9899, one_mul]
  have h_loc_19850 : G.1 y' = y'.1 none ^ d * G.1 x₀ := by
    rw [hf y', hf x₀, h_arg_10531, h_arg_9899, one_pow, one_mul]
  have h_ne_zero_1114 : y'.1 none ^ d * G.1 x₀ ≠ 0 := h_loc_19850 ▸ h_loc_7876 ▸ hy1
  have hκ : 0 < ‖y'.1 none‖ ^ d := by
    rw [← norm_pow]
    exact norm_pos_iff.2 (left_ne_zero_of_mul h_ne_zero_1114)
  have h1 : S / 2 * ‖fun a => (theta_constant M a).1 y'‖ ^ d ≤ ‖G.1 y'‖ := by
    rw [h_loc_7876, show ‖fun a => (theta_constant M a).1 y'‖ = ‖fun a => (theta_constant M a).1 y‖ from
      Γ'.theta_norm_invariant y]
    exact hy2
  refine ⟨Γ'.combine_domain_surjections Γ₁, G, x₀, S, h_le_3485, h_loc_23403, h_arg_9899, ?_, right_ne_zero_of_mul h_ne_zero_1114, ?_, fun z => ?_⟩
  · rw [h_arg_10531, h_loc_20417]
    exact h_loc_25132
  · refine le_of_mul_le_mul_left ?_ hκ
    calc ‖y'.1 none‖ ^ d * (S / 2 * ‖fun a => (theta_constant M a).1 x₀‖ ^ d)
        = S / 2 * ‖fun a => (theta_constant M a).1 y'‖ ^ d := by
          rw [hθ, norm_smul, mul_pow]
          ring
      _ ≤ ‖G.1 y'‖ := h1
      _ = ‖y'.1 none‖ ^ d * ‖G.1 x₀‖ := by rw [h_loc_19850, norm_mul, norm_pow]
  · exact (hs G h_le_3485 z).trans (mul_le_mul_of_nonneg_right (hle G (hmem _ G h_loc_5913 h_loc_23403)) (hden z))

theorem mem_bounded_monomial_span (h : complex_matrix_condition) (g : ℕ) : ∃ (c : ℝ) (M₀ : ℕ), 0 < c ∧
    ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M → ∀ (d : ℕ) (F : polynomial_index_space_1 g), F ∈ bounded_monomial_span g M d → F ≠ 0 →
      ∃ (Γ : SmoothDomainSurjection g M) (G : polynomial_index_space_1 g) (x₀ : complex_coordinate_domain g) (S : ℝ),
        G ∈ bounded_monomial_span g M d ∧ Γ.torus_approximation_of_linear_maps G = F ∧ x₀.1 none = 1 ∧ period_matrix_bound_1 c (matrix_of_coordinates x₀.1) ∧ G.1 x₀ ≠ 0 ∧
        S / 2 * ‖fun a => (theta_constant M a).1 x₀‖ ^ d ≤ ‖G.1 x₀‖ ∧
        ∀ y : complex_coordinate_domain g, ‖G.1 y‖ ≤ S * ‖fun a => (theta_constant M a).1 y‖ ^ d := by
  obtain ⟨c, M₀, hL⟩ := eventually_finite_size_of_matrix_condition h g
  have hc : 0 < c := (hL (4 * (M₀ + 1)) (by omega) (by omega) (dvd_mul_right 4 _)).pos_of_finite_size
  exact ⟨c, M₀, hc, fun M h_loc_10984 hM h4 => exists_normalized_period_preimage (hL M h_loc_10984 hM h4)⟩

end w_arith.AbelianHeights_1
