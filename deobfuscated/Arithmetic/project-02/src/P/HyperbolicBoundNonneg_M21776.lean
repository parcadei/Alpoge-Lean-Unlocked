import P.DirectionalValuationData_M17190

noncomputable section

open MeasureTheory Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

private lemma hyperbolic_bound_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma le_of_eventually_pow_le_choose {n : ℕ} {c D : ℝ} (hD : 0 ≤ D)
    (h : ∃ᶠ k : ℕ in atTop,
      c * (k : ℝ) ^ (n + 1) ≤ (n + 1).factorial * (D * ((k + (n + 1)).choose (n + 1) : ℕ))) :
    c ≤ D := by
  by_contra hc
  push Not at hc
  have hlim : Tendsto (fun k : ℕ => D * (1 + (n + 1 : ℝ) / k) ^ (n + 1)) atTop (𝓝 (D * (1 + 0) ^ (n + 1))) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)).pow _)
  rw [add_zero, one_pow, mul_one] at hlim
  obtain ⟨k, hk, valuation_condition_of_analytic_hypotheses, val_151⟩ :=
    (h.and_eventually ((hlim.eventually (gt_mem_nhds hc)).and (eventually_ge_atTop 1))).exists
  have h_lt_380 : (0 : ℝ) < k := by exact_mod_cast val_151
  have h_mem_1759 : ((n + 1).factorial : ℝ) * ((k + (n + 1)).choose (n + 1) : ℕ) ≤ ((k : ℝ) + (n + 1)) ^ (n + 1) := by
    have := Nat.descFactorial_le_pow (k + (n + 1)) (n + 1)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    exact_mod_cast this
  have h1 : D * (1 + (n + 1 : ℝ) / k) ^ (n + 1) * (k : ℝ) ^ (n + 1) = D * ((k : ℝ) + (n + 1)) ^ (n + 1) := by
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp
  have h2 : c * (k : ℝ) ^ (n + 1) ≤ D * ((k : ℝ) + (n + 1)) ^ (n + 1) :=
    calc c * (k : ℝ) ^ (n + 1) ≤ _ := hk
      _ = D * (((n + 1).factorial : ℝ) * ((k + (n + 1)).choose (n + 1) : ℕ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_mem_1759 hD
  have h3 : D * (1 + (n + 1 : ℝ) / k) ^ (n + 1) * (k : ℝ) ^ (n + 1) < c * (k : ℝ) ^ (n + 1) :=
    mul_lt_mul_of_pos_right valuation_condition_of_analytic_hypotheses (pow_pos h_lt_380 _)
  linarith

private lemma dim_eq_zero_of_forall_eq_zero {X : Type} {A : Set (X → ℂ)} (h : ∀ f ∈ A, f = 0) : dim A = 0 := by
  unfold dim
  rw [Submodule.span_eq_bot.2 h]
  exact finrank_bot ℂ _

private lemma dim_le_of_inj_on_span {X : Type} {A B : Set (X → ℂ)} (T : (X → ℂ) →ₗ[ℂ] (X → ℂ))
    (hB : Module.Finite ℂ (Submodule.span ℂ B)) (hAB : ∀ f ∈ A, T f ∈ B)
    (hinj : ∀ f ∈ Submodule.span ℂ A, T f = 0 → f = 0) : dim A ≤ dim B := by
  have is_unit_of_matrix_base_change : Submodule.map T (Submodule.span ℂ A) ≤ Submodule.span ℂ B := by
    rw [Submodule.map_span]
    exact Submodule.span_mono (by rintro _ ⟨f, hf, rfl⟩; exact hAB f hf)
  let S : Submodule.span ℂ A →ₗ[ℂ] Submodule.span ℂ B :=
    (T.domRestrict (Submodule.span ℂ A)).codRestrict (Submodule.span ℂ B) fun f => is_unit_of_matrix_base_change ⟨f, f.2, rfl⟩
  have hS : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have : T f = 0 := by simpa [S] using congrArg Subtype.val hf
    exact Subtype.ext (hinj f f.2 this)
  exact LinearMap.finrank_le_finrank_of_injective hS

private lemma differentiable_function_pow (hL : EquivariantRadialContraction) {n : ℕ} {X : Type} [TopologicalSpace X] {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition)
    {h : X → ℂ} (hh : U.is_differentiable_function h) (k : ℕ) : U.is_differentiable_function (h ^ k) := by
  obtain ⟨exists_mvpolynomial_of_bivariate, h_loc_16034, -⟩ := hL.germ_control_of_bounded_norm n X U hU
  induction k with
  | zero =>
    have := exists_mvpolynomial_of_bivariate 1
    simp only [map_one] at this
    rw [pow_zero]
    exact this
  | succ k ih =>
    rw [pow_succ]
    exact (h_loc_16034 _ _ ih hh).2

private lemma eq_zero_of_vanish_on_subdomain (hL : EquivariantRadialContraction) {n : ℕ} {X : Type} [TopologicalSpace X] {U V : BoundaryClosedFlags X n}
    {J : X → ℂ} (hU : U.radial_contraction_and_connected) (hUV : U.has_unit_multiplier V J) {f : X → ℂ} (hf : U.DifferentiablePointGerm f)
    (hoff : ∀ x ∉ U.Ω, f x = 0) (house_zero_2 : ∀ x ∈ V.Ω, f x = 0) : f = 0 := by
  obtain ⟨-, ⟨x₀, hx₀⟩, ⟨g, hg, h_subset_104, -⟩, -⟩ := hUV
  obtain ⟨-, -, -, -, -, hcont, local_valuation_transfer_of_variable_family, -⟩ := hL.analytic_family_specialization_1 n X U hU.1
  funext x
  by_cases hx : x ∈ U.Ω
  swap
  · exact hoff x hx
  by_contra hfx
  have nonvanishing_on_closed_ball_of_frequently := (local_valuation_transfer_of_variable_family hU.2.isPreconnected f hf ⟨x, hx, hfx⟩).1
  rw [h_subset_104] at hx₀
  obtain ⟨h_mem_825, h_arg_8244⟩ := hx₀
  have exi_115 : ∀ᶠ y in 𝓝[U.Ω] x₀, g y ≠ 0 := (hcont g hg.1 x₀ h_mem_825).eventually_ne h_arg_8244
  have hmem : x₀ ∈ closure {y ∈ U.Ω | f y ≠ 0} := nonvanishing_on_closed_ball_of_frequently h_mem_825
  rw [mem_closure_iff_nhdsWithin_neBot] at hmem
  have hle : 𝓝[{y ∈ U.Ω | f y ≠ 0}] x₀ ≤ 𝓝[U.Ω] x₀ := nhdsWithin_mono _ fun y hy => hy.1
  obtain ⟨y, hgy, hy⟩ := ((exi_115.filter_mono hle).and self_mem_nhdsWithin).exists
  exact hy.2 (house_zero_2 y (by rw [h_subset_104]; exact ⟨hy.1, hgy⟩))

private lemma weighted_pow_bound {s d a w u e C₁ C₂ : ℝ} {E k : ℕ} (hk : 0 < k) (hs : 0 ≤ s) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hu : 1 ≤ u) (h₁ : s ^ (2 / (k : ℝ)) * d ^ (2 * E) ≤ C₁ * w) (h₂ : w * u ≤ C₂ * (a ^ 2 * e)) :
    s ^ 2 * d ^ (2 * (E * k)) ≤ (max C₁ 0 * C₂) ^ k * (a ^ (2 * k) * e ^ k) := by
  have hw' : w ≤ C₂ * (a ^ 2 * e) := le_trans (le_mul_of_one_le_right hw hu) h₂
  have hb : s ^ (2 / (k : ℝ)) * d ^ (2 * E) ≤ max C₁ 0 * C₂ * (a ^ 2 * e) :=
    calc _ ≤ C₁ * w := h₁
      _ ≤ max C₁ 0 * w := mul_le_mul_of_nonneg_right (le_max_left _ _) hw
      _ ≤ max C₁ 0 * (C₂ * (a ^ 2 * e)) := mul_le_mul_of_nonneg_left hw' (le_max_right _ _)
      _ = _ := by ring
  have ha : 0 ≤ s ^ (2 / (k : ℝ)) * d ^ (2 * E) := by positivity
  have ten_101 := pow_le_pow_left₀ ha hb k
  have det_eq_weight_two_minor : (s ^ (2 / (k : ℝ))) ^ k = s ^ 2 := by
    rw [← Real.rpow_mul_natCast hs, div_mul_cancel₀ _ (by positivity : (k : ℝ) ≠ 0)]
    exact Real.rpow_two s
  calc s ^ 2 * d ^ (2 * (E * k)) = (s ^ (2 / (k : ℝ)) * d ^ (2 * E)) ^ k := by
        rw [mul_pow, det_eq_weight_two_minor, ← pow_mul, mul_assoc]
    _ ≤ _ := ten_101
    _ = _ := by ring

private lemma differentiable_growth_estimate (hL : EquivariantRadialContraction) {n : ℕ} {X : Type} [TopologicalSpace X] {U V : BoundaryClosedFlags X n}
    {J : X → ℂ} (hU : U.radial_contraction_and_connected) (hUV : U.has_unit_multiplier V J) {ψ : X → ℝ} (hψ : U.IsMeromorphicUnitAtCusp ψ) (E k : ℕ)
    {h : X → ℂ} (hh : U.is_differentiable_function h) (log_height_linear_family : ∀ x ∈ V.Ω, h x ≠ 0)
    (hbound : ∀ σ ∈ U.derivation_coordinate_valuation ψ, ∃ C : ℝ, ∀ x ∈ V.Ω, ‖σ x‖ ^ 2 * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * (E * k)) ≤
      C * (‖h x‖ ^ (2 * k) * (1 + exists_bounded_radical_certificate (V.p x)) ^ k)) :
    dim (U.derivation_coordinate_valuation ψ) ≤ dim (V.derivation_coordinate_valuation ((k : ℝ) • V.α)) := by
  have hUs := hU.1
  obtain ⟨hVs, -, ⟨g, -, h_subset_104, -⟩, orbit_height, -⟩ := id hUV
  have hVU : ∀ x ∈ V.Ω, x ∈ U.Ω := fun x hx => by rw [h_subset_104] at hx; exact hx.1
  obtain ⟨exists_mvpolynomial_of_bivariate, -⟩ := hL.germ_control_of_bounded_norm n X U hUs
  obtain ⟨-, h_arg_6591, h_arg_3180, -, h_arg_3183, -, h_arg_5349, -⟩ := hL.germ_control_of_bounded_norm n X V hVs
  obtain ⟨-, h_mem_1007⟩ := hL.module_condition n X U hUs
  obtain ⟨-, h_finite_43⟩ := hL.module_condition n X V hVs
  obtain ⟨-, -, hlo_136, -⟩ := hL.mass n X U hUs
  set P : X → ℂ := fun x => MvPolynomial.eval (U.p x) (U.Δ ^ (E * k)) with hP
  have hm : V.is_differentiable_function (P * (h ^ k)⁻¹) :=
    (h_arg_6591 _ _ (orbit_height _ (exists_mvpolynomial_of_bivariate _))
      (h_arg_3183 _ (orbit_height _ (differentiable_function_pow hL hUs hh k)) fun x hx => pow_ne_zero _ (log_height_linear_family x hx))).2
  have hm0 : ∀ x ∈ V.Ω, (P * (h ^ k)⁻¹) x ≠ 0 := by
    intro x hx
    simp only [hP, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, map_pow]
    exact mul_ne_zero (pow_ne_zero _ (hUs.2.1 x (hVU x hx))) (inv_ne_zero (pow_ne_zero _ (log_height_linear_family x hx)))
  have h_loc_3039 : V.IsMeromorphicUnitAtCusp ((k : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span h_arg_5349)
  apply dim_le_of_inj_on_span (LinearMap.mulLeft ℂ (V.Ω.indicator (P * (h ^ k)⁻¹))) (h_finite_43 _ h_loc_3039).2.1
  · intro σ hσ
    have h_loc_3874 : U.is_differentiable_function σ := (h_mem_1007 ψ hψ).2.2.1 σ (Or.inr hσ)
    obtain ⟨C, hC⟩ := hbound σ hσ
    refine ⟨?_, ?_, C, ?_⟩
    · refine (h_arg_3180 _ _ (h_arg_6591 _ _ hm (orbit_height _ h_loc_3874)).2 fun x hx => ?_).1
      simp [Set.indicator_of_mem hx]
    · intro x hx
      simp [Set.indicator_of_notMem hx]
    · intro x hx
      have hb := hC x hx
      have ha : 0 < ‖h x‖ ^ k := pow_pos (norm_pos_iff.2 (log_height_linear_family x hx)) k
      have he : Real.exp (((k : ℝ) • V.α) x) = (1 + exists_bounded_radical_certificate (V.p x)) ^ k := by
        rw [Pi.smul_apply, smul_eq_mul, Real.exp_nat_mul, BoundaryClosedFlags.α, Real.exp_log (by
          have := hyperbolic_bound_nonneg (V.p x); linarith)]
      rw [he, LinearMap.mulLeft_apply, Pi.mul_apply, Set.indicator_of_mem hx]
      simp only [hP, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, map_pow, norm_mul, norm_inv, norm_pow]
      rw [show (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (E * k) * (‖h x‖ ^ k)⁻¹ * ‖σ x‖) ^ 2 =
          ‖σ x‖ ^ 2 * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * (E * k)) / (‖h x‖ ^ k) ^ 2 by
        field_simp; ring, div_le_iff₀ (by positivity)]
      calc _ ≤ _ := hb
        _ = _ := by ring
  · intro f hf h_finite_34
    have hfA : f ∈ U.derivation_coordinate_valuation ψ := (hlo_136 ψ).subset (SetLike.mem_coe.2 hf)
    obtain ⟨hfhol, h_arg_6284, -⟩ := hfA
    refine eq_zero_of_vanish_on_subdomain hL hU hUV hfhol h_arg_6284 fun x hx => ?_
    have := congrFun h_finite_34 x
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Set.indicator_of_mem hx, Pi.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left (hm0 x hx)

theorem differentiable_continuity_estimate : continuous_parametrization_condition := by
  intro hL _ h_arg_4219 h_arg_9435 _ h_arg_13733 h_arg_6437 n X _ U φ hU hφ hvol ε hε
  have hUs := hU.1
  obtain ⟨-, -, -, -, -, -, h_loc_6282, -⟩ := hL.germ_control_of_bounded_norm (n + 1) X U hUs
  have h_loc_25180 : U.IsMeromorphicUnitAtCusp U.α := Submodule.subset_span h_loc_6282
  have hα0 : ∀ x, 0 ≤ U.α x := fun x =>
    Real.log_nonneg (by have := hyperbolic_bound_nonneg (U.p x); linarith)
  set φ' : X → ℝ := φ + (ε / 2) • U.α with hφ'
  have h_loc_2437 : U.IsMeromorphicUnitAtCusp φ' := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ h_loc_25180)
  obtain ⟨E, c, hdom⟩ := h_arg_6437 (n + 1) X U φ' hUs h_loc_2437
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨l, hl⟩ := exists_nat_gt ((c + 1) / (ε / 2))
  have nonvanishing_on_closed_ball_of_frequently : (c : ℝ) + 1 ≤ l * (ε / 2) := ((div_lt_iff₀ hε2).1 hl).le
  have h_loc_9606 : (0 : ℝ) < l := lt_of_le_of_lt (by positivity) hl
  have hlo_200 : 0 < l := by exact_mod_cast h_loc_9606
  obtain ⟨r, W, hW, h_arg_12571⟩ := hdom l
  have key : ∀ D : ℝ, 0 ≤ D → (∀ k : ℕ, 1 ≤ k → (dim (U.derivation_coordinate_valuation ((k : ℝ) • (l : ℝ) • φ')) : ℝ) ≤
      D * ((k + (n + 1)).choose (n + 1) : ℕ)) → (l : ℝ) ^ (n + 1) * U.compact_chart_density_gluing φ ≤ D := by
    intro D hD hdim
    obtain ⟨-, hhom, -⟩ := h_arg_9435 n X U φ hU hφ
    rw [← hhom l h_loc_9606]
    refine le_of_forall_lt_imp_le_of_dense fun c' hc' => ?_
    have h_exists_106 := (h_arg_4219 n X U ((l : ℝ) • φ) c' hUs (Submodule.smul_mem _ _ hφ)).2 hc' (l * (ε / 2))
      (by positivity)
    refine le_of_eventually_pow_le_choose (n := n) hD ((h_exists_106.and_eventually (eventually_ge_atTop 1)).mono ?_)
    rintro k ⟨hk, val_151⟩
    have hw : (k : ℝ) • ((l : ℝ) • φ + ((l : ℝ) * (ε / 2)) • U.α) = (k : ℝ) • (l : ℝ) • φ' := by
      funext x
      simp only [hφ', Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [hw] at hk
    calc _ ≤ _ := hk
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdim k val_151) (by positivity)
  by_cases h_ne_zero_699 : W = 0
  · exfalso
    have h0 := key 0 le_rfl fun k hk => ?_
    · have : 0 < (l : ℝ) ^ (n + 1) * U.compact_chart_density_gluing φ := by positivity
      linarith
    · rw [zero_mul, Nat.cast_nonpos]
      refine dim_eq_zero_of_forall_eq_zero fun σ hσ => ?_
      have h_lt_380 : (0 : ℝ) < k := by exact_mod_cast hk
      obtain ⟨C, hC⟩ := h_arg_12571 k h_lt_380 σ hσ
      funext x
      by_cases hx : x ∈ U.Ω
      · have hb := hC x hx
        have hsq : sq_le_sum_norm_pow_sq W x = 0 := by simp [h_ne_zero_699, sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate]
        rw [hsq, mul_zero] at hb
        have hΔ : 0 < ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) := pow_pos (norm_pos_iff.2 (hUs.2.1 x hx)) _
        have h1 : ‖σ x‖ ^ (2 / (k : ℝ)) = 0 := by
          refine le_antisymm ?_ (Real.rpow_nonneg (norm_nonneg _) _)
          by_contra eva_108
          push Not at eva_108
          have := mul_pos eva_108 hΔ
          linarith
        rw [Real.rpow_eq_zero (norm_nonneg _) (by positivity)] at h1
        simpa using h1
      · exact hσ.2.1 x hx
  have h_loc_10797 : U.IsMeromorphicUnitAtCusp ((l : ℝ) • φ' + (c : ℝ) • U.α) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ h_loc_2437) (Submodule.smul_mem _ _ h_loc_25180)
  obtain ⟨V, h, C₂, ⟨⟨J, hUV⟩, h', h_arg_14507, h_le_1659⟩, h_loc_3725, h_arg_4893⟩ :=
    h_arg_13733 (n + 1) r X U ((l : ℝ) • φ' + (c : ℝ) • U.α) W hU h_loc_10797 hW h_ne_zero_699
  have hVU : ∀ x ∈ V.Ω, x ∈ U.Ω := by
    obtain ⟨-, -, ⟨g, -, h_subset_104, -⟩, -⟩ := hUV
    intro x hx
    rw [h_subset_104] at hx
    exact hx.1
  refine ⟨V, l, hlo_200, ⟨⟨J, hUV⟩, h', ?_, h_le_1659⟩, ?_⟩
  · obtain ⟨h_loc_23680, hoff, C, hC⟩ := h_arg_14507
    refine ⟨h_loc_23680, hoff, max C 0, fun x hx => ?_⟩
    have hle : ((l : ℝ) • φ' + (c : ℝ) • U.α + U.α - V.α) x ≤ ((l : ℝ) • (φ + ε • U.α) - V.α) x := by
      have := mul_le_mul_of_nonneg_right nonvanishing_on_closed_ball_of_frequently (hα0 x)
      simp only [hφ', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    calc ‖h' x‖ ^ 2 ≤ C * Real.exp (((l : ℝ) • φ' + (c : ℝ) • U.α + U.α - V.α) x) := hC x hx
      _ ≤ max C 0 * Real.exp (((l : ℝ) • φ' + (c : ℝ) • U.α + U.α - V.α) x) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hle) (le_max_right _ _)
  · have hVs : V.radial_contraction_condition := hUV.1
    have hdim : ∀ k : ℕ, 1 ≤ k → dim (U.derivation_coordinate_valuation ((k : ℝ) • (l : ℝ) • φ')) ≤ dim (V.derivation_coordinate_valuation ((k : ℝ) • V.α)) := by
      intro k hk
      have h_lt_380 : (0 : ℝ) < k := by exact_mod_cast hk
      refine differentiable_growth_estimate hL hU hUV (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ h_loc_2437)) E k h_loc_3725
        (fun x hx => (h_arg_4893 x hx).1) fun σ hσ => ?_
      obtain ⟨C₁, hC₁⟩ := h_arg_12571 k h_lt_380 σ hσ
      exact ⟨(max C₁ 0 * C₂) ^ k, fun x hx => weighted_pow_bound hk (norm_nonneg _) (norm_nonneg _)
        (hyperbolic_bound_nonneg _) (by have := hyperbolic_bound_nonneg (U.p x); linarith) (hC₁ x (hVU x hx)) (h_arg_4893 x hx).2⟩
    have h_le_4222 := key V.finrank_adjoin_le_card_of_galois_labels (Nat.cast_nonneg _) fun k hk => by
      have h1 := (hdim k hk).trans ((hL.module_condition (n + 1) X V hVs).1 k)
      exact_mod_cast h1
    exact_mod_cast h_le_4222

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
