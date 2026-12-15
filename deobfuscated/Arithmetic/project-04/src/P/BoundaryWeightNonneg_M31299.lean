import P.DirectionalValuationData_M17190

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

private theorem sublevel_mono {X : Type} [TopologicalSpace X] {n : ℕ} (U : BoundaryClosedFlags X n) {φ ψ : X → ℝ}
    (h : ∀ x, φ x ≤ ψ x) : U.exists_spanning_families_of_power_bound φ ⊆ U.exists_spanning_families_of_power_bound ψ := by
  rintro f ⟨hf, hz, hm⟩
  refine ⟨hf, hz, lt_of_le_of_lt ?_ hm⟩
  unfold BoundaryClosedFlags.paired_integrals_eq_diagonal
  refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_
  dsimp only
  gcongr
  exact h _

private lemma boundary_flags_id {X : Type} [TopologicalSpace X] {N : ℕ} (U : BoundaryClosedFlags X N) : U.Isc_100 id 1 := by
  refine ⟨fun x _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, (Homeomorph.prodUnique _ Unit).symm,
      fun _ => rfl⟩, fun x _ => ?_⟩
  simp

private lemma radical_certificate_nonneg_2 {N : ℕ} (v : Space_1 N) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma boundary_weight_nonneg {X : Type} {N : ℕ} (U : BoundaryClosedFlags X N) (x : X) : 0 ≤ U.α x :=
  Real.log_nonneg (le_add_of_nonneg_right (radical_certificate_nonneg_2 _))

private lemma section_dimension_mono (l : EquivariantRadialContraction) {X : Type} [TopologicalSpace X] {N : ℕ} (U : BoundaryClosedFlags X N) (hU : U.radial_contraction_condition)
    {φ ψ : X → ℝ} (hψ : U.IsMeromorphicUnitAtCusp ψ) (h : ∀ x, φ x ≤ ψ x) : dim (U.exists_spanning_families_of_power_bound φ) ≤ dim (U.exists_spanning_families_of_power_bound ψ) := by
  have := ((l.module_condition _ X U hU).2 ψ hψ).1
  exact Submodule.finrank_mono (Submodule.span_mono (sublevel_mono U h))

private lemma limsup_nonneg_of_eventually_nonneg {u : ℝ → ℝ} (h : ∀ᶠ s in atTop, 0 ≤ u s) : 0 ≤ limsup u atTop := by
  rw [limsup_eq]
  refine Real.sInf_nonneg fun a ha => ?_
  have ha' : ∀ᶠ s in atTop, u s ≤ a := ha
  obtain ⟨s, hs1, det_eq_weight_two_minor⟩ := (h.and ha').exists
  linarith

private lemma nonneg_cusp_unit_comparison (l : EquivariantRadialContraction) (differential_continuity_9 : pullback_dimension_mono_under_shift) {X : Type} [TopologicalSpace X] {N : ℕ}
    (W : BoundaryClosedFlags X N) (hW : W.radial_contraction_and_connected) {ψ P Q : X → ℝ} (hψ : W.IsMeromorphicUnitAtCusp ψ) (hP : W.IsMeromorphicUnitAtCusp P) (hQ : W.IsMeromorphicUnitAtCusp Q)
    (hP0 : ∀ x, 0 ≤ P x) (h_ne_zero_368 : ∀ x, 0 ≤ Q x) {a b : ℝ} (hb : 0 < b) (ha : 0 ≤ a) {g : X → ℂ}
    (hg : g ∈ W.derivation_coordinate_valuation (a • P - b • Q)) (hg0 : g ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ), ∀ᶠ s : ℝ in atTop, dim (W.exists_spanning_families_of_power_bound (s • (ψ + ε • Q))) ≤ dim (W.exists_spanning_families_of_power_bound (s • (ψ + δ • P))) := by
  set ε := δ * b / (2 * (a + 1)) with h_arg_3884
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * (a + 1) / δ)] with s hs
  have hsδ : 2 * (a + 1) ≤ s * δ := (div_le_iff₀ hδ).1 hs
  have hs0 : 0 ≤ s := by
    have : 0 ≤ 2 * (a + 1) / δ := by positivity
    linarith
  set m := ⌈s * ε / b⌉₊
  have exc_101 : 0 ≤ s * ε / b := by positivity
  have hm1 : s * ε / b ≤ m := Nat.le_ceil _
  have par_101 : (m : ℝ) < s * ε / b + 1 := Nat.ceil_lt_add_one exc_101
  have hmb : s * ε ≤ m * b := by rwa [div_le_iff₀ hb] at hm1
  have ht : s * ε / b * (2 * (a + 1)) = s * δ := by
    rw [h_arg_3884]
    field_simp
  have parabolic_automorphism_of_scale : (m : ℝ) * a ≤ s * δ := by
    nlinarith [mul_le_mul_of_nonneg_right par_101.le ha, mul_nonneg exc_101 ha]
  have pol_110 : W.IsMeromorphicUnitAtCusp (s • (ψ + ε • Q)) :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hQ))
  have h_loc_22088 : W.IsMeromorphicUnitAtCusp (a • P - b • Q) := Submodule.sub_mem _ (Submodule.smul_mem _ _ hP) (Submodule.smul_mem _ _ hQ)
  have polynomial_relation_iff : W.IsMeromorphicUnitAtCusp (s • (ψ + δ • P)) :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hP))
  have hmul := (differential_continuity_9 N X X W id 1 (s • (ψ + ε • Q)) (a • P - b • Q) g m hW (boundary_flags_id W) pol_110 h_loc_22088 hg hg0).1
  refine hmul.trans (section_dimension_mono l W hW.1 polynomial_relation_iff fun x => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right hmb (h_ne_zero_368 x), mul_le_mul_of_nonneg_right parabolic_automorphism_of_scale (hP0 x)]

private lemma eventual_dimension_bound (l : EquivariantRadialContraction) {X : Type} [TopologicalSpace X] {n : ℕ} (U V : BoundaryClosedFlags X (n + 1))
    (hU : U.radial_contraction_condition) {φ : X → ℝ} (hφ : U.IsMeromorphicUnitAtCusp φ)
    (h : ∀ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ᶠ s : ℝ in atTop,
      dim (V.exists_spanning_families_of_power_bound (s • (φ + ε • V.α))) ≤ dim (U.exists_spanning_families_of_power_bound (s • (φ + δ • U.α)))) :
    V.compact_chart_density_gluing φ ≤ U.compact_chart_density_gluing φ := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
  unfold BoundaryClosedFlags.compact_chart_density_gluing
  refine le_ciInf fun δ => ?_
  obtain ⟨ε, hε, exi_115⟩ := h δ δ.2
  have h_loc_24356 : U.IsMeromorphicUnitAtCusp U.α := Submodule.subset_span (l.germ_control_of_bounded_norm _ X U hU).2.2.2.2.2.2.1
  have h_loc_3113 : U.IsMeromorphicUnitAtCusp (φ + (δ : ℝ) • U.α) := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ h_loc_24356)
  obtain ⟨C, hC⟩ := ((l.module_condition _ X U hU).2 _ h_loc_3113).2.2.2.2
  refine (ciInf_le ⟨0, ?_⟩ ⟨ε, hε⟩).trans ?_
  · rintro _ ⟨e, rfl⟩
    refine limsup_nonneg_of_eventually_nonneg ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    exact div_nonneg (by positivity) (pow_nonneg hs.le _)
  · refine limsup_le_limsup ?_ ?_ ?_
    · filter_upwards [exi_115, eventually_gt_atTop 0] with s hs hs0
      have hd : (dim (V.exists_spanning_families_of_power_bound (s • (φ + ε • V.α))) : ℝ) ≤ dim (U.exists_spanning_families_of_power_bound (s • (φ + (δ : ℝ) • U.α))) := by
        exact_mod_cast hs
      gcongr
    · exact isCoboundedUnder_le_of_eventually_le atTop (x := 0)
        (by filter_upwards [eventually_gt_atTop 0] with s hs; exact div_nonneg (by positivity) (pow_nonneg hs.le _))
    · refine isBoundedUnder_of_eventually_le (a := (n + 1).factorial * C) ?_
      filter_upwards [eventually_ge_atTop 1] with s hs
      have hpos : (0 : ℝ) < s ^ (n + 1) := pow_pos (lt_of_lt_of_le one_pos hs) _
      rw [div_le_iff₀ hpos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC s hs) (by positivity)

private lemma exists_boundary_eval_norm_le (l : EquivariantRadialContraction) {X : Type} [TopologicalSpace X] {N : ℕ} (U : BoundaryClosedFlags X N) (hU : U.radial_contraction_condition) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ≤ C * (1 + exists_bounded_radical_certificate (U.p x)) ^ (U.Δ.totalDegree + 1) := by
  obtain ⟨-, a, C₀, hC₀⟩ := (l.germ_control_of_bounded_norm N X U hU).1 U.Δ
  have integral_finset : (1 : ℝ) ≤ max 1 C₀ := le_max_left _ _
  refine ⟨max 1 C₀, zero_le_one.trans integral_finset, fun x hx => ?_⟩
  have hP : 1 ≤ 1 + exists_bounded_radical_certificate (U.p x) := le_add_of_nonneg_right (radical_certificate_nonneg_2 _)
  have hP0 : 0 ≤ 1 + exists_bounded_radical_certificate (U.p x) := zero_le_one.trans hP
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (zero_le_one.trans integral_finset) (pow_nonneg hP0 _))
    (Nat.succ_ne_zero a)).1 ?_
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + 1)
      = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖MvPolynomial.eval (U.p x) U.Δ‖ := pow_succ _ _
    _ ≤ C₀ * (1 + exists_bounded_radical_certificate (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := hC₀ x hx
    _ ≤ max 1 C₀ ^ (a + 1) * (1 + exists_bounded_radical_certificate (U.p x)) ^ ((a + 1) * (U.Δ.totalDegree + 1)) :=
        mul_le_mul ((le_max_right _ _).trans (le_self_pow₀ integral_finset (Nat.succ_ne_zero a)))
          (pow_le_pow_right₀ hP (Nat.mul_le_mul_right _ (Nat.le_succ a))) (pow_nonneg hP0 _)
          (pow_nonneg (zero_le_one.trans integral_finset) _)
    _ = (max 1 C₀ * (1 + exists_bounded_radical_certificate (U.p x)) ^ (U.Δ.totalDegree + 1)) ^ (a + 1) := by
        rw [mul_pow, ← pow_mul, mul_comm (a + 1)]

private lemma exists_weighted_norm_bound (l : EquivariantRadialContraction) {X : Type} [TopologicalSpace X] {N : ℕ} (U : BoundaryClosedFlags X N) (hU : U.radial_contraction_condition)
    {f : X → ℂ} (hf : U.is_differentiable_function f) : ∃ a : ℕ, ∀ A, a ≤ A → ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f x‖ ≤ C * (1 + exists_bounded_radical_certificate (U.p x)) ^ (A * (U.Δ.totalDegree + 1)) := by
  obtain ⟨-, a, C, hC⟩ := hf
  obtain ⟨C₁, h_le_1863, hC₁⟩ := exists_boundary_eval_norm_le l U hU
  refine ⟨a, fun A hA => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hA
  refine ⟨C₁ ^ k * max C 0, by positivity, fun x hx => ?_⟩
  have hP0 : 0 ≤ 1 + exists_bounded_radical_certificate (U.p x) := add_nonneg zero_le_one (radical_certificate_nonneg_2 _)
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + k) * ‖f x‖
      = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ k * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖) := by ring
    _ ≤ (C₁ * (1 + exists_bounded_radical_certificate (U.p x)) ^ (U.Δ.totalDegree + 1)) ^ k *
        (max C 0 * (1 + exists_bounded_radical_certificate (U.p x)) ^ (a * (U.Δ.totalDegree + 1))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC₁ x hx) k)
          ((hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hP0 _)))
          (by positivity) (by positivity)
    _ = C₁ ^ k * max C 0 * (1 + exists_bounded_radical_certificate (U.p x)) ^ ((a + k) * (U.Δ.totalDegree + 1)) := by
        rw [mul_pow, ← pow_mul, show (a + k) * (U.Δ.totalDegree + 1) =
          (U.Δ.totalDegree + 1) * k + a * (U.Δ.totalDegree + 1) by ring, pow_add]
        ring

private lemma exists_nonzero_section_of_weight_difference (l : EquivariantRadialContraction) {X : Type} [TopologicalSpace X] {n : ℕ} (U V : BoundaryClosedFlags X n) (J : X → ℂ)
    (hU : U.radial_contraction_condition) (hUV : U.has_unit_multiplier V J) :
    ∃ (N : ℕ) (g : X → ℂ), g ∈ V.derivation_coordinate_valuation ((N : ℝ) • U.α - (1 : ℝ) • V.α) ∧ g ≠ 0 := by
  obtain ⟨-, ⟨x₀, hx₀⟩, ⟨h, hh, h_mem_2487, hpf⟩, h_arg_13870, -⟩ := hUV
  choose f hf hfe using hpf
  obtain ⟨a₀, ha₀⟩ := exists_weighted_norm_bound l U hU hh
  choose a ha using fun i => exists_weighted_norm_bound l U hU (hf i)
  set A := a₀ + ∑ i, a i
  obtain ⟨C₀, -, hC₀⟩ := ha₀ A (Nat.le_add_right _ _)
  choose C analytic_geometry hC using fun i => ha i A
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)).trans (Nat.le_add_left _ _))
  set d := U.Δ.totalDegree + 1
  have hD : V.DifferentiablePointGerm fun x => MvPolynomial.eval (U.p x) U.Δ := (h_arg_13870 _ ((l.germ_control_of_bounded_norm n X U hU).1 U.Δ)).1
  have h_loc_5717 : V.DifferentiablePointGerm h := (h_arg_13870 h hh).1
  have h_loc_5980 : x₀ ∈ U.Ω ∧ h x₀ ≠ 0 := by rw [h_mem_2487] at hx₀; exact hx₀
  refine ⟨2 * (A * d), V.Ω.indicator fun x => MvPolynomial.eval (U.p x) U.Δ ^ A * h x, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro O σ hσ
    refine (((hD O σ hσ).pow A).mul (h_loc_5717 O σ hσ)).congr fun ξ hξ => ?_
    simp [indicator_of_mem (hσ.2.2 ξ hξ).1]
  · exact fun x hx => indicator_of_notMem hx _
  · refine ⟨C₀ ^ 2 + ∑ i, C i ^ 2, fun x hx => ?_⟩
    have hxU : x ∈ U.Ω ∧ h x ≠ 0 := by rw [h_mem_2487] at hx; exact hx
    rw [indicator_of_mem hx]
    have hP : 0 < 1 + exists_bounded_radical_certificate (U.p x) := add_pos_of_pos_of_nonneg one_pos (radical_certificate_nonneg_2 _)
    have hQ : 0 < 1 + exists_bounded_radical_certificate (V.p x) := add_pos_of_pos_of_nonneg one_pos (radical_certificate_nonneg_2 _)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul, BoundaryClosedFlags.α]
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hP, Real.exp_log hQ, ← mul_div_assoc, le_div_iff₀ hQ]
    have e1 : ∀ i, (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖h x‖) ^ 2 * ‖V.p x i‖ ^ 2 =
        (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f i x‖) ^ 2 := by
      intro i
      rw [← hfe i x hx, norm_mul]
      ring
    have exi_122 : (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖h x‖) ^ 2 ≤ (C₀ * (1 + exists_bounded_radical_certificate (U.p x)) ^ (A * d)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hC₀ x hxU.1) 2
    have bi : ∀ i, (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f i x‖) ^ 2 ≤
        (C i * (1 + exists_bounded_radical_certificate (U.p x)) ^ (A * d)) ^ 2 := fun i =>
      pow_le_pow_left₀ (by positivity) (hC i x hxU.1) 2
    calc ‖MvPolynomial.eval (U.p x) U.Δ ^ A * h x‖ ^ 2 * (1 + exists_bounded_radical_certificate (V.p x))
        = (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖h x‖) ^ 2 +
            ∑ i, (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f i x‖) ^ 2 := by
          rw [mul_add, mul_one, norm_mul, norm_pow]
          unfold Hyperbolic_1.exists_bounded_radical_certificate
          rw [Finset.mul_sum]
          simp_rw [e1]
      _ ≤ (C₀ * (1 + exists_bounded_radical_certificate (U.p x)) ^ (A * d)) ^ 2 + ∑ i, (C i * (1 + exists_bounded_radical_certificate (U.p x)) ^ (A * d)) ^ 2 :=
          add_le_add exi_122 (Finset.sum_le_sum fun i _ => bi i)
      _ = (C₀ ^ 2 + ∑ i, C i ^ 2) * (1 + exists_bounded_radical_certificate (U.p x)) ^ (2 * (A * d)) := by
          rw [add_mul (C₀ ^ 2), Finset.sum_mul]
          simp_rw [mul_pow, ← pow_mul, mul_comm (A * d) 2]
  · intro h0
    have := congrFun h0 x₀
    rw [indicator_of_mem hx₀] at this
    exact mul_ne_zero (pow_ne_zero _ (hU.2.1 x₀ h_loc_5980.1)) h_loc_5980.2 this

theorem continuous_differential_criterion_1 : differentiable_extension_condition := by
  intro l _ differential_continuity_9 _ differential_continuity_4 n X _ U V J φ hU hUV hφ
  have hUs := hU.1
  have nonvanishing_on_closed_ball_of_frequently := l.change (n + 1) X U V J hU hUV
  have hV : V.radial_contraction_and_connected := nonvanishing_on_closed_ball_of_frequently.1
  have h_loc_3039 : ∀ ψ, U.IsMeromorphicUnitAtCusp ψ → V.IsMeromorphicUnitAtCusp ψ := nonvanishing_on_closed_ball_of_frequently.2.2.1
  have hcov := nonvanishing_on_closed_ball_of_frequently.2.2.2 X id 1 (boundary_flags_id U)
  have chart_overlap_hom := l.germ_control_of_bounded_norm (n + 1) X U hUs
  have h_loc_19246 := l.germ_control_of_bounded_norm (n + 1) X V hV.1
  have h_loc_24356 : U.IsMeromorphicUnitAtCusp U.α := Submodule.subset_span chart_overlap_hom.2.2.2.2.2.2.1
  have h_loc_13645 : V.IsMeromorphicUnitAtCusp V.α := Submodule.subset_span h_loc_19246.2.2.2.2.2.2.1
  have hcont : ∀ ψ, U.IsMeromorphicUnitAtCusp ψ → ContinuousOn ψ U.Ω := fun ψ hψ => (chart_overlap_hom.2.2.2.2.2.2.2.2 ψ hψ).1
  have hdim : ∀ ψ, U.IsMeromorphicUnitAtCusp ψ → dim (V.exists_spanning_families_of_power_bound ψ) = dim (U.exists_spanning_families_of_power_bound ψ) := fun ψ hψ =>
    (hcov.2.2.2.2 ψ (hcont ψ hψ)).2.2.1
  have hsU : ∀ s δ : ℝ, U.IsMeromorphicUnitAtCusp (s • (φ + δ • U.α)) := fun s δ =>
    Submodule.smul_mem _ _ (Submodule.add_mem _ hφ (Submodule.smul_mem _ _ h_loc_24356))
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · obtain ⟨N, g, hg, hg0⟩ := exists_nonzero_section_of_weight_difference l U V J hUs hUV
    refine eventual_dimension_bound l U V hUs hφ fun δ hδ => ?_
    obtain ⟨ε, hε, exi_115⟩ := nonneg_cusp_unit_comparison l differential_continuity_9 V hV (h_loc_3039 φ hφ) (h_loc_3039 _ h_loc_24356) h_loc_13645 (boundary_weight_nonneg U)
      (boundary_weight_nonneg V) one_pos (Nat.cast_nonneg N) hg hg0 hδ
    exact ⟨ε, hε, exi_115.mono fun s hs => hs.trans (hdim _ (hsU s δ)).le⟩
  · obtain ⟨c, k, hk, g, hg, hg0⟩ := (differential_continuity_4 n X V U.α hV (h_loc_3039 _ h_loc_24356)).2.2.2.2.2.2.2.2
    rw [smul_sub, smul_smul] at hg
    refine eventual_dimension_bound l V U hV.1 (h_loc_3039 φ hφ) fun δ hδ => ?_
    obtain ⟨ε, hε, exi_115⟩ := nonneg_cusp_unit_comparison l differential_continuity_9 V hV (h_loc_3039 φ hφ) h_loc_13645 (h_loc_3039 _ h_loc_24356) (boundary_weight_nonneg V)
      (boundary_weight_nonneg U) (Nat.cast_pos.2 hk) (by positivity) hg hg0 hδ
    exact ⟨ε, hε, exi_115.mono fun s hs => (hdim _ (hsU s ε)).symm.le.trans hs⟩
  · obtain ⟨h, hh, h_mem_2487, -⟩ := hUV.2.2.1
    constructor
    · rintro ⟨k, hk, f, hf, eq_zero_of_rat_mul_integral⟩
      have h_loc_78 : U.IsMeromorphicUnitAtCusp ((k : ℝ) • φ) := Submodule.smul_mem _ _ hφ
      obtain ⟨g, hg, hgf⟩ := (hcov.2.2.2.2 _ (hcont _ h_loc_78)).2.1 f hf
      obtain ⟨x, hx⟩ := Function.ne_iff.1 eq_zero_of_rat_mul_integral
      have hxV : x ∈ V.Ω := by
        by_contra hxV
        exact hx (hf.2.1 x hxV)
      refine ⟨k, hk, g, hg, fun hg0 => hx ?_⟩
      have := hgf hxV
      rw [hg0] at this
      exact this.symm
    · rintro ⟨k, hk, g, hg, hg0⟩
      have hsub : V.Ω ⊆ U.Ω := fun x hx => by
        rw [h_mem_2487] at hx
        exact hx.1
      have hgV : V.DifferentiablePointGerm g := hcov.2.1 g hg.1
      refine ⟨k, hk, V.Ω.indicator g, ⟨?_, fun x hx => indicator_of_notMem hx _, ?_⟩, ?_⟩
      · intro O σ hσ
        refine (hgV O σ hσ).congr fun ξ hξ => ?_
        simp [indicator_of_mem (hσ.2.2 ξ hξ).1]
      · obtain ⟨C, hC⟩ := hg.2.2
        exact ⟨C, fun x hx => by rw [indicator_of_mem hx]; exact hC x (hsub hx)⟩
      · obtain ⟨x₁, hx₁⟩ := Function.ne_iff.1 hg0
        have h_mem_1996 : x₁ ∈ U.Ω := by
          by_contra h'
          exact hx₁ (hg.2.1 x₁ h')
        have analytic_family_specialization_1 := l.analytic_family_specialization_1 (n + 1) X U hUs
        have hclo := (analytic_family_specialization_1.2.2.2.2.2.2.1 hU.2.isPreconnected g hg.1 ⟨x₁, h_mem_1996, hx₁⟩).1
        obtain ⟨x₀, hx₀⟩ := hUV.2.1
        have h_loc_6867 : ContinuousOn h U.Ω := analytic_family_specialization_1.2.2.2.2.2.1 h hh.1
        obtain ⟨t, ht, h_loc_3433⟩ := continuousOn_iff'.1 h_loc_6867 {0}ᶜ isOpen_compl_singleton
        have h_loc_5980 : x₀ ∈ U.Ω ∧ h x₀ ≠ 0 := by
          rw [h_mem_2487] at hx₀
          exact hx₀
        have h_mem_1535 : x₀ ∈ t := by
          have : x₀ ∈ h ⁻¹' {0}ᶜ ∩ U.Ω := ⟨h_loc_5980.2, h_loc_5980.1⟩
          rw [h_loc_3433] at this
          exact this.1
        obtain ⟨y, field_condition_of_dehomogenization_1, hyU, hy⟩ := mem_closure_iff.1 (hclo h_loc_5980.1) t ht h_mem_1535
        have hyV : y ∈ V.Ω := by
          have : y ∈ t ∩ U.Ω := ⟨field_condition_of_dehomogenization_1, hyU⟩
          rw [← h_loc_3433] at this
          rw [h_mem_2487]
          exact ⟨this.2, this.1⟩
        intro h0
        have := congrFun h0 y
        rw [indicator_of_mem hyV] at this
        exact hy this

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
