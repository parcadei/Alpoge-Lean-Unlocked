import P.SubstitutionOfIntegralPolynomialTests_M98322

noncomputable section

open Metric Set Filter Topology

namespace w_arith.Hyperbolic_1.Log_1

private lemma dense_eval_ne_zero {n : ℕ} {h : MvPolynomial (Fin n) ℂ} (hh : h ≠ 0) :
    Dense {ξ : Space_1 n | MvPolynomial.eval ξ h ≠ 0} := by
  rw [dense_iff_inter_open]
  intro O hO ⟨z, hz⟩
  by_contra hempty
  have house_zero_2 : (fun ξ : Space_1 n => MvPolynomial.eval ξ h) =ᶠ[𝓝 z] 0 := by
    filter_upwards [hO.mem_nhds hz] with ξ hξ
    by_contra eva_108
    exact hempty ⟨ξ, hξ, eva_108⟩
  have szp_100 := (AnalyticOnNhd.eval_mvPolynomial h).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ z) house_zero_2
  exact hh (MvPolynomial.funext fun ξ => by simpa using szp_100 (mem_univ ξ))

private lemma gauge_pos_of_ne_zero {k : ℕ} {y : Space_1 k} (hy : y ≠ 0) : 0 < exists_bounded_radical_certificate y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun j _ => by positivity)
    ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (by simpa using hi)) 2⟩

private lemma analytic_nested_polynomial_eval {n : ℕ} {U : Set (Space_1 n)} {t : Space_1 n → ℂ} (ht : AnalyticOnNhd ℂ t U)
    (S : Polynomial (MvPolynomial (Fin n) ℂ)) : AnalyticOnNhd ℂ (fun ξ => eval_nested_mv_polynomial S (ξ, t ξ)) U := by
  intro ξ hξ
  simp only [eval_nested_mv_polynomial, Polynomial.eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    ((AnalyticOnNhd.eval_mvPolynomial _) ξ (mem_univ ξ)).mul ((ht ξ hξ).pow k)

private lemma analytic_on_polynomial_family {n : ℕ} (Z : SeparatingFormFamily n) {U : Set (Space_1 n)} {t : Space_1 n → ℂ}
    (int_109 : ∀ ξ ∈ U, (ξ, t ξ) ∈ Z.homogeneous_system_of_integral_extension) (ht : AnalyticOnNhd ℂ t U) {ι : Type}
    (S : ι → Polynomial (MvPolynomial (Fin n) ℂ)) (e : ℕ) (i : ι) :
    AnalyticOnNhd ℂ (fun ξ => Z.tangent_minor_cross_identity S e (ξ, t ξ) i) U := fun ξ hξ =>
  (analytic_nested_polynomial_eval ht (S i) ξ hξ).div
    (((AnalyticOnNhd.eval_mvPolynomial Z.scaled_ball_mean_le_integral) ξ (mem_univ ξ)).pow e) (pow_ne_zero _ (int_109 ξ hξ).2)

private lemma analytic_at_mv_polynomial_eval_comp {m N : ℕ} {x : Space_1 m} {χ : Space_1 m → Space_1 N} (hχ : AnalyticAt ℂ χ x)
    (q : MvPolynomial (Fin N) ℂ) : AnalyticAt ℂ (fun ξ => MvPolynomial.eval (χ ξ) q) x :=
  (AnalyticOnNhd.eval_mvPolynomial q (χ x) (mem_univ _)).comp hχ

private lemma analytic_at_specialization {N n m : ℕ} (C : Pair N n) {x : Space_1 m} {χ : Space_1 m → Space_1 N}
    {b : Space_1 m → Fin n → Space_1 C.R} (hχ : AnalyticAt ℂ χ x) (hb : ∀ j r, AnalyticAt ℂ (fun ξ => b ξ j r) x)
    (a : Fin (n + 1)) (i : Fin C.P) : AnalyticAt ℂ (fun ξ => C.specialization_at_marked_point (χ ξ) (b ξ) a i) x := by
  cases a using Fin.cases with
  | zero => simpa only [Pair.specialization_at_marked_point, Fin.cons_zero] using analytic_at_mv_polynomial_eval_comp hχ (C.euler i)
  | succ j =>
    simp only [Pair.specialization_at_marked_point, Fin.cons_succ, coordinate_representation_binop]
    exact Finset.analyticAt_fun_sum _ fun r _ => (hb j r).mul (analytic_at_mv_polynomial_eval_comp hχ _)

private lemma analytic_at_coordinate_contraction {n M k P : ℕ} {x : Space_1 n} (l : Fin M → (Fin k → Fin P) → ℂ)
    {y : Space_1 n → Space_1 M} {B : Space_1 n → Fin k → Space_1 P} (hy : ∀ i, AnalyticAt ℂ (fun ξ => y ξ i) x)
    (hB : ∀ a i, AnalyticAt ℂ (fun ξ => B ξ a i) x) : AnalyticAt ℂ (fun ξ => conjugate_dual_list_criterion l (y ξ) (B ξ)) x := by
  simp only [conjugate_dual_list_criterion, row_100, Matrix.det_apply', Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun α _ =>
    analyticAt_const.mul ((hy i).mul (Finset.analyticAt_fun_sum _ fun σ _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ => hB _ _)))

theorem growth_condition_holds : uniform_height_of_differential_bounds := by
  intro h_loc_22819 h_loc_12706 _ h_loc_6447 h_loc_5469 h_arg_3935 h_le_7493 h_arg_2738 M n C Z u δ hn hδ hD h_le_2504
  obtain ⟨K, hK⟩ := h_loc_5469 (M + 1) n C
  let C' : ConeMatrixWitness (M + 1) n := ⟨C, K, hK⟩
  let y : Space_1 n × ℂ → Space_1 (M + 1) := Z.tangent_minor_cross_identity u.num 1
  let c : Space_1 n × ℂ → Fin n → Space_1 C.R := fun p j => Z.tangent_minor_cross_identity (u.lift j) 1 p
  let P : Space_1 n × ℂ → ℂ := fun p => conjugate_dual_list_criterion u.coeff (y p) (C.specialization_at_marked_point (y p) (c p))
  let w : Space_1 n × ℂ → ℝ := fun p =>
    C.box_approximation_bound δ (C'.specialize_arithmetic_bound δ) (y p) (c p) - (1 + δ) * Real.log (‖P p‖ ^ 2)
  obtain ⟨a, ha⟩ := (h_arg_3935 (M + 1) n C' δ hn).1
  obtain ⟨B, hB⟩ := u.compare
  have h_le_4956 : ∀ x, C'.specialize_arithmetic_bound δ x ≤ max a 0 := by
    intro x
    show sInf _ ≤ _
    by_cases hb : BddBelow {a | ∃ ψ, C'.field_point_and_mordell_bounds δ ψ ∧ ψ x = a}
    · exact (csInf_le hb ⟨fun _ => a, ha, rfl⟩).trans (le_max_left _ _)
    · rw [Real.sInf_of_not_bddBelow hb]
      exact le_max_right _ _
  have h_loc_11712 : ∀ p ∈ Z.homogeneous_system_of_integral_extension, 0 < exists_bounded_radical_certificate (y p) ∧ 0 < sum_100 (C.specialization_at_marked_point (y p) (c p)) ∧ 0 < B ∧ 0 < ‖P p‖ ^ 2 := by
    intro p hp
    have hb := u.basis p hp
    have hY : 0 < exists_bounded_radical_certificate (y p) := gauge_pos_of_ne_zero hb.1.1.1
    have hG : 0 < sum_100 (C.specialization_at_marked_point (y p) (c p)) := (((h_loc_12706 C.P (n + 1)).1 _).2.1).2 hb.2.2
    have hX : 0 < 1 + exists_bounded_radical_certificate p.1 := by
      have : 0 ≤ exists_bounded_radical_certificate p.1 := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcmp : exists_bounded_radical_certificate (y p) * sum_100 (C.specialization_at_marked_point (y p) (c p)) ≤ B * (‖P p‖ ^ 2 * (1 + exists_bounded_radical_certificate p.1)) := (hB p hp _ rfl).1
    have height_bound_prod := lt_of_lt_of_le (mul_pos hY hG) hcmp
    have hQ : 0 ≤ ‖P p‖ ^ 2 * (1 + exists_bounded_radical_certificate p.1) := by positivity
    have h_lt_849 : 0 < B := by
      by_contra h_le_952
      rw [not_lt] at h_le_952
      nlinarith [mul_le_mul_of_nonneg_right h_le_952 hQ]
    refine ⟨hY, hG, h_lt_849, ?_⟩
    by_contra hP
    have h0 : ‖P p‖ ^ 2 = 0 := le_antisymm (not_lt.1 hP) (by positivity)
    rw [h0, zero_mul, mul_zero] at height_bound_prod
    exact lt_irrefl _ height_bound_prod
  refine ⟨w, (1 + δ) * Real.log B + max a 0, ?_, ?_⟩
  · intro U t hUt
    obtain ⟨hU, htd, htp⟩ := hUt
    have global_bound_of_local_estimates : AnalyticOnNhd ℂ t U := ((h_loc_22819 n U hU).1 t htd).1
    let χ : Space_1 n → Space_1 (M + 1) := fun ξ => y (ξ, t ξ)
    let b : Space_1 n → Fin n → Space_1 C.R := fun ξ => c (ξ, t ξ)
    have hχ : AnalyticOnNhd ℂ χ U := AnalyticOnNhd.pi fun i => analytic_on_polynomial_family Z htp global_bound_of_local_estimates u.num 1 i
    have hbj : ∀ j r, AnalyticOnNhd ℂ (fun ξ => b ξ j r) U := fun j r =>
      analytic_on_polynomial_family Z htp global_bound_of_local_estimates (u.lift j) 1 r
    have hb : AnalyticOnNhd ℂ b U := AnalyticOnNhd.pi fun j => AnalyticOnNhd.pi fun r => hbj j r
    have h_loc_14253 : ∀ ξ ∈ U, ∀ j, fderiv ℂ χ ξ (drop_nonpos_of_zero_direction j) = coordinate_representation_binop C.field (χ ξ) (b ξ j) :=
      u.exists_glued_residue_data U t ⟨hU, htd, htp⟩
    have hg : AnalyticOnNhd ℂ (fun ξ => P (ξ, t ξ)) U := fun ξ hξ =>
      analytic_at_coordinate_contraction u.coeff (fun i => analytic_on_polynomial_family Z htp global_bound_of_local_estimates u.num 1 i ξ hξ)
        (analytic_at_specialization C (hχ ξ hξ) fun j r => hbj j r ξ hξ)
    refine h_arg_2738 (M + 1) n C' δ U χ b (fun ξ => P (ξ, t ξ)) (fun ξ => w (ξ, t ξ)) hn hU hχ hb hg ?_
    intro s hs
    have hbs := u.basis _ (htp s hs)
    have hframe : first_jet_vectors χ s = Fin.cons (χ s) fun j => coordinate_representation_binop C.field (χ s) (b s j) := by
      simp only [first_jet_vectors, h_loc_14253 s hs]
    refine ⟨?_, hbs.2, fun j => (h_loc_14253 s hs j).symm, ?_, rfl, ?_⟩
    · rw [hframe]
      exact ((h_loc_6447 (M + 1) n C (χ s) hbs.1.1).2.1 (b s) hbs.2).2.1 hbs.1
    · intro h0
      change P (s, t s) = 0 at h0
      have h2 := (h_loc_11712 _ (htp s hs)).2.2.2
      rw [h0, norm_zero] at h2
      norm_num at h2
    · obtain ⟨D, h_loc_19104⟩ := hD (s, t s) (htp s hs)
      obtain ⟨v, wed_100⟩ := ((h_loc_6447 (M + 1) n C (χ s) hbs.1.1).2.2.1 hbs.1).2
      have hUs : U ∈ 𝓝 s := hU.mem_nhds hs
      have hχs : Tendsto χ (𝓝 s) (𝓝[C.homogeneous_system_of_integral_extension] (χ s)) :=
        tendsto_nhdsWithin_iff.2 ⟨(hχ s hs).continuousAt.tendsto,
          Filter.mem_of_superset hUs fun r hr => (u.basis _ (htp r hr)).1.1⟩
      have exi_115 : ∀ᶠ r in 𝓝 s, r ∈ U ∧ C.analytic_growth_at_point (χ r) D ∧ C.has_analytic_bound (χ r) v :=
        Filter.Eventually.and hUs (((hχ s hs).continuousAt.tendsto.eventually h_loc_19104).and (hχs.eventually wed_100))
      obtain ⟨O, h_loc_12228, hOo, h_loc_7349⟩ := _root_.eventually_nhds_iff.1 exi_115
      refine ⟨D + v, ?_⟩
      filter_upwards [hOo.mem_nhds h_loc_7349] with r hr φ hφ
      obtain ⟨δ', h_arg_2755, prime_measure_eq_3⟩ := (((h_arg_3935 (M + 1) n C' δ hn).2.1 φ hφ).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : Ioi δ ∈ 𝓝[>] δ)).exists
      obtain ⟨h, log_height_linear_family, hh⟩ := h_le_2504 δ' prime_measure_eq_3
      have h_loc_21843 : ∀ r' ∈ O ∩ {ξ | MvPolynomial.eval ξ h ≠ 0}, -(D + v) ≤ φ (χ r') := by
        rintro r' ⟨h_mem_238, h_arg_4817⟩
        obtain ⟨h_arg_8032, h_loc_9630, h_loc_306⟩ := h_loc_12228 r' h_mem_238
        have := h_le_7493 (M + 1) n C' δ' φ (χ r') D v (by linarith) h_arg_2755
          (u.basis _ (htp r' h_arg_8032)).1 h_loc_9630 (hh _ (htp r' h_arg_8032) h_arg_4817) h_loc_306
        linarith
      have nonvanishing_on_closed_ball_of_frequently : r ∈ closure (O ∩ {ξ | MvPolynomial.eval ξ h ≠ 0}) :=
        (dense_eval_ne_zero log_height_linear_family).open_subset_closure_inter hOo hr
      have hcont : ContinuousWithinAt (fun ξ => φ (χ ξ)) O r :=
        (hφ.1.1.continuousOn.comp (hχ.continuousOn.mono fun ξ hξ => (h_loc_12228 ξ hξ).1)
          fun ξ hξ => (u.basis _ (htp ξ (h_loc_12228 ξ hξ).1)).1.1.1) r hr
      have := mem_closure_iff_nhdsWithin_neBot.1 nonvanishing_on_closed_ball_of_frequently
      exact ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_mono _ inter_subset_left))
        (eventually_nhdsWithin_of_forall h_loc_21843)
  · intro p hp
    obtain ⟨hY, hG, h_lt_849, hP⟩ := h_loc_11712 p hp
    have hX : 0 < 1 + exists_bounded_radical_certificate p.1 := by
      have : 0 ≤ exists_bounded_radical_certificate p.1 := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcmp : exists_bounded_radical_certificate (y p) * sum_100 (C.specialization_at_marked_point (y p) (c p)) ≤ B * (‖P p‖ ^ 2 * (1 + exists_bounded_radical_certificate p.1)) := (hB p hp _ rfl).1
    have exh_100 := Real.log_le_log (mul_pos hY hG) hcmp
    rw [Real.log_mul hY.ne' hG.ne', Real.log_mul h_lt_849.ne' (mul_pos hP hX).ne',
      Real.log_mul hP.ne' hX.ne'] at exh_100
    have key := mul_le_mul_of_nonneg_left exh_100 (by linarith : (0 : ℝ) ≤ 1 + δ)
    have he := h_le_4956 (y p)
    simp only [w, Pair.box_approximation_bound]
    push_cast
    linarith

end w_arith.Hyperbolic_1.Log_1
