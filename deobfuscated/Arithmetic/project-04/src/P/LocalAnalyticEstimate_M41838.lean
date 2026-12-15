import P.ModelLiftingPrinciples_M40020

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.Order
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

section Local
variable {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]

private def boundary_fiber_weight (C : BoundaryClosedFlags X 1) (π : Z → X) (s : Z → ℂ) (t : ℂ) : ℝ :=
  ∏ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), √(lie_word_functional_of_graph_condition π s x)

private lemma exists_neighborhood_off_exceptional_set (h_arg_5196 : covering_branches_off_finite_set) (h_loc_16225 : differentiable_lp_family_realization) {C : BoundaryClosedFlags X 1} {π : Z → X} {s : Z → ℂ}
    {L : X → ℝ} (hC : C.radial_contraction_condition) (hP : IsInvariantCoveringOn G π C.Ω) (hS : boundary_flag_estimate C π s L) (hLc : ContinuousOn L C.Ω)
    {t : ℂ} (ht : t ∉ integral_family_over_fraction_field C) :
    ∃ O : Set ℂ, IsOpen O ∧ t ∈ O ∧ ∃ (y : Fin C.finrank_adjoin_le_card_of_galois_labels → ℂ → X) (Φ : Fin C.finrank_adjoin_le_card_of_galois_labels → ℂ → lp (fun _ : G => ℂ) 2),
      (∀ i, DifferentiableOn ℂ (Φ i) O) ∧ ∀ w ∈ O, BijOn (fun i => y i w) univ (C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate w)) ∧
        (∀ i, ‖Φ i w‖ ^ 2 = lie_word_functional_of_graph_condition π s (y i w)) ∧ boundary_fiber_weight C π s w = ∏ i, ‖Φ i w‖ := by
  obtain ⟨-, hfin, hsplit, -, h_loc_17243⟩ := h_arg_5196 X Z G C π hC hP
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl t ht
  obtain ⟨τ, hτ, hbij⟩ := hsplit _ Metric.isOpen_ball (convex_ball t ε) hball
  have extended_function_family := fun i => (h_loc_17243 _ (τ i) (hτ i)).2.2.2 s L hS hLc
  choose Φ hΦ h_loc_1929 using fun i => h_loc_16225 G _ _ (extended_function_family i).1
  refine ⟨_, Metric.isOpen_ball, Metric.mem_ball_self hε, fun i w => π (τ i w), Φ, hΦ, fun w hw => ?_⟩
  have hnorm : ∀ i, ‖Φ i w‖ ^ 2 = lie_word_functional_of_graph_condition π s (π (τ i w)) := fun i => by
    rw [((h_loc_1929 i) w hw).2, ((extended_function_family i).2 w hw)]
  refine ⟨hbij w hw, hnorm, ?_⟩
  rw [boundary_fiber_weight, ← finprod_mem_eq_of_bijOn (f := fun i => √(lie_word_functional_of_graph_condition π s (π (τ i w)))) _ (hbij w hw)
    (fun i _ => rfl), finprod_mem_univ, finprod_eq_prod_of_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hnorm i, Real.sqrt_sq (norm_nonneg _)]

end Local

private lemma pow_mul_exp_le_of_log_bound {q u l K : ℝ} {a D : ℕ} (hq : 0 < q) (hu : 0 < u)
    (h : l ≤ a * ((D + 1) * Real.log u - Real.log q) + K) :
    q ^ a * Real.exp l ≤ Real.exp K * u ^ (a * (D + 1)) := by
  rw [← Real.exp_log (pow_pos hq a), ← Real.exp_log (pow_pos hu (a * (D + 1))), ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.log_pow, Real.log_pow]
  push_cast
  nlinarith [h]

theorem local_analytic_estimate : separation_condition_1 := by
  intro h_loc_2020 h_arg_5196 h_loc_16225 h_loc_15553 X Z G _ _ _ _ C π s L hC hP hL hS h_arg_3387
  obtain ⟨⟨Q, h_ne_zero_368, hQ⟩, -⟩ := h_arg_5196 X Z G C π hC hP
  obtain ⟨-, -, -, -, -, -, -, -, h_loc_14658⟩ := h_loc_2020.germ_control_of_bounded_norm 1 X C hC
  obtain ⟨hLc, a, K, hK⟩ := h_loc_14658 L hL
  obtain ⟨C₀, hC₀⟩ := hS.2
  have hroots : ∀ t, t ∉ integral_family_over_fraction_field C ↔ Q.eval t ≠ 0 := fun t => by simp only [integral_family_over_fraction_field, Set.mem_ofPred_eq, hQ]
  have shear_error_le_max : ∀ x ∈ C.Ω, ∀ A : Finset (π ⁻¹' {x}), ∑ z ∈ A, ‖s z‖ ^ 2 ≤ C₀ * Real.exp (L x) := by
    intro x hx A
    have h := hC₀ x hx (A.map (Function.Embedding.subtype _)) (by
      intro z hz
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hz
      exact w.2)
    simpa [Finset.sum_map] using h
  have hsum : ∀ x ∈ C.Ω, Summable fun z : π ⁻¹' {x} => ‖s z‖ ^ 2 :=
    fun x hx => summable_of_sum_le (fun _ => sq_nonneg _) (shear_error_le_max x hx)
  have h_le_8771 : ∀ x ∈ C.Ω, lie_word_functional_of_graph_condition π s x ≤ C₀ * Real.exp (L x) :=
    fun x hx => Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (shear_error_le_max x hx)
  have h_mem_1986 : ∀ x ∈ C.Ω, ∀ z, π z = x → s z ≠ 0 → 0 < lie_word_functional_of_graph_condition π s x := fun x hx z hz hs =>
    (hsum x hx).tsum_pos (fun _ => sq_nonneg _) ⟨z, hz⟩ (by positivity)
  have h_loc_14712 : ∀ x, (∀ z, π z = x → s z = 0) → lie_word_functional_of_graph_condition π s x = 0 := by
    intro x h
    have h0 : (fun z : π ⁻¹' {x} => ‖s z‖ ^ 2) = 0 := funext fun z => by simp [h z z.2]
    simp only [lie_word_functional_of_graph_condition, h0]
    exact tsum_zero
  have hn : ∀ t : ℂ, exists_bounded_radical_certificate (field_range_le_of_ratios_generate t) = ‖t‖ ^ 2 := fun t => by simp [exists_bounded_radical_certificate, field_range_le_of_ratios_generate]
  have key := fun t (ht : Q.eval t ≠ 0) => exists_neighborhood_off_exceptional_set h_arg_5196 h_loc_16225 hC hP hS hLc ((hroots t).2 ht)
  refine (h_loc_15553 Q (boundary_fiber_weight C π s) (a * C.finrank_adjoin_le_card_of_galois_labels) (a * (C.Δ.totalDegree + 1) * C.finrank_adjoin_le_card_of_galois_labels)
    ((|C₀| * Real.exp K) ^ C.finrank_adjoin_le_card_of_galois_labels) h_ne_zero_368 ?_ ?_ ?_).subset ?_
  · intro t ht
    obtain ⟨O, hO, h_mem_1748, y, Φ, hΦ, hw⟩ := key t ht
    have h_loc_1051 : O ∈ 𝓝 t := hO.mem_nhds h_mem_1748
    have hcont : ContinuousAt (fun w => ∏ i, ‖Φ i w‖) t :=
      (continuousOn_finsetProd _ fun i _ => (hΦ i).continuousOn.norm).continuousAt h_loc_1051
    exact (hcont.congr (eventually_of_mem h_loc_1051 fun w hw' => ((hw w hw').2.2).symm)).continuousWithinAt
  · intro t ht
    obtain ⟨O, hO, h_mem_1748, y, Φ, hΦ, hw⟩ := key t ht
    obtain ⟨hbij, hnorm, hN⟩ := hw t h_mem_1748
    have h_loc_1051 : O ∈ 𝓝 t := hO.mem_nhds h_mem_1748
    refine ⟨?_, ?_, ?_⟩
    · have h_loc_18107 : 0 < ‖Q.eval t‖ := norm_pos_iff.2 ht
      have hu : 0 < 1 + ‖t‖ ^ 2 := by positivity
      have bounded_field_representation_one : ∀ i, ‖Q.eval t‖ ^ a * ‖Φ i t‖ ^ 2 ≤
          |C₀| * Real.exp K * (1 + ‖t‖ ^ 2) ^ (a * (C.Δ.totalDegree + 1)) := by
        intro i
        obtain ⟨hx, hpx⟩ := hbij.mapsTo (mem_univ i)
        have h_loc_776 : C.p (y i t) = field_range_le_of_ratios_generate t := hpx
        have hKx : L (y i t) ≤ a * ((C.Δ.totalDegree + 1) * Real.log (1 + ‖t‖ ^ 2) - Real.log ‖Q.eval t‖) + K := by
          have := hK (y i t) hx
          simpa only [BoundaryClosedFlags.α, h_loc_776, hn, ← hQ] using this
        have h2 := pow_mul_exp_le_of_log_bound h_loc_18107 hu hKx
        rw [hnorm i]
        calc ‖Q.eval t‖ ^ a * lie_word_functional_of_graph_condition π s (y i t) ≤ ‖Q.eval t‖ ^ a * (|C₀| * Real.exp (L (y i t))) := by
              gcongr
              exact (h_le_8771 _ hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
          _ = |C₀| * (‖Q.eval t‖ ^ a * Real.exp (L (y i t))) := by ring
          _ ≤ |C₀| * (Real.exp K * (1 + ‖t‖ ^ 2) ^ (a * (C.Δ.totalDegree + 1))) := by gcongr
          _ = _ := by ring
      calc ‖Q.eval t‖ ^ (a * C.finrank_adjoin_le_card_of_galois_labels) * boundary_fiber_weight C π s t ^ 2 = ∏ i, (‖Q.eval t‖ ^ a * ‖Φ i t‖ ^ 2) := by
            rw [hN, Finset.prod_mul_distrib, Fin.prod_const, ← pow_mul, Finset.prod_pow]
        _ ≤ ∏ _i : Fin C.finrank_adjoin_le_card_of_galois_labels, (|C₀| * Real.exp K * (1 + ‖t‖ ^ 2) ^ (a * (C.Δ.totalDegree + 1))) :=
            Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => bounded_field_representation_one i
        _ = _ := by rw [Fin.prod_const, mul_pow, ← pow_mul]
    · choose ℓ hℓ h_loc_22497 using fun i => exists_dual_vector'' ℂ (Φ i t)
      refine ⟨fun w => ∏ i, ℓ i (Φ i w), ?_, ?_, ?_⟩
      · have hd : DifferentiableOn ℂ (∏ i, fun w => ℓ i (Φ i w)) O :=
          DifferentiableOn.finsetProd fun i _ => (ℓ i).differentiable.comp_differentiableOn (hΦ i)
        have he : (∏ i, fun w => ℓ i (Φ i w)) = fun w => ∏ i, ℓ i (Φ i w) := by
          ext w
          simp [Finset.prod_apply]
        exact (he ▸ hd).analyticAt h_loc_1051
      · simp only [norm_prod, h_loc_22497, hN]
        exact Finset.prod_congr rfl fun i _ => by simp
      · filter_upwards [h_loc_1051] with w hw'
        rw [(hw w hw').2.2, norm_prod]
        exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ =>
          ((ℓ i).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hℓ i))
    · intro h0
      rw [hN] at h0
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h0
      have mul_vec_mem_kernel : Φ i t = 0 := norm_eq_zero.1 hi
      obtain ⟨c, hc⟩ := ((hΦ i).differentiableAt h_loc_1051).hasFDerivAt.isBigO_sub.bound
      have h_loc_19040 : ∀ᶠ w in 𝓝 t, ∀ j, ‖Φ j w‖ < ‖Φ j t‖ + 1 := eventually_all.2 fun j =>
        ((hΦ j).differentiableAt h_loc_1051).continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _)
      refine ⟨c * ∏ j ∈ Finset.univ.erase i, (‖Φ j t‖ + 1), ?_⟩
      filter_upwards [h_loc_1051, hc, h_loc_19040] with w hw' h_loc_8932 h_loc_16518
      rw [mul_vec_mem_kernel, sub_zero] at h_loc_8932
      rw [(hw w hw').2.2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      calc ‖Φ i w‖ * ∏ j ∈ Finset.univ.erase i, ‖Φ j w‖
          ≤ (c * ‖w - t‖) * ∏ j ∈ Finset.univ.erase i, (‖Φ j t‖ + 1) :=
            mul_le_mul h_loc_8932 (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => (h_loc_16518 j).le)
              (Finset.prod_nonneg fun j _ => norm_nonneg _) ((norm_nonneg _).trans h_loc_8932)
        _ = _ := by ring
  · obtain ⟨t, ht, h_exists_78⟩ := h_arg_3387
    have h_loc_18107 := (hroots t).1 ht
    obtain ⟨O, hO, h_mem_1748, y, Φ, hΦ, hw⟩ := key t h_loc_18107
    obtain ⟨hbij, hnorm, hN⟩ := hw t h_mem_1748
    refine ⟨t, h_loc_18107, ?_⟩
    rw [hN, Finset.prod_ne_zero_iff]
    intro i _
    obtain ⟨z, hz, log_height_le_of_size_bound⟩ := h_exists_78 _ (hbij.mapsTo (mem_univ i))
    have hpos := h_mem_1986 _ (hbij.mapsTo (mem_univ i)).1 z hz log_height_le_of_size_bound
    rw [← hnorm i] at hpos
    intro h
    rw [h] at hpos
    simp at hpos
  · intro t ht
    simp only [Set.mem_ofPred_eq, boundary_section_condition] at ht
    push Not at ht
    obtain ⟨x, hx, house_zero_2⟩ := ht
    have hpx : C.p x = field_range_le_of_ratios_generate t := hx.2
    have h_loc_18107 : Q.eval t ≠ 0 := by rw [hQ, ← hpx]; exact hC.2.1 x hx.1
    obtain ⟨O, hO, h_mem_1748, y, Φ, hΦ, hw⟩ := key t h_loc_18107
    obtain ⟨hbij, hnorm, hN⟩ := hw t h_mem_1748
    obtain ⟨i, -, hi⟩ := hbij.surjOn hx
    have hi' : y i t = x := hi
    refine ⟨h_loc_18107, ?_⟩
    rw [hN]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have h0 : lie_word_functional_of_graph_condition π s x = 0 := h_loc_14712 x house_zero_2
    rw [← hi', ← hnorm i] at h0
    exact pow_eq_zero_iff two_ne_zero |>.1 h0

end w_arith.PolynomialLinearAlgebra_1.Order
