import P.ModelLiftingPrinciples_M40020

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.Order
open Hyperbolic_1 (Space_1)

variable {X Z G T : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z] [MulAction G T]

private lemma singleton_coordinate_eta (ξ : Space_1 1) : field_range_le_of_ratios_generate (ξ 0) = ξ :=
  funext fun j => by rw [Subsingleton.elim j 0]; rfl

private def equivariant_prime_family_bound (π : Z → X) (s : Z → ℂ) (z : Z) (h : G) : ℝ := ‖s (h⁻¹ • z)‖ ^ 2 / lie_word_functional_of_graph_condition π s (π z)

private def arithmetic_and_polynomial_implications (c : T → T → ℝ) (t₀ b β : T) (p : G → ℝ) : ℝ := ∑' h : G, (c (h • t₀) b - c (h • t₀) β) * p h

open Classical in
private def exists_valuation_adapted_coordinates (G : Type) [Group G] [MulAction G Z] [MulAction G T] (C : BoundaryClosedFlags X 1) (π : Z → X)
    (τ : Fin C.finrank_adjoin_le_card_of_galois_labels → ℂ → Z) (t₀ : T) (z : Z) : T :=
  if hz : ∃ q : G × Fin C.finrank_adjoin_le_card_of_galois_labels, q.1 • τ q.2 (C.p (π z) 0) = z then (Classical.choose hz).1 • t₀ else t₀

private lemma alternating_defect_sub_le {c : T → T → ℝ} (hc : AlternatingDefectBound c) (r b β : T) :
    |c r b - c r β| ≤ 1 / 2 + |c b β| := by
  have h1 := hc.bound r b β
  have h2 := hc.anti β r
  have h3 : c r b - c r β = triangle_defect c r b β - c b β := by unfold triangle_defect; linarith
  rw [h3]
  exact (abs_sub _ _).trans (by linarith)

omit [TopologicalSpace X] [TopologicalSpace Z] in
private lemma exception_bound_nonneg (π : Z → X) (s : Z → ℂ) (z : Z) (h : G) : 0 ≤ equivariant_prime_family_bound π s z h :=
  div_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)

private lemma summable_weighted_defect_diff {c : T → T → ℝ} (hc : AlternatingDefectBound c) (t₀ b β : T) {p : G → ℝ}
    (hp : HasSum p 1) (hp0 : ∀ h, 0 ≤ p h) : Summable fun h : G => (c (h • t₀) b - c (h • t₀) β) * p h := by
  refine Summable.of_norm_bounded (hp.summable.mul_left (1 / 2 + |c b β|)) fun h => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hp0 h)]
  exact mul_le_mul_of_nonneg_right (alternating_defect_sub_le hc _ _ _) (hp0 h)

private lemma weighted_difference_eq_tsum {c : T → T → ℝ} (hc : AlternatingDefectBound c) (t₀ b b' β : T) {p : G → ℝ}
    (hp : HasSum p 1) (hp0 : ∀ h, 0 ≤ p h) :
    arithmetic_and_polynomial_implications c t₀ b' β p - arithmetic_and_polynomial_implications c t₀ b β p = ∑' h : G, (c (h • t₀) b' - c (h • t₀) b) * p h := by
  unfold arithmetic_and_polynomial_implications
  rw [← (summable_weighted_defect_diff hc t₀ b' β hp hp0).tsum_sub (summable_weighted_defect_diff hc t₀ b β hp hp0)]
  exact tsum_congr fun h => by ring

private lemma bounded_average_of_derivation_estimates {C : BoundaryClosedFlags X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}
    (hD : BoundaryBundleData G C π c s L) (hL : covering_branches_off_finite_set) (hC : analytic_differentiability_condition_8) {O : Set ℂ} {τ : ℂ → Z}
    (hτ : IndependentDerivationEstimates (C.pull π) O τ) :
    (∀ (κ : G → ℝ) (M : ℝ), (∀ h, |κ h| ≤ M) →
      ContDiffOn ℝ 2 (mul_volume_ball_le_lintegral_of_circle_average κ (analytic_component_size fun (h : G) t => s (h⁻¹ • τ t))) O) ∧
    ∀ t ∈ O, equivariant_prime_family_bound (G := G) π s (τ t) = analytic_component_size (fun (h : G) t => s (h⁻¹ • τ t)) t ∧ HasSum (equivariant_prime_family_bound (G := G) π s (τ t)) 1 := by
  obtain ⟨-, -, -, -, h_loc_17243⟩ := hL X Z G C π hD.eventually_transfer_to_alg_closed_fields hD.principal
  obtain ⟨-, -, -, extended_function_family⟩ := h_loc_17243 O τ hτ
  obtain ⟨hf, h_le_3987⟩ := extended_function_family s L hD.balanced_direction_estimate hD.cont
  have h_exists_78 : ∀ t ∈ O, ∃ h : G, s (h⁻¹ • τ t) ≠ 0 := by
    intro t ht
    obtain ⟨h_mem_2487, hp⟩ := hτ.2.2 t ht
    obtain ⟨z, hz, hs⟩ := hD.alive (field_range_le_of_ratios_generate t) (π (τ t)) ⟨h_mem_2487, hp⟩
    obtain ⟨g, hg, -⟩ := hD.principal.trans (τ t) z h_mem_2487 hz
    exact ⟨g⁻¹, by rwa [inv_inv, hg]⟩
  obtain ⟨-, hsum, h_loc_21451, -⟩ := hC G O _ hf h_exists_78
  have heq : ∀ t ∈ O, equivariant_prime_family_bound (G := G) π s (τ t) = analytic_component_size (fun (h : G) t => s (h⁻¹ • τ t)) t := fun t ht =>
    funext fun h => by simp only [equivariant_prime_family_bound, analytic_component_size, h_le_3987 t ht]
  exact ⟨h_loc_21451, fun t ht => ⟨heq t ht, heq t ht ▸ hsum t ht⟩⟩

private lemma has_sum_equivariant_weights {C : BoundaryClosedFlags X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}
    (hD : BoundaryBundleData G C π c s L) (hL : covering_branches_off_finite_set) (hC : analytic_differentiability_condition_8) {z : Z} (hz : π z ∈ C.Ω) :
    HasSum (equivariant_prime_family_bound (G := G) π s z) 1 := by
  obtain ⟨-, -, -, h_arg_2999, -⟩ := hL X Z G C π hD.eventually_transfer_to_alg_closed_fields hD.principal
  obtain ⟨O, τ, hτ, hO, h_loc_11307⟩ := h_arg_2999 z hz
  have := ((bounded_average_of_derivation_estimates hD hL hC hτ).2 _ hO).2
  rwa [h_loc_11307] at this

private lemma equivariant_weight_smul {C : BoundaryClosedFlags X 1} {π : Z → X} (hP : IsInvariantCoveringOn G π C.Ω) (s : Z → ℂ) (z : Z) (g h : G) :
    equivariant_prime_family_bound π s (g • z) (g * h) = equivariant_prime_family_bound π s z h := by
  simp only [equivariant_prime_family_bound, hP.inv, mul_inv_rev, mul_smul, inv_smul_smul]

private lemma equivariant_weight_estimate {C : BoundaryClosedFlags X 1} {π : Z → X} (hP : IsInvariantCoveringOn G π C.Ω) {O : Set ℂ}
    {τ : Fin C.finrank_adjoin_le_card_of_galois_labels → ℂ → Z} (hτ : ∀ k, IndependentDerivationEstimates (C.pull π) O (τ k))
    (hbij : ∀ t ∈ O, BijOn (fun k => π (τ k t)) univ (C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t))) {z : Z} (hz : π z ∈ C.Ω)
    (ht : C.p (π z) 0 ∈ O) : ∃ (g : G) (k : Fin C.finrank_adjoin_le_card_of_galois_labels), g • τ k (C.p (π z) 0) = z := by
  obtain ⟨k, -, hk⟩ := (hbij _ ht).surjOn ⟨hz, (singleton_coordinate_eta _).symm⟩
  obtain ⟨g, hg, -⟩ := hP.trans (τ k (C.p (π z) 0)) z ((hτ k).2.2 _ ht).1 hk.symm
  exact ⟨g, k, hg⟩

private lemma fiber_of_bijective_sections {C : BoundaryClosedFlags X 1} {π : Z → X} (hP : IsInvariantCoveringOn G π C.Ω) {O : Set ℂ}
    {τ : Fin C.finrank_adjoin_le_card_of_galois_labels → ℂ → Z} (hτ : ∀ k, IndependentDerivationEstimates (C.pull π) O (τ k))
    (hbij : ∀ t ∈ O, BijOn (fun k => π (τ k t)) univ (C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t))) (t₀ : T) {z : Z}
    (ht : C.p (π z) 0 ∈ O) {g : G} {k : Fin C.finrank_adjoin_le_card_of_galois_labels} (hg : g • τ k (C.p (π z) 0) = z) :
    exists_valuation_adapted_coordinates G C π τ t₀ z = g • t₀ := by
  have hex : ∃ q : G × Fin C.finrank_adjoin_le_card_of_galois_labels, q.1 • τ q.2 (C.p (π z) 0) = z := ⟨(g, k), hg⟩
  unfold exists_valuation_adapted_coordinates
  split_ifs with hex'
  swap
  · exact absurd hex hex'
  have hq := Classical.choose_spec hex'
  generalize Classical.choose hex' = q at hq ⊢
  obtain ⟨g', k'⟩ := q
  simp only at hq ⊢
  have e₁ := hP.inv g' (τ k' (C.p (π z) 0))
  have e₂ := hP.inv g (τ k (C.p (π z) 0))
  rw [hq] at e₁
  rw [hg] at e₂
  have hk : k' = k := (hbij _ ht).injOn (mem_univ _) (mem_univ _) (e₁.symm.trans e₂)
  subst hk
  have h_mem_2487 := ((hτ k').2.2 _ ht).1
  obtain ⟨g₀, -, huniq⟩ := hP.trans (τ k' (C.p (π z) 0)) z h_mem_2487 e₂
  rw [huniq g' hq, huniq g hg]

theorem weighted_filtration_of_sharp_conductor : weight_cutout_valuation_extension_condition := by
  intro _ hL hC h_loc_5209 X Z G T _ _ _ _ _ C π c s L t₀ hD
  obtain ⟨-, hfin, hframe, -, h_loc_17243⟩ := hL X Z G C π hD.eventually_transfer_to_alg_closed_fields hD.principal
  have hopen : IsOpen (integral_family_over_fraction_field C)ᶜ := hfin.isClosed.isOpen_compl
  choose ε hε hball using fun i : {t // t ∉ integral_family_over_fraction_field C} => Metric.isOpen_iff.1 hopen i.1 i.2
  choose τ hτ hbij using fun i : {t // t ∉ integral_family_over_fraction_field C} =>
    hframe _ Metric.isOpen_ball (convex_ball i.1 (ε i)) (hball i)
  obtain ⟨χ, hχ⟩ := h_loc_5209 _ (fun i => Metric.ball i.1 (ε i)) fun _ => Metric.isOpen_ball
  have scaled_root_bound : ∀ x ∈ C.Ω, C.p x 0 ∉ integral_family_over_fraction_field C := fun x hx h => by
    change MvPolynomial.eval (field_range_le_of_ratios_generate (C.p x 0)) C.Δ = 0 at h
    rw [singleton_coordinate_eta] at h
    exact hD.eventually_transfer_to_alg_closed_fields.2.1 x hx h
  have hloc : ∀ t ∉ integral_family_over_fraction_field C, ∃ A : Finset {t // t ∉ integral_family_over_fraction_field C}, (∀ i ∈ A, t ∈ Metric.ball i.1 (ε i)) ∧
      (∀ i, ContDiffAt ℝ 2 (χ i) t) ∧ ∀ᶠ w in 𝓝 t, ∑ i ∈ A, χ i w = 1 ∧ ∀ i ∉ A, χ i w = 0 := fun t ht => by
    obtain ⟨hcd, A, hA, exi_115⟩ := hχ t (mem_iUnion.2 ⟨⟨t, ht⟩, Metric.mem_ball_self (hε _)⟩)
    exact ⟨A, hA, hcd, exi_115⟩
  refine ⟨fun z b => ∑' i, χ i (C.p (π z) 0) * arithmetic_and_polynomial_implications c t₀ b (exists_valuation_adapted_coordinates G C π (τ i) t₀ z) (equivariant_prime_family_bound (G := G) π s z), ?_, ?_, ?_⟩
  · intro g z b hz
    have hπ : π (g • z) = π z := hD.principal.inv g z
    simp only [hπ]
    refine tsum_congr fun i => ?_
    obtain ⟨A, hA, -, exi_115⟩ := hloc _ (scaled_root_bound _ hz)
    by_cases hi : i ∈ A
    · congr 1
      have ht := hA i hi
      obtain ⟨g₁, k, hg₁⟩ := equivariant_weight_estimate hD.principal (hτ i) (hbij i) hz ht
      have hb₁ := fiber_of_bijective_sections hD.principal (hτ i) (hbij i) t₀ ht hg₁
      have hb₂ : exists_valuation_adapted_coordinates G C π (τ i) t₀ (g • z) = (g * g₁) • t₀ :=
        fiber_of_bijective_sections hD.principal (hτ i) (hbij i) t₀ (by rwa [hπ]) (by rw [hπ, mul_smul, hg₁])
      rw [hb₁, hb₂]
      unfold arithmetic_and_polynomial_implications
      rw [← (Equiv.mulLeft g).tsum_eq]
      refine tsum_congr fun h => ?_
      simp only [Equiv.coe_mulLeft, equivariant_weight_smul hD.principal, mul_smul, hD.map_int_smul]
    · rw [exi_115.self_of_nhds.2 i hi, zero_mul, zero_mul]
  · intro z b b' hz
    obtain ⟨A, -, -, exi_115⟩ := hloc _ (scaled_root_bound _ hz)
    have h1 := exi_115.self_of_nhds
    have hs := has_sum_equivariant_weights hD hL hC hz
    have hs0 := exception_bound_nonneg (G := G) π s z
    rw [tsum_eq_sum (s := A) fun i hi => by rw [h1.2 i hi, zero_mul],
      tsum_eq_sum (s := A) fun i hi => by rw [h1.2 i hi, zero_mul], ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun i _ => by rw [← mul_sub, weighted_difference_eq_tsum hD.norm_data _ _ _ _ hs hs0],
      ← Finset.sum_mul, h1.1, one_mul]
    rfl
  · intro O τ' b hτ'
    have hO := hτ'.1
    refine fun t₁ ht₁ => ContDiffAt.contDiffWithinAt ?_
    have h_loc_10271 := bounded_average_of_derivation_estimates hD hL hC hτ'
    obtain ⟨h_loc_13438, hp₁⟩ := hτ'.2.2 t₁ ht₁
    have h_loc_18213 : ∀ t ∈ O, C.p (π (τ' t)) 0 = t := fun t ht => congrFun (hτ'.2.2 t ht).2 0
    have hr : t₁ ∉ integral_family_over_fraction_field C := by
      have := scaled_root_bound _ h_loc_13438
      rwa [h_loc_18213 t₁ ht₁] at this
    obtain ⟨A, hA, hcd, exi_115⟩ := hloc t₁ hr
    have h_loc_5629 : ∀ i ∈ A, ContDiffAt ℝ 2
        (fun t => arithmetic_and_polynomial_implications c t₀ b (exists_valuation_adapted_coordinates G C π (τ i) t₀ (τ' t)) (equivariant_prime_family_bound (G := G) π s (τ' t))) t₁ := by
      intro i hi
      have hti := hA i hi
      obtain ⟨k, -, hk⟩ := (hbij i t₁ hti).surjOn ⟨h_loc_13438, hp₁⟩
      obtain ⟨-, -, h_loc_2985, -⟩ := h_loc_17243 _ _ (hτ i k)
      obtain ⟨g, hg⟩ := h_loc_2985 O τ' t₁ hτ' hti ht₁ hk.symm
      have hκ : ∀ h : G, |c (h • t₀) b - c (h • t₀) (g • t₀)| ≤ 1 / 2 + |c b (g • t₀)| :=
        fun h => alternating_defect_sub_le hD.norm_data _ _ _
      refine ((h_loc_10271.1 _ _ hκ).contDiffAt (hO.mem_nhds ht₁)).congr_of_eventuallyEq ?_
      filter_upwards [hg, hO.mem_nhds ht₁, Metric.isOpen_ball.mem_nhds hti] with w hw h_loc_8144 hwi
      have hc := h_loc_18213 w h_loc_8144
      rw [fiber_of_bijective_sections hD.principal (hτ i) (hbij i) t₀ (by rw [hc]; exact hwi) (by rw [hc, hw]),
        (h_loc_10271.2 w h_loc_8144).1]
      rfl
    have h_loc_15145 : (fun t => ∑' i, χ i (C.p (π (τ' t)) 0) *
        arithmetic_and_polynomial_implications c t₀ b (exists_valuation_adapted_coordinates G C π (τ i) t₀ (τ' t)) (equivariant_prime_family_bound (G := G) π s (τ' t))) =ᶠ[𝓝 t₁]
        fun t => ∑ i ∈ A, χ i t * arithmetic_and_polynomial_implications c t₀ b (exists_valuation_adapted_coordinates G C π (τ i) t₀ (τ' t)) (equivariant_prime_family_bound (G := G) π s (τ' t)) := by
      filter_upwards [exi_115, hO.mem_nhds ht₁] with w hw h_loc_8144
      rw [h_loc_18213 w h_loc_8144]
      exact tsum_eq_sum fun i hi => by rw [hw.2 i hi, zero_mul]
    exact (ContDiffAt.sum fun i hi => (hcd i).mul (h_loc_5629 i hi)).congr_of_eventuallyEq h_loc_15145

end w_arith.PolynomialLinearAlgebra_1.Order
