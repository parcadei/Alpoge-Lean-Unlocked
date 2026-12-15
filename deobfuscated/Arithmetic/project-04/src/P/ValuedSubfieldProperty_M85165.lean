import P.ModelLiftingPrinciples_M40020

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.Order
open Hyperbolic_1 (Space_1)

private theorem evaluation_chart_mono {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n}
    {O O' : Set (Space_1 n)} {σ : Space_1 n → X} (h : U.evaluation_chart_condition O σ) (h_loc_12522 : IsOpen O') (hsub : O' ⊆ O) :
    U.evaluation_chart_condition O' σ :=
  ⟨h_loc_12522, h.2.1.mono hsub, fun ξ hξ => h.2.2 ξ (hsub hξ)⟩

theorem valued_subfield_property_3 : submodule_condition := by
  classical
  intro hL hF n X Z G _ _ _ _ U π s hU hπ hs hz
  obtain ⟨z₀, h_arg_3691, hz₀⟩ := hz
  obtain ⟨S1, -, -, binary_relation_polynomials, -⟩ := hL.analytic_family_specialization_1 n X U hU.1
  obtain ⟨constraint_indicator_product, joint_observable_filtration, binary_cubic_value_1, dedekind_weierstrass_of_integrality⟩ := hF n X Z G U π hU.1 hπ
  have ident : ∀ (B : Set (Space_1 n)) (σ : Space_1 n → Z) (g : G), IsPreconnected B → (U.pull π).evaluation_chart_condition B σ →
      ∀ ξ ∈ B, (∀ᶠ ζ in 𝓝 ξ, s (g • σ ζ) = 0) → ∀ ζ ∈ B, s (g • σ ζ) = 0 := by
    intro B σ g hB hσ ξ hξ exi_115 ζ hζ
    have hd : DifferentiableOn ℂ (s ∘ fun ξ => g • σ ξ) B := hs B _ ((joint_observable_filtration B σ hσ).2.1 g)
    have han := ((hL.bound_index.analytic_ball_subalgebra n B hσ.1).1 _ hd).1
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hB hξ exi_115 hζ
  have transfer : ∀ (B B' : Set (Space_1 n)) (σ σ' : Space_1 n → Z) (ξ : Space_1 n), IsPreconnected B →
      (U.pull π).evaluation_chart_condition B σ → (U.pull π).evaluation_chart_condition B' σ' → ξ ∈ B → ξ ∈ B' → π (σ' ξ) = π (σ ξ) →
      (∀ g : G, ∀ ζ ∈ B', s (g • σ' ζ) = 0) → ∀ g : G, ∀ ζ ∈ B, s (g • σ ζ) = 0 := by
    intro B B' σ σ' ξ hB hσ hσ' hξ h_loc_11991 heq house_zero_2 g
    obtain ⟨h, hh⟩ := dedekind_weierstrass_of_integrality B σ B' σ' ξ hσ hσ' hξ h_loc_11991 heq
    refine ident B σ g hB hσ ξ hξ ?_
    filter_upwards [hh, hσ'.1.mem_nhds h_loc_11991] with ζ hζ h_arg_9321
    have h0 := house_zero_2 (g * h⁻¹) ζ h_arg_9321
    rwa [hζ, smul_smul, inv_mul_cancel_right] at h0
  have exists_chart_for_parameter_fiber : ∀ x ∈ U.Ω, ∃ (B : Set (Space_1 n)) (σ : Space_1 n → Z), Convex ℝ B ∧ (U.pull π).evaluation_chart_condition B σ ∧
      U.p x ∈ B ∧ π (σ (U.p x)) = x := by
    intro x hx
    obtain ⟨z, rfl⟩ := hπ.surj x hx
    obtain ⟨O, τ, hτ, hO, h_loc_11307⟩ := binary_cubic_value_1 z hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hτ.1 _ hO
    exact ⟨Metric.ball (U.p (π z)) r, τ, convex_ball _ _, evaluation_chart_mono hτ Metric.isOpen_ball hball,
      Metric.mem_ball_self hr, by rw [h_loc_11307]⟩
  have mab_100 : ∀ (B : Set (Space_1 n)) (σ : Space_1 n → Z) (x : X), x ∈ U.Ω → (U.pull π).evaluation_chart_condition B σ → U.p x ∈ B →
      π (σ (U.p x)) = x → ∀ᶠ x' in 𝓝[U.Ω] x, U.p x' ∈ B ∧ π (σ (U.p x')) = x' := by
    intro B σ x hx hσ hB h_loc_12867
    have h1 := binary_relation_polynomials B (π ∘ σ) (joint_observable_filtration B σ hσ).1 (U.p x) hB
    simp only [Function.comp_apply, h_loc_12867] at h1
    filter_upwards [(S1 x hx).tendsto.eventually_mem (hσ.1.mem_nhds hB), h1] with x' h2 h3
    exact ⟨h2, h3⟩
  let circuit_assignment_condition : X → Prop := fun x => ∃ (B : Set (Space_1 n)) (σ : Space_1 n → Z), Convex ℝ B ∧
    (U.pull π).evaluation_chart_condition B σ ∧ U.p x ∈ B ∧ π (σ (U.p x)) = x ∧ ∀ g : G, ∀ ζ ∈ B, s (g • σ ζ) = 0
  have h_loc_11443 : ∀ (x : X) (B : Set (Space_1 n)) (σ : Space_1 n → Z), Convex ℝ B → (U.pull π).evaluation_chart_condition B σ →
      U.p x ∈ B → π (σ (U.p x)) = x → (circuit_assignment_condition x ↔ ∀ g : G, ∀ ζ ∈ B, s (g • σ ζ) = 0) := by
    intro x B σ hBc hσ hB h_loc_12867
    constructor
    · rintro ⟨B', σ', -, hσ', hB', h_arg_12510, house_zero_2⟩
      exact transfer B B' σ σ' (U.p x) hBc.isPreconnected hσ hσ' hB hB' (h_arg_12510.trans h_loc_12867.symm) house_zero_2
    · exact fun h => ⟨B, σ, hBc, hσ, hB, h_loc_12867, h⟩
  have locally : ∀ x ∈ U.Ω, ∀ᶠ x' in 𝓝[U.Ω] x, (circuit_assignment_condition x' ↔ circuit_assignment_condition x) := by
    intro x hx
    obtain ⟨B, σ, hBc, hσ, hB, h_loc_12867⟩ := exists_chart_for_parameter_fiber x hx
    filter_upwards [mab_100 B σ x hx hσ hB h_loc_12867] with x' hx'
    rw [h_loc_11443 x' B σ hBc hσ hx'.1 hx'.2, h_loc_11443 x B σ hBc hσ hB h_loc_12867]
  have alive : ∀ x ∈ U.Ω, ¬circuit_assignment_condition x := by
    have hcont : ContinuousOn (fun x => decide (circuit_assignment_condition x)) U.Ω := by
      intro x hx
      rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
      filter_upwards [locally x hx] with x' hx'
      simp only [hx']
    have h_loc_9638 : ¬circuit_assignment_condition (π z₀) := by
      rintro ⟨B, σ, -, hσ, hB, h_loc_12867, house_zero_2⟩
      obtain ⟨g, hg⟩ := (hπ.trans (σ (U.p (π z₀))) z₀ (hσ.2.2 _ hB).1 h_loc_12867.symm).exists
      have h0 := house_zero_2 g _ hB
      rw [hg] at h0
      exact hz₀ h0
    intro x hx hd
    have h := hU.2.isPreconnected.constant hcont hx h_arg_3691
    simp [hd, h_loc_9638] at h
  obtain ⟨h_loc_13854, h_loc_7967⟩ : ∃ h_loc_13854 : Space_1 n, MvPolynomial.eval h_loc_13854 U.Δ ≠ 0 := by
    by_contra h
    push Not at h
    exact hU.1.1 (MvPolynomial.funext fun ξ => by simp [h ξ])
  obtain ⟨B, h_loc_490, hBc, h_arg_205, h_loc_2153⟩ : ∃ B : Set (Space_1 n), IsOpen B ∧ Convex ℝ B ∧ h_loc_13854 ∈ B ∧
      ∀ ξ ∈ B, MvPolynomial.eval ξ U.Δ ≠ 0 := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
      (isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const) h_loc_13854 h_loc_7967
    exact ⟨Metric.ball h_loc_13854 r, Metric.isOpen_ball, convex_ball _ _, Metric.mem_ball_self hr, fun ξ hξ => hball hξ⟩
  obtain ⟨τ, hτ, hbij⟩ := constraint_indicator_product B h_loc_490 hBc h_loc_2153
  have h_loc_19714 : ∀ i, ∃ g : G, ∃ ζ ∈ B, s (g • τ i ζ) ≠ 0 := by
    intro i
    have hmem := (hτ i).2.2 h_loc_13854 h_arg_205
    have hp : U.p (π (τ i h_loc_13854)) = h_loc_13854 := hmem.2
    by_contra h
    push Not at h
    exact alive _ hmem.1 ⟨B, τ i, hBc, hτ i, by rw [hp]; exact h_arg_205, by rw [hp], h⟩
  choose g hg using h_loc_19714
  have hcont : ∀ i, ContinuousOn (fun ξ => s (g i • τ i ξ)) B := fun i =>
    (hs B _ ((joint_observable_filtration B (τ i) (hτ i)).2.1 (g i))).continuousOn
  have step : ∀ i (V : Set (Space_1 n)), IsOpen V → V ⊆ B → V.Nonempty → ∃ ξ ∈ V, s (g i • τ i ξ) ≠ 0 := by
    intro i V hV h_loc_5647 ⟨ξ, hξ⟩
    by_contra h
    push Not at h
    obtain ⟨ζ, hζ, eva_108⟩ := hg i
    exact eva_108 (ident B (τ i) (g i) hBc.isPreconnected (hτ i) ξ (h_loc_5647 hξ)
      (Filter.eventually_of_mem (hV.mem_nhds hξ) h) ζ hζ)
  have dense : ∀ (S : Finset (Fin U.finrank_adjoin_le_card_of_galois_labels)) (V : Set (Space_1 n)), IsOpen V → V ⊆ B → V.Nonempty →
      ∃ ξ ∈ V, ∀ i ∈ S, s (g i • τ i ξ) ≠ 0 := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · exact fun V _ _ ⟨ξ, hξ⟩ => ⟨ξ, hξ, by simp⟩
    · intro a S _ ih V hV h_loc_5647 h_ne_zero_681
      have hV' : IsOpen (V ∩ (fun ξ => s (g a • τ a ξ)) ⁻¹' {0}ᶜ) :=
        ((hcont a).mono h_loc_5647).isOpen_inter_preimage hV isOpen_compl_singleton
      obtain ⟨ξ₁, h_arg_5552, h_loc_16821⟩ := step a V hV h_loc_5647 h_ne_zero_681
      obtain ⟨ξ, ⟨h_arg_7208, h_le_3961⟩, h_loc_3362⟩ := ih _ hV' (inter_subset_left.trans h_loc_5647) ⟨ξ₁, h_arg_5552, h_loc_16821⟩
      refine ⟨ξ, h_arg_7208, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h_le_3961
      · exact h_loc_3362 i hi
  refine ⟨{ξ ∈ B | ∀ i, s (g i • τ i ξ) ≠ 0}, ?_, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro ξ ⟨h_arg_8282, hξ⟩
    have hB := h_loc_490.mem_nhds h_arg_8282
    have exi_115 : ∀ i, ∀ᶠ ζ in 𝓝 ξ, s (g i • τ i ζ) ≠ 0 := fun i =>
      ((hcont i).continuousAt hB).eventually_ne (hξ i)
    filter_upwards [hB, Filter.eventually_all.2 exi_115] with ζ h1 h2 using ⟨h1, h2⟩
  · obtain ⟨ξ, hξ, h⟩ := dense Finset.univ B h_loc_490 subset_rfl ⟨h_loc_13854, h_arg_205⟩
    exact ⟨ξ, hξ, fun i => h i (Finset.mem_univ i)⟩
  · rintro ξ ⟨h_arg_8282, hξ⟩
    refine ⟨h_loc_2153 ξ h_arg_8282, fun x hx => ?_⟩
    obtain ⟨i, -, rfl⟩ := (hbij ξ h_arg_8282).surjOn hx
    exact ⟨g i • τ i ξ, hπ.inv _ _, hξ i⟩

end w_arith.PolynomialLinearAlgebra_1.Order
