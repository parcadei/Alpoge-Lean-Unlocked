import P.ModelLiftingPrinciples_M40020

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.Order
open Hyperbolic_1 (Space_1)

variable {X Z G : Type}

private lemma singleton_coordinate_inverse (ξ : Space_1 1) : field_range_le_of_ratios_generate (ξ 0) = ξ := by
  funext i
  fin_cases i
  rfl

private lemma continuous_ratio_map : Continuous field_range_le_of_ratios_generate := continuous_pi fun _ => continuous_id

private lemma differentiable_ratio_curve : Differentiable ℂ field_range_le_of_ratios_generate := differentiable_pi.2 fun _ => differentiable_id

private lemma exists_polynomial_discriminant_eval {C : BoundaryClosedFlags X 1} (hΔ : C.Δ ≠ 0) :
    ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ t, Q.eval t = MvPolynomial.eval (field_range_le_of_ratios_generate t) C.Δ := by
  have exi_115 : ∀ t, ((MvPolynomial.aeval fun _ => Polynomial.X : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] Polynomial ℂ)
      C.Δ).eval t = MvPolynomial.eval (field_range_le_of_ratios_generate t) C.Δ := by
    intro t
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [Polynomial.aeval_X]
    rfl
  refine ⟨_, fun hQ => hΔ (MvPolynomial.funext fun ξ => ?_), exi_115⟩
  rw [← singleton_coordinate_inverse ξ, ← exi_115, hQ, Polynomial.eval_zero, map_zero]

private lemma finite_of_discriminant_eval {C : BoundaryClosedFlags X 1} {Q : Polynomial ℂ} (hQ : Q ≠ 0)
    (exi_115 : ∀ t, Q.eval t = MvPolynomial.eval (field_range_le_of_ratios_generate t) C.Δ) : (integral_family_over_fraction_field C).Finite := by
  convert Polynomial.finite_setOfPred_isRoot hQ using 1
  ext t
  simp [integral_family_over_fraction_field, exi_115]

variable [TopologicalSpace X] [TopologicalSpace Z]

private lemma independent_derivation_estimates_preimage {R : BoundaryClosedFlags X 1} {O : Set (Space_1 1)} {σ : Space_1 1 → X} (h : R.evaluation_chart_condition O σ) :
    IndependentDerivationEstimates R (field_range_le_of_ratios_generate ⁻¹' O) (σ ∘ field_range_le_of_ratios_generate) :=
  ⟨h.1.preimage continuous_ratio_map, h.2.1.comp continuous_ratio_map.continuousOn (mapsTo_preimage _ _), fun _ ht => h.2.2 _ ht⟩

private lemma evaluation_chart_of_projection {R : BoundaryClosedFlags X 1} {O : Set ℂ} {τ : ℂ → X} (h : IndependentDerivationEstimates R O τ) :
    R.evaluation_chart_condition ((fun ξ : Space_1 1 => ξ 0) ⁻¹' O) (fun ξ => τ (ξ 0)) :=
  ⟨h.1.preimage (continuous_apply 0), h.2.1.comp (continuous_apply 0).continuousOn (mapsTo_preimage _ _),
    fun ξ hξ => ⟨(h.2.2 _ hξ).1, (h.2.2 _ hξ).2.trans (singleton_coordinate_inverse ξ)⟩⟩

variable [Group G] [MulAction G Z]

private lemma sum_norm_sq_orbit_le {π : Z → X} {Ω : Set X} (h : IsInvariantCoveringOn G π Ω) {s : Z → ℂ} {b : ℝ} {z : Z}
    (hz : π z ∈ Ω) (hb : ∀ A : Finset Z, (∀ w ∈ A, π w = π z) → ∑ w ∈ A, ‖s w‖ ^ 2 ≤ b) (A : Finset G) :
    ∑ g ∈ A, ‖s (g⁻¹ • z)‖ ^ 2 ≤ b := by
  classical
  have hinj : Set.InjOn (fun g : G => g⁻¹ • z) A := by
    intro g _ k _ hgk
    exact inv_injective ((h.trans z _ hz (h.inv _ _)).unique rfl hgk.symm)
  rw [← Finset.sum_image (f := fun w => ‖s w‖ ^ 2) hinj]
  refine hb _ fun w hw => ?_
  obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hw
  exact h.inv _ _

private lemma fiber_sum_eq_orbit_tsum {π : Z → X} {Ω : Set X} (h : IsInvariantCoveringOn G π Ω) (s : Z → ℂ) {z : Z}
    (hz : π z ∈ Ω) : lie_word_functional_of_graph_condition π s (π z) = ∑' g : G, ‖s (g⁻¹ • z)‖ ^ 2 := by
  have hbij : Function.Bijective fun g : G => (⟨g⁻¹ • z, h.inv _ _⟩ : π ⁻¹' {π z}) := by
    refine ⟨fun g k hgk => inv_injective ((h.trans z _ hz (h.inv _ _)).unique rfl (Subtype.ext_iff.1 hgk).symm),
      fun w => ?_⟩
    obtain ⟨u, hu, -⟩ := h.trans z w hz w.2
    exact ⟨u⁻¹, Subtype.ext (by simpa using hu)⟩
  exact ((Equiv.ofBijective _ hbij).tsum_eq fun w : π ⁻¹' {π z} => ‖s w‖ ^ 2).symm

theorem differential_continuity_criterion_1 : approximation_condition_3 := by
  intro exists_bihomogeneous_coordinates frame X Z G _ _ _ _ C π hC hπ
  obtain ⟨hsplit, homogeneous_component_mem_move, hcover, hlocal⟩ := frame 1 X Z G C π hC hπ
  obtain ⟨Q, hQ, exi_115⟩ := exists_polynomial_discriminant_eval hC.1
  refine ⟨⟨Q, hQ, exi_115⟩, finite_of_discriminant_eval hQ exi_115, ?_, ?_, ?_⟩
  · intro O hO hconv hroots
    obtain ⟨τ, hτ, hbij⟩ := hsplit ((fun ξ : Space_1 1 => ξ 0) ⁻¹' O) (hO.preimage (continuous_apply 0))
      (hconv.linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0))
      (fun ξ hξ => by simpa [integral_family_over_fraction_field, singleton_coordinate_inverse] using hroots hξ)
    exact ⟨fun i => τ i ∘ field_range_le_of_ratios_generate, fun i => independent_derivation_estimates_preimage (hτ i), fun t ht => hbij (field_range_le_of_ratios_generate t) ht⟩
  · intro z hz
    obtain ⟨O, σ, hσ, hO, h_loc_10208⟩ := hcover z hz
    refine ⟨field_range_le_of_ratios_generate ⁻¹' O, σ ∘ field_range_le_of_ratios_generate, independent_derivation_estimates_preimage hσ, ?_, ?_⟩
    · show field_range_le_of_ratios_generate (C.p (π z) 0) ∈ O
      rw [singleton_coordinate_inverse]
      exact hO
    · show σ (field_range_le_of_ratios_generate (C.p (π z) 0)) = z
      rw [singleton_coordinate_inverse]
      exact h_loc_10208
  · intro O τ hτ
    have hσ := evaluation_chart_of_projection hτ
    obtain ⟨hbase, hg, hloc⟩ := homogeneous_component_mem_move _ _ hσ
    have hmem : ∀ w ∈ O, π (τ w) ∈ C.Ω := fun w hw => (hτ.2.2 w hw).1
    refine ⟨fun g => independent_derivation_estimates_preimage (hg g),
      fun t ht => ⟨hloc (field_range_le_of_ratios_generate t) ht, (exists_bihomogeneous_coordinates.analytic_family_specialization_1 1 X C hC).2.2.2.1 _ _ hbase (field_range_le_of_ratios_generate t) ht⟩, ?_, ?_⟩
    · intro O' τ' t hτ' ht ht' heq
      obtain ⟨g, hgt⟩ := hlocal _ _ _ _ (field_range_le_of_ratios_generate t) hσ (evaluation_chart_of_projection hτ') ht ht' heq
      exact ⟨g, (continuous_ratio_map.tendsto t).eventually hgt⟩
    · intro s L hs hL
      obtain ⟨h_loc_23680, K, hK⟩ := hs
      have hcont : ContinuousOn (fun w => π (τ w)) O :=
        hbase.2.1.comp continuous_ratio_map.continuousOn fun w hw => hw
      refine ⟨⟨hτ.1, fun g => ?_, fun t ht => ?_⟩, fun t ht => fiber_sum_eq_orbit_tsum hπ s (hmem t ht)⟩
      · exact (h_loc_23680 _ _ (hg g⁻¹)).comp differentiable_ratio_curve.differentiableOn fun w hw => hw
      · have hLc : ContinuousAt (fun w => L (π (τ w))) t :=
          (hL.comp hcont fun w hw => hmem w hw).continuousAt (hτ.1.mem_nhds ht)
        refine ⟨|K| * Real.exp (L (π (τ t)) + 1), ?_⟩
        filter_upwards [hτ.1.mem_nhds ht, Filter.Tendsto.eventually hLc (gt_mem_nhds (lt_add_one (L (π (τ t)))))]
          with w hw hlt A
        exact (sum_norm_sq_orbit_le hπ (hmem w hw) (fun A hA => hK _ (hmem w hw) A hA) A).trans
          ((mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hlt.le) (abs_nonneg K)))

end w_arith.PolynomialLinearAlgebra_1.Order
