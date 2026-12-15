import P.PrimeQuotientSubstitutionRelations_M50856

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

variable {X : Type} {n : ℕ}

private theorem differentiable_germ_indicator [TopologicalSpace X] {U : BoundaryClosedFlags X n} {f : X → ℂ} (hf : U.DifferentiablePointGerm f) : U.DifferentiablePointGerm (U.Ω.indicator f) := by
  intro O σ hσ
  refine (hf O σ hσ).congr fun ξ hξ => ?_
  simp [Function.comp, Set.indicator_of_mem (hσ.2.2 ξ hξ).1]

private theorem is_compact_weighted_function_set (Ω : Set X) (w : X → ℝ) :
    IsCompact {f : X → ℂ | ∀ x, (x ∈ Ω → ‖f x‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → f x = 0)} := by
  have hpi : {f : X → ℂ | ∀ x, (x ∈ Ω → ‖f x‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → f x = 0)} =
      Set.pi univ fun x => {z : ℂ | (x ∈ Ω → ‖z‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → z = 0)} := by
    ext f; simp
  rw [hpi]
  refine isCompact_univ_pi fun x => ?_
  by_cases hx : x ∈ Ω
  · have h_loc_4613 : {z : ℂ | (x ∈ Ω → ‖z‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → z = 0)} = {z : ℂ | ‖z‖ ^ 2 ≤ w x} := by
      ext z; simp [hx]
    rw [h_loc_4613]
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := √(w x))).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff, ← abs_norm]
    exact Real.abs_le_sqrt hz
  · have h_loc_4613 : {z : ℂ | (x ∈ Ω → ‖z‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → z = 0)} = {0} := by
      ext z; simp [hx]
    rw [h_loc_4613]
    exact isCompact_singleton

theorem differentiability_submodule_criterion : local_continuity_condition := by
  classical
  intro exists_bihomogeneous_coordinates n X _ U φ G A C hU hφ hG hA h_loc_5548 x₀ hx₀
  obtain ⟨h_mem_323, h_arg_3423⟩ := hx₀
  set W := Submodule.span ℂ (U.derivation_coordinate_valuation φ)
  have h_loc_2337 : (W : Set (X → ℂ)) = U.derivation_coordinate_valuation φ := (exists_bihomogeneous_coordinates.mass n X U hU).2.2.1 φ
  have : FiniteDimensional ℂ W := ((exists_bihomogeneous_coordinates.module_condition n X U hU).2 φ hφ).2.1
  have hcont : ∀ f, U.DifferentiablePointGerm f → ContinuousOn f U.Ω := (exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X U hU).2.2.2.2.2.1
  choose! f hfhol h_arg_8926 hfG using h_loc_5548
  set F : X → X → ℂ := fun x => U.Ω.indicator (f x)
  have h_le_891 : ∀ x ∈ A, F x ∈ W := fun x hx => Submodule.subset_span
    ⟨differentiable_germ_indicator (hfhol x hx), fun y hy => Set.indicator_of_notMem hy _,
      C, fun y hy => by simp only [F, Set.indicator_of_mem hy]; exact h_arg_8926 x hx y hy⟩
  have : (𝓝[A] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h_arg_3423
  set u := Ultrafilter.of (𝓝[A] x₀)
  have hu : (u : Filter X) ≤ 𝓝[A] x₀ := Ultrafilter.of_le _
  have h_le_5357 : ∀ᶠ x in (u : Filter X), x ∈ A := hu self_mem_nhdsWithin
  have h_loc_24253 : (u : Filter X) ≤ 𝓝[U.Ω] x₀ := hu.trans (nhdsWithin_mono _ hA)
  obtain ⟨g, h_loc_8429, hg⟩ := (is_compact_weighted_function_set U.Ω fun y => C * Real.exp (φ y)).ultrafilter_le_nhds
    (u.map F) (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact h_le_5357.mono fun x hx y => ⟨fun hy => by simp only [F, Set.indicator_of_mem hy]; exact h_arg_8926 x hx y hy,
        fun hy => Set.indicator_of_notMem hy _⟩)
  have hFg : Tendsto F u (𝓝 g) := by rwa [Ultrafilter.coe_map] at hg
  have h_mem_530 : g ∈ W := (Submodule.closed_of_finiteDimensional W).mem_of_tendsto hFg (h_le_5357.mono h_le_891)
  set F' : X → W := fun x => if hx : x ∈ A then ⟨F x, h_le_891 x hx⟩ else 0
  have hF' : Tendsto F' u (𝓝 ⟨g, h_mem_530⟩) := by
    refine tendsto_subtype_rng.2 (hFg.congr' (h_le_5357.mono fun x hx => ?_))
    simp [F', hx]
  set b := Module.finBasis ℂ W
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ (h : W) (y : X), (h : X → ℂ) y = ∑ i, b.equivFun h i * (b i : X → ℂ) y := by
    intro h y
    have hsum := congrArg (fun k : W => (k : X → ℂ) y) (b.sum_equivFun h)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum
    exact hsum.symm
  have hc : Continuous b.equivFun := LinearMap.continuous_of_finiteDimensional b.equivFun.toLinearMap
  have hdiag : Tendsto (fun x => ((F' x : W) : X → ℂ) x) u (𝓝 (g x₀)) := by
    have hsum : Tendsto (fun x => ∑ i, b.equivFun (F' x) i * (b i : X → ℂ) x) u
        (𝓝 (∑ i, b.equivFun ⟨g, h_mem_530⟩ i * (b i : X → ℂ) x₀)) := by
      refine tendsto_finsetSum _ fun i _ => Tendsto.mul ?_ ?_
      · exact ((continuous_apply i).comp hc).continuousAt.tendsto.comp hF'
      · have pri_105 : (b i : X → ℂ) ∈ U.derivation_coordinate_valuation φ := h_loc_2337 ▸ (b i).2
        exact ((hcont _ pri_105.1) x₀ h_mem_323).tendsto.mono_left h_loc_24253
    rw [show g x₀ = _ from parabolic_lie_automorphism_exp_of_nilpotent_ad ⟨g, h_mem_530⟩ x₀]
    exact hsum.congr fun x => (parabolic_lie_automorphism_exp_of_nilpotent_ad _ _).symm
  refine ⟨g, (show g ∈ U.derivation_coordinate_valuation φ from h_loc_2337 ▸ h_mem_530).1, fun x hx => (h_loc_8429 x).1 hx, ?_⟩
  have h_loc_2815 : Tendsto G u (𝓝 (G x₀)) := (hG x₀ h_mem_323).tendsto.mono_left h_loc_24253
  have hsq : Tendsto (fun x => ‖((F' x : W) : X → ℂ) x‖ ^ 2) u (𝓝 (‖g x₀‖ ^ 2)) := hdiag.norm.pow 2
  refine le_of_tendsto_of_tendsto h_loc_2815 hsq (h_le_5357.mono fun x hx => ?_)
  simp only [F', dite_eq_left, hx, F, Set.indicator_of_mem (hA hx)]
  exact hfG x hx

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
