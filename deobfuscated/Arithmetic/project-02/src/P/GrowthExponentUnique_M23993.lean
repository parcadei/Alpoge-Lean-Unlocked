import P.Curves_M28213

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition

private theorem growth_exponent_unique_1 {X : Type} {σ : ℂ → X} {φ : X → ℝ} {a b : ℝ}
    (ha : complex_pullback_growth_condition σ φ a) (hb : complex_pullback_growth_condition σ φ b) : a = b := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨c', hc'⟩ := hb
  by_contra hab
  have hpos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
  have exh_100 : Tendsto (fun s : ℂ => Real.log (‖s‖ ^ 2)) (𝓝[≠] 0) atBot := by
    have complex_function_pairing : (fun s : ℂ => Real.log (‖s‖ ^ 2)) = fun s => 2 * Real.log ‖s‖ := by
      funext s
      rw [Real.log_pow]
      norm_num
    rw [complex_function_pairing]
    exact (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot two_pos
  obtain ⟨s, hs, hs', exists_bounded_automorphy_factor_1⟩ :=
    (hc.and (hc'.and (exh_100.eventually (eventually_le_atBot (-((c + c' + 1) / |a - b|)))))).exists
  have hcpos : 0 ≤ c := (abs_nonneg _).trans hs
  have h_le_1454 : 0 ≤ c' := (abs_nonneg _).trans hs'
  set L := Real.log (‖s‖ ^ 2)
  have hdiff : |(a - b) * L| ≤ c + c' := by
    have hsplit : (a - b) * L = (φ (σ s) - b * L) - (φ (σ s) - a * L) := by ring
    rw [hsplit]
    exact (abs_sub _ _).trans (by linarith)
  rw [abs_mul] at hdiff
  have hL : (c + c' + 1) / |a - b| ≤ |L| := by
    have := neg_abs_le L
    linarith
  rw [div_le_iff₀ hpos] at hL
  nlinarith

private theorem not_matrix_orbit_of_empty {X : Type} [TopologicalSpace X] {m : ℕ} {U : BoundaryClosedFlags X m}
    (hU : U.Ω = ∅) (σ : ℂ → X) : ¬U.matrix_orbit_condition σ := by
  intro hσ
  obtain ⟨s, -, hs⟩ := hσ.1.exists
  rw [hU] at hs
  exact hs

private theorem is_covering_map_on_id {X : Type} [TopologicalSpace X] : IsCoveringMapOn (id : X → X) univ := by
  intro x _
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
      (Homeomorph.setCongr (preimage_id)).trans (Homeomorph.prodPUnit _).symm, fun _ => rfl⟩

@[instance_reducible]
private def unit_action_2 (Z : Type) : MulAction Unit Z where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private def topological_tower_constants (X : Type) [TopologicalSpace X] : Tow_100 X where
  G := Unit
  Z := X
  act := unit_action_2 X
  π := id
  principal := by
    let := unit_action_2 X
    exact
      { covering := is_covering_map_on_id
        cont := fun _ => continuous_id
        inv := fun _ _ => rfl
        surj := fun x _ => ⟨x, rfl⟩
        trans := fun z z' _ h => ⟨(), h.symm, fun _ _ => rfl⟩ }
  N _ := ⊤
  residual := ⟨fun _ => ⟨inferInstance, inferInstance⟩, fun g hg => (hg rfl).elim⟩
  anti _ _ _ := le_rfl
  free g _ _ _ := rfl
  T := Unit
  exists_universal_polynomial_system := unit_action_2 Unit
  t₀ := ()
  c _ _ := 0
  norm_data := ⟨fun _ _ => by simp, fun _ _ _ => by simp [Order.triangle_defect], fun _ _ _ _ => by simp; positivity⟩
  map_int_smul _ _ _ := rfl

theorem logarithmic_continuity_condition : arithmetic_bound := by
  intro exists_bounded_integral_vectors polynomial_finset_eq finite_index_eq_4 analytic_eq m k d n X _ U y ψ θ hk entry_bound_and_exists_pullback h_mem_2487 hy hlo_168 h_loc_9801
  rcases U.Ω.eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · exact ⟨topological_tower_constants X, fun σ _ hσ _ => (not_matrix_orbit_of_empty hempty σ hσ).elim,
      fun σ _ hσ _ => (not_matrix_orbit_of_empty hempty σ hσ).elim⟩
  let Q : ExtendedRootCoordinates k d n := (polynomial_finset_eq k d n hk entry_bound_and_exists_pullback).some
  let exists_integral_tuple_of_valuation_bound : X → InvariantPairApproximation k (d + 2) n := fun x => ⟨y x, hlo_168 x⟩
  have h_cont_47 : Continuous exists_integral_tuple_of_valuation_bound := hy.subtype_mk _
  obtain ⟨A, Ω, h_mem_323, h_mem_1440⟩ := finite_index_eq_4 k d n Q (exists_integral_tuple_of_valuation_bound x₀) ⟨0, hk⟩
  have hmaps : U.Ω ⊆ exists_integral_tuple_of_valuation_bound ⁻¹' Ω := h_mem_2487.subset_isClopen (h_mem_1440.1.preimage h_cont_47) ⟨x₀, hx₀, h_mem_323⟩
  have hmono := analytic_eq k d n Q A Ω ⟨0, hk⟩ h_mem_1440
  obtain ⟨A', hA'⟩ := exists_bounded_integral_vectors.filter_continuity (InvariantPairApproximation k (d + 2) n) X A exists_integral_tuple_of_valuation_bound h_cont_47
  have h_exists_154 : ∀ σ, U.matrix_orbit_condition σ → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt (exists_integral_tuple_of_valuation_bound ∘ σ) s ∧ (exists_integral_tuple_of_valuation_bound ∘ σ) s ∈ Ω :=
    fun σ hσ => hσ.1.mono fun s hs => ⟨h_cont_47.continuousAt.comp hs.1, hmaps hs.2⟩
  refine ⟨A', fun σ a hσ ha => ?_, fun σ a hσ ha => ?_⟩
  · obtain ⟨N, e, u, orbit_height, hψ, -⟩ := (h_loc_9801 σ hσ).1
    rw [growth_exponent_unique_1 ha hψ]
    exact (hA' σ).1 _ (hmono (exists_integral_tuple_of_valuation_bound ∘ σ) N e u (h_exists_154 σ hσ) orbit_height).1
  · refine (hA' σ).2 (a = 0) ?_
    by_cases ha0 : a = 0
    · subst ha0
      obtain ⟨N, u, orbit_height, hnormal⟩ := (h_loc_9801 σ hσ).2 ha
      have hiff : ((0 : ℤ) = 0 ∧ (u 0).RelatedMatrixImages) = ((0 : ℝ) = 0) := propext ⟨fun _ => rfl, fun _ => ⟨rfl, hnormal⟩⟩
      have hbase := (hmono (exists_integral_tuple_of_valuation_bound ∘ σ) N 0 u (h_exists_154 σ hσ) orbit_height).2
      rwa [hiff] at hbase
    · obtain ⟨N, e, u, orbit_height, -, hθ⟩ := (h_loc_9801 σ hσ).1
      have hiff : (e = 0 ∧ (u 0).RelatedMatrixImages) = (a = 0) :=
        propext ⟨fun h => growth_exponent_unique_1 ha (hθ h.1 h.2), fun h => (ha0 h).elim⟩
      have hbase := (hmono (exists_integral_tuple_of_valuation_bound ∘ σ) N e u (h_exists_154 σ hσ) orbit_height).2
      rwa [hiff] at hbase

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition
