import P.ModelLiftingPrinciples_M96740

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace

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

private theorem not_matrix_orbit_of_empty {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n}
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

theorem logarithmic_continuity_condition_1 : local_bound_condition_1 := by
  intro polynomial_finset_eq_1 continuous_polynomial_eq polynomial_property filter_continuity finite_index_condition_6 analytic_property n k d X _ U y ψ θ hk entry_bound_and_exists_pullback h_mem_2487 hy hlo_168
    h_loc_9801
  rcases U.Ω.eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · exact ⟨topological_tower_constants X, fun σ _ hσ _ => (not_matrix_orbit_of_empty hempty σ hσ).elim,
      fun σ _ hσ _ => (not_matrix_orbit_of_empty hempty σ hσ).elim⟩
  choose ε hε using fun u => polynomial_property k d (polynomial_finset_eq_1 (d + 2)).some (continuous_polynomial_eq k (d + 2) hk).some u hk
  let Q : NormalLevelSubgroup k (d + 2) := ⟨(polynomial_finset_eq_1 (d + 2)).some, (continuous_polynomial_eq k (d + 2) hk).some, ε, hε, hk, entry_bound_and_exists_pullback⟩
  let exists_bounded_integral_vectors : X → Num_100 k (d + 2) := fun x => ⟨y x, hlo_168 x⟩
  have h_cont_133 : Continuous exists_bounded_integral_vectors := hy.subtype_mk _
  obtain ⟨A, Ω, h_mem_323, h_mem_1440⟩ := finite_index_condition_6 k d Q (exists_bounded_integral_vectors x₀) ⟨0, hk⟩
  have hmaps : U.Ω ⊆ exists_bounded_integral_vectors ⁻¹' Ω := h_mem_2487.subset_isClopen (h_mem_1440.1.preimage h_cont_133) ⟨x₀, hx₀, h_mem_323⟩
  have hmono := analytic_property k d Q A Ω ⟨0, hk⟩ h_mem_1440
  obtain ⟨A', hA'⟩ := filter_continuity (Num_100 k (d + 2)) X A exists_bounded_integral_vectors h_cont_133
  have h_exists_154 : ∀ σ, U.matrix_orbit_condition σ → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt (exists_bounded_integral_vectors ∘ σ) s ∧ (exists_bounded_integral_vectors ∘ σ) s ∈ Ω :=
    fun σ hσ => hσ.1.mono fun s hs => ⟨h_cont_133.continuousAt.comp hs.1, hmaps hs.2⟩
  refine ⟨A', fun σ a hσ ha => ?_, fun σ a hσ ha => ?_⟩
  · obtain ⟨N, e, u, orbit_height, hcusp, hψ, -⟩ := h_loc_9801 σ hσ
    rw [growth_exponent_unique_1 ha hψ]
    exact (hA' σ).1 _ (hmono (exists_bounded_integral_vectors ∘ σ) N e u (h_exists_154 σ hσ) orbit_height hcusp).1
  · obtain ⟨N, e, u, orbit_height, hcusp, -, hθ⟩ := h_loc_9801 σ hσ
    have hiff : (e = 0 ∧ (u 0).RelatedMatrixImages) ↔ a = 0 :=
      hθ.symm.trans ⟨fun h0 => growth_exponent_unique_1 ha h0, fun h => h ▸ ha⟩
    have positive_matrix_family_data := (hA' σ).2 _ (hmono (exists_bounded_integral_vectors ∘ σ) N e u (h_exists_154 σ hσ) orbit_height hcusp).2
    rwa [hiff] at positive_matrix_family_data

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
