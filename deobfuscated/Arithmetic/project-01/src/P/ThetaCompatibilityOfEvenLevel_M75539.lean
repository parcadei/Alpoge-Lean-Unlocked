import P.BoundedLatticePairsOfMem_M20449
set_option autoImplicit false

noncomputable section
open Filter Topology Metric Complex
open Matrix hiding vec
open scoped ContDiff
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace polynomial_differential_condition_15
variable {n : ℕ} {Y Z Y₀ Z₀ : CompactChartedSpace n}

theorem mem_pullback_source_iff {Φ : Z₀.M ≃ₜ Z.M} {c : AnalyticLocalSection n Z.M} {x : Z₀.M} : x ∈ (adjoin_generator_comparison Φ c).source ↔ Φ x ∈ c.source := by
  simp [adjoin_generator_comparison]
theorem pullback_section_apply (Φ : Z₀.M ≃ₜ Z.M) (c : AnalyticLocalSection n Z.M) (x : Z₀.M) : adjoin_generator_comparison Φ c x = c (Φ x) := rfl
theorem up {π : Y.M → Z.M} {π₀ : Y₀.M → Z₀.M} {Φ : Z₀.M ≃ₜ Z.M} {Ψ : Y₀.M ≃ₜ Y.M} (h : ∀ y, π (Ψ y) = Φ (π₀ y))
    {c' : AnalyticLocalSection n Y.M} {c : AnalyticLocalSection n Z.M} (u : bounded_lattice_pairs_of_mem π c' c) : bounded_lattice_pairs_of_mem π₀ (adjoin_generator_comparison Ψ c') (adjoin_generator_comparison Φ c) := fun y hy => by
  have := u _ (mem_pullback_source_iff.1 hy)
  rw [h] at this
  exact ⟨mem_pullback_source_iff.2 this.1, this.2⟩
theorem local_section_transform_pullback (C : padic_subfield_polynomial_continuity) {a : ℕ} {Γ : Z.M → ℂ} {π : Y.M → Z.M} {Ω : Y.M → ℂ} (commuting_span_involution_bound : Isc_100 a Z Γ Y π Ω)
    {c' : AnalyticLocalSection n Y.M} {c : AnalyticLocalSection n Z.M} (u : bounded_lattice_pairs_of_mem π c' c) {z : E n} (hz : z ∈ c'.target) : local_section_transform_3 Y.g c' z = local_section_transform_3 Z.g c z := by
  obtain ⟨-, e, t, -⟩ := ((C n a Z Γ Y π Ω commuting_span_involution_bound).2.2.2.1 c' c u).2.1 z hz
  unfold local_section_transform_3
  rw [commuting_span_involution_bound.g, e, t]
theorem wedge_derivative_formula (C : padic_subfield_polynomial_continuity) {a : ℕ} {Γ : Z.M → ℂ} {π : Y.M → Z.M} {Ω : Y.M → ℂ} (commuting_span_involution_bound : Isc_100 a Z Γ Y π Ω)
    {c' : AnalyticLocalSection n Y.M} {c : AnalyticLocalSection n Z.M} (u : bounded_lattice_pairs_of_mem π c' c) {y : Y.M} (hy : y ∈ c'.source) {θ : E n → Fin n → ℂ}
    (p : local_matrix_coordinate_condition (local_section_transform_3 Z.g c) θ (c (π y))) : local_matrix_coordinate_condition (local_section_transform_3 Y.g c') θ (c' y) := by
  rw [← (u y hy).2] at p
  unfold local_matrix_coordinate_condition at p ⊢
  filter_upwards [p, c'.open_target.mem_nhds (c'.map_source hy)] with z dependent_pair_germ_bound hz
  rw [local_section_transform_pullback C commuting_span_involution_bound u hz]
  exact dependent_pair_germ_bound

theorem the_104 (C : padic_subfield_polynomial_continuity) : residue_basis_lifts_under_chart_pullback := by
  intro n a Z Γ Y π Ω commuting_span_involution_bound Z₀ Γ₀ Y₀ π₀ Ω₀ Φ Ψ h_arg_2300 h
  obtain ⟨-, -, ex, L, -⟩ := C n a Z Γ Y π Ω commuting_span_involution_bound
  obtain ⟨-, -, h_loc_1753, L₀, -⟩ := C n a Z₀ Γ₀ Y₀ π₀ Ω₀ h_arg_2300
  refine ⟨fun b z => (L₀ _ _ (up h (commuting_span_involution_bound.exists_chart_for_parameter_fiber z))).1 (b (π z)), fun ⟨η, hη⟩ => ⟨η ∘ π₀, fun y => ?_⟩, fun μ μ₀ l y => ?_⟩
  · obtain ⟨c₀, c, measure_parameter, θ, ψ, h₀, h₁, m₀, m₁, p₀, p₁, ev⟩ := hη (π₀ y)
    rw [← h] at m₁ p₁
    obtain ⟨h_loc_21981, n₀, u₀⟩ := h_loc_1753 c₀ y m₀
    obtain ⟨c', n₁, u₁⟩ := ex c (Ψ y) m₁
    refine ⟨h_loc_21981, c', measure_parameter, θ, ψ, (L₀ _ _ u₀).1 h₀, (L _ _ u₁).1 h₁, n₀, n₁, wedge_derivative_formula C h_arg_2300 u₀ n₀ p₀, wedge_derivative_formula C commuting_span_involution_bound u₁ n₁ p₁, ?_⟩
    rw [← (u₀ y n₀).2] at ev
    have nb := h_loc_21981.open_target.mem_nhds (h_loc_21981.map_source n₀)
    have t : Tendsto (fun z => Ψ (h_loc_21981.symm z)) (𝓝 (h_loc_21981 y)) (𝓝 (Ψ y)) :=
      (Ψ.continuous.tendsto y).comp (h_loc_21981.tendsto_symm n₀)
    have e : (adjoin_generator_comparison Ψ c' ∘ h_loc_21981.symm) =ᶠ[𝓝 (h_loc_21981 y)] (adjoin_generator_comparison Φ c ∘ c₀.symm) := by
      filter_upwards [nb, t.eventually (c'.open_source.mem_nhds n₁)] with z hz hz'
      change c' (Ψ (h_loc_21981.symm z)) = c (Φ (c₀.symm z))
      rw [(u₁ _ hz').2, h, ((L₀ _ _ u₀).2.1 z hz).2.1]
    filter_upwards [ev, nb, e.eventuallyEq_nhds] with z ⟨s, q⟩ hz specialize_integer_variables
    obtain ⟨-, e1, e2, -⟩ := (L₀ _ _ u₀).2.1 z hz
    have spe_100 : local_section_differential_1 (η ∘ π₀) h_loc_21981 z = local_section_differential_1 η c₀ z := by
      unfold local_section_differential_1
      rw [Function.comp_apply, e1, e2]
    have finite_prime_condition_of_max_valuation_diff : c' (Ψ (h_loc_21981.symm z)) = c (Φ (c₀.symm z)) := specialize_integer_variables.self_of_nhds
    have integral_polynomial_hypothesis_of_aux_conditions : trdeg_of_independent_coordinate_polynomials h_loc_21981 (adjoin_generator_comparison Ψ c') z = trdeg_of_independent_coordinate_polynomials c₀ (adjoin_generator_comparison Φ c) z := specialize_integer_variables.fderiv_eq
    rw [spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions]
    exact ⟨s, q⟩
  · obtain ⟨c, W, l₁, l₀⟩ := l (π₀ y)
    rw [← h] at l₁
    obtain ⟨c', n₁, u₁⟩ := ex c (Ψ y) l₁.2.1
    exact ⟨c', W, (L _ _ u₁).2.2 μ W _ n₁ l₁, (L₀ _ _ (up h u₁)).2.2 μ₀ W y (mem_pullback_source_iff.2 n₁) l₀⟩
end polynomial_differential_condition_15

theorem continuity_of_differential_hypotheses_1 : DifferentialHypotheses → padic_subfield_polynomial_continuity → residue_basis_lifts_under_chart_pullback := fun _ C => polynomial_differential_condition_15.the_104 C

end ProjectiveVarieties_1.centralizes_rational_vector
