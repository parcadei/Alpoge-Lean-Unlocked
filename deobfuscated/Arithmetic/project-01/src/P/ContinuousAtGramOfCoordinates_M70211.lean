import P.BoundedLatticePairsOfMem_M20449
import P.Cont_Filter_M87753

set_option autoImplicit false
open Filter Topology
namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace is_adjoint_weight_basis
variable {n a : ℕ} {Z Y : CompactChartedSpace n} {Γ : Z.M → ℂ} {π : Y.M → Z.M} {Ω : Y.M → ℂ} {c : AnalyticLocalSection n Z.M}

theorem interpolation_bound_of_height (pl : polynomial_continuity_condition_5) (h : chart_polynomial_condition_1 a Z Γ) (hc : differentiable_chart_transitions c) {x : Z.M} (m : x ∈ c.source) : (exists_section_derivative_matrix (toP c (c x))).det ≠ 0 :=
  (pow_ne_zero_iff h.1.ne').1 (left_ne_zero_of_mul ((pl n a Z Γ h).1 c x hc m).2.1)

theorem continuous_at_gram_of_coordinates (pl : polynomial_continuity_condition_5) (cl : padic_subfield_polynomial_continuity) (h : Isc_100 a Z Γ Y π Ω) (hc : differentiable_chart_transitions c) {y : Y.M} (m : π y ∈ c.source) :
    ContinuousAt (fun w => (exists_section_derivative_matrix (toP c (c (π w)))).det * Ω w) y := by
  obtain ⟨-, -, k₁, k₂, -⟩ := cl n a Z Γ Y π Ω h
  obtain ⟨c', m', u⟩ := k₁ c y m
  obtain ⟨h', k, -⟩ := k₂ c' c u
  have e : ∀ d : AnalyticLocalSection n Y.M, local_section_value_2 1 Ω d = local_section_value_1 Ω d := fun d => funext fun z => by rw [local_section_value_2, local_section_value_1, pow_one]
  have p : chart_polynomial_condition_1 1 Y Ω := ⟨one_pos, fun w => ⟨(pow_ne_zero_iff h.analytic_germ_comparison_1.1.ne').1 ((h.pow w).trans_ne (h.analytic_germ_comparison_1.2 _).1),
    (h.top w).imp fun d l => ⟨l.1, l.2.1, (e d).symm ▸ l.2.2⟩⟩⟩
  have q : DifferentiableAt ℂ (local_section_value_2 1 Ω c') (c' y) := Filter.Eventually.self_of_nhds ((pl n 1 Y Ω p).1 c' y (h' hc) m').1
  refine (q.continuousAt.comp (c'.continuousAt m')).congr ?_
  filter_upwards [c'.open_source.mem_nhds m'] with w l
  rw [Function.comp_apply, local_section_value_2, pow_one, c'.left_inv l, (k _ (c'.map_source l)).2.2.1, (u w l).2]
end is_adjoint_weight_basis

theorem polynomial_continuity_imp : DifferentialHypotheses → polynomial_continuity_condition_5 → padic_subfield_polynomial_continuity → compact_chart_condition_1 := by
  intro _ pl cl n a Z Γ Y π Ω h Z₀ Γ₀ Y₀ π₀ Ω₀ Φ h₀ ⟨ρ, r⟩
  have k₀ := (cl n a Z₀ Γ₀ Y₀ π₀ Ω₀ h₀).1
  refine is_adjoint_weight_basis.lift Φ k₀ (cl n a Z Γ Y π Ω h).1 h₀.pow h.pow h₀.bij h.bij (fun x => (r x).1)
    (fun x => (pow_ne_zero_iff h.analytic_germ_comparison_1.1.ne').1 (left_ne_zero_of_mul ((r x).1.trans_ne (h.analytic_germ_comparison_1.2 _).1))) fun y => ?_
  obtain ⟨c₀, c, a₀, a₁, m₀, m, k⟩ := (r (π₀ y)).2
  refine ⟨fun x => (exists_section_derivative_matrix (toP c (c x))).det, is_adjoint_weight_basis.interpolation_bound_of_height pl h.analytic_germ_comparison_1 a₁ m, fun w e => is_adjoint_weight_basis.continuous_at_gram_of_coordinates pl cl h a₁ (e.symm ▸ m),
    ((k.comp k₀.continuousAt).mul (is_adjoint_weight_basis.continuous_at_gram_of_coordinates pl cl h₀ a₀ m₀)).congr ?_⟩
  filter_upwards [k₀.continuousAt.preimage_mem_nhds (c₀.open_source.mem_nhds m₀)] with w l
  have d := is_adjoint_weight_basis.interpolation_bound_of_height pl h₀.analytic_germ_comparison_1 a₀ l
  simp only [Function.comp_apply, Pi.mul_apply]
  field_simp

end ProjectiveVarieties_1.centralizes_rational_vector
