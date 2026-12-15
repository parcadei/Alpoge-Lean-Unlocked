import P.ExplicitInequalities_M86570

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open AbelianSetting_1 NumberField Height

private theorem nonneg_of_invariant_approximation {K : Ground_1} [NumberField K] {A : AbelianVariety_1 K} {m} {X : A.AffineRatioCover m} {P q}
    (h : X.affine_ratio_height_bound P q) : 0 ≤ q :=
  have key (Q) : 0 ≤ X.height_1 Q := Real.sInf_nonneg fun _ ⟨_, _, e⟩ =>
    e ▸ div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  ge_of_tendsto' h fun _ => div_nonneg (add_nonneg (key _) (key _)) (by positivity)

private theorem matrix_height_bound_mono_2 {g C C' : ℕ} {x : ℝ} {Ω : Siegel_1 g} (h : theta_coordinate_height_bound Ω C (C * x)) (hC : C ≤ C') (hx : 0 ≤ x) :
    theta_coordinate_height_bound Ω C' (C' * x) := by
  obtain ⟨L, _, i, y, κ, a, b, c⟩ := h
  exact ⟨L, ‹_›, i, y, κ, a, b.trans hC, c.trans (by gcongr)⟩

theorem monotone_of_adelic_basis : height_and_growth_bounds_mono := fun c c' le => by
  refine ⟨fun h K _ A m X P q hq => ?_, fun h K _ A m X P q hq g₀ o => ?_, fun h K _ A m X P q hq g₀ o σ Λ hΛ => ?_,
    fun h K _ A m X P q hq g₀ o σ Λ hΛ => ?_⟩
  all_goals
    have q₀ := nonneg_of_invariant_approximation hq
    have hC := le A.relative_dimension_eq_one (Module.finrank ℚ K)
  · exact (h K A m X P q hq).imp (.imp fun _ k => ⟨k.1, k.2.1.trans hC, k.2.2⟩) fun k => k.trans (by gcongr)
  · exact (h K A m X P q hq g₀ o).imp fun _ k => ⟨k.1, k.2.trans (by gcongr)⟩
  · obtain ⟨g, hg, Ω, k, k₀, hk, a, b⟩ := h K A m X P q hq g₀ o σ Λ hΛ
    exact ⟨g, hg, Ω, k, k₀, hk.trans hC, a, matrix_height_bound_mono_2 b hC q₀⟩
  · have x₀ : 0 ≤ q + Real.log |(discr K : ℝ)| := add_nonneg q₀ (by
      rw [Real.log_abs]
      exact Real.log_intCast_nonneg _)
    obtain ⟨a, b⟩ := h K A m X P q hq g₀ o σ Λ hΛ
    exact ⟨a.imp fun _ k => ⟨k.1, matrix_height_bound_mono_2 k.2 hC x₀⟩, fun Ω k => matrix_height_bound_mono_2 (b Ω k) hC x₀⟩

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
