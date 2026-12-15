import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.ImaginaryPartIntegralCongruence_M25977
import P.ExistsFiniteValuationCover_M44852
import P.OrbitDomainOpenPreconnectedNonempty_M09419

set_option linter.unusedSectionVars false
open Module Matrix ComplexArithmetic.K is_dependent_over_set int_106
noncomputable section
namespace finite_place_sum.K.DifferentialGeneratingSystem

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem adjoint_orbit_coordinate_bound (g r : ℕ) : ContinuousOn (integral_field_realization_norm_of_coords r) {Ω : Matrix (Fin g) (Fin g) ℂ | Adj_101 Ω} := by
  let p : Matrix (Fin g) (Fin g) ℂ → ZeroFreePolydisc g := fun Ω => (0, fun s => Ω (Quot.out s).1 (Quot.out s).2)
  have c : Continuous p := continuous_const.prodMk (continuous_pi fun s => by fun_prop)
  have e : ∀ Ω, Adj_101 Ω → cont_diff_at_smul_fderiv_apply (p Ω) = Ω := fun Ω h => by
    ext i j
    have : s((Quot.out s(i, j)).1, (Quot.out s(i, j)).2) = s(i, j) := Quot.out_eq _
    simp only [cont_diff_at_smul_fderiv_apply, p, of_apply]
    rcases Sym2.eq_iff.1 this with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]
    · rw [a, b]
      exact h.1.apply _ _
  refine ((analytic_on_nhd_orbit_domain (g := g) (r := r)).continuousOn.comp c.continuousOn fun Ω h => ?_).congr fun Ω h => ?_
  · show Adj_101 (cont_diff_at_smul_fderiv_apply (p Ω))
    rwa [e Ω h]
  · simp only [Function.comp_apply, common_zero_iff_of_span_eq, e Ω h, p, Complex.exp_zero, one_smul]

theorem mem_of_coordinate_complexity (d : 8 ∣ r) (z : r ≠ 0) {w : FiniteRelationWitnesses (Fin g) r → ℂ}
    (h : w ∈ closure {y | ∃ (Ω : _) (c : ℂ), ReductionCompatible Ω ∧ y = c • integral_field_realization_norm_of_coords r Ω}) (k : CoordinateComplexityBounds (w · ≠ 0)) : w ∈ relation_locus g r := by
  have d₂ : 2 ∣ r := Dvd.dvd.trans (by norm_num) d
  obtain ⟨δ, δ₀, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ b, w b ≠ 0 → 2 * δ ≤ ‖w b‖ := by
    have : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ b, w b ≠ 0 → 2 * δ ≤ ‖w b‖ := by
      refine Filter.eventually_all.2 fun b => ?_
      by_cases q : w b = 0
      · simp [q]
      · have : ∀ᶠ δ : ℝ in nhds 0, δ ≤ ‖w b‖ / 2 := eventually_le_nhds (half_pos (norm_pos_iff.2 q))
        filter_upwards [nhdsWithin_le_nhds this] with δ a _
        linarith
    exact (eventually_mem_nhdsWithin.and this).exists
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 ^ g * (‖w‖ + δ) := ⟨_, rfl⟩
  have A₀ : 0 < A := by rw [hA]; positivity
  obtain ⟨C, tot_100, period_series_value, hC⟩ := exists_finite_valuation_cover_2 g d z (div_pos δ₀ A₀)
  have K : IsCompact ((fun q : ℂ × Matrix (Fin g) (Fin g) ℂ => q.1 • integral_field_realization_norm_of_coords r q.2) '' Metric.closedBall 0 A ×ˢ C) :=
    ((isCompact_closedBall 0 A).prod tot_100).image_of_continuousOn (continuous_fst.continuousOn.smul
      ((adjoint_orbit_coordinate_bound g r).comp continuous_snd.continuousOn fun q a => period_series_value _ a.2))
  have m := closure_minimal (s := Metric.ball w δ ∩ {y | ∃ (Ω : _) (c : ℂ), ReductionCompatible Ω ∧ y = c • integral_field_realization_norm_of_coords r Ω}) ?_ K.isClosed
    (Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self δ₀, h⟩)
  · obtain ⟨⟨c, Ω⟩, a, rfl⟩ := m
    refine ⟨Ω, c, period_series_value _ a.2, ?_, rfl⟩
    rintro rfl
    obtain ⟨b, -, n⟩ := k (fun _ => ⟨0, Nat.pos_of_ne_zero z⟩, fun _ => ⟨0, Nat.pos_of_ne_zero z⟩)
    simp at n
  rintro _ ⟨n, Ω, c, a, rfl⟩
  rw [mem_ball_iff_norm] at n
  have u : ‖c‖ * ‖integral_field_realization_norm_of_coords r Ω‖ ≤ ‖w‖ + δ := by
    rw [← norm_smul]
    linarith [norm_sub_norm_le (c • integral_field_realization_norm_of_coords r Ω) w]
  have v : ‖c‖ ≤ A := by
    have := mul_le_mul_of_nonneg_left (low d₂ z a.1.1) (norm_nonneg c)
    have := mul_le_mul_of_nonneg_left u (by positivity : (0 : ℝ) ≤ 2 ^ g)
    nlinarith
  refine ⟨(c, Ω), ⟨mem_closedBall_zero_iff.2 v, hC Ω a fun b => ?_⟩, rfl⟩
  obtain ⟨b', x, y⟩ := k b
  refine ⟨b', x, ?_⟩
  have a₁ := hδ b' y
  have a₂ := norm_le_pi_norm (c • integral_field_realization_norm_of_coords r Ω - w) b'
  have a₃ := norm_sub_norm_le (w b') ((c • integral_field_realization_norm_of_coords r Ω) b')
  rw [norm_sub_rev] at a₃
  rw [Pi.sub_apply] at a₂
  have a₄ : ‖(c • integral_field_realization_norm_of_coords r Ω) b'‖ ≤ A * ‖integral_field_realization_norm_of_coords r Ω b'‖ := by
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_right v (norm_nonneg _)
  exact (div_le_iff₀' A₀).2 (by linarith)

theorem ofl_100 (d : 8 ∣ r) (z : r ≠ 0) {v} (h : v ∈ closure (relation_locus g r)) (k : CoordinateComplexityBounds (v · ≠ 0)) : v ∈ relation_locus g r := by
  have d₂ : 2 ∣ r := Dvd.dvd.trans (by norm_num) d
  have s : relation_locus g r ⊆ ⋃ M ∈ {M : End ℂ (FiniteRelationWitnesses (Fin g) r → ℂ) | MonomialPhaseOperator M},
      M '' {y | ∃ (Ω : _) (c : ℂ), ReductionCompatible Ω ∧ y = c • integral_field_realization_norm_of_coords r Ω} := by
    rintro _ ⟨Ω, c, a, -, rfl⟩
    obtain ⟨Ω', c', M, b, m, -, e⟩ := reduce d₂ z a
    exact Set.mem_biUnion m ⟨_, ⟨Ω', c * c', b, rfl⟩, by rw [e, map_smul, mul_smul]⟩
  have t := closure_mono s h
  rw [(card_monomial_phase_operators_le z).1.closure_biUnion] at t
  obtain ⟨M, m, t⟩ := Set.mem_iUnion₂.1 t
  obtain ⟨M', -, e⟩ := MonomialPhaseOperator.exi_104 z m
  have e' : M (M' v) = v := by
    rw [← End.mul_apply, mul_eq_one_comm.1 e, End.one_apply]
  have q := image_closure_subset_closure_image M'.continuous_of_finiteDimensional ⟨v, t, rfl⟩
  rw [Set.image_image] at q
  simp only [← End.mul_apply, e, End.one_apply, Set.image_id'] at q
  exact e' ▸ MonomialPhaseOperator.map m _ (mem_of_coordinate_complexity d z q (MonomialPhaseOperator.exists_integral_regular_representation m (by rwa [e'])))

end finite_place_sum.K.DifferentialGeneratingSystem

end
