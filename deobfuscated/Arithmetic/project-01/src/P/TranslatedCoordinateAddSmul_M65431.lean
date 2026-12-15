import P.IsIntegralOfPrimeLocalTests_M62199
import P.HomogeneousGradientEstimate_M27264

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem analytic_subfield_condition.translated_coordinate_add_smul {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ExteriorOperatorData n V) (L : smooth_map_condition) (a : ℂ)
    (X Y : E n →L[ℝ] E n) : G.translated_coordinate_estimate (a • X + Y) = a • G.translated_coordinate_estimate X + G.translated_coordinate_estimate Y := by
  unfold ExteriorOperatorData.translated_coordinate_estimate
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : derivation_eq_on_transcendence_basis j ∘L dist_le_of_approximates_linear (a • X + Y) = a • (derivation_eq_on_transcendence_basis j ∘L dist_le_of_approximates_linear X) + derivation_eq_on_transcendence_basis j ∘L dist_le_of_approximates_linear Y := by
    rw [((L n).2.2 a X Y).1]
    exact analytic_subfield_condition.proj_comp_smul_add j a _ _
  rw [this, map_add, map_smul, add_mul, smul_mul_assoc]

theorem analytic_subfield_condition.continuous_linear_family_smul_add (h : DifferentialHypotheses) {n : ℕ} (Z : CompactChartedSpace n) {μ μ' : Z.M → E n →L[ℝ] E n} (h1 : continuous_linear_family_condition_1 μ) (h2 : continuous_linear_family_condition_1 μ') (a : ℂ) :
    continuous_linear_family_condition_1 (a • μ + μ') := fun x => by
  obtain ⟨c, W, hW⟩ := h1 x
  obtain ⟨c', W', hW'⟩ := h2 x
  obtain ⟨U, l⟩ : ∃ U, ResidueBasisLifts μ' c U x := ⟨_, (h.ContinuousDifferential_1 n Z c' c x hW'.1 hW.1 hW'.2.1 hW.2.1).1 μ' W' hW'⟩
  refine ⟨c, a • W + U, hW.1, hW.2.1, ?_⟩
  filter_upwards [hW.2.2, l.2.2, c.open_target.mem_nhds (c.map_source hW.2.1)] with y p q t
  have e1 : local_linear_field (a • μ + μ') c y = a • local_linear_field μ c y + local_linear_field μ' c y :=
    analytic_subfield_condition.paired_representation_product_bound ((h.period_function_space n).1 _ (((h.D1 n Z).1 c hW.1).2 y t).2).2.1 a (μ (c.symm y)) (μ' (c.symm y)) (toP c y)
  refine ⟨(analytic_subfield_condition.exists_simultaneous_valuation_witness p.1 q.1 a).1, ?_⟩
  rw [e1, (analytic_subfield_condition.exists_simultaneous_valuation_witness p.1 q.1 a).2, ((h.period_function_space n).2.2 a (local_linear_field μ c y) _).1, ((h.period_function_space n).2.2 a (fderiv ℝ W y) _).1, p.2, q.2]

theorem finite_measure_of_extended_hypotheses : ExtendedDifferentialHypotheses → differential_continuity_hypothesis := fun h n V _ _ _ G Z K r b hb μ μ' h1 h2 => by
  have act : ∀ ν : Z.M → E n →L[ℝ] E n, continuous_linear_family_condition_1 ν → ∀ s x, K.ι (K.translated_coordinate_estimate ν s) x = G.translated_coordinate_estimate (ν x) (K.ι s x) :=
    fun ν k => (h.K1 n V G Z K ν k).1
  have lin : ∀ ν ν' : Z.M → E n →L[ℝ] E n, continuous_linear_family_condition_1 ν → continuous_linear_family_condition_1 ν' → ∀ a : ℂ, K.translated_coordinate_estimate (a • ν + ν') = a • K.translated_coordinate_estimate ν + K.translated_coordinate_estimate ν' :=
    fun ν ν' shifted_commutator_sandwich_eq_zero mul_106 a => (h.ContinuousDifferentiation n V G Z K).2.1 _ _ fun s x => by
      have e : G.translated_coordinate_estimate (a • ν x + ν' x) (K.ι s x) = a • G.translated_coordinate_estimate (ν x) (K.ι s x) + G.translated_coordinate_estimate (ν' x) (K.ι s x) :=
        congrArg (fun T : V →L[ℂ] V => T (K.ι s x)) (analytic_subfield_condition.translated_coordinate_add_smul G h.period_function_space a (ν x) (ν' x))
      show K.ι (a • K.translated_coordinate_estimate ν s + K.translated_coordinate_estimate ν' s) x = G.translated_coordinate_estimate (a • ν x + ν' x) (K.ι s x)
      rw [e, map_add, map_smul, Pi.add_apply, Pi.smul_apply, act ν shifted_commutator_sandwich_eq_zero, act ν' mul_106]
  obtain ⟨-, -, -, -, -, -, -, -, assemble_block_matrix, h_loc_24637, -⟩ := h.number_field_dedekind_domain_condition_1 K.S K.P ((h.finite_witnesses_for_derivation_defect_drop n V G Z).2 K).1 r b hb
  refine ⟨fun a => ⟨analytic_subfield_condition.continuous_linear_family_smul_add h.toDifferentialHypotheses Z h1 h2 a, lin μ μ' h1 h2 a⟩, fun valuation_det_le_of_span => ?_, fun c c0 hc => ?_⟩
  · rw [analytic_subfield_condition.abs_val_form_le] at valuation_det_le_of_span
    have := (h_loc_24637 K.P.disjoint_average_norm_dist_bounds (by simp)).2.1 _ ((h.K1 n V G Z K _ (analytic_subfield_condition.continuous_linear_family_smul_add h.toDifferentialHypotheses Z h2 h1 (-1))).2.2.2.2.2 valuation_det_le_of_span)
    rw [lin μ' μ h2 h1, map_add, map_smul, neg_one_smul, neg_add_eq_zero] at this
    exact this.symm
  · have n0 : (0 : ℝ) ≤ n * c := mul_nonneg (Nat.cast_nonneg n) c0
    have local_test_mul_left : ‖K.translated_coordinate_estimate μ‖ ≤ n * c := ContinuousLinearMap.opNorm_le_bound _ n0 fun s =>
      (h.MeasureContinuity_1 n V G Z K).2.1 s _ _ n0 fun x => by
        obtain ⟨d0, de, -⟩ := (h.period_function_space n).2.1 _ (Z.pos x)
        unfold isi_100
        rw [act μ h1]
        exact analytic_subfield_condition.coordinate_derivative_of_simple_root d0 de n0 (h.valuation_normalization_condition n V G (Z.g x) (μ x) c (Z.pos x) (hc x) (K.ι s x))
    have e := ((h.M0 r).2 (completion_tuple b (K.translated_coordinate_estimate μ)) 1).2.2.2.1
    rw [Matrix.mul_one] at e
    rw [e]
    refine (Finset.sum_le_sum (g := fun _ => ((n : ℝ) * c) ^ 2) fun j _ => (assemble_block_matrix _ _).trans ?_).trans (by simp)
    have e1 : exists_bounded_radical_certificate (fun i => (1 : Matrix (Fin r) (Fin r) ℂ) i j) = 1 := analytic_subfield_condition.homogeneous_gradient_estimate j
    rw [e1, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) local_test_mul_left 2

end ProjectiveVarieties_1.centralizes_rational_vector
