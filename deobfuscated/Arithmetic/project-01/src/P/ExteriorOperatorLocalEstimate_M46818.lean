import P.ExistsColumnChoiceForDetProduct_M91874
import P.OperatorRelationsOfAnticommutation_M51672

set_option autoImplicit false

open Filter Topology Complex MeasureTheory UniformSpace
open scoped ComplexOrder

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem exponential_coordinate_list.exterior_operator_local_estimate {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (G : ExteriorOperatorData n V)
    (abv_100 : translated_coordinate_quadratic_form_bound) {X : CompactChartedSpace n} (x : X.M) (c : ℝ) (v : V) (l : List (X.M → E n →L[ℝ] E n))
    (h : ∀ ν ∈ l, ∀ w, transformation_factor (X.g x) (dist_le_of_approximates_linear (ν x) w) ≤ c ^ 2 * transformation_factor (X.g x) w) :
    (G.q (G.exterior_operator_local_estimate l x v) (G.σ (X.g x) (G.exterior_operator_local_estimate l x v))).re ≤ ((n * c) ^ 2) ^ l.length * (G.q v (G.σ (X.g x) v)).re := by
  induction l with
  | nil =>
    have e : G.exterior_operator_local_estimate [] x v = v := rfl
    rw [e, List.length_nil, pow_zero, one_mul]
  | cons ν l ih =>
    have e : G.exterior_operator_local_estimate (ν :: l) x v = G.translated_coordinate_estimate (ν x) (G.exterior_operator_local_estimate l x v) := rfl
    rw [e, List.length_cons, pow_succ' (((n : ℝ) * c) ^ 2), mul_assoc (((n : ℝ) * c) ^ 2)]
    exact (abv_100 n V G _ _ c (X.pos x) (h ν (List.mem_cons.2 (Or.inl rfl))) _).trans
      (mul_le_mul_of_nonneg_left (ih fun ν' m => h ν' (List.mem_cons_of_mem _ m)) (sq_nonneg _))

theorem list_bound_of_measure : ExtendedDifferentialHypotheses → exterior_operator_transformation_law → continuous_measure_hypothesis_1 → continuous_measure_property → product_measure_condition := by
  intro H l1 exists_square_decomposition_of_quartic exi_119 n V _ _ _ G
  obtain ⟨C, hC⟩ := (l1 n V G).1
  refine ⟨max C 0, fun Z X K ψ F ho hle r b fr l c hl => ?_⟩
  obtain ⟨s, hs, -, co_mul_vec_eq_map_of_real_mul_vec⟩ := exi_119 n V G Z K X ψ F ho r b fr l fun q hq => (hl q hq).1
  obtain ⟨-, coefficient_linear_map_3, hcont, -⟩ := exists_square_decomposition_of_quartic n V G Z X ψ F ho
  have exists_integral_regular_representation := ((H.finite_witnesses_for_derivation_defect_drop n V G Z).2 K).1
  have h1 := ((H.number_field_dedekind_domain_condition_1 K.S K.P exists_integral_regular_representation r b fr).2.2.2.2.2.2.2.1 (s : Completion K.S)).1
  rw [Completion.norm_coe, ((H.MeasureContinuity_1 n V G Z K).1 s).2, co_mul_vec_eq_map_of_real_mul_vec] at h1
  rw [← integral_const_mul]
  haveI := K.compact_chart_density_gluing.1
  refine h1.trans (integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _)
    ((hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _) (.of_forall fun z => ?_))
  have hp := X.pos (ψ z)
  obtain ⟨d1, d2, -⟩ := (H.period_function_space n).2.1 _ hp
  obtain ⟨u, hu⟩ : ∃ u, u = G.exterior_operator_local_estimate (l.map Prod.snd) (ψ z) (F z • G.top) := ⟨_, rfl⟩
  have e : K.ι s z = G.Γ (map_prod_det ψ z) u := by
    rw [hs, hu, map_smul, map_smul]
    rfl
  have t : (G.q (F z • G.top) (G.σ (X.g (ψ z)) (F z • G.top))).re = ‖F z‖ ^ 2 := by
    have definable_chart_fiber_condition : G.q G.top G.top = 1 := G.q_top_top
    rw [map_smul (G.σ _), bounded_integral_relation_of_rational.action_top_of_pos_def G H.A1 H.level_subgroup hp, map_smul (G.q (F z • G.top)), map_smulₛₗ G.q,
      ContinuousLinearMap.smul_apply, definable_chart_fiber_condition, smul_eq_mul, smul_eq_mul, mul_one, Complex.mul_conj, ofReal_re,
      Complex.normSq_eq_norm_sq]
  have k := exponential_coordinate_list.exterior_operator_local_estimate G H.valuation_normalization_condition (ψ z) c (F z • G.top) (l.map Prod.snd) fun ν m w => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 m
    exact (hl q hq).2 _ w
  rw [← hu, t, List.length_map] at k
  have p : 0 ≤ (G.q u (G.σ (X.g (ψ z)) u)).re := by
    by_cases h0 : u = 0
    · simp [h0]
    · exact ((H.bounded_integral_relation_of_rational n V G _ hp).2.2.1 u h0).le
  have a := hC _ _ _ u (Z.pos z) hp (coefficient_linear_map_3 z) (hle z)
  rw [d2, Complex.div_ofReal_re (G.q u _)] at a
  have m : C * ((G.q u (G.σ (X.g (ψ z)) u)).re / (X.g (ψ z)).det.re) ≤
      max C 0 * (((n : ℝ) * c) ^ 2) ^ l.length * (‖F z‖ ^ 2 / (X.g (ψ z)).det.re) := by
    rw [mul_assoc (max C 0), ← mul_div_assoc ((((n : ℝ) * c) ^ 2) ^ l.length)]
    exact mul_le_mul (le_max_left _ _) (div_le_div_of_nonneg_right k d1.le) (div_nonneg p d1.le) (le_max_right _ _)
  have z0 : 0 ≤ max C 0 * (((n : ℝ) * c) ^ 2) ^ l.length * (‖F z‖ ^ 2 / (X.g (ψ z)).det.re) :=
    mul_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg (sq_nonneg _) _)) (div_nonneg (sq_nonneg _) d1.le)
  have f : isi_100 G Z (K.ι s) z ^ 2 ≤
      max C 0 * (((n : ℝ) * c) ^ 2) ^ l.length * (‖F z‖ ^ 2 / (X.g (ψ z)).det.re) := by
    rw [isi_100, e, Real.sq_sqrt']
    exact max_le (a.trans m) z0
  exact f

end ProjectiveVarieties_1.centralizes_rational_vector
