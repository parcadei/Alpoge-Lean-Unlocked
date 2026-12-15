module
public import P.UniformBasisBound_M84485
public import P.UniformBasisBound_M24525
public import P.WeightedSizeLe_M80595
public import P.LeJumpOfLeIterate_M54223
public import P.WeightFiltrationComparison_M85636
public import P.SizeBoundLeFivefoldJump_M67467
public import P.CompatiblePlanePresentation_M57647

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {G : ℕ → ℕ} {hT : FramePoleHypotheses} {s : WeightedBasisData} {d b : ℕ} {Ω : Type}

private theorem le_sixfold_jump (hG : Num_100 G) {x k : ℕ} (hk : k ≤ 5) (hx : x ≤ jump_1^[k] G ((jump_1^[5] G)^[1] b)) :
    x ≤ jump_1^[6] G b :=
  hG.le_jump_succ_of_le_iterate (by norm_num) (hG.le_iterate_jump_succ hk hx)

private theorem size_complex_coeff_le {R : Type} [CommRing R] (ν : WeightedRingFiltration R) (hG : Num_100 G) {k : ℕ} (hk : k ≤ 5) {q : R[X]}
    (hq : ν.map_pow_and_aeval_of_map_mul_right.size q ≤ jump_1^[k] G ((jump_1^[5] G)^[1] b)) : ∀ z ∈ complex_coeff_set q, ν.size z ≤ jump_1^[6] G b := by
  rintro _ ⟨i, rfl⟩
  exact hG.le_jump_succ_of_le_iterate (by norm_num) (ν.exp_bound_of_scale_separation (hG.prime_power_window_iterate_jump_1 5) (hG.le_iterate_jump_succ hk hq) i)

private theorem specialization_size_le_jump {R : Type} [CommRing R] (ν : WeightedRingFiltration R) (hG : Num_100 G) {k : ℕ} (hk : k ≤ 5)
    {q : R[X][Y]} (hq : ν.energy_gap_le_perturbed_norm_sq.size q ≤ jump_1^[k] G ((jump_1^[5] G)^[1] b)) :
    ∀ z ∈ specialization_set q, ν.size z ≤ jump_1^[6] G b := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact hG.le_jump_succ_of_le_iterate (by norm_num)
    (ν.exp_bound_of_scale_separation (hG.prime_power_window_iterate_jump_1 5) (ν.map_pow_and_aeval_of_map_mul_right.exp_bound_of_scale_separation (hG.prime_power_window_iterate_jump_1 5) (hG.le_iterate_jump_succ hk hq) j) i)

theorem LocalHeightFamily.UniformBasisBound.weight_filtration_comparison (hG : Num_100 G) (hs : s.UniformBasisBound b) (hd : d ≤ b)
    {V : LocalHeightFamily hT s d Ω} (hV : V.UniformBasisBound b) {t : BranchCoordinateData s V.dedekind_fiber}
    (ht : ∀ o, (V.C o).GaloisRestrictionWitness (V.f o) (t.map_abelian_variety_points (V.value_1 o)))
    (hU : ∀ o, (field_weight_filtration (V.X o).F (V.J o)).size (V.value_1 o t.U) ≤ b) (A B : s.σ.Γ)
    (hAB : ∀ o, ∃ l ∉ (V.X o).S, (V.C o).pair l = (A, B)) :
    ∃ P : PrimitiveElementDerivationData V.dedekind_fiber, ∀ o, (P.map_abelian_variety_points (V.value_1 o)).IsNormalizedClassScaling (t.map_abelian_variety_points (V.value_1 o)) A B s.weighted_basis_size ∧
      (∀ l ∉ (V.X o).S, (V.C o).pair l = (A, B) → FinitePlace.mk l (V.value_1 o t.U) ≤ 1 →
        ∀ z ∈ (P.map_abelian_variety_points (V.value_1 o)).relation_generator_set (t.map_abelian_variety_points (V.value_1 o)) A s.weighted_basis_size, FinitePlace.mk l z ≤ 1) ∧
      (P.map_abelian_variety_points (V.value_1 o)).UniformBasisBound (weighted_degree_filtration_3 _) (jump_1^[6] G b) ∧
      ∀ z ∈ (P.map_abelian_variety_points (V.value_1 o)).relation_generator_set (t.map_abelian_variety_points (V.value_1 o)) A s.weighted_basis_size,
        (field_weight_filtration (V.X o).F (V.J o)).size z ≤ jump_1^[6] G b := by
  have key : ∀ o, coeff_eq_one_and_nat_degree_le (s.σ.eight_times_genus_sub_one * s.σ.eight_times_genus_sub_one) ((V.C o).frame_polynomial A B) ∧
      IsCoprime ((V.C o).frame_polynomial A B) ((V.C o).scaled_ball_mean_le_integral A) := by
    intro o
    obtain ⟨l, hl, hp⟩ := hAB o
    have h := (V.C o).coprime_reduction_pair (V.admissible o) hl
    rw [hp] at h
    obtain ⟨m, n, -, hmn, hm, hn⟩ := h.coprime
    refine ⟨h.monic, ?_⟩
    rw [← Polynomial.isCoprime_map (algebraMap (V.X o).F (V.X o).exists_seq_lift_with_algebraic_extension), ← hm, ← hn]
    obtain ⟨u, v, huv⟩ := hmn
    exact ⟨u.map _, v.map _, by rw [← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, huv,
      Polynomial.map_one]⟩
  obtain ⟨P, hP⟩ := V.exists_primitive_fraction_bounds A B (fun o => (key o).1) (fun o => (key o).2)
  obtain ⟨w, hw, h_loc_18223⟩ := compatible_sections_subring.exists_bounded_section_polynomial P.n fun o => (hP o).nonzero.local_factor_congruence
  let P' : PrimitiveElementDerivationData V.dedekind_fiber := { P with solution_size_le := w, index_le := P.n.natDegree }
  have hcan : ∀ o, (V.C o).PrimitiveFractionBounds A B (P'.map_abelian_variety_points (V.value_1 o)) := fun o =>
    ⟨(hP o).num, (hP o).den, (hP o).n_eq, hw.map _, (hP o).polar, (hP o).eqn, (hP o).lcInv, (hP o).wronskian,
      (hP o).degree_lt, (hP o).exists_integer_of_power_basis_exists_root⟩
  have hb : b ≤ (jump_1^[5] G)^[1] b := (hG.prime_power_window_iterate_jump_1 5).le_iterate_of_growth 1 b
  have hs' : s.UniformBasisBound ((jump_1^[5] G)^[1] b) := hs.mono hb
  have h_loc_18716 : ∀ o, (V.C o).ArithmeticChartSizeBound (V.J o) ((jump_1^[5] G)^[1] b) := fun o => by
    rw [Function.iterate_one]
    exact WeightedTranslationFamily.UniformBasisBound.chart_size_of_uniform_basis_bound hG hs hd hV.uniform_basis_bound o
  have hn : ∀ o, (field_weight_filtration (V.X o).F (V.J o)).map_pow_and_aeval_of_map_mul_right.size (P'.map_abelian_variety_points (V.value_1 o)).n ≤ jump_1^[6] G b := fun o =>
    le_sixfold_jump hG (k := 1) (by norm_num) (LocalPolynomialData.ArithmeticChartSizeBound.size_index_le_jump hG hs' (h_loc_18716 o) (hcan o))
  have hnd : P.n.natDegree ≤ jump_1^[6] G b := compatible_sections_subring.section_evaluation_family.minpoly_nat_degree_le_of_size fun o =>
    ((field_weight_filtration (V.X o).F (V.J o)).nat_degree_le_size _).trans (hn o)
  refine ⟨P', fun o => ⟨LocalPolynomialData.PrimitiveFractionBounds.polynomial_condition_of_genus_bound (hcan o) (ht o) (key o).1, fun l hl hp hU' z hz => ?_,
    ?_, fun z hz => ?_⟩⟩
  · have hf : ∀ i, V.f o i ∈ (V.X o).dis_101 l hl i.1.1 := fun i => by
      rw [← (V.C o).scaled_chart_eq_coordinate (V.admissible o) hl hT]
      exact LocalFrameFamily.discrete_iff_forall_chart.1 ((V.reduced o i.1).mem i.2) l
    have hc : (V.C o).PrimitiveFractionBounds ((V.C o).pair l).1 ((V.C o).pair l).2 (P'.map_abelian_variety_points (V.value_1 o)) := by
      rw [hp]
      exact hcan o
    have hle := LocalPolynomialData.PrimitiveFractionBounds.finite_place_le_one_of_mem (V.admissible o) hl hc (ht o) hf hU'
    rw [hp] at hle
    exact hle z hz
  · set ν := field_weight_filtration (V.X o).F (V.J o)
    refine ⟨(weighted_degree_size_le ν _).trans
        (le_sixfold_jump hG (by norm_num) (LocalPolynomialData.ArithmeticChartSizeBound.numerator_size_le hG (h_loc_18716 o) (hcan o))),
      (weighted_degree_size_le ν _).trans
        (le_sixfold_jump hG (by norm_num) (LocalPolynomialData.ArithmeticChartSizeBound.denominator_size_le hG (h_loc_18716 o) (hcan o))),
      (weighted_degree_size_le ν _).trans
        (le_sixfold_jump hG (by norm_num) (LocalPolynomialData.ArithmeticChartSizeBound.size_bound_le_double_jump hG hs' (h_loc_18716 o) (hcan o))),
      (weighted_degree_size_le ν _).trans
        (le_sixfold_jump hG (by norm_num) (LocalPolynomialData.ArithmeticChartSizeBound.size_bound_le_fivefold_jump hG hs' (h_loc_18716 o) (hcan o))),
      (polynomial_size_comparison ν _).trans (hn o), ?_, hnd,
      (polynomial_size_comparison ν _).trans
        (le_sixfold_jump hG (by norm_num) (LocalPolynomialData.ArithmeticChartSizeBound.solution_size_le_fivefold_jump hG hs' (h_loc_18716 o) (hcan o) (key o).1.monic_of_monic_specializations)),
      (weighted_degree_size_le ν _).trans
        (le_sixfold_jump hG (by norm_num) (LocalPolynomialData.ArithmeticChartSizeBound.character_size_le_triple_jump hG hs' (h_loc_18716 o) (hcan o))),
      weighted_size_le _⟩
    rw [weighted_size_eq_nat_degree]
    exact natDegree_map_le.trans (h_loc_18223.trans hnd)
  · set ν := field_weight_filtration (V.X o).F (V.J o)
    simp only [PrimitiveElementDerivationData.relation_generator_set, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion] at hz
    rcases hz with rfl | ((((((((hz | hz) | hz) | hz) | hz) | hz) | hz) | hz) | ⟨i, hz⟩)
    · exact hG.le_iterate_jump 6 (hU o)
    · rw [(ht o).exists_local_hypersurface_presentation A] at hz
      exact specialization_size_le_jump ν hG (k := 0) (by norm_num) (hG.le_iterate_jump 0 ((h_loc_18716 o).exists_local_hypersurface_presentation A)) z hz
    · exact specialization_size_le_jump ν hG (by norm_num) (LocalPolynomialData.ArithmeticChartSizeBound.numerator_size_le hG (h_loc_18716 o) (hcan o)) z hz
    · exact specialization_size_le_jump ν hG (by norm_num) (LocalPolynomialData.ArithmeticChartSizeBound.denominator_size_le hG (h_loc_18716 o) (hcan o)) z hz
    · exact specialization_size_le_jump ν hG (by norm_num)
        (LocalPolynomialData.ArithmeticChartSizeBound.size_bound_le_double_jump hG hs' (h_loc_18716 o) (hcan o)) z hz
    · exact specialization_size_le_jump ν hG (by norm_num)
        (LocalPolynomialData.ArithmeticChartSizeBound.size_bound_le_fivefold_jump hG hs' (h_loc_18716 o) (hcan o)) z hz
    · exact size_complex_coeff_le ν hG (k := 1) (by norm_num) (LocalPolynomialData.ArithmeticChartSizeBound.size_index_le_jump hG hs' (h_loc_18716 o) (hcan o)) z hz
    · exact size_complex_coeff_le ν hG (by norm_num)
        (LocalPolynomialData.ArithmeticChartSizeBound.solution_size_le_fivefold_jump hG hs' (h_loc_18716 o) (hcan o) (key o).1.monic_of_monic_specializations) z hz
    · exact size_complex_coeff_le ν hG (by norm_num)
        (LocalPolynomialData.ArithmeticChartSizeBound.auxiliary_pow_size_le hG hs' (h_loc_18716 o) (hcan o)) z hz
    · exact specialization_size_le_jump ν hG (by norm_num) (LocalPolynomialData.ArithmeticChartSizeBound.branch_polynomial_remainder_size hG hs' (h_loc_18716 o) (ht o)
        (fun a => (hV.basis o a).mono hb) A i) z hz

end w_arith.scalar_extension_condition_1
