import P.SubstitutionOfIntegralPolynomialTests_M98322
import P.RadicalBoundPosOfUnit_M33183
import P.EvalSmulOfHomogeneousTernary_M01581

noncomputable section

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.Log_1

open w_arith.Hyperbolic_1.DifferentialIntegration.polynomial_elimination_auxiliary_hypothesis.ContinuousLinearIndependence w_arith.Hyperbolic_1.Log_1.DifferentialIntegration.polynomial_elimination_auxiliary_hypothesis.HomogeneousEvaluation

variable {N n : ℕ}

private def cone_test_values (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ) (y : Space_1 N) (c : Fin n → Space_1 C.R) :
    ℝ × ℝ × ℝ × ℝ :=
  (∑ j, C.gram_form_eq_quadratic_of_sum δ φ y (coordinate_representation_binop C.field y (c j)), ∑ j, measurable_fiber_integral_sum y (coordinate_representation_binop C.field y (c j)),
    sum_100 (C.specialization_at_marked_point y c) / exists_bounded_radical_certificate y ^ ((n + 1) * (C.k + 1)), φ y)

private lemma cone_test_values_smul_1 (hG : PrimeFamilyEstimates) (hF : DifferentialExactnessHypotheses) {C : ConeMatrixWitness N n} {δ : ℝ}
    {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (c : Fin n → Space_1 C.R)
    {a : ℂ} (ha : a ≠ 0) :
    cone_test_values C δ φ (a • y) (fun j => a ^ ((1 : ℤ) - C.e) • c j) = cone_test_values C δ φ y c := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have complex_function_pairing := fun V => ((hb y hy).2 V).2.2 a 0 ha
  have h_loc_17407 := fun W : Space_1 N => ((hG N 0).2 y hy.1).2 W |>.2.2.2 a 0 ha
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hny := radical_bound_pos_of_unit hy.1
  simp only [cone_test_values, Prod.mk.injEq]
  refine ⟨Finset.sum_congr rfl fun j _ => ?_, Finset.sum_congr rfl fun j _ => ?_, ?_, hφ.2 a y ha⟩
  · rw [coordinate_representation_smul C.toPair ha]; simpa using complex_function_pairing (coordinate_representation_binop C.field y (c j))
  · rw [coordinate_representation_smul C.toPair ha]; simpa using h_loc_17407 (coordinate_representation_binop C.field y (c j))
  · rw [specialization_smul_1 C.toPair ha, inner_product_diagonal_scaling hG, quadratic_value_smul_eq_sq_mul, mul_pow, ← pow_mul, norm_pow, ← pow_mul]
    field_simp
    ring_nf

private lemma continuous_within_at_cone_test_values_1 (hF : DifferentialExactnessHypotheses) {C : ConeMatrixWitness N n} {δ : ℝ}
    {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) (c : Fin n → Space_1 C.R) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) :
    ContinuousWithinAt (fun z => cone_test_values C δ φ z c) C.homogeneous_system_of_integral_extension y := by
  obtain ⟨⟨H, h_loc_1738, hH⟩, -, -, -⟩ := hF N n C δ φ hφ
  have hy0 : y ≠ 0 := hy.1
  simp only [cone_test_values]
  refine ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ ?_))
  · have combine_arithmetic_bounds : ContinuousWithinAt (fun z => (H z, z)) C.homogeneous_system_of_integral_extension y := (h_loc_1738 y hy).prodMk continuousWithinAt_id
    have hout : Continuous fun m : (Fin N → Fin N → ℂ) × Space_1 N =>
        ∑ j, exists_hermitian_quadratic_potential (Matrix.of m.1) (coordinate_representation_binop C.field m.2 (c j)) :=
      continuous_finsetSum _ fun j _ =>
        continuous_hermitian_quadratic_potential.comp (continuous_fst.prodMk ((continuous_coordinate_binop_left _ _).comp continuous_snd))
    refine (hout.continuousAt.comp_continuousWithinAt combine_arithmetic_bounds).congr (fun z hz => ?_) ?_
    · exact Finset.sum_congr rfl fun j _ => (hH z hz).2 _
    · exact Finset.sum_congr rfl fun j _ => (hH y hy).2 _
  · refine ContinuousAt.continuousWithinAt ?_
    refine tendsto_finsetSum _ fun j _ => ?_
    have hj : ContinuousAt ((fun q : Space_1 N × Space_1 N => measurable_fiber_integral_sum q.1 q.2) ∘
        fun z => (z, coordinate_representation_binop C.field z (c j))) y :=
      ContinuousAt.comp (continuous_at_fiber_integral_of_ne_zero (V := coordinate_representation_binop C.field y (c j)) hy0)
        (continuous_id.prodMk (continuous_coordinate_binop_left _ _)).continuousAt
    exact hj
  · refine ContinuousAt.continuousWithinAt ?_
    exact ((continuous_inner_product_bound.comp (continuous_marked_specialization C.toPair c)).continuousAt).div
      (continuous_complex_coordinate_function.pow _).continuousAt (pow_ne_zero _ (radical_bound_pos_of_unit hy0).ne')
  · exact (hφ.1.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hy0)).continuousWithinAt

private lemma cone_test_values_neighborhood (hG : PrimeFamilyEstimates) (hF : DifferentialExactnessHypotheses) {C : ConeMatrixWitness N n} {δ : ℝ}
    {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) {y₀ : Space_1 N} {c₀ : Fin n → Space_1 C.R} (h₀ : C.Dua_100 y₀ c₀)
    {O : Set (ℝ × ℝ × ℝ × ℝ)} (hO : O ∈ 𝓝 (cone_test_values C δ φ y₀ c₀)) :
    ∀ᶠ y in 𝓝 y₀, y ∈ C.homogeneous_system_of_integral_extension → ∃ c, C.Dua_100 y c ∧ cone_test_values C δ φ y c ∈ O := by
  have hy₀ : y₀ ∈ C.homogeneous_system_of_integral_extension := h₀.1
  have hpos : 0 < sum_100 (C.specialization_at_marked_point y₀ c₀) := ((hG C.P (n + 1)).1 _).2.1.mpr h₀.2
  have h1 : ∀ᶠ z in 𝓝 y₀, 0 < sum_100 (C.specialization_at_marked_point z c₀) :=
    ((continuous_inner_product_bound.comp (continuous_marked_specialization C.toPair c₀)).tendsto y₀).eventually_const_lt hpos
  have h2 : ∀ᶠ z in 𝓝[C.homogeneous_system_of_integral_extension] y₀, cone_test_values C δ φ z c₀ ∈ O :=
    (continuous_within_at_cone_test_values_1 hF hφ c₀ hy₀).tendsto.eventually_mem hO
  rw [eventually_nhdsWithin_iff] at h2
  filter_upwards [h1, h2] with z coordinate_height_bound_one hz2 hzC
  exact ⟨c₀, ⟨hzC, ((hG C.P (n + 1)).1 _).2.1.mp coordinate_height_bound_one⟩, hz2 hzC⟩

private lemma dual_tangent_family_estimate (hG : PrimeFamilyEstimates) (hF : DifferentialExactnessHypotheses) {C : ConeMatrixWitness N n} {δ : ℝ} {φ : Space_1 N → ℝ}
    (hφ : field_point_condition φ) {y : Space_1 N} {c : Fin n → Space_1 C.R} (hc : C.Dua_100 y c) (j : Fin n)
    (b : Space_1 C.R) (g : Fin (n + 1) → ℂ) (hb : coordinate_representation_binop C.value y b = ∑ i, g i • C.specialization_at_marked_point y c i)
    (hg : g j.succ ≠ 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    C.Dua_100 y (Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b)) ∧
      sum_100 (C.specialization_at_marked_point y (Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b))) =
        t ^ 2 * (‖g j.succ‖ ^ 2 * (s ^ 2) ^ (n - 1) * sum_100 (C.specialization_at_marked_point y c)) ∧
      ∑ i, C.gram_form_eq_quadratic_of_sum δ φ y (coordinate_representation_binop C.field y (Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b) i)) =
        t ^ 2 * C.gram_form_eq_quadratic_of_sum δ φ y (coordinate_representation_binop C.field y b) +
          s ^ 2 * ∑ i ∈ Finset.univ \ {j}, C.gram_form_eq_quadratic_of_sum δ φ y (coordinate_representation_binop C.field y (c i)) := by
  set k : Fin (n + 1) := j.succ with h_arg_1200
  set c' : Fin n → Space_1 C.R := Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b) with hc'
  set d : Fin (n + 1) → ℂ := Fin.cons 1 (Function.update (fun _ => (s : ℂ)) j 1) with hd
  set M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).updateRow k
    ((t : ℂ) • g) with hM₁
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.diagonal d * M₁ with hM
  have h_le_7156 : M₁.det = (t : ℂ) * g k := by
    have h := Matrix.det_updateRow_sum (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) k ((t : ℂ) • g)
    have height_bihomogeneous_le : (∑ m, ((t : ℂ) • g) m • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) m) = (t : ℂ) • g := by
      funext b'
      simp [Matrix.one_apply, Finset.sum_apply]
    rw [height_bihomogeneous_le, Matrix.det_one] at h
    simpa [hM₁] using h
  have height_bound_prod : ∏ a, d a = (s : ℂ) ^ (n - 1) := by
    rw [hd, Fin.prod_univ_succ, Fin.cons_zero, one_mul]
    simp only [Fin.cons_succ]
    rw [Finset.prod_update_of_mem (Finset.mem_univ j), Finset.prod_const, one_mul,
      Finset.card_univ_sdiff, Finset.card_singleton, Fintype.card_fin]
  have dif_105 : M.det = (t : ℂ) * g k * (s : ℂ) ^ (n - 1) := by
    rw [hM, Matrix.det_mul, Matrix.det_diagonal, height_bound_prod, h_le_7156]; ring
  have h_loc_2247 : M.det ≠ 0 := by
    rw [dif_105]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast ht.ne') hg) (pow_ne_zero _ (by exact_mod_cast hs.ne'))
  have extended_function_family : (fun a => ∑ b', M a b' • C.specialization_at_marked_point y c b') = C.specialization_at_marked_point y c' := by
    funext a
    simp only [hM, Matrix.diagonal_mul]
    refine Fin.cases ?_ (fun i => ?_) a
    · have h0 : (0 : Fin (n + 1)) ≠ k := (Fin.succ_ne_zero j).symm
      simp only [hM₁, Matrix.updateRow_ne h0, hd, Fin.cons_zero, one_mul, Matrix.one_apply, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp [Pair.specialization_at_marked_point]
    · by_cases hi : i = j
      · subst hi
        simp only [hM₁, h_arg_1200, Matrix.updateRow_self, hd, Fin.cons_succ, Function.update_self, one_mul,
          Pi.smul_apply, smul_eq_mul, mul_smul]
        rw [← Finset.smul_sum, ← hb]
        simp [Pair.specialization_at_marked_point, hc']
        rw [← Complex.coe_smul, ← Complex.coe_smul, coordinate_representation_smul_1]
      · have eva_108 : i.succ ≠ k := fun h => hi (Fin.succ_injective _ h)
        simp only [hM₁, Matrix.updateRow_ne eva_108, hd, Fin.cons_succ, Function.update_of_ne hi, Matrix.one_apply,
          mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        simp [Pair.specialization_at_marked_point, hc', Function.update_of_ne hi]
        rw [← Complex.coe_smul, ← Complex.coe_smul, coordinate_representation_smul_1]
  obtain ⟨hli, h_loc_3952⟩ := inner_product_bound_change_basis hG hc.2 M h_loc_2247
  rw [extended_function_family] at hli h_loc_3952
  refine ⟨⟨hc.1, hli⟩, ?_, ?_⟩
  · rw [h_loc_3952, dif_105]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos ht]
    ring
  · have h_loc_12675 : (fun i => C.gram_form_eq_quadratic_of_sum δ φ y (coordinate_representation_binop C.field y (c' i))) = Function.update
        (fun i => C.gram_form_eq_quadratic_of_sum δ φ y (coordinate_representation_binop C.field y ((s : ℂ) • c i))) j
          (C.gram_form_eq_quadratic_of_sum δ φ y (coordinate_representation_binop C.field y ((t : ℂ) • b))) := by
      funext i
      exact Function.apply_update (fun _ v => C.gram_form_eq_quadratic_of_sum δ φ y (coordinate_representation_binop C.field y v)) _ j _ i
    rw [show ∑ i, C.gram_form_eq_quadratic_of_sum δ φ y (coordinate_representation_binop C.field y (c' i)) =
        ∑ i, (fun i => C.gram_form_eq_quadratic_of_sum δ φ y (coordinate_representation_binop C.field y (c' i))) i from rfl, h_loc_12675,
      Finset.sum_update_of_mem (Finset.mem_univ j), Finset.mul_sum]
    simp only [coordinate_representation_smul_1, gram_form_smul hF hφ hc.1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
      abs_of_pos ht]

private lemma effective_mordell_bound_of_exclusion (hG : PrimeFamilyEstimates) (hP : analytic_derivative_condition_3) (hF : DifferentialExactnessHypotheses) {C : ConeMatrixWitness N n}
    {δ : ℝ} {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) (hn : 0 < n) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension)
    (hyi : y ∉ C.paired_bounds_of_parity_reduction) : C.effective_mordell_bound δ φ y := by
  obtain ⟨⟨c, hc⟩, hcb, -, -⟩ := hP N n C.toPair y hy
  obtain ⟨htan, -, -, ⟨ce, hce, h_arg_4054⟩, -⟩ := C.fibre y hy
  set B : Fin (n + 1) → Space_1 N := Fin.cons y fun j => coordinate_representation_binop C.field y (c j) with hB
  set e : Fin (n + 1) → Space_1 C.R := Fin.cons ce c with he
  have heB : ∀ i, coordinate_representation_binop C.field y (e i) = B i := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [he, hB] using hce
    · simp [he, hB]
  have exi_115 : ∀ i, coordinate_representation_binop C.value y (e i) = C.specialization_at_marked_point y c i := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [he, Pair.specialization_at_marked_point] using h_arg_4054
    · simp [he, Pair.specialization_at_marked_point]
  have h_linIndep_60 : ¬ LinearIndependent ℂ B := by
    intro h
    refine hyi (((hcb c hc).2).mpr ⟨hy, fun i => ?_, h⟩)
    have h' := htan (e i)
    rw [heB] at h'
    exact h'
  obtain ⟨g, h_loc_1094, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp h_linIndep_60
  obtain ⟨j, hj⟩ : ∃ j : Fin n, g j.succ ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hsum := h_loc_1094
    rw [Fin.sum_univ_succ] at hsum
    simp only [h, zero_smul, Finset.sum_const_zero, add_zero, hB, Fin.cons_zero] at hsum
    have hg0 : g 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hy.1
    exact hi₀ (Fin.cases hg0 (fun i => h i) i₀)
  set b : Space_1 C.R := ∑ i, g i • e i with h_arg_12842
  have h_loc_20348 : coordinate_representation_binop C.field y b = 0 := by
    rw [h_arg_12842, coordinate_representation_sum]
    simp only [coordinate_representation_smul_1, heB]
    exact h_loc_1094
  have h_loc_15860 : coordinate_representation_binop C.value y b = ∑ i, g i • C.specialization_at_marked_point y c i := by
    rw [h_arg_12842, coordinate_representation_sum]
    simp only [coordinate_representation_smul_1, exi_115]
  have h0 : C.gram_form_eq_quadratic_of_sum δ φ y 0 = 0 := by simpa using gram_form_vanishes_on_radial_vectors hF hφ hy 0
  set K := ∑ i ∈ Finset.univ \ {j}, C.gram_form_eq_quadratic_of_sum δ φ y (coordinate_representation_binop C.field y (c i))
  set E := Real.exp (-φ y) * exists_bounded_radical_certificate y ^ ((n + 1) * (C.k + 1))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set s : ℝ := Real.sqrt (n / (|K| + 1))
  have hK1 : 0 < |K| + 1 := by have := abs_nonneg K; linarith
  have det_eq_weight_two_minor : s ^ 2 = n / (|K| + 1) := Real.sq_sqrt (div_pos hnR hK1).le
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hnR hK1)
  have h_loc_3952 : 0 < sum_100 (C.specialization_at_marked_point y c) := ((hG C.P (n + 1)).1 _).2.1.mpr hc.2
  set X := ‖g j.succ‖ ^ 2 * (s ^ 2) ^ (n - 1) * sum_100 (C.specialization_at_marked_point y c)
  have hX : 0 < X := by
    have : 0 < ‖g j.succ‖ := norm_pos_iff.mpr hj
    exact mul_pos (mul_pos (pow_pos this 2) (pow_pos (pow_pos hs 2) _)) h_loc_3952
  set t : ℝ := Real.sqrt ((|E| + 1) / X)
  have number_field_polynomial_4 : 0 < |E| + 1 := by have := abs_nonneg E; linarith
  have height_pair_one : t ^ 2 = (|E| + 1) / X := Real.sq_sqrt (div_pos number_field_polynomial_4 hX).le
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos number_field_polynomial_4 hX)
  obtain ⟨hbasis, h_lt_1245, complex_function_pairing⟩ := dual_tangent_family_estimate hG hF hφ hc j b g h_loc_15860 hj hs ht (δ := δ)
  refine ⟨_, hbasis, ?_, ?_⟩
  · rw [complex_function_pairing, h_loc_20348, h0, mul_zero, zero_add, det_eq_weight_two_minor]
    have h1 : n / (|K| + 1) * K ≤ n / (|K| + 1) * |K| :=
      mul_le_mul_of_nonneg_left (le_abs_self K) (div_pos hnR hK1).le
    have h2 : n / (|K| + 1) * |K| < n := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hK1]
      nlinarith [abs_nonneg K]
    linarith
  · rw [h_lt_1245, height_pair_one, div_mul_cancel₀ _ hX.ne']
    linarith [le_abs_self E]

private lemma cone_negativity_of_opposite_map (hG : PrimeFamilyEstimates) (hP : analytic_derivative_condition_3) (hF : DifferentialExactnessHypotheses) {C : ConeMatrixWitness N n}
    {δ : ℝ} {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) (hn : 0 < n) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension)
    {V : Space_1 N} (hV : C.HomogeneousOppositeMap y V) (hneg : C.gram_form_eq_quadratic_of_sum δ φ y V < 0) : C.effective_mordell_bound δ φ y := by
  by_cases hyi : y ∈ C.paired_bounds_of_parity_reduction
  swap
  · exact effective_mordell_bound_of_exclusion hG hP hF hφ hn hy hyi
  obtain ⟨⟨c, hc⟩, hcb, -, -⟩ := hP N n C.toPair y hy
  obtain ⟨-, -, -, -, hlo_136⟩ := C.fibre y hy
  obtain ⟨b, h_mem_1614⟩ := hlo_136.mpr hyi.2 V hV
  obtain ⟨a₀, a, h_loc_18735, h_loc_20348⟩ := (hcb c hc).1 b
  set g : Fin (n + 1) → ℂ := Fin.cons a₀ a with h_arg_11927
  have h_loc_15860 : coordinate_representation_binop C.value y b = ∑ i, g i • C.specialization_at_marked_point y c i := by
    rw [h_loc_18735, Fin.sum_univ_succ]
    simp [h_arg_11927, Pair.specialization_at_marked_point]
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have h_loc_11731 : V = a₀ • y := by
      rw [← h_mem_1614, h_loc_20348]
      simp [h]
    rw [h_loc_11731, gram_form_vanishes_on_radial_vectors hF hφ hy] at hneg
    exact lt_irrefl _ hneg
  have h_ne_zero_181 : g j.succ ≠ 0 := by simpa [h_arg_11927] using hj
  set f := C.gram_form_eq_quadratic_of_sum δ φ y V
  set K := ∑ i ∈ Finset.univ \ {j}, C.gram_form_eq_quadratic_of_sum δ φ y (coordinate_representation_binop C.field y (c i))
  set E := Real.exp (-φ y) * exists_bounded_radical_certificate y ^ ((n + 1) * (C.k + 1))
  have h_loc_3952 : 0 < sum_100 (C.specialization_at_marked_point y c) := ((hG C.P (n + 1)).1 _).2.1.mpr hc.2
  set P := ‖g j.succ‖ ^ 2 * ((1 : ℝ) ^ 2) ^ (n - 1) * sum_100 (C.specialization_at_marked_point y c)
  have hP0 : 0 < P := by
    have : 0 < ‖g j.succ‖ := norm_pos_iff.mpr h_ne_zero_181
    simp only [P, one_pow, mul_one]
    exact mul_pos (pow_pos this 2) h_loc_3952
  have hK0 : 0 ≤ |K| + n + 1 := by have := abs_nonneg K; positivity
  have number_field_polynomial_4 : 0 < |E| + 1 := by have := abs_nonneg E; linarith
  set A := (|K| + n + 1) / (-f)
  set Q := (|E| + 1) / P
  have hA : A * f = -(|K| + n + 1) := by
    simp only [A]; rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
  have h_ne_zero_861 : 0 ≤ A := div_nonneg hK0 (by linarith)
  have hQ : Q * P = |E| + 1 := by simp only [Q]; field_simp
  have h_lt_421 : 0 < Q := div_pos number_field_polynomial_4 hP0
  set t : ℝ := Real.sqrt (A + Q)
  have height_pair_one : t ^ 2 = A + Q := Real.sq_sqrt (by linarith)
  have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨hbasis, h_lt_1245, complex_function_pairing⟩ := dual_tangent_family_estimate hG hF hφ hc j b g h_loc_15860 h_ne_zero_181 one_pos ht (δ := δ)
  refine ⟨_, hbasis, ?_, ?_⟩
  · rw [complex_function_pairing, h_mem_1614, height_pair_one, one_pow, one_mul, add_mul]
    have : Q * f ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_lt_421.le hneg.le
    have hK := le_abs_self K
    have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · rw [h_lt_1245]
    change E < t ^ 2 * P
    rw [height_pair_one, add_mul]
    have : 0 ≤ A * P := mul_nonneg h_ne_zero_861 hP0.le
    have hE := le_abs_self E
    linarith

private lemma cone_exponential_bound {C : ConeMatrixWitness N n} {δ : ℝ} {φ : Space_1 N → ℝ} {y : Space_1 N}
    (hy : y ∈ C.homogeneous_system_of_integral_extension) : C.effective_mordell_bound δ φ y ↔ ∃ c, C.Dua_100 y c ∧
      (cone_test_values C δ φ y c).1 < n ∧ Real.exp (-(cone_test_values C δ φ y c).2.2.2) < (cone_test_values C δ φ y c).2.2.1 := by
  have hpos : 0 < exists_bounded_radical_certificate y ^ ((n + 1) * (C.k + 1)) := pow_pos (radical_bound_pos_of_unit hy.1) _
  simp only [ConeMatrixWitness.effective_mordell_bound, cone_test_values, lt_div_iff₀ hpos]

private def real_quadruple_region (m η : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | x.1 + η * |x.2.1| < m ∧ Real.exp (η - x.2.2.2) < x.2.2.1}

private lemma is_open_cone_region (m η : ℝ) : IsOpen (real_quadruple_region m η) := by
  have h1 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | x.1 + η * |x.2.1| < m} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | Real.exp (η - x.2.2.2) < x.2.2.1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

private lemma cone_region_antitone (m : ℝ) : ∀ η η', 0 < η' → η' ≤ η → real_quadruple_region m η ⊆ real_quadruple_region m η' := by
  intro η η' _ hle x hx
  refine ⟨lt_of_le_of_lt ?_ hx.1, lt_of_le_of_lt (Real.exp_le_exp.2 (by linarith)) hx.2⟩
  have := mul_le_mul_of_nonneg_right hle (abs_nonneg x.2.1)
  linarith

private lemma exists_pos_margin_exp_lt {a b p r m : ℝ} (ha : a < m) (hr : Real.exp (-p) < r) :
    ∃ η > 0, a + η * |b| < m ∧ Real.exp (η - p) < r := by
  have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), a + η * |b| < m := by
    have : Tendsto (fun η : ℝ => a + η * |b|) (𝓝 0) (𝓝 (a + 0 * |b|)) :=
      tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
    exact this.eventually_lt_const (by simpa using ha)
  have h2 : ∀ᶠ η in 𝓝 (0 : ℝ), Real.exp (η - p) < r := by
    have : Tendsto (fun η : ℝ => Real.exp (η - p)) (𝓝 0) (𝓝 (Real.exp (0 - p))) :=
      (Real.continuous_exp.comp (continuous_id.sub continuous_const)).tendsto 0
    exact this.eventually_lt_const (by simpa using hr)
  obtain ⟨η, ⟨h1, h2⟩, hη⟩ :=
    (((h1.and h2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨η, hη, h1, h2⟩

private lemma exists_cone_test_basis {C : ConeMatrixWitness N n} {δ : ℝ} {φ : Space_1 N → ℝ} {y : Space_1 N}
    (hy : y ∈ C.homogeneous_system_of_integral_extension) (h : C.effective_mordell_bound δ φ y) :
    ∃ η > 0, ∃ c, C.Dua_100 y c ∧ cone_test_values C δ φ y c ∈ real_quadruple_region n η := by
  obtain ⟨c, hc, h1, h2⟩ := (cone_exponential_bound hy).1 h
  obtain ⟨η, hη, h3, h4⟩ := exists_pos_margin_exp_lt (b := (cone_test_values C δ φ y c).2.1) h1 h2
  exact ⟨η, hη, c, hc, h3, h4⟩

private lemma exists_uniform_open_threshold (hG : PrimeFamilyEstimates) (hF : DifferentialExactnessHypotheses) {C : ConeMatrixWitness N n} {δ : ℝ}
    {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) {S : Set (Space_1 N)} (hS : IsCompact S)
    {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)} (hO : ∀ η, IsOpen (O η)) (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ S, ∃ η > 0, ∃ c, C.Dua_100 y c ∧ cone_test_values C δ φ y c ∈ O η) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.homogeneous_system_of_integral_extension → ∃ c, C.Dua_100 y c ∧ cone_test_values C δ φ y c ∈ O η := by
  refine hS.induction_on (p := fun s => ∃ η > 0, ∀ᶠ y in 𝓝ˢ s, y ∈ C.homogeneous_system_of_integral_extension →
      ∃ c, C.Dua_100 y c ∧ cone_test_values C δ φ y c ∈ O η) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, by simp [nhdsSet_empty]⟩
  · rintro s t hst ⟨η, hη, ht⟩
    exact ⟨η, hη, ht.filter_mono (nhdsSet_mono hst)⟩
  · rintro s t ⟨η, hη, hs⟩ ⟨η', complex_coordinates, ht⟩
    have stable_subspace_of_commuting_span : 0 < min η η' := lt_min hη complex_coordinates
    refine ⟨min η η', stable_subspace_of_commuting_span, ?_⟩
    rw [nhdsSet_union, eventually_sup]
    constructor
    · filter_upwards [hs] with y hy h_loc_14410
      obtain ⟨c, hc, h_mem_1318⟩ := hy h_loc_14410
      exact ⟨c, hc, hmono _ _ stable_subspace_of_commuting_span (min_le_left _ _) h_mem_1318⟩
    · filter_upwards [ht] with y hy h_loc_14410
      obtain ⟨c, hc, h_mem_1318⟩ := hy h_loc_14410
      exact ⟨c, hc, hmono _ _ stable_subspace_of_commuting_span (min_le_right _ _) h_mem_1318⟩
  · intro x hx
    obtain ⟨η, hη, c₀, hc₀, h_loc_11990⟩ := h x hx
    have exi_115 := cone_test_values_neighborhood hG hF hφ hc₀ ((hO η).mem_nhds h_loc_11990)
    refine ⟨interior {y | y ∈ C.homogeneous_system_of_integral_extension → ∃ c, C.Dua_100 y c ∧ cone_test_values C δ φ y c ∈ O η},
      mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 exi_115), η, hη, ?_⟩
    exact Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 subset_rfl) interior_subset

private lemma uniform_open_cover_bound (hG : PrimeFamilyEstimates) (hC : analytic_section_differentiability_condition) (hF : DifferentialExactnessHypotheses) {C : ConeMatrixWitness N n}
    {δ : ℝ} {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)} (hO : ∀ η, IsOpen (O η))
    (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ C.homogeneous_system_of_integral_extension, exists_bounded_radical_certificate y = 1 → ∃ η > 0, ∃ c, C.Dua_100 y c ∧ cone_test_values C δ φ y c ∈ O η) :
    ∃ η > 0, ∀ y ∈ C.homogeneous_system_of_integral_extension, ∃ c, C.Dua_100 y c ∧ cone_test_values C δ φ y c ∈ O η := by
  obtain ⟨η, hη, exi_115⟩ := exists_uniform_open_threshold hG hF hφ (hC N n C.toCone).1
    hO hmono (fun y hy => h y hy.1 hy.2)
  refine ⟨η, hη, fun y hy => ?_⟩
  have hpos := radical_bound_pos_of_unit hy.1
  set r : ℝ := Real.sqrt (exists_bounded_radical_certificate y)
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  set a : ℂ := ((r⁻¹ : ℝ) : ℂ)
  have ha : a ≠ 0 := by simp [a, hr.ne']
  have hay : a • y ∈ C.homogeneous_system_of_integral_extension := ((hC N n C.toCone).2.2 y hy).1 a ha |>.1
  have hnorm : exists_bounded_radical_certificate (a • y) = 1 := by
    rw [quadratic_value_smul_eq_sq_mul]
    have : ‖a‖ = r⁻¹ := by simp [a, abs_of_pos hr]
    rw [this, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  obtain ⟨c, hc, h_mem_1318⟩ := exi_115.self_of_nhdsSet (a • y) ⟨hay, hnorm⟩ hay
  have ha' : a⁻¹ ≠ 0 := inv_ne_zero ha
  have h_loc_7969 : a⁻¹ • a • y = y := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  refine ⟨fun j => a⁻¹ ^ ((1 : ℤ) - C.e) • c j, ?_, ?_⟩
  · have := dual_tangent_family_smul hC ha' hc
    rwa [h_loc_7969] at this
  · have := cone_test_values_smul_1 hG hF hφ hay c ha' (δ := δ)
    rw [h_loc_7969] at this
    rwa [this]

private lemma exists_constant_analytic_differential (hG : PrimeFamilyEstimates) (hC : analytic_section_differentiability_condition) (hP : analytic_derivative_condition_3) (hF : DifferentialExactnessHypotheses)
    {C : ConeMatrixWitness N n} (δ : ℝ) (hn : 0 < n) : ∃ a : ℝ, C.field_point_and_mordell_bounds δ fun _ => a := by
  have h_le_170 : field_point_condition (fun _ : Space_1 N => (0 : ℝ)) := ⟨contDiffOn_const, fun _ _ _ => rfl⟩
  obtain ⟨m, hm, szp_100⟩ := uniform_open_cover_bound hG hC hF (C := C) (δ := δ) h_le_170
    (O := fun η => {x | x.1 < n ∧ η < x.2.2.1})
    (fun η => by
      have h1 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | x.1 < n} := isOpen_lt (by fun_prop) continuous_const
      have h2 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | η < x.2.2.1} := isOpen_lt continuous_const (by fun_prop)
      exact h1.inter h2)
    (fun η η' _ hle x hx => ⟨hx.1, lt_of_le_of_lt hle hx.2⟩) (fun y hy _ => by
      obtain ⟨c, hc⟩ := (hP N n C.toPair y hy).1
      set j : Fin n := ⟨0, hn⟩
      set K := ∑ i, C.gram_form_eq_quadratic_of_sum δ (fun _ => 0) y (coordinate_representation_binop C.field y (c i))
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      set s : ℝ := Real.sqrt (n / (|K| + 1))
      have det_eq_weight_two_minor : s ^ 2 = n / (|K| + 1) := Real.sq_sqrt (by positivity)
      have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
      have hb : coordinate_representation_binop C.value y (c j) = ∑ i, (Pi.single j.succ (1 : ℂ) : Fin (n + 1) → ℂ) i • C.specialization_at_marked_point y c i := by
        simp [Pi.single_apply, Pair.specialization_at_marked_point]
      obtain ⟨hc', h_loc_3952, hsum⟩ := dual_tangent_family_estimate hG hF h_le_170 hc j (c j) _ hb (by simp) hs hs
      rw [Function.update_eq_self j (fun i => (s : ℂ) • c i)] at hc' h_loc_3952 hsum
      have hK : C.gram_form_eq_quadratic_of_sum δ (fun _ => 0) y (coordinate_representation_binop C.field y (c j)) +
          ∑ i ∈ Finset.univ \ {j}, C.gram_form_eq_quadratic_of_sum δ (fun _ => 0) y (coordinate_representation_binop C.field y (c i)) = K := by
        exact (Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j)
          (fun i => C.gram_form_eq_quadratic_of_sum δ (fun _ => 0) y (coordinate_representation_binop C.field y (c i)))).symm
      have h_loc_743 : ∑ i, C.gram_form_eq_quadratic_of_sum δ (fun _ => 0) y (coordinate_representation_binop C.field y ((s : ℂ) • c i)) = s ^ 2 * K := by
        rw [hsum, ← hK]; ring
      have hg0 : 0 < sum_100 (C.specialization_at_marked_point y c) := ((hG C.P (n + 1)).1 _).2.1.2 hc.2
      have h_lt_1245 : 0 < sum_100 (C.specialization_at_marked_point y fun i => (s : ℂ) • c i) := by
        rw [h_loc_3952]; simp only [Pi.single_eq_same, norm_one, one_pow, one_mul]; positivity
      have h_loc_12721 : 0 < (cone_test_values C δ (fun _ => 0) y fun i => (s : ℂ) • c i).2.2.1 :=
        div_pos h_lt_1245 (pow_pos (radical_bound_pos_of_unit hy.1) _)
      refine ⟨_, half_pos h_loc_12721, _, hc', ?_, half_lt_self h_loc_12721⟩
      show ∑ i, C.gram_form_eq_quadratic_of_sum δ (fun _ => 0) y (coordinate_representation_binop C.field y ((s : ℂ) • c i)) < n
      rw [h_loc_743, det_eq_weight_two_minor]
      have h1 : n / (|K| + 1) * K ≤ n / (|K| + 1) * |K| :=
        mul_le_mul_of_nonneg_left (le_abs_self K) (by positivity)
      have h2 : n / (|K| + 1) * |K| < n := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg K]
      linarith)
  refine ⟨-Real.log m, ⟨contDiffOn_const, fun _ _ _ => rfl⟩, fun y hy => ?_⟩
  obtain ⟨c, hc, hsum, hlt⟩ := szp_100 y hy
  have complex_function_pairing : ∀ V, C.gram_form_eq_quadratic_of_sum δ (fun _ => -Real.log m) y V = C.gram_form_eq_quadratic_of_sum δ (fun _ => 0) y V := by
    intro V; simp [ConeMatrixWitness.gram_form_eq_quadratic_of_sum, mem_weight_subgroup_of_block_diagonal]
  refine (cone_exponential_bound hy).2 ⟨c, hc, ?_, ?_⟩
  · simpa [cone_test_values, complex_function_pairing] using hsum
  · simpa [cone_test_values, Real.exp_log hm] using hlt

private lemma eventually_analytic_differential (hG : PrimeFamilyEstimates) (hC : analytic_section_differentiability_condition) (hF : DifferentialExactnessHypotheses) {C : ConeMatrixWitness N n}
    {δ : ℝ} {φ : Space_1 N → ℝ} (h : C.field_point_and_mordell_bounds δ φ) : ∀ᶠ δ' in 𝓝 δ, C.field_point_and_mordell_bounds δ' φ := by
  obtain ⟨η, hη, szp_100⟩ := uniform_open_cover_bound hG hC hF h.1 (is_open_cone_region n) (cone_region_antitone n)
    (fun y hy _ => exists_cone_test_basis hy (h.2 y hy))
  obtain ⟨b₀, hb₀⟩ := (hF N n C δ φ h.1).2.1
  obtain ⟨b₁, hb₁⟩ := (hF N n C (δ + 1) φ h.1).2.1
  have hlim : Tendsto (fun δ' => |δ' - δ| * (|b₀| + |b₁|)) (𝓝 δ) (𝓝 (|δ - δ| * (|b₀| + |b₁|))) :=
    ((continuous_id.sub continuous_const).abs.mul continuous_const).tendsto δ
  filter_upwards [hlim.eventually_lt_const (by simpa using hη)] with δ' prime_measure_eq_3
  refine ⟨h.1, fun y hy => ?_⟩
  obtain ⟨c, hc, h1, h2⟩ := szp_100 y hy
  have h_loc_17407 : ∀ j, 0 ≤ measurable_fiber_integral_sum y (coordinate_representation_binop C.field y (c j)) := fun j =>
    ((hG N 0).2 y hy.1).2 (coordinate_representation_binop C.field y (c j)) |>.2.1
  have hj : ∀ j, C.gram_form_eq_quadratic_of_sum δ' φ y (coordinate_representation_binop C.field y (c j)) ≤
      C.gram_form_eq_quadratic_of_sum δ φ y (coordinate_representation_binop C.field y (c j)) + η * measurable_fiber_integral_sum y (coordinate_representation_binop C.field y (c j)) := by
    intro j
    set V := coordinate_representation_binop C.field y (c j)
    have e : C.gram_form_eq_quadratic_of_sum δ' φ y V = C.gram_form_eq_quadratic_of_sum δ φ y V + (δ' - δ) * (C.gram_form_eq_quadratic_of_sum (δ + 1) φ y V - C.gram_form_eq_quadratic_of_sum δ φ y V) := by
      simp only [ConeMatrixWitness.gram_form_eq_quadratic_of_sum]; ring
    have a₀ := ((hb₀ y hy).2 V).1
    have a₁ := ((hb₁ y hy).2 V).1
    have k₁ : (δ' - δ) * (C.gram_form_eq_quadratic_of_sum (δ + 1) φ y V - C.gram_form_eq_quadratic_of_sum δ φ y V) ≤ |δ' - δ| * ((|b₀| + |b₁|) * measurable_fiber_integral_sum y V) := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine le_trans (abs_sub _ _) ?_
      have := le_abs_self b₀
      have := le_abs_self b₁
      nlinarith [h_loc_17407 j]
    have k₂ : |δ' - δ| * ((|b₀| + |b₁|) * measurable_fiber_integral_sum y V) ≤ η * measurable_fiber_integral_sum y V := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right prime_measure_eq_3.le (h_loc_17407 j)
    linarith
  have hsum : ∑ j, C.gram_form_eq_quadratic_of_sum δ' φ y (coordinate_representation_binop C.field y (c j)) ≤ ∑ j, C.gram_form_eq_quadratic_of_sum δ φ y (coordinate_representation_binop C.field y (c j)) +
      η * |∑ j, measurable_fiber_integral_sum y (coordinate_representation_binop C.field y (c j))| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => h_loc_17407 j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  refine (cone_exponential_bound hy).2 ⟨c, hc, lt_of_le_of_lt hsum h1, ?_⟩
  exact lt_of_le_of_lt (Real.exp_le_exp.2 (by simp [cone_test_values]; linarith)) h2

private lemma effective_mordell_bound_smul (hG : PrimeFamilyEstimates) (hC : analytic_section_differentiability_condition) (hF : DifferentialExactnessHypotheses) {C : ConeMatrixWitness N n} {δ : ℝ}
    {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) {a : ℂ} (ha : a ≠ 0)
    (h : C.effective_mordell_bound δ φ y) : C.effective_mordell_bound δ φ (a • y) := by
  obtain ⟨c, hc, h1, h2⟩ := (cone_exponential_bound hy).1 h
  have hay : a • y ∈ C.homogeneous_system_of_integral_extension := ((hC N n C.toCone).2.2 y hy).1 a ha |>.1
  have e := cone_test_values_smul_1 hG hF hφ hy c ha (δ := δ)
  refine (cone_exponential_bound hay).2 ⟨_, dual_tangent_family_smul hC ha hc, ?_, ?_⟩ <;> rw [e] <;> assumption

private lemma exists_uniform_margin_of_is_compact (hG : PrimeFamilyEstimates) (hF : DifferentialExactnessHypotheses) {C : ConeMatrixWitness N n} {δ : ℝ}
    {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) {S : Set (Space_1 N)} (hSC : S ⊆ C.homogeneous_system_of_integral_extension) (hS : IsCompact S)
    (h : ∀ y ∈ S, C.effective_mordell_bound δ φ y) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.homogeneous_system_of_integral_extension → ∀ ψ, φ y - η ≤ ψ y →
      (∀ V, C.HomogeneousOppositeMap y V → mem_weight_subgroup_of_block_diagonal ψ y V ≤ mem_weight_subgroup_of_block_diagonal φ y V + η * measurable_fiber_integral_sum y V) → C.effective_mordell_bound δ ψ y := by
  obtain ⟨η, hη, exi_115⟩ := exists_uniform_open_threshold hG hF hφ hS (is_open_cone_region n)
    (cone_region_antitone n) (fun y hy => exists_cone_test_basis (hSC hy) (h y hy))
  refine ⟨η, hη, ?_⟩
  filter_upwards [exi_115] with y hy h_loc_14410 ψ hψ h_loc_1296
  obtain ⟨c, hc, h1, h2⟩ := hy h_loc_14410
  have h_loc_17407 : ∀ j, 0 ≤ measurable_fiber_integral_sum y (coordinate_representation_binop C.field y (c j)) := fun j =>
    ((hG N 0).2 y h_loc_14410.1).2 (coordinate_representation_binop C.field y (c j)) |>.2.1
  have hj : ∀ j, C.gram_form_eq_quadratic_of_sum δ ψ y (coordinate_representation_binop C.field y (c j)) ≤
      C.gram_form_eq_quadratic_of_sum δ φ y (coordinate_representation_binop C.field y (c j)) + η * measurable_fiber_integral_sum y (coordinate_representation_binop C.field y (c j)) := by
    intro j
    have := h_loc_1296 (coordinate_representation_binop C.field y (c j)) ((C.fibre y h_loc_14410).1 (c j))
    simp only [ConeMatrixWitness.gram_form_eq_quadratic_of_sum]; linarith
  have hsum : ∑ j, C.gram_form_eq_quadratic_of_sum δ ψ y (coordinate_representation_binop C.field y (c j)) ≤ ∑ j, C.gram_form_eq_quadratic_of_sum δ φ y (coordinate_representation_binop C.field y (c j)) +
      η * |∑ j, measurable_fiber_integral_sum y (coordinate_representation_binop C.field y (c j))| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => h_loc_17407 j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  have hpos : 0 < exists_bounded_radical_certificate y ^ ((n + 1) * (C.k + 1)) := pow_pos (radical_bound_pos_of_unit h_loc_14410.1) _
  refine ⟨c, hc, lt_of_le_of_lt hsum h1, ?_⟩
  have h2' : Real.exp (η - φ y) * exists_bounded_radical_certificate y ^ ((n + 1) * (C.k + 1)) < sum_100 (C.specialization_at_marked_point y c) := by
    have := h2; simp only [cone_test_values] at this; rwa [lt_div_iff₀ hpos] at this
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hpos.le) h2'

theorem auxiliary_hypothesis_holds : polynomial_elimination_auxiliary_hypothesis := by
  intro hG hC hP hF N n C δ hn
  refine ⟨exists_constant_analytic_differential hG hC hP hF δ hn, fun φ hφ => eventually_analytic_differential hG hC hF hφ,
    fun φ hφ y hy => ⟨fun a ha h => effective_mordell_bound_smul hG hC hF hφ hy ha h,
      effective_mordell_bound_of_exclusion hG hP hF hφ hn hy, fun V hV hneg => cone_negativity_of_opposite_map hG hP hF hφ hn hy hV hneg⟩,
    fun φ hφ S hSC hS h => exists_uniform_margin_of_is_compact hG hF hφ hSC hS h⟩

end w_arith.Hyperbolic_1.Log_1
