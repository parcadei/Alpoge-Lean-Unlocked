import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.RadicalBoundPosOfUnit_M33183

noncomputable section

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1

open w_arith.Hyperbolic_1.DifferentialIntegration.polynomial_elimination_auxiliary_hypothesis.ContinuousLinearIndependence

variable {N n : ℕ}

private def cone_test_values_1 (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ) (y : Space_1 N) (V : Fin n → Space_1 N) :
    ℝ × ℝ × ℝ × ℝ :=
  (∑ j, C.gram_form_eq_quadratic_of_sum δ φ y (V j), ∑ j, measurable_fiber_integral_sum y (V j),
    sum_100 (Fin.cons y V : Fin (n + 1) → Space_1 N) / exists_bounded_radical_certificate y ^ (n + 1), φ y)

private lemma lifted_field_basis_smul (hG : PrimeFamilyEstimates) (hC : analytic_section_differentiability_condition) {C : Cone N n} {y : Space_1 N}
    {V : Fin n → Space_1 N} {c : ℂ} (hc : c ≠ 0) (h : C.IntegralDifferentialBasis y (Fin.cons y V)) :
    C.IntegralDifferentialBasis (c • y) (Fin.cons (c • y) (c • V)) := by
  obtain ⟨hy, htan, hli⟩ := h
  have aev_102 := ((hC N n C).2.2 y hy).1 c hc
  rw [cons_smul_1]
  refine ⟨aev_102.1, fun a => ?_, ?_⟩
  · intro j
    have := aev_102.2 _ (htan a) j
    simp only [Pi.smul_apply, dotProduct_smul, this, smul_zero]
  · have hg := ((hG N (n + 1)).1 (Fin.cons y V)).2.1
    have hg' := ((hG N (n + 1)).1 (c • (Fin.cons y V : Fin (n + 1) → Space_1 N))).2.1
    rw [← hg', inner_product_diagonal_scaling hG]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hc) _) (hg.mpr hli)

private lemma cone_test_values_smul (hG : PrimeFamilyEstimates) (hF : DifferentialExactnessHypotheses) {C : ConeMatrixWitness N n} {δ : ℝ}
    {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (V : Fin n → Space_1 N)
    {c : ℂ} (hc : c ≠ 0) : cone_test_values_1 C δ φ (c • y) (c • V) = cone_test_values_1 C δ φ y V := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have complex_function_pairing := ((hb y hy).2 · |>.2.2 c 0 hc)
  have h_loc_17407 := fun W : Space_1 N => ((hG N 0).2 y hy.1).2 W |>.2.2.2 c 0 hc
  have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hny := radical_bound_pos_of_unit hy.1
  simp only [cone_test_values_1, Prod.mk.injEq]
  refine ⟨Finset.sum_congr rfl fun j _ => ?_, Finset.sum_congr rfl fun j _ => ?_, ?_, hφ.2 c y hc⟩
  · simpa using complex_function_pairing (V j)
  · simpa using h_loc_17407 (V j)
  · rw [cons_smul_1, inner_product_diagonal_scaling hG, quadratic_value_smul_eq_sq_mul]
    field_simp
    ring

private lemma continuous_within_at_cone_test_values (hF : DifferentialExactnessHypotheses) {C : ConeMatrixWitness N n} {δ : ℝ}
    {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) {p : Space_1 N × (Fin n → Space_1 N)} (hp : p.1 ∈ C.homogeneous_system_of_integral_extension) :
    ContinuousWithinAt (fun q : Space_1 N × (Fin n → Space_1 N) => cone_test_values_1 C δ φ q.1 q.2)
      {q | q.1 ∈ C.homogeneous_system_of_integral_extension} p := by
  obtain ⟨⟨H, h_loc_1738, hH⟩, -, -, -⟩ := hF N n C δ φ hφ
  have hy : p.1 ≠ 0 := hp.1
  simp only [cone_test_values_1]
  refine ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ ?_))
  · have combine_arithmetic_bounds : ContinuousWithinAt (fun q : Space_1 N × (Fin n → Space_1 N) => (H q.1, q.2))
        {q | q.1 ∈ C.homogeneous_system_of_integral_extension} p :=
      ((h_loc_1738 p.1 hp).comp continuousWithinAt_fst fun q hq => hq).prodMk continuousWithinAt_snd
    have hout : Continuous fun m : (Fin N → Fin N → ℂ) × (Fin n → Space_1 N) =>
        ∑ j, exists_hermitian_quadratic_potential (Matrix.of m.1) (m.2 j) :=
      continuous_finsetSum _ fun j _ =>
        continuous_hermitian_quadratic_potential.comp (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))
    refine (hout.continuousAt.comp_continuousWithinAt combine_arithmetic_bounds).congr (fun q hq => ?_) ?_
    · exact Finset.sum_congr rfl fun j _ => (hH q.1 hq).2 (q.2 j)
    · exact Finset.sum_congr rfl fun j _ => (hH p.1 hp).2 (p.2 j)
  · refine ContinuousAt.continuousWithinAt ?_
    refine tendsto_finsetSum _ fun j _ => ?_
    have h_loc_7251 : ContinuousAt (fun q : Space_1 N × (Fin n → Space_1 N) => (q.1, q.2 j)) p :=
      (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd)).continuousAt
    have hj : ContinuousAt ((fun q : Space_1 N × Space_1 N => measurable_fiber_integral_sum q.1 q.2) ∘
        fun q : Space_1 N × (Fin n → Space_1 N) => (q.1, q.2 j)) p :=
      ContinuousAt.comp (continuous_at_fiber_integral_of_ne_zero (V := p.2 j) hy) h_loc_7251
    exact hj
  · refine ContinuousAt.continuousWithinAt ?_
    have hcons : Continuous fun q : Space_1 N × (Fin n → Space_1 N) =>
        (Fin.cons q.1 q.2 : Fin (n + 1) → Space_1 N) :=
      Continuous.finCons continuous_fst continuous_snd
    exact ((continuous_inner_product_bound.comp hcons).continuousAt).div
      ((continuous_complex_coordinate_function.comp continuous_fst).pow (n + 1)).continuousAt
      (pow_ne_zero _ (radical_bound_pos_of_unit hy).ne')
  · refine ContinuousAt.continuousWithinAt ?_
    have hφc : ContinuousAt φ p.1 :=
      hφ.1.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hy)
    exact hφc.comp continuous_fst.continuousAt

private lemma cone_test_neighborhood_of_basis (hG : PrimeFamilyEstimates) (hC : analytic_section_differentiability_condition) (hF : DifferentialExactnessHypotheses)
    {C : ConeMatrixWitness N n} {δ : ℝ} {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) {y₀ : Space_1 N}
    {V₀ : Fin n → Space_1 N} (h₀ : C.IntegralDifferentialBasis y₀ (Fin.cons y₀ V₀)) {O : Set (ℝ × ℝ × ℝ × ℝ)}
    (hO : O ∈ 𝓝 (cone_test_values_1 C δ φ y₀ V₀)) :
    ∀ᶠ y in 𝓝 y₀, y ∈ C.homogeneous_system_of_integral_extension → ∃ V, C.IntegralDifferentialBasis y (Fin.cons y V) ∧ cone_test_values_1 C δ φ y V ∈ O := by
  have hy₀ : y₀ ∈ C.homogeneous_system_of_integral_extension := h₀.1
  obtain ⟨-, -, h_loc_2486⟩ := hC N n C.toCone
  obtain ⟨-, -, -, h_loc_84, hcover⟩ := h_loc_2486 y₀ hy₀
  obtain ⟨χ, hχ, h_loc_14253, hfr⟩ := h_loc_84 V₀ h₀
  obtain ⟨h_le_4882, h_le_6551⟩ := Fin.cons_injective2 h_loc_14253
  set g : Space_1 n → Space_1 N × (Fin n → Space_1 N) := fun t => (χ t, fun j => fderiv ℂ χ t (drop_nonpos_of_zero_direction j)) with hg
  have hg0 : g 0 = (y₀, V₀) := by
    simp only [hg, h_le_4882, Prod.mk.injEq, true_and]
    exact h_le_6551
  have hgt : Tendsto g (𝓝 0) (𝓝 (g 0)) := by
    refine hχ.continuousAt.prodMk (tendsto_pi_nhds.2 fun j => ?_)
    exact (hχ.fderiv.continuousAt.clm_apply continuousAt_const).tendsto
  have h_loc_18451 : Tendsto g (𝓝 0) (𝓝[{q | q.1 ∈ C.homogeneous_system_of_integral_extension}] (y₀, V₀)) := by
    rw [← hg0]
    exact tendsto_nhdsWithin_iff.2 ⟨hgt, hfr.mono fun t ht => ht.1⟩
  have hmem : ∀ᶠ t in 𝓝 (0 : Space_1 n), cone_test_values_1 C δ φ (g t).1 (g t).2 ∈ O :=
    ((continuous_within_at_cone_test_values hF hφ (p := (y₀, V₀)) hy₀).tendsto.comp h_loc_18451) hO
  have hW : {t | C.IntegralDifferentialBasis (χ t) (first_jet_vectors χ t) ∧ cone_test_values_1 C δ φ (g t).1 (g t).2 ∈ O} ∈ 𝓝 0 :=
    hfr.and hmem
  have hz := eventually_nhdsWithin_iff.1 (hcover χ 0 hχ h_le_4882 hfr _ hW)
  refine hz.mono fun z hz hzC => ?_
  obtain ⟨t, ⟨htF, h_mem_1748⟩, c, rfl⟩ := hz hzC
  have hc : c ≠ 0 := by
    rintro rfl
    exact hzC.1 (zero_smul ℂ (χ t))
  refine ⟨c • fun j => fderiv ℂ χ t (drop_nonpos_of_zero_direction j), lifted_field_basis_smul hG hC hc htF, ?_⟩
  rw [cone_test_values_smul hG hF hφ htF.1 _ hc]
  exact h_mem_1748

private lemma gram_form_smul_1 (hF : DifferentialExactnessHypotheses) {C : ConeMatrixWitness N n} {δ : ℝ} {φ : Space_1 N → ℝ}
    (hφ : field_point_condition φ) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (c : ℂ) (V : Space_1 N) :
    C.gram_form_eq_quadratic_of_sum δ φ y (c • V) = ‖c‖ ^ 2 * C.gram_form_eq_quadratic_of_sum δ φ y V := by
  obtain ⟨H, -, hH⟩ := (hF N n C δ φ hφ).1
  rw [(hH y hy).2, (hH y hy).2]
  simp only [exists_hermitian_quadratic_potential, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, RCLike.star_def, Complex.mul_conj']
  have : ((‖c‖ : ℂ) ^ 2) = ((‖c‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

private lemma gram_form_smul_self_eq_zero (hF : DifferentialExactnessHypotheses) {C : ConeMatrixWitness N n} {δ : ℝ} {φ : Space_1 N → ℝ}
    (hφ : field_point_condition φ) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (a : ℂ) : C.gram_form_eq_quadratic_of_sum δ φ y (a • y) = 0 := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have h := ((hb y hy).2 0).2.2 1 a one_ne_zero
  simp only [one_smul, smul_zero, zero_add] at h
  rw [h]
  have := gram_form_smul_1 hF (δ := δ) hφ hy 0 0
  simpa using this

private lemma exists_lifted_basis_sum_lt (hG : PrimeFamilyEstimates) (hC : analytic_section_differentiability_condition) (hF : DifferentialExactnessHypotheses)
    {C : ConeMatrixWitness N n} {δ : ℝ} (hn : 0 < n) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) :
    ∃ V, C.IntegralDifferentialBasis y (Fin.cons y V) ∧ ∑ j, C.gram_form_eq_quadratic_of_sum δ (fun _ => 0) y (V j) < n := by
  have hφ : field_point_condition (fun _ : Space_1 N => (0 : ℝ)) := ⟨contDiffOn_const, fun _ _ _ => rfl⟩
  obtain ⟨V₀, h_ne_zero_1096⟩ := ((hC N n C.toCone).2.2 y hy).2.1
  set s := ∑ j, C.gram_form_eq_quadratic_of_sum δ (fun _ => 0) y (V₀ j)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set t : ℝ := Real.sqrt (n / (|s| + 1))
  have height_pair_one : t ^ 2 = n / (|s| + 1) := Real.sq_sqrt (by positivity)
  have h_lt_269 : 0 < t := Real.sqrt_pos.mpr (by positivity)
  let d : Fin (n + 1) → ℂ := Fin.cons 1 fun _ => (t : ℂ)
  have dif_105 : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_succ]
    simp [d, h_lt_269.ne']
  obtain ⟨hli, -⟩ := inner_product_bound_change_basis hG h_ne_zero_1096.2.2 _ dif_105
  have extended_function_family : (fun a => ∑ b, Matrix.diagonal d a b • (Fin.cons y V₀ : Fin (n + 1) → Space_1 N) b) =
      (Fin.cons y fun j => (t : ℂ) • V₀ j : Fin (n + 1) → Space_1 N) := by
    funext a
    simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Fin.cases ?_ (fun i => ?_) a <;> simp [d]
  refine ⟨fun j => (t : ℂ) • V₀ j, ⟨hy, fun a => ?_, extended_function_family ▸ hli⟩, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) a
    · simpa using h_ne_zero_1096.2.1 0
    · simpa using homogeneous_opposite_map_smul (h_ne_zero_1096.2.1 i.succ) (t : ℂ)
  · have hsum : ∑ j, C.gram_form_eq_quadratic_of_sum δ (fun _ => 0) y ((t : ℂ) • V₀ j) = t ^ 2 * s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [gram_form_smul_1 hF hφ hy]
      simp [Complex.norm_real, abs_of_pos h_lt_269]
    rw [hsum, height_pair_one]
    have h1 : n / (|s| + 1) * s ≤ n / (|s| + 1) * |s| :=
      mul_le_mul_of_nonneg_left (le_abs_self s) (by positivity)
    have h2 : n / (|s| + 1) * |s| < n := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg s]
    linarith

private lemma cone_negativity_of_opposite_map (hG : PrimeFamilyEstimates) (hC : analytic_section_differentiability_condition) (hF : DifferentialExactnessHypotheses) {C : ConeMatrixWitness N n}
    {δ : ℝ} {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) {V : Space_1 N}
    (hV : C.HomogeneousOppositeMap y V) (hneg : C.gram_form_eq_quadratic_of_sum δ φ y V < 0) : C.effective_mordell_bound δ φ y := by
  have h_loc_2486 := (hC N n C.toCone).2.2 y hy
  obtain ⟨V₀, h_ne_zero_1096⟩ := h_loc_2486.2.1
  set B : Fin (n + 1) → Space_1 N := Fin.cons y V₀ with h_arg_4920
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (h_loc_2486.2.2.1 B h_ne_zero_1096 V hV)
  obtain ⟨j, hj⟩ : ∃ j : Fin n, a j.succ ≠ 0 := by
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    have : V = a 0 • y := by
      rw [← ha, Fin.sum_univ_succ]
      simp [B, h]
    rw [this, gram_form_smul_self_eq_zero hF hφ hy] at hneg
    exact lt_irrefl _ hneg
  set k : Fin (n + 1) := j.succ
  set f := C.gram_form_eq_quadratic_of_sum δ φ y V
  set K := ∑ i ∈ Finset.univ \ {j}, C.gram_form_eq_quadratic_of_sum δ φ y (V₀ i)
  set E := Real.exp (-φ y) * exists_bounded_radical_certificate y ^ (n + 1)
  have hg : 0 < sum_100 B := ((hG N (n + 1)).1 B).2.1.mpr h_ne_zero_1096.2.2
  set P := ‖a k‖ ^ 2 * sum_100 B
  have hP : 0 < P := mul_pos (by positivity) hg
  set A := (|K| + n + 1) / (-f)
  set Q := (|E| + 1) / P
  have hA : A * f = -(|K| + n + 1) := by
    simp only [A]; rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
  have h_ne_zero_861 : 0 ≤ A := div_nonneg (by positivity) (by linarith)
  have hQ : Q * P = |E| + 1 := by simp only [Q]; field_simp
  have h_ne_zero_368 : 0 ≤ Q := div_nonneg (by positivity) hP.le
  set s := A + Q
  have hs0 : 0 ≤ s := add_nonneg h_ne_zero_861 h_ne_zero_368
  have finite_place_sum_of_projective_image : K + s * f < n := by
    have : Q * f ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_ne_zero_368 hneg.le
    have hK := le_abs_self K
    have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [add_mul]; linarith
  have hsP : E < s * P := by
    have : 0 ≤ A * P := mul_nonneg h_ne_zero_861 hP.le
    have hE := le_abs_self E
    rw [add_mul]; linarith
  set t : ℝ := Real.sqrt s
  have height_pair_one : t ^ 2 = s := Real.sq_sqrt hs0
  let W : Fin n → Space_1 N := Function.update V₀ j ((t : ℂ) • V)
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i b => if i = k then (t : ℂ) * a b else (1 : Matrix _ _ ℂ) i b
  have hM : M = 1 + Matrix.replicateCol Unit (Pi.single k (1 : ℂ)) * Matrix.replicateRow Unit ((t : ℂ) • a - Pi.single k (1 : ℂ)) := by
    ext i b
    simp only [M, Matrix.add_apply, Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      Matrix.one_apply]
    split_ifs <;> subst_vars <;> first | ring1 | (exfalso; exact ‹¬ _ = _› rfl)
  have dif_105 : M.det = (t : ℂ) * a k := by
    rw [hM, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct, Pi.single_apply]
  have extended_function_family : (fun i => ∑ b, M i b • B b) = (Fin.cons y W : Fin (n + 1) → Space_1 N) := by
    funext i
    by_cases hi : i = k
    · subst hi
      have hk : (Fin.cons y W : Fin (n + 1) → Space_1 N) k = (t : ℂ) • V := by simp [W, k]
      simp only [M, ite_true]
      rw [hk, ← ha, Finset.smul_sum]
      simp only [smul_smul]
    · simp only [M, hi, ite_false, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      cases i using Fin.cases with
      | zero => simp [B]
      | succ i' =>
        have : i' ≠ j := fun h => hi (by rw [h])
        simp [B, W, this]
  have h_lt_269 : 0 < t := by
    apply Real.sqrt_pos.mpr
    have : 0 < Q := div_pos (by positivity) hP
    linarith
  have h_loc_2247 : M.det ≠ 0 := by rw [dif_105]; exact mul_ne_zero (by exact_mod_cast h_lt_269.ne') hj
  obtain ⟨hli, h_loc_3952⟩ := inner_product_bound_change_basis hG h_ne_zero_1096.2.2 M h_loc_2247
  rw [extended_function_family] at hli h_loc_3952
  refine ⟨W, ⟨hy, fun i => ?_, hli⟩, ?_, ?_⟩
  · refine Fin.cases ?_ (fun i' => ?_) i
    · simpa [B] using h_ne_zero_1096.2.1 0
    · by_cases h : i' = j
      · subst h; simpa [W] using homogeneous_opposite_map_smul hV (t : ℂ)
      · simpa [W, h, B] using h_ne_zero_1096.2.1 i'.succ
  · have h_loc_12675 : (fun i => C.gram_form_eq_quadratic_of_sum δ φ y (W i)) =
        Function.update (fun i => C.gram_form_eq_quadratic_of_sum δ φ y (V₀ i)) j (C.gram_form_eq_quadratic_of_sum δ φ y ((t : ℂ) • V)) := by
      funext i
      exact Function.apply_update (fun _ v => C.gram_form_eq_quadratic_of_sum δ φ y v) V₀ j _ i
    have hsum : ∑ i, C.gram_form_eq_quadratic_of_sum δ φ y (W i) = C.gram_form_eq_quadratic_of_sum δ φ y ((t : ℂ) • V) + K := by
      rw [show ∑ i, C.gram_form_eq_quadratic_of_sum δ φ y (W i) = ∑ i, (fun i => C.gram_form_eq_quadratic_of_sum δ φ y (W i)) i from rfl, h_loc_12675,
        Finset.sum_update_of_mem (Finset.mem_univ j)]
    rw [hsum, gram_form_smul_1 hF hφ hy, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_lt_269, height_pair_one]
    linarith
  · rw [h_loc_3952, dif_105, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_lt_269, height_pair_one,
      mul_assoc]
    exact hsP


private lemma cone_test_values_bounds {C : ConeMatrixWitness N n} {δ : ℝ} {φ : Space_1 N → ℝ} {y : Space_1 N}
    (hy : y ∈ C.homogeneous_system_of_integral_extension) : C.effective_mordell_bound δ φ y ↔ ∃ V, C.IntegralDifferentialBasis y (Fin.cons y V) ∧
      (cone_test_values_1 C δ φ y V).1 < n ∧ Real.exp (-(cone_test_values_1 C δ φ y V).2.2.2) < (cone_test_values_1 C δ φ y V).2.2.1 := by
  have hpos : 0 < exists_bounded_radical_certificate y ^ (n + 1) := pow_pos (radical_bound_pos_of_unit hy.1) _
  simp only [ConeMatrixWitness.effective_mordell_bound, cone_test_values_1, lt_div_iff₀ hpos]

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

private lemma exists_cone_test_basis {C : ConeMatrixWitness N n} {δ : ℝ} {φ : Space_1 N → ℝ} {y : Space_1 N}
    (hy : y ∈ C.homogeneous_system_of_integral_extension) (h : C.effective_mordell_bound δ φ y) :
    ∃ η > 0, ∃ V, C.IntegralDifferentialBasis y (Fin.cons y V) ∧ cone_test_values_1 C δ φ y V ∈ real_quadruple_region n η := by
  obtain ⟨V, hV, h1, h2⟩ := (cone_test_values_bounds hy).1 h
  obtain ⟨η, hη, h3, h4⟩ := exists_pos_margin_exp_lt (b := (cone_test_values_1 C δ φ y V).2.1) h1 h2
  exact ⟨η, hη, V, hV, h3, h4⟩

private lemma exists_uniform_open_threshold (hG : PrimeFamilyEstimates) (hC : analytic_section_differentiability_condition) (hF : DifferentialExactnessHypotheses)
    {C : ConeMatrixWitness N n} {δ : ℝ} {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) {S : Set (Space_1 N)}
    (hS : IsCompact S) {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)} (hO : ∀ η, IsOpen (O η))
    (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ S, ∃ η > 0, ∃ V, C.IntegralDifferentialBasis y (Fin.cons y V) ∧ cone_test_values_1 C δ φ y V ∈ O η) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.homogeneous_system_of_integral_extension →
      ∃ V, C.IntegralDifferentialBasis y (Fin.cons y V) ∧ cone_test_values_1 C δ φ y V ∈ O η := by
  refine hS.induction_on (p := fun s => ∃ η > 0, ∀ᶠ y in 𝓝ˢ s, y ∈ C.homogeneous_system_of_integral_extension →
      ∃ V, C.IntegralDifferentialBasis y (Fin.cons y V) ∧ cone_test_values_1 C δ φ y V ∈ O η) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, by simp [nhdsSet_empty]⟩
  · rintro s t hst ⟨η, hη, ht⟩
    exact ⟨η, hη, ht.filter_mono (nhdsSet_mono hst)⟩
  · rintro s t ⟨η, hη, hs⟩ ⟨η', complex_coordinates, ht⟩
    have stable_subspace_of_commuting_span : 0 < min η η' := lt_min hη complex_coordinates
    refine ⟨min η η', stable_subspace_of_commuting_span, ?_⟩
    rw [nhdsSet_union, eventually_sup]
    constructor
    · filter_upwards [hs] with y hy h_loc_14410
      obtain ⟨V, hV, h_loc_15536⟩ := hy h_loc_14410
      exact ⟨V, hV, hmono _ _ stable_subspace_of_commuting_span (min_le_left _ _) h_loc_15536⟩
    · filter_upwards [ht] with y hy h_loc_14410
      obtain ⟨V, hV, h_loc_15536⟩ := hy h_loc_14410
      exact ⟨V, hV, hmono _ _ stable_subspace_of_commuting_span (min_le_right _ _) h_loc_15536⟩
  · intro x hx
    obtain ⟨η, hη, V₀, h_ne_zero_1096, h_loc_11990⟩ := h x hx
    have exi_115 := cone_test_neighborhood_of_basis hG hC hF hφ h_ne_zero_1096 ((hO η).mem_nhds h_loc_11990)
    refine ⟨interior {y | y ∈ C.homogeneous_system_of_integral_extension → ∃ V, C.IntegralDifferentialBasis y (Fin.cons y V) ∧ cone_test_values_1 C δ φ y V ∈ O η},
      mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 exi_115), η, hη, ?_⟩
    exact Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 subset_rfl) interior_subset

private lemma uniform_open_cover_bound (hG : PrimeFamilyEstimates) (hC : analytic_section_differentiability_condition) (hF : DifferentialExactnessHypotheses)
    {C : ConeMatrixWitness N n} {δ : ℝ} {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)}
    (hO : ∀ η, IsOpen (O η)) (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ C.homogeneous_system_of_integral_extension, exists_bounded_radical_certificate y = 1 → ∃ η > 0, ∃ V, C.IntegralDifferentialBasis y (Fin.cons y V) ∧ cone_test_values_1 C δ φ y V ∈ O η) :
    ∃ η > 0, ∀ y ∈ C.homogeneous_system_of_integral_extension, ∃ V, C.IntegralDifferentialBasis y (Fin.cons y V) ∧ cone_test_values_1 C δ φ y V ∈ O η := by
  obtain ⟨η, hη, exi_115⟩ := exists_uniform_open_threshold hG hC hF hφ (hC N n C.toCone).1
    hO hmono (fun y hy => h y hy.1 hy.2)
  refine ⟨η, hη, fun y hy => ?_⟩
  have hpos := radical_bound_pos_of_unit hy.1
  set r : ℝ := Real.sqrt (exists_bounded_radical_certificate y)
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  set c : ℂ := ((r⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := by simp [c, hr.ne']
  have h_mem_2362 : c • y ∈ C.homogeneous_system_of_integral_extension := ((hC N n C.toCone).2.2 y hy).1 c hc |>.1
  have hnorm : exists_bounded_radical_certificate (c • y) = 1 := by
    rw [quadratic_value_smul_eq_sq_mul]
    have : ‖c‖ = r⁻¹ := by simp [c, abs_of_pos hr]
    rw [this, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  obtain ⟨V, hV, h_loc_15536⟩ := exi_115.self_of_nhdsSet (c • y) ⟨h_mem_2362, hnorm⟩ h_mem_2362
  have hc' : c⁻¹ ≠ 0 := inv_ne_zero hc
  have h_loc_7969 : c⁻¹ • c • y = y := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  refine ⟨c⁻¹ • V, ?_, ?_⟩
  · have := lifted_field_basis_smul hG hC hc' hV
    rwa [h_loc_7969] at this
  · have := cone_test_values_smul hG hF hφ h_mem_2362 V hc' (δ := δ)
    rw [h_loc_7969] at this
    rwa [this]

private lemma gram_form_const_eq_zero_shift (C : ConeMatrixWitness N n) (δ a : ℝ) (y V : Space_1 N) :
    C.gram_form_eq_quadratic_of_sum δ (fun _ => a) y V = C.gram_form_eq_quadratic_of_sum δ (fun _ => 0) y V := by
  simp [ConeMatrixWitness.gram_form_eq_quadratic_of_sum, mem_weight_subgroup_of_block_diagonal]

private lemma field_point_const (a : ℝ) : field_point_condition (fun _ : Space_1 N => a) :=
  ⟨contDiffOn_const, fun _ _ _ => rfl⟩

private lemma exists_constant_analytic_differential (hG : PrimeFamilyEstimates) (hC : analytic_section_differentiability_condition) (hF : DifferentialExactnessHypotheses) {C : ConeMatrixWitness N n}
    (δ : ℝ) (hn : 0 < n) : ∃ a : ℝ, C.field_point_and_mordell_bounds δ fun _ => a := by
  obtain ⟨m, hm, szp_100⟩ := uniform_open_cover_bound hG hC hF (C := C) (δ := δ) (field_point_const 0)
    (O := fun η => {x | x.1 < n ∧ η < x.2.2.1})
    (fun η => by
      have h1 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | x.1 < n} := isOpen_lt (by fun_prop) continuous_const
      have h2 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | η < x.2.2.1} := isOpen_lt continuous_const (by fun_prop)
      exact h1.inter h2)
    (fun η η' _ hle x hx => ⟨hx.1, lt_of_le_of_lt hle hx.2⟩) (fun y hy _ => by
      obtain ⟨V, hV, hsum⟩ := exists_lifted_basis_sum_lt hG hC hF (δ := δ) hn hy
      have h_loc_3952 : 0 < sum_100 (Fin.cons y V : Fin (n + 1) → Space_1 N) :=
        ((hG N (n + 1)).1 _).2.1.2 hV.2.2
      have h_loc_12721 : 0 < (cone_test_values_1 C δ (fun _ => 0) y V).2.2.1 :=
        div_pos h_loc_3952 (pow_pos (radical_bound_pos_of_unit hy.1) _)
      exact ⟨_, half_pos h_loc_12721, V, hV, hsum, half_lt_self h_loc_12721⟩)
  refine ⟨-Real.log m, field_point_const _, fun y hy => ?_⟩
  obtain ⟨V, hV, hsum, hlt⟩ := szp_100 y hy
  refine (cone_test_values_bounds hy).2 ⟨V, hV, ?_, ?_⟩
  · simpa [cone_test_values_1, gram_form_const_eq_zero_shift] using hsum
  · simpa [cone_test_values_1, Real.exp_log hm] using hlt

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
  obtain ⟨V, hV, h1, h2⟩ := szp_100 y hy
  have h_loc_17407 : ∀ j, 0 ≤ measurable_fiber_integral_sum y (V j) := fun j => ((hG N 0).2 y hy.1).2 (V j) |>.2.1
  have hj : ∀ j, C.gram_form_eq_quadratic_of_sum δ' φ y (V j) ≤ C.gram_form_eq_quadratic_of_sum δ φ y (V j) + η * measurable_fiber_integral_sum y (V j) := by
    intro j
    have e : C.gram_form_eq_quadratic_of_sum δ' φ y (V j) = C.gram_form_eq_quadratic_of_sum δ φ y (V j) +
        (δ' - δ) * (C.gram_form_eq_quadratic_of_sum (δ + 1) φ y (V j) - C.gram_form_eq_quadratic_of_sum δ φ y (V j)) := by
      simp only [ConeMatrixWitness.gram_form_eq_quadratic_of_sum]; ring
    have a₀ := ((hb₀ y hy).2 (V j)).1
    have a₁ := ((hb₁ y hy).2 (V j)).1
    have k₁ : (δ' - δ) * (C.gram_form_eq_quadratic_of_sum (δ + 1) φ y (V j) - C.gram_form_eq_quadratic_of_sum δ φ y (V j)) ≤
        |δ' - δ| * ((|b₀| + |b₁|) * measurable_fiber_integral_sum y (V j)) := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine le_trans (abs_sub _ _) ?_
      have := le_abs_self b₀
      have := le_abs_self b₁
      nlinarith [h_loc_17407 j]
    have k₂ : |δ' - δ| * ((|b₀| + |b₁|) * measurable_fiber_integral_sum y (V j)) ≤ η * measurable_fiber_integral_sum y (V j) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right prime_measure_eq_3.le (h_loc_17407 j)
    linarith
  have hsum : ∑ j, C.gram_form_eq_quadratic_of_sum δ' φ y (V j) ≤ ∑ j, C.gram_form_eq_quadratic_of_sum δ φ y (V j) + η * |∑ j, measurable_fiber_integral_sum y (V j)| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => h_loc_17407 j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  refine (cone_test_values_bounds hy).2 ⟨V, hV, lt_of_le_of_lt hsum h1, ?_⟩
  exact lt_of_le_of_lt (Real.exp_le_exp.2 (by simp [cone_test_values_1]; linarith)) h2

private lemma effective_mordell_bound_smul (hG : PrimeFamilyEstimates) (hC : analytic_section_differentiability_condition) (hF : DifferentialExactnessHypotheses) {C : ConeMatrixWitness N n} {δ : ℝ}
    {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) {c : ℂ} (hc : c ≠ 0)
    (h : C.effective_mordell_bound δ φ y) : C.effective_mordell_bound δ φ (c • y) := by
  obtain ⟨V, hV, h1, h2⟩ := (cone_test_values_bounds hy).1 h
  have h_mem_2362 : c • y ∈ C.homogeneous_system_of_integral_extension := ((hC N n C.toCone).2.2 y hy).1 c hc |>.1
  have e := cone_test_values_smul hG hF hφ hy V hc (δ := δ)
  refine (cone_test_values_bounds h_mem_2362).2 ⟨c • V, lifted_field_basis_smul hG hC hc hV, ?_, ?_⟩ <;> rw [e] <;> assumption

private lemma exists_uniform_margin_of_is_compact (hG : PrimeFamilyEstimates) (hC : analytic_section_differentiability_condition) (hF : DifferentialExactnessHypotheses)
    {C : ConeMatrixWitness N n} {δ : ℝ} {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) {S : Set (Space_1 N)}
    (hSC : S ⊆ C.homogeneous_system_of_integral_extension) (hS : IsCompact S) (h : ∀ y ∈ S, C.effective_mordell_bound δ φ y) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.homogeneous_system_of_integral_extension → ∀ ψ, φ y - η ≤ ψ y →
      (∀ V, C.HomogeneousOppositeMap y V → mem_weight_subgroup_of_block_diagonal ψ y V ≤ mem_weight_subgroup_of_block_diagonal φ y V + η * measurable_fiber_integral_sum y V) → C.effective_mordell_bound δ ψ y := by
  obtain ⟨η, hη, exi_115⟩ := exists_uniform_open_threshold hG hC hF hφ hS (is_open_cone_region n)
    (cone_region_antitone n) (fun y hy => exists_cone_test_basis (hSC hy) (h y hy))
  refine ⟨η, hη, ?_⟩
  filter_upwards [exi_115] with y hy h_loc_14410 ψ hψ h_loc_1296
  obtain ⟨V, hV, h1, h2⟩ := hy h_loc_14410
  have h_loc_17407 : ∀ j, 0 ≤ measurable_fiber_integral_sum y (V j) := fun j => ((hG N 0).2 y h_loc_14410.1).2 (V j) |>.2.1
  have hj : ∀ j, C.gram_form_eq_quadratic_of_sum δ ψ y (V j) ≤ C.gram_form_eq_quadratic_of_sum δ φ y (V j) + η * measurable_fiber_integral_sum y (V j) := by
    intro j
    have := h_loc_1296 (V j) (by simpa using hV.2.1 j.succ)
    simp only [ConeMatrixWitness.gram_form_eq_quadratic_of_sum]; linarith
  have hsum : ∑ j, C.gram_form_eq_quadratic_of_sum δ ψ y (V j) ≤ ∑ j, C.gram_form_eq_quadratic_of_sum δ φ y (V j) + η * |∑ j, measurable_fiber_integral_sum y (V j)| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => h_loc_17407 j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  have hpos : 0 < exists_bounded_radical_certificate y ^ (n + 1) := pow_pos (radical_bound_pos_of_unit h_loc_14410.1) _
  refine ⟨V, hV, lt_of_le_of_lt hsum h1, ?_⟩
  have h2' : Real.exp (η - φ y) * exists_bounded_radical_certificate y ^ (n + 1) < sum_100 (Fin.cons y V : Fin (n + 1) → Space_1 N) := by
    have := h2; simp only [cone_test_values_1] at this; rwa [lt_div_iff₀ hpos] at this
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hpos.le) h2'

theorem auxiliary_hypothesis_holds : polynomial_elimination_auxiliary_hypothesis := by
  intro hG hC hF N n C δ hn
  refine ⟨exists_constant_analytic_differential hG hC hF δ hn, fun φ hφ => eventually_analytic_differential hG hC hF hφ,
    fun φ hφ y hy => ⟨fun c hc h => effective_mordell_bound_smul hG hC hF hφ hy hc h,
      fun V hV hneg => cone_negativity_of_opposite_map hG hC hF hφ hy hV hneg⟩,
    fun φ hφ S hSC hS h => exists_uniform_margin_of_is_compact hG hC hF hφ hSC hS h⟩

end w_arith.Hyperbolic_1
