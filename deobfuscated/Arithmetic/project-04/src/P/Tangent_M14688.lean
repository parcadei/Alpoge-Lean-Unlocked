import P.SubstitutionOfIntegralPolynomialTests_M98322
import P.EvalSmulOfHomogeneous_M19806
import P.ExistsIndependentMinor_M63188

noncomputable section

open Metric Set Filter Topology Module

namespace w_arith.Hyperbolic_1.Log_1

variable {N n : ℕ}

private def eval_matrix_linear_map {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space_1 N) :
    Space_1 R →ₗ[ℂ] Space_1 P where
  toFun := coordinate_representation_binop σ y
  map_add' c d := by
    funext l
    simp [coordinate_representation_binop, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    funext l
    simp [coordinate_representation_binop, Finset.mul_sum, mul_assoc]

private lemma eval_matrix_eq_coordinate_binop {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space_1 N) (c : Space_1 R) :
    eval_matrix_linear_map σ y c = coordinate_representation_binop σ y c := rfl

private def cone_submodule_at_point (C : Cone N n) (y : Space_1 N) : Submodule ℂ (Space_1 N) where
  carrier := {V | C.HomogeneousOppositeMap y V}
  add_mem' {V W} hV hW j := by
    have h1 : prime_factors_at_chart (C.eqn j) y ⬝ᵥ V = 0 := hV j
    have h2 : prime_factors_at_chart (C.eqn j) y ⬝ᵥ W = 0 := hW j
    show prime_factors_at_chart (C.eqn j) y ⬝ᵥ (V + W) = 0
    rw [dotProduct_add, h1, h2, add_zero]
  zero_mem' j := dotProduct_zero _
  smul_mem' a V hV j := by
    have h1 : prime_factors_at_chart (C.eqn j) y ⬝ᵥ V = 0 := hV j
    show prime_factors_at_chart (C.eqn j) y ⬝ᵥ (a • V) = 0
    rw [dotProduct_smul, h1, smul_zero]

private lemma linear_relation_of_ker_le {V W₁ W₂ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W₁]
    [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂] (f : V →ₗ[ℂ] W₁) (g : V →ₗ[ℂ] W₂)
    (h : LinearMap.ker f ≤ LinearMap.ker g) {ι : Type} [Fintype ι] (d : ι → V)
    (hg : LinearIndependent ℂ fun i => g (d i)) : LinearIndependent ℂ fun i => f (d i) := by
  rw [Fintype.linearIndependent_iff] at hg ⊢
  intro w hw
  refine hg w ?_
  have h1 : f (∑ i, w i • d i) = 0 := by
    rw [map_sum]
    simp_rw [map_smul]
    exact hw
  have h2 := LinearMap.mem_ker.mp (h (LinearMap.mem_ker.mpr h1))
  rw [map_sum] at h2
  simp_rw [map_smul] at h2
  exact h2

namespace Pair
variable (C : Pair N n)

private lemma evaluation_kernel_le {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) :
    LinearMap.ker (eval_matrix_linear_map C.value y) ≤ LinearMap.ker (eval_matrix_linear_map C.field y) := by
  intro c hc
  rw [LinearMap.mem_ker, eval_matrix_eq_coordinate_binop] at hc ⊢
  exact (C.fibre y hy).2.2.1 c hc

private lemma finrank_eval_range {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) :
    finrank ℂ (LinearMap.range (eval_matrix_linear_map C.value y)) = n + 1 := by
  have h : eval_matrix_linear_map C.value y =
      Fintype.linearCombination ℂ (Matrix.of fun i a => MvPolynomial.eval y (C.value i a)).row := by
    refine LinearMap.ext fun c => funext fun l => ?_
    rw [Fintype.linearCombination_apply, eval_matrix_eq_coordinate_binop, Finset.sum_apply]
    simp [coordinate_representation_binop, Matrix.row]
  rw [h, Fintype.range_linearCombination, ← Matrix.rank_eq_finrank_span_row]
  exact (C.fibre y hy).2.1

private lemma eval_range_le_tangent {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) :
    LinearMap.range (eval_matrix_linear_map C.field y) ≤ cone_submodule_at_point C.toCone y := by
  rintro V ⟨c, rfl⟩
  exact (C.fibre y hy).1 c

private lemma chart_kernel_finrank (hC : analytic_section_differentiability_condition) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) :
    finrank ℂ (cone_submodule_at_point C.toCone y) = n + 1 := by
  obtain ⟨-, ⟨V, hV⟩, hlo_136, -⟩ := ((hC N n C.toCone).2.2 y hy)
  have h : cone_submodule_at_point C.toCone y = Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → Space_1 N)) :=
    le_antisymm (fun W hW => hlo_136 _ hV W hW)
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => hV.2.1 a))
  rw [h, finrank_span_eq_card hV.2.2, Fintype.card_fin]

private lemma eval_range_eq_tangent {y : Space_1 N} (hy : y ∈ C.paired_bounds_of_parity_reduction) :
    LinearMap.range (eval_matrix_linear_map C.field y) = cone_submodule_at_point C.toCone y := by
  refine le_antisymm (C.eval_range_le_tangent hy.1) fun V hV => ?_
  obtain ⟨c, hc⟩ := (C.fibre y hy.1).2.2.2.2.mpr hy.2 V hV
  exact ⟨c, hc⟩

private lemma paired_bounds_of_range_le {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension)
    (h : cone_submodule_at_point C.toCone y ≤ LinearMap.range (eval_matrix_linear_map C.field y)) : y ∈ C.paired_bounds_of_parity_reduction := by
  refine ⟨hy, (C.fibre y hy).2.2.2.2.mp fun V hV => ?_⟩
  obtain ⟨c, hc⟩ := h hV
  exact ⟨c, hc⟩

private lemma ker_field_eval_le_ker_value_eval (hC : analytic_section_differentiability_condition) {y : Space_1 N} (hy : y ∈ C.paired_bounds_of_parity_reduction) :
    LinearMap.ker (eval_matrix_linear_map C.field y) ≤ LinearMap.ker (eval_matrix_linear_map C.value y) := by
  have hf := LinearMap.finrank_range_add_finrank_ker (eval_matrix_linear_map C.field y)
  have wed_100 := LinearMap.finrank_range_add_finrank_ker (eval_matrix_linear_map C.value y)
  rw [C.eval_range_eq_tangent hy, C.chart_kernel_finrank hC hy.1] at hf
  rw [C.finrank_eval_range hy.1] at wed_100
  exact (Submodule.eq_of_le_of_finrank_eq (C.evaluation_kernel_le hy.1) (by omega)).symm.le

private lemma coordinate_representation_eq_eval_euler {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) : ∃ d : Space_1 C.R,
    coordinate_representation_binop C.field y d = y ∧ coordinate_representation_binop C.value y d = fun a => MvPolynomial.eval y (C.euler a) :=
  (C.fibre y hy).2.2.2.1

private lemma coordinate_binop_cons {y : Space_1 N} {d : Space_1 C.R}
    (hd : coordinate_representation_binop C.value y d = fun a => MvPolynomial.eval y (C.euler a)) (c : Fin n → Space_1 C.R) :
    C.specialization_at_marked_point y c = fun a => coordinate_representation_binop C.value y ((Fin.cons d c : Fin (n + 1) → Space_1 C.R) a) := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a <;> simp [Pair.specialization_at_marked_point, hd]

private lemma coordinate_representation_cons {y : Space_1 N} {d : Space_1 C.R} (hd : coordinate_representation_binop C.field y d = y)
    (c : Fin n → Space_1 C.R) : (Fin.cons y fun j => coordinate_representation_binop C.field y (c j) : Fin (n + 1) → Space_1 N) =
      fun a => coordinate_representation_binop C.field y ((Fin.cons d c : Fin (n + 1) → Space_1 C.R) a) := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a <;> simp [hd]

private lemma coordinate_representation_eq_of_relations {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) {m : ℕ} (d d' : Fin m → Space_1 C.R)
    (M : Matrix (Fin m) (Fin m) ℂ) (h : ∀ a, coordinate_representation_binop C.value y (d a) = ∑ b, M a b • coordinate_representation_binop C.value y (d' b)) (a : Fin m) :
    coordinate_representation_binop C.field y (d a) = ∑ b, M a b • coordinate_representation_binop C.field y (d' b) := by
  have h1 : eval_matrix_linear_map C.value y (d a - ∑ b, M a b • d' b) = 0 := by
    rw [map_sub, map_sum]
    simp_rw [map_smul, eval_matrix_eq_coordinate_binop]
    rw [h a, sub_self]
  have h2 := LinearMap.mem_ker.mp (C.evaluation_kernel_le hy (LinearMap.mem_ker.mpr h1))
  rw [map_sub, map_sum] at h2
  simp_rw [map_smul, eval_matrix_eq_coordinate_binop] at h2
  exact sub_eq_zero.mp h2

private lemma range_eval_eq_of_specialization {y : Space_1 N} {c : Fin n → Space_1 C.R} (hc : C.Dua_100 y c) :
    Submodule.span ℂ (Set.range (C.specialization_at_marked_point y c)) = LinearMap.range (eval_matrix_linear_map C.value y) := by
  obtain ⟨d, -, hd⟩ := C.coordinate_representation_eq_eval_euler hc.1
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => ?_)) ?_
  · rw [C.coordinate_binop_cons hd]
    exact ⟨_, rfl⟩
  · rw [finrank_span_eq_card hc.2, Fintype.card_fin, C.finrank_eval_range hc.1]

private lemma exists_dual_tangent_family {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) : ∃ c, C.Dua_100 y c := by
  obtain ⟨d₀, hf, wed_100⟩ := C.coordinate_representation_eq_eval_euler hy
  have he : coordinate_representation_binop C.value y d₀ ≠ 0 := by
    intro h0
    have hk : d₀ ∈ LinearMap.ker (eval_matrix_linear_map C.value y) := h0
    have := C.evaluation_kernel_le hy hk
    rw [LinearMap.mem_ker, eval_matrix_eq_coordinate_binop, hf] at this
    exact hy.1 this
  have key : ∀ m ≤ n, ∃ c : Fin m → Space_1 C.R,
      LinearIndependent ℂ fun a => coordinate_representation_binop C.value y ((Fin.cons d₀ c : Fin (m + 1) → Space_1 C.R) a) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨Fin.elim0, ?_⟩
      have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
      refine linearIndependent_unique_iff.mpr ?_
      have h0 : ∀ i : Fin (0 + 1), (Fin.cons d₀ Fin.elim0 : Fin (0 + 1) → Space_1 C.R) i = d₀ := fun i => by
        rw [Subsingleton.elim i 0, Fin.cons_zero]
      rw [h0]
      exact he
    | succ m ih =>
      intro hm
      obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hm)
      set W := LinearMap.range (eval_matrix_linear_map C.value y)
      let v : Fin (m + 1) → W := fun a => ⟨coordinate_representation_binop C.value y ((Fin.cons d₀ c : Fin (m + 1) → Space_1 C.R) a),
        LinearMap.mem_range_self (eval_matrix_linear_map C.value y) _⟩
      have hv' : LinearIndependent ℂ v := LinearIndependent.of_comp W.subtype hc
      have hlt : m + 1 < finrank ℂ W := by rw [C.finrank_eval_range hy]; omega
      obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hv' hlt
      obtain ⟨d, hd⟩ := LinearMap.mem_range.mp x.2
      refine ⟨Fin.snoc c d, ?_⟩
      have is_unit_of_matrix_base_change := hx.map' W.subtype (Submodule.ker_subtype W)
      convert is_unit_of_matrix_base_change using 1
      funext a
      rw [Fin.cons_snoc_eq_snoc_cons]
      refine Fin.lastCases ?_ (fun i => ?_) a
      · simp [Fin.snoc_last, ← hd, eval_matrix_eq_coordinate_binop]
      · simp [Fin.snoc_castSucc, v]
  obtain ⟨c, hc⟩ := key n le_rfl
  exact ⟨c, hy, by rw [C.coordinate_binop_cons wed_100 c]; exact hc⟩

private lemma analytic_bidisc_bound {y : Space_1 N} {c : Fin n → Space_1 C.R} (hc : C.Dua_100 y c) (b : Space_1 C.R) :
    ∃ (a₀ : ℂ) (a : Fin n → ℂ), coordinate_representation_binop C.value y b = a₀ • C.specialization_at_marked_point y c 0 + ∑ j, a j • coordinate_representation_binop C.value y (c j) ∧
      coordinate_representation_binop C.field y b = a₀ • y + ∑ j, a j • coordinate_representation_binop C.field y (c j) := by
  obtain ⟨d₀, hf, wed_100⟩ := C.coordinate_representation_eq_eval_euler hc.1
  have hb : coordinate_representation_binop C.value y b ∈ Submodule.span ℂ (Set.range (C.specialization_at_marked_point y c)) := by
    rw [C.range_eval_eq_of_specialization hc]
    exact LinearMap.mem_range_self (eval_matrix_linear_map C.value y) b
  obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hb
  have com_102 : ∀ a : Fin (n + 1), coordinate_representation_binop C.value y ((fun _ => b) a) =
      ∑ b', (Matrix.of fun (_ : Fin (n + 1)) b' => l b') a b' •
        coordinate_representation_binop C.value y ((Fin.cons d₀ c : Fin (n + 1) → Space_1 C.R) b') := by
    intro a
    simp only [Matrix.of_apply]
    rw [← hl, C.coordinate_binop_cons wed_100 c]
  have h_loc_7392 := C.coordinate_representation_eq_of_relations hc.1 (fun _ => b) (Fin.cons d₀ c) _ com_102 0
  refine ⟨l 0, fun j => l j.succ, ?_, ?_⟩
  · rw [← hl, Fin.sum_univ_succ]
    simp [Pair.specialization_at_marked_point]
  · rw [h_loc_7392, Fin.sum_univ_succ]
    simp [hf]

private lemma lifted_basis_of_dual_tangent_family (hC : analytic_section_differentiability_condition) {y : Space_1 N} {c : Fin n → Space_1 C.R} (hc : C.Dua_100 y c) :
    y ∈ C.paired_bounds_of_parity_reduction ↔ C.IntegralDifferentialBasis y (Fin.cons y fun j => coordinate_representation_binop C.field y (c j)) := by
  obtain ⟨d₀, hf, wed_100⟩ := C.coordinate_representation_eq_eval_euler hc.1
  rw [C.coordinate_representation_cons hf c]
  constructor
  · intro hi
    refine ⟨hc.1, fun a => C.eval_range_le_tangent hc.1 (LinearMap.mem_range_self _ _), ?_⟩
    have hli := hc.2
    rw [C.coordinate_binop_cons wed_100 c] at hli
    exact linear_relation_of_ker_le (eval_matrix_linear_map C.field y) (eval_matrix_linear_map C.value y) (C.ker_field_eval_le_ker_value_eval hC hi)
      (Fin.cons d₀ c) hli
  · intro hF
    apply C.paired_bounds_of_range_le hc.1
    have hle : Submodule.span ℂ (Set.range fun a => coordinate_representation_binop C.field y ((Fin.cons d₀ c : Fin (n + 1) → Space_1 C.R) a))
        ≤ cone_submodule_at_point C.toCone y := Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => hF.2.1 a)
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by
      rw [finrank_span_eq_card hF.2.2, Fintype.card_fin, C.chart_kernel_finrank hC hc.1])
    rw [← heq]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => LinearMap.mem_range_self (eval_matrix_linear_map C.field y) _)

private lemma smul_mem_parity_reduction (hC : analytic_section_differentiability_condition) {y : Space_1 N} (hy : y ∈ C.paired_bounds_of_parity_reduction) {a : ℂ} (ha : a ≠ 0) :
    a • y ∈ C.paired_bounds_of_parity_reduction := by
  have hs := ((hC N n C.toCone).2.2 y hy.1).1
  have hay : a • y ∈ C.homogeneous_system_of_integral_extension := (hs a ha).1
  apply C.paired_bounds_of_range_le hay
  intro V hV
  have h_loc_11731 : C.HomogeneousOppositeMap y V := by
    have := ((hC N n C.toCone).2.2 (a • y) hay).1 a⁻¹ (inv_ne_zero ha)
    have h2 := this.2 V hV
    rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h2
  have hmem : V ∈ LinearMap.range (eval_matrix_linear_map C.field y) := by
    rw [C.eval_range_eq_tangent hy]
    exact h_loc_11731
  obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hmem
  refine ⟨(a ^ C.e)⁻¹ • c, ?_⟩
  funext l
  have ten_101 : a ^ C.e ≠ 0 := pow_ne_zero _ ha
  simp only [eval_matrix_eq_coordinate_binop, coordinate_representation_binop, Pi.smul_apply, smul_eq_mul,
    w_arith.Hyperbolic_1.AnalyticMaps.eval_smul_of_homogeneous (C.degrees.1 _ l)]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

private lemma continuous_inner_product_bound {k M : ℕ} : Continuous (sum_100 : (Fin k → Space_1 M) → ℝ) := by
  unfold sum_100
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun B : Fin k → Space_1 M => star (B a) ⬝ᵥ B b
  exact (continuous_apply a).star.dotProduct (continuous_apply b)

private lemma continuous_complex_coordinate_function {M : ℕ} : Continuous (exists_bounded_radical_certificate : Space_1 M → ℝ) := by
  unfold exists_bounded_radical_certificate
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

private lemma radical_bound_pos_of_unit {M : ℕ} {y : Space_1 M} (hy : y ≠ 0) : 0 < exists_bounded_radical_certificate y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  unfold exists_bounded_radical_certificate
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma continuous_coordinate_binop_left {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (c : Space_1 R) :
    Continuous fun y : Space_1 N => coordinate_representation_binop σ y c := by
  unfold coordinate_representation_binop
  exact continuous_pi fun l => continuous_finsetSum _ fun i _ =>
    continuous_const.mul (MvPolynomial.continuous_eval _)

private lemma continuous_marked_specialization (c : Fin n → Space_1 C.R) : Continuous fun x => C.specialization_at_marked_point x c := by
  refine continuous_pi fun a => ?_
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [Pair.specialization_at_marked_point, Fin.cons_zero]
    exact continuous_pi fun l => MvPolynomial.continuous_eval _
  · simp only [Pair.specialization_at_marked_point, Fin.cons_succ]
    exact continuous_coordinate_binop_left _ _

private lemma coordinate_frame_cons (c : Fin n → Space_1 C.R) :
    Continuous fun x => (Fin.cons x fun j => coordinate_representation_binop C.field x (c j) : Fin (n + 1) → Space_1 N) := by
  refine continuous_pi fun a => ?_
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [Fin.cons_zero]
    exact continuous_id'
  · simpa using continuous_coordinate_binop_left C.field (c j)

private lemma exists_local_analytic_bound (hG : PrimeFamilyEstimates) (hC : analytic_section_differentiability_condition) {y : Space_1 N} (hy : y ∈ C.paired_bounds_of_parity_reduction) :
    ∃ A, ∀ᶠ x in 𝓝[C.homogeneous_system_of_integral_extension] y, C.has_analytic_bound x A := by
  obtain ⟨c, hc⟩ := C.exists_dual_tangent_family hy.1
  set F : Space_1 N → Fin (n + 1) → Space_1 N := fun x => Fin.cons x fun j => coordinate_representation_binop C.field x (c j)
  have hFc : Continuous F := C.coordinate_frame_cons c
  have hVc : Continuous fun x => C.specialization_at_marked_point x c := C.continuous_marked_specialization c
  have hq : Continuous fun x => exists_bounded_radical_certificate x ^ ((n + 1) * C.k) * sum_100 (F x) :=
    (continuous_complex_coordinate_function.pow _).mul (continuous_inner_product_bound.comp hFc)
  have h_lt_369 : 0 < sum_100 (F y) := ((hG N (n + 1)).1 (F y)).2.1.mpr ((C.lifted_basis_of_dual_tangent_family hC hc).mp hy).2.2
  have h_loc_11731 : 0 < sum_100 (C.specialization_at_marked_point y c) := ((hG C.P (n + 1)).1 _).2.1.mpr hc.2
  have hny : 0 < exists_bounded_radical_certificate y := radical_bound_pos_of_unit hy.1.1
  set g := sum_100 (C.specialization_at_marked_point y c)
  set q := exists_bounded_radical_certificate y ^ ((n + 1) * C.k) * sum_100 (F y)
  have h_mem_1226 : 0 < q := mul_pos (pow_pos hny _) h_lt_369
  refine ⟨Real.log (2 * (|g| + 1) / q), ?_⟩
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (Real.log (2 * (|g| + 1) / q)) = 2 * (|g| + 1) / q := Real.exp_log (by positivity)
  have h1 : ∀ᶠ x in 𝓝 y, 0 < sum_100 (C.specialization_at_marked_point x c) :=
    continuousAt_const.eventually_lt (continuous_inner_product_bound.comp hVc).continuousAt h_loc_11731
  have h2 : ∀ᶠ x in 𝓝 y, sum_100 (C.specialization_at_marked_point x c) <
      Real.exp (Real.log (2 * (|g| + 1) / q)) * (exists_bounded_radical_certificate x ^ ((n + 1) * C.k) * sum_100 (F x)) := by
    refine (continuous_inner_product_bound.comp hVc).continuousAt.eventually_lt (continuousAt_const.mul hq.continuousAt) ?_
    show g < Real.exp (Real.log (2 * (|g| + 1) / q)) * q
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, div_mul_cancel₀ _ h_mem_1226.ne']
    linarith [le_abs_self g]
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2] with x hx h1x h_le_8449
  intro b
  obtain ⟨d, transformed_vector_eigenvalue, h_loc_17015⟩ := C.coordinate_representation_eq_eval_euler hx
  have hbx : C.Dua_100 x c := ⟨hx, ((hG C.P (n + 1)).1 _).2.1.mp h1x⟩
  have hmem : ∀ a, C.specialization_at_marked_point x b a ∈ Submodule.span ℂ (Set.range (C.specialization_at_marked_point x c)) := by
    intro a
    rw [C.range_eval_eq_of_specialization hbx, C.coordinate_binop_cons h_loc_17015 b]
    exact LinearMap.mem_range_self _ _
  choose M hM using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hmem a)
  have com_102 : C.specialization_at_marked_point x b = fun a => ∑ e, M a e • C.specialization_at_marked_point x c e := funext fun a => (hM a).symm
  have h_loc_7392 : (Fin.cons x fun j => coordinate_representation_binop C.field x (b j) : Fin (n + 1) → Space_1 N) =
      fun a => ∑ e, M a e • F x e := by
    have hF' : F x = fun a => coordinate_representation_binop C.field x ((Fin.cons d c : Fin (n + 1) → Space_1 C.R) a) :=
      C.coordinate_representation_cons transformed_vector_eigenvalue c
    rw [C.coordinate_representation_cons transformed_vector_eigenvalue b, hF']
    funext a
    refine C.coordinate_representation_eq_of_relations hx _ _ M (fun a' => ?_) a
    have h := hM a'
    rw [C.coordinate_binop_cons h_loc_17015 b, C.coordinate_binop_cons h_loc_17015 c] at h
    exact h.symm
  rw [com_102, h_loc_7392, ((hG C.P (n + 1)).1 _).2.2 M, ((hG N (n + 1)).1 _).2.2 M]
  calc ‖Matrix.det M‖ ^ 2 * sum_100 (C.specialization_at_marked_point x c)
      ≤ ‖Matrix.det M‖ ^ 2 * (Real.exp (Real.log (2 * (|g| + 1) / q)) * (exists_bounded_radical_certificate x ^ ((n + 1) * C.k) * sum_100 (F x))) :=
        mul_le_mul_of_nonneg_left h_le_8449.le (by positivity)
    _ = _ := by ring

private lemma analytic_at_det_1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}
    {M : E → Matrix (Fin k) (Fin k) ℂ} {t₀ : E} (hM : ∀ a b, AnalyticAt ℂ (fun t => M t a b) t₀) :
    AnalyticAt ℂ (fun t => (M t).det) t₀ := by
  simp only [Matrix.det_apply']
  exact Finset.univ.analyticAt_fun_sum fun σ _ => analyticAt_const.mul
    (Finset.univ.analyticAt_fun_prod fun i _ => hM _ _)

private lemma analytic_at_inverse_entry {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}
    {M : E → Matrix (Fin k) (Fin k) ℂ} {t₀ : E} (hM : ∀ a b, AnalyticAt ℂ (fun t => M t a b) t₀)
    (h₀ : (M t₀).det ≠ 0) (a b : Fin k) : AnalyticAt ℂ (fun t => (M t)⁻¹ a b) t₀ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((analytic_at_det_1 hM).inv h₀).mul (analytic_at_det_1 fun i j => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact analyticAt_const
  · exact hM i j

private lemma exists_analytic_first_jet_coordinates (hC : analytic_section_differentiability_condition) (χ : Space_1 n → Space_1 N) (t₀ : Space_1 n)
    (hχ : AnalyticAt ℂ χ t₀) (hy : χ t₀ ∈ C.paired_bounds_of_parity_reduction) (hF : ∀ᶠ t in 𝓝 t₀, C.IntegralDifferentialBasis (χ t) (first_jet_vectors χ t)) :
    ∃ c : Space_1 n → Fin n → Space_1 C.R, AnalyticAt ℂ c t₀ ∧
      ∀ᶠ t in 𝓝 t₀, C.Dua_100 (χ t) (c t) ∧ ∀ j, coordinate_representation_binop C.field (χ t) (c t j) = fderiv ℂ χ t (drop_nonpos_of_zero_direction j) := by
  have hF₀ : C.IntegralDifferentialBasis (χ t₀) (first_jet_vectors χ t₀) := hF.self_of_nhds
  have exi_115 : ∀ p : MvPolynomial (Fin N) ℂ, AnalyticAt ℂ (fun t => MvPolynomial.eval (χ t) p) t₀ :=
    fun p => (AnalyticMaps.analytic_at_mv_polynomial_eval_1 p (χ t₀)).comp hχ
  have hcs : ∀ a, ∃ d : Space_1 C.R, coordinate_representation_binop C.field (χ t₀) d = first_jet_vectors χ t₀ a := by
    intro a
    have hmem : first_jet_vectors χ t₀ a ∈ cone_submodule_at_point C.toCone (χ t₀) := hF₀.2.1 a
    rw [← C.eval_range_eq_tangent hy] at hmem
    obtain ⟨d, hd⟩ := LinearMap.mem_range.1 hmem
    exact ⟨d, hd⟩
  choose cs hcs using hcs
  set B : Space_1 n → Fin (n + 1) → Space_1 N := fun t a => coordinate_representation_binop C.field (χ t) (cs a) with hB
  have hB₀ : B t₀ = first_jet_vectors χ t₀ := funext hcs
  obtain ⟨β, hβ⟩ := PolynomialFamily.exi_129 (B t₀) (hB₀ ▸ hF₀.2.2)
  set M : Space_1 n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun t => Matrix.of fun a b => B t a (β b) with hM
  have h_lt_686 : ∀ a b, AnalyticAt ℂ (fun t => M t a b) t₀ := by
    intro a b
    simp only [hM, hB, Matrix.of_apply, coordinate_representation_binop]
    exact Finset.univ.analyticAt_fun_sum fun i _ => analyticAt_const.mul (exi_115 _)
  have dif_105 : ∀ᶠ t in 𝓝 t₀, (M t).det ≠ 0 := (analytic_at_det_1 h_lt_686).continuousAt.eventually_ne hβ
  set w : Fin n → Space_1 n → Fin (n + 1) → ℂ := fun j t b => fderiv ℂ χ t (drop_nonpos_of_zero_direction j) (β b) with hw
  have hwa : ∀ j b, AnalyticAt ℂ (fun t => w j t b) t₀ := by
    intro j b
    have h1 : AnalyticAt ℂ (fun t => fderiv ℂ χ t (drop_nonpos_of_zero_direction j)) t₀ :=
      ((ContinuousLinearMap.apply ℂ (Space_1 N) (drop_nonpos_of_zero_direction j)).analyticAt _).comp hχ.fderiv
    exact analyticAt_pi_iff.1 h1 (β b)
  set m : Fin n → Space_1 n → Fin (n + 1) → ℂ := fun j t => Matrix.vecMul (w j t) (M t)⁻¹ with hm
  refine ⟨fun t j => ∑ a, m j t a • cs a, ?_, ?_⟩
  · refine analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.2 fun i => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hm, Matrix.vecMul, dotProduct]
    exact Finset.univ.analyticAt_fun_sum fun a _ => (Finset.univ.analyticAt_fun_sum fun b _ =>
      (hwa j b).mul (analytic_at_inverse_entry h_lt_686 hβ b a)).mul analyticAt_const
  · filter_upwards [hF, dif_105] with t h_loc_6618 hdt
    have exists_ad_nilpotent_eigenvector_of_row_pairings : χ t ∈ C.homogeneous_system_of_integral_extension := h_loc_6618.1
    have hli : LinearIndependent ℂ (B t) := PolynomialFamily.linear_independent_of_eval_det_ne_zero (B t) β hdt
    have hlo_136 : Submodule.span ℂ (Set.range (B t)) = cone_submodule_at_point C.toCone (χ t) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        exact C.eval_range_le_tangent exists_ad_nilpotent_eigenvector_of_row_pairings (LinearMap.mem_range_self _ _)
      · rw [finrank_span_eq_card hli, Fintype.card_fin, C.chart_kernel_finrank hC exists_ad_nilpotent_eigenvector_of_row_pairings]
    have h_loc_7392 : ∀ j, coordinate_representation_binop C.field (χ t) (∑ a, m j t a • cs a) = fderiv ℂ χ t (drop_nonpos_of_zero_direction j) := by
      intro j
      have hmem : fderiv ℂ χ t (drop_nonpos_of_zero_direction j) ∈ Submodule.span ℂ (Set.range (B t)) := by
        rw [hlo_136]
        have h1 := h_loc_6618.2.1 j.succ
        simp only [first_jet_vectors, Fin.cons_succ] at h1
        exact h1
      obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
      have h_le_8841 : Matrix.vecMul g (M t) = w j t := by
        funext b
        have h1 := congrFun hg (β b)
        simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, hM, hw] using h1
      have hgm : m j t = g := by
        simp only [hm]
        rw [← h_le_8841, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdt), Matrix.vecMul_one]
      rw [← eval_matrix_eq_coordinate_binop, map_sum]
      simp only [map_smul, eval_matrix_eq_coordinate_binop]
      rw [hgm]
      exact hg
    refine ⟨⟨exists_ad_nilpotent_eigenvector_of_row_pairings, ?_⟩, h_loc_7392⟩
    obtain ⟨d, hd₁, hd₂⟩ := C.coordinate_representation_eq_eval_euler exists_ad_nilpotent_eigenvector_of_row_pairings
    rw [C.coordinate_binop_cons hd₂]
    have h2 := C.coordinate_representation_cons hd₁ (fun j => ∑ a, m j t a • cs a)
    have h3 : (Fin.cons (χ t) fun j => coordinate_representation_binop C.field (χ t) (∑ a, m j t a • cs a) : Fin (n + 1) → Space_1 N) =
        first_jet_vectors χ t := by
      simp only [h_loc_7392]
      rfl
    rw [h3] at h2
    exact linear_relation_of_ker_le (eval_matrix_linear_map C.value (χ t)) (eval_matrix_linear_map C.field (χ t)) (C.evaluation_kernel_le exists_ad_nilpotent_eigenvector_of_row_pairings)
      (Fin.cons d (fun j => ∑ a, m j t a • cs a) : Fin (n + 1) → Space_1 C.R) (h2 ▸ h_loc_6618.2.2)

end Pair

theorem structural_condition_holds : dual_tangent_criterion_of_prime_estimates := by
  intro hG hC N n C y hy
  refine ⟨C.exists_dual_tangent_family hy, fun c hc => ⟨C.analytic_bidisc_bound hc, C.lifted_basis_of_dual_tangent_family hC hc⟩,
    fun hi => ⟨fun a ha => C.smul_mem_parity_reduction hC hi ha, C.exists_local_analytic_bound hG hC hi⟩, ?_⟩
  intro χ t₀ hχ h0 hi hF
  exact C.exists_analytic_first_jet_coordinates hC χ t₀ hχ (h0 ▸ hi) hF

end w_arith.Hyperbolic_1.Log_1
