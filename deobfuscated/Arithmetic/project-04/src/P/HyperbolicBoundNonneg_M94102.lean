import P.SubstitutionOfIntegralPolynomialTests_M98322
import P.CircleAverageAffineCombination_M64980

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.Log_1

open w_arith.Hyperbolic_1.DifferentialIntegration.basic_condition.MeromorphicExtension

private theorem hyperbolic_bound_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem continuous_complex_coordinate_function {ι : Type} [Fintype ι] : Continuous fun v : ι → ℂ => exists_bounded_radical_certificate v := by
  unfold exists_bounded_radical_certificate; fun_prop

private theorem continuous_inner_product_bound {N k : ℕ} : Continuous fun B : Fin k → Space_1 N => sum_100 B := by
  unfold sum_100
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_matrix fun a b => ?_
  simp only [Matrix.of_apply, dotProduct]
  fun_prop

private theorem cont_diff_radical_certificate {ι : Type} [Fintype ι] : ContDiff ℝ ∞ (fun y : ι → ℂ => exists_bounded_radical_certificate y) := by
  unfold exists_bounded_radical_certificate
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem radical_bound_pos_of_unit {ι : Type} [Fintype ι] {y : ι → ℂ} (hy : y ≠ 0) : 0 < exists_bounded_radical_certificate y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have hi' : y i ≠ 0 := by simpa using hi
  unfold exists_bounded_radical_certificate
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi') 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private theorem analytic_at_apply {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → ι → E} {z : ℂ} (hf : AnalyticAt ℂ f z) (i : ι) : AnalyticAt ℂ (fun w => f w i) z :=
  analyticAt_pi_iff.1 hf i

private theorem analytic_at_mv_polynomial_eval_1 {N : ℕ} {X : ℂ → Space_1 N} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (Q : MvPolynomial (Fin N) ℂ) : AnalyticAt ℂ (fun w => MvPolynomial.eval (X w) Q) z := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (analytic_at_apply hX i)

private theorem analytic_at_coefficient_det {N k : ℕ} {B : ℂ → Fin k → Space_1 N} {z : ℂ} (hB : AnalyticAt ℂ B z)
    (α : Fin k → Fin N) : AnalyticAt ℂ (fun w => row_100 (B w) α) z := by
  have h : (fun w => row_100 (B w) α) =
      fun w => ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℂ) * ∏ i, B w (σ i) (α i) := by
    funext w
    simp [row_100, Matrix.det_apply']
  rw [h]
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => ?_)
  exact analytic_at_apply (analytic_at_apply hB (σ i)) (α i)

private theorem analytic_at_specialization {N n : ℕ} (C : Pair N n) {X : ℂ → Space_1 N} {c : ℂ → Fin n → Space_1 C.R}
    {z : ℂ} (hX : AnalyticAt ℂ X z) (hc : AnalyticAt ℂ c z) : AnalyticAt ℂ (fun w => C.specialization_at_marked_point (X w) (c w)) z := by
  refine AnalyticAt.pi fun b => ?_
  cases b using Fin.cases with
  | zero =>
    simp only [Pair.specialization_at_marked_point, Fin.cons_zero]
    exact AnalyticAt.pi fun a => analytic_at_mv_polynomial_eval_1 hX _
  | succ j =>
    simp only [Pair.specialization_at_marked_point, Fin.cons_succ]
    exact AnalyticAt.pi fun l => Finset.analyticAt_fun_sum _ fun i _ =>
      (analytic_at_apply (analytic_at_apply hc j) i).mul (analytic_at_mv_polynomial_eval_1 hX _)

private theorem analytic_disk_estimate (hL : matrix_analyticity_hypothesis) (hD : analytic_differential_hypothesis_1) (hG : PrimeFamilyEstimates) {N : ℕ}
    {w : ℂ → Space_1 N} (hw : AnalyticOnNhd ℂ w (closedBall 0 1)) (eva_108 : ∀ z ∈ closedBall (0 : ℂ) 1, w z ≠ 0) :
    Real.log (exists_bounded_radical_certificate (w 0)) ≤ Real.circleAverage (fun z => Real.log (exists_bounded_radical_certificate (w z))) 0 1 := by
  have hf : ∀ y : Space_1 N, y ≠ 0 → ContDiffAt ℝ 2 (fun y : Space_1 N => Real.log (exists_bounded_radical_certificate y)) y := fun y hy =>
    (cont_diff_radical_certificate.contDiffAt.of_le (by norm_cast)).log (radical_bound_pos_of_unit hy).ne'
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun z => Real.log (exists_bounded_radical_certificate (w z))) z := fun z hz =>
    (hf (w z) (eva_108 z hz)).comp z ((hw z hz).contDiffAt.restrict_scalars ℝ)
  have h_loc_11381 := hD.1 _ hu
  have hint : 0 ≤ ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) *
      mem_weight_subgroup_of_block_diagonal (fun z => Real.log (exists_bounded_radical_certificate (w z))) z 1 := by
    refine setIntegral_nonneg measurableSet_ball fun z hz => ?_
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have h_loc_1296 : mem_weight_subgroup_of_block_diagonal (fun z => Real.log (exists_bounded_radical_certificate (w z))) z 1 =
        mem_weight_subgroup_of_block_diagonal (fun y : Space_1 N => Real.log (exists_bounded_radical_certificate y)) (w z) (fderiv ℂ w z 1) :=
      hL.2.1 ℂ (Space_1 N) (fun y => Real.log (exists_bounded_radical_certificate y)) w z 1 (hf (w z) (eva_108 z hz')) (hw z hz')
    have h_loc_17407 := ((hG N 0).2 (w z) (eva_108 z hz')).2 (fderiv ℂ w z 1)
    have exh_100 : 0 ≤ -Real.log ‖z‖ :=
      neg_nonneg.2 (Real.log_nonpos (norm_nonneg z) (by simpa using (mem_ball_zero_iff.1 hz).le))
    rw [h_loc_1296, h_loc_17407.1]
    exact mul_nonneg (mul_nonneg (by positivity) exh_100) h_loc_17407.2.1
  linarith

private theorem log_inner_bound_at_center (hL : matrix_analyticity_hypothesis) (hD : analytic_differential_hypothesis_1) (hG : PrimeFamilyEstimates) {N k : ℕ}
    {B : ℂ → Fin k → Space_1 N} (hB : AnalyticOnNhd ℂ B (closedBall 0 1))
    (eva_108 : ∀ z ∈ closedBall (0 : ℂ) 1, LinearIndependent ℂ (B z)) :
    Real.log (sum_100 (B 0)) ≤ Real.circleAverage (fun z => Real.log (sum_100 (B z))) 0 1 := by
  set eqv := Fintype.equivFin (Fin k → Fin N)
  set w : ℂ → Space_1 (Fintype.card (Fin k → Fin N)) := fun z β => row_100 (B z) (eqv.symm β)
  have h_loc_3952 : ∀ z, (k.factorial : ℝ) * sum_100 (B z) = exists_bounded_radical_certificate (w z) := fun z => by
    have h_loc_16538 : exists_bounded_radical_certificate (w z) = exists_bounded_radical_certificate (row_100 (B z)) := by
      unfold exists_bounded_radical_certificate
      exact Fintype.sum_equiv eqv.symm _ _ fun β => rfl
    rw [h_loc_16538]
    exact ((hG N k).1 (B z)).1
  have hpos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < sum_100 (B z) := fun z hz => ((hG N k).1 (B z)).2.1.2 (eva_108 z hz)
  have hfac : (0 : ℝ) < k.factorial := by positivity
  have hw : AnalyticOnNhd ℂ w (closedBall 0 1) := fun z hz =>
    AnalyticAt.pi fun β => analytic_at_coefficient_det (hB z hz) _
  have h_loc_10126 : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < exists_bounded_radical_certificate (w z) := fun z hz => by
    rw [← h_loc_3952 z]
    exact mul_pos hfac (hpos z hz)
  have h_loc_7145 : ∀ z ∈ closedBall (0 : ℂ) 1, w z ≠ 0 := fun z hz h => by
    have h1 := h_loc_10126 z hz
    rw [h] at h1
    simp [exists_bounded_radical_certificate] at h1
  have exh_100 : ∀ z ∈ closedBall (0 : ℂ) 1,
      Real.log (sum_100 (B z)) = Real.log (exists_bounded_radical_certificate (w z)) - Real.log k.factorial := fun z hz => by
    rw [← h_loc_3952 z, Real.log_mul hfac.ne' (hpos z hz).ne']
    ring
  have hcont : ContinuousOn (fun z => Real.log (exists_bounded_radical_certificate (w z))) (sphere 0 1) := fun z hz =>
    have hz' : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    ((cont_diff_radical_certificate.continuous.continuousAt.comp (hw z hz').continuousAt).log (h_loc_10126 z hz').ne').continuousWithinAt
  have key := analytic_disk_estimate hL hD hG hw h_loc_7145
  rw [exh_100 0 (by simp), Real.circleAverage_congr_sphere (f₂ := fun z => Real.log (exists_bounded_radical_certificate (w z)) - Real.log k.factorial)
    (fun z hz => exh_100 z (sphere_subset_closedBall (by simpa using hz))),
    Real.circleAverage_fun_sub (hcont.circleIntegrable zero_le_one) (circleIntegrable_const _ _ _),
    Real.circleAverage_const]
  linarith

private theorem analytic_at_coordinate_contraction {N k P : ℕ} (l : Fin N → (Fin k → Fin P) → ℂ) {X : ℂ → Space_1 N}
    {B : ℂ → Fin k → Space_1 P} {z : ℂ} (hX : AnalyticAt ℂ X z) (hB : AnalyticAt ℂ B z) :
    AnalyticAt ℂ (fun w => conjugate_dual_list_criterion l (X w) (B w)) z := by
  unfold conjugate_dual_list_criterion
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun α _ => ?_
  exact analyticAt_const.mul ((analytic_at_apply hX i).mul (analytic_at_coefficient_det hB α))

private theorem eval_smul_of_homogeneous_ternary {N e : ℕ} {Q : MvPolynomial (Fin N) ℂ} (hQ : Q.IsHomogeneous e)
    (c : ℂ) (y : Space_1 N) : MvPolynomial.eval (c • y) Q = c ^ e * MvPolynomial.eval y Q := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : e = ∑ i, d i := by
    rw [hQ.degree_eq_sum_deg_support hd]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simpa using hi
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← exists_weighted_homogeneous_monic_relation]
  ring

private theorem quadratic_value_smul_eq_sq_mul {N : ℕ} (c : ℂ) (y : Space_1 N) : exists_bounded_radical_certificate (c • y) = ‖c‖ ^ 2 * exists_bounded_radical_certificate y := by
  simp only [exists_bounded_radical_certificate, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem tangent_minor_eq_one {M n : ℕ} {C : Pair (M + 1) n} {Z : SeparatingFormFamily n} (u : ConePolynomialData C Z) {p : Space_1 n × ℂ}
    (hp : p ∈ Z.homogeneous_system_of_integral_extension) : Z.tangent_minor_cross_identity u.num 1 p 0 = 1 := by
  have h := hp.2
  simp only [SeparatingFormFamily.tangent_minor_cross_identity, u.num_zero, eval_nested_mv_polynomial]
  rw [Polynomial.eval₂_C, map_pow]
  exact div_self (pow_ne_zero _ h)

private theorem derivation_det_linear_combination {N k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (F : Fin k → Space_1 N) (α : Fin k → Fin N) :
    row_100 (fun a => ∑ b, A a b • F b) α = A.det * row_100 F α := by
  unfold row_100
  rw [← Matrix.det_mul]
  congr 1
  ext a c
  simp [Matrix.mul_apply, Finset.sum_apply]

private theorem conjugate_dual_linear_combination {N k P : ℕ} (l : Fin N → (Fin k → Fin P) → ℂ) (y : Space_1 N)
    (A : Matrix (Fin k) (Fin k) ℂ) (F : Fin k → Space_1 P) :
    conjugate_dual_list_criterion l y (fun a => ∑ b, A a b • F b) = A.det * conjugate_dual_list_criterion l y F := by
  simp only [conjugate_dual_list_criterion, derivation_det_linear_combination, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem dual_list_smul {N k P : ℕ} (l : Fin N → (Fin k → Fin P) → ℂ) (c : ℂ) (y : Space_1 N)
    (F : Fin k → Space_1 P) : conjugate_dual_list_criterion l (c • y) F = c * conjugate_dual_list_criterion l y F := by
  simp only [conjugate_dual_list_criterion, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem radical_certificate_of_tangent_identity (hG : PrimeFamilyEstimates) (hPL : analytic_derivative_condition_3) {M n : ℕ} {C : Pair (M + 1) n} {Z : SeparatingFormFamily n}
    (u : ConePolynomialData C Z) {Int_101 : ℝ}
    (hBc : ∀ p ∈ Z.homogeneous_system_of_integral_extension, ∀ W, W = C.specialization_at_marked_point (Z.tangent_minor_cross_identity u.num 1 p) (fun j => Z.tangent_minor_cross_identity (u.lift j) 1 p) →
      exists_bounded_radical_certificate (Z.tangent_minor_cross_identity u.num 1 p) * sum_100 W ≤ Int_101 * (‖conjugate_dual_list_criterion u.coeff (Z.tangent_minor_cross_identity u.num 1 p) W‖ ^ 2 * (1 + exists_bounded_radical_certificate p.1)) ∧
      ‖conjugate_dual_list_criterion u.coeff (Z.tangent_minor_cross_identity u.num 1 p) W‖ ^ 2 * (1 + exists_bounded_radical_certificate p.1) ≤ Int_101 * (exists_bounded_radical_certificate (Z.tangent_minor_cross_identity u.num 1 p) * sum_100 W))
    {y : Space_1 (M + 1)} {c : Fin n → Space_1 C.R} (hy : C.Dua_100 y c) {q : Space_1 n × ℂ}
    (hq : q ∈ Z.homogeneous_system_of_integral_extension) (polynomial_descent_of_dehomogenization : y = y 0 • Z.tangent_minor_cross_identity u.num 1 q) :
    exists_bounded_radical_certificate y * sum_100 (C.specialization_at_marked_point y c) ≤ Int_101 * (‖conjugate_dual_list_criterion u.coeff y (C.specialization_at_marked_point y c)‖ ^ 2 * (1 + exists_bounded_radical_certificate q.1)) ∧
      ‖conjugate_dual_list_criterion u.coeff y (C.specialization_at_marked_point y c)‖ ^ 2 * (1 + exists_bounded_radical_certificate q.1) ≤ Int_101 * (exists_bounded_radical_certificate y * sum_100 (C.specialization_at_marked_point y c)) := by
  obtain ⟨hyp, -⟩ := hy
  set x := Z.tangent_minor_cross_identity u.num 1 q with h_arg_1444
  set L : Fin n → Space_1 C.R := fun j => Z.tangent_minor_cross_identity (u.lift j) 1 q with h_loc_21268
  set F := C.specialization_at_marked_point x L with h_loc_13165
  have hxb : C.Dua_100 x L := (u.basis q hq).2
  have hl : y 0 ≠ 0 := fun h => hyp.1 (by rw [polynomial_descent_of_dehomogenization, h, zero_smul])
  have aev_102 : ∀ {d : ℕ} {Q : MvPolynomial (Fin (M + 1)) ℂ}, Q.IsHomogeneous d →
      MvPolynomial.eval y Q = y 0 ^ d * MvPolynomial.eval x Q := fun hQ => by
    rw [show MvPolynomial.eval y _ = MvPolynomial.eval (y 0 • x) _ from congrArg (MvPolynomial.eval · _) polynomial_descent_of_dehomogenization]
    exact eval_smul_of_homogeneous_ternary hQ _ _
  have hF0 : F 0 = fun a => MvPolynomial.eval x (C.euler a) := by simp [h_loc_13165, Pair.specialization_at_marked_point]
  have h_loc_21547 : ∀ b, coordinate_representation_binop C.value x b ∈ Submodule.span ℂ (Set.range F) := by
    intro b
    obtain ⟨a₀, a, h1, -⟩ := ((hPL _ _ C x hxb.1).2.1 L hxb).1 b
    rw [h1]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, ?_⟩))
    simp [h_loc_13165, h_loc_21268, Pair.specialization_at_marked_point]
  have hlo_136 : ∀ b, C.specialization_at_marked_point y c b ∈ Submodule.span ℂ (Set.range F) := by
    intro b
    cases b using Fin.cases with
    | zero =>
      have h : C.specialization_at_marked_point y c 0 = y 0 ^ (C.k + 1) • F 0 := by
        rw [hF0]; funext a; simp [Pair.specialization_at_marked_point, aev_102 (C.degrees.2.2 a)]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    | succ j =>
      have h : C.specialization_at_marked_point y c j.succ = y 0 ^ (C.e + C.k) • coordinate_representation_binop C.value x (c j) := by
        funext l
        simp only [Pair.specialization_at_marked_point, Fin.cons_succ, coordinate_representation_binop, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [aev_102 (C.degrees.2.1 i l)]; ring
      rw [h]
      exact Submodule.smul_mem _ _ (h_loc_21547 _)
  choose A hA using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hlo_136 a)
  have hB : C.specialization_at_marked_point y c = fun a => ∑ b, A a b • F b := funext fun a => (hA a).symm
  have h_loc_3952 : sum_100 (C.specialization_at_marked_point y c) = ‖(Matrix.of A).det‖ ^ 2 * sum_100 F := by
    rw [hB]
    exact ((hG C.P (n + 1)).1 F).2.2 (Matrix.of A)
  have h_loc_7251 : conjugate_dual_list_criterion u.coeff y (C.specialization_at_marked_point y c) = (Matrix.of A).det * (y 0 * conjugate_dual_list_criterion u.coeff x F) := by
    have h := conjugate_dual_linear_combination u.coeff y (Matrix.of A) F
    simp only [Matrix.of_apply] at h
    rw [hB, h]
    congr 1
    rw [← dual_list_smul, ← polynomial_descent_of_dehomogenization]
  have hn : exists_bounded_radical_certificate y = ‖y 0‖ ^ 2 * exists_bounded_radical_certificate x := by
    calc exists_bounded_radical_certificate y = exists_bounded_radical_certificate (y 0 • x) := congrArg exists_bounded_radical_certificate polynomial_descent_of_dehomogenization
      _ = _ := quadratic_value_smul_eq_sq_mul _ _
  obtain ⟨h1, h2⟩ := hBc q hq F rfl
  have hP : ‖conjugate_dual_list_criterion u.coeff y (C.specialization_at_marked_point y c)‖ ^ 2 =
      (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * ‖conjugate_dual_list_criterion u.coeff x F‖ ^ 2 := by
    rw [h_loc_7251, norm_mul, norm_mul]
    ring
  have hL : 0 ≤ ‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2 := by positivity
  constructor
  · calc exists_bounded_radical_certificate y * sum_100 (C.specialization_at_marked_point y c) = (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (exists_bounded_radical_certificate x * sum_100 F) := by
          rw [hn, h_loc_3952]; ring
      _ ≤ (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (Int_101 * (‖conjugate_dual_list_criterion u.coeff x F‖ ^ 2 * (1 + exists_bounded_radical_certificate q.1))) :=
        mul_le_mul_of_nonneg_left h1 hL
      _ = Int_101 * (‖conjugate_dual_list_criterion u.coeff y (C.specialization_at_marked_point y c)‖ ^ 2 * (1 + exists_bounded_radical_certificate q.1)) := by rw [hP]; ring
  · calc ‖conjugate_dual_list_criterion u.coeff y (C.specialization_at_marked_point y c)‖ ^ 2 * (1 + exists_bounded_radical_certificate q.1)
        = (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (‖conjugate_dual_list_criterion u.coeff x F‖ ^ 2 * (1 + exists_bounded_radical_certificate q.1)) := by rw [hP]; ring
      _ ≤ (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (Int_101 * (exists_bounded_radical_certificate x * sum_100 F)) := mul_le_mul_of_nonneg_left h2 hL
      _ = Int_101 * (exists_bounded_radical_certificate y * sum_100 (C.specialization_at_marked_point y c)) := by rw [hn, h_loc_3952]; ring

private theorem homogeneous_derivative_estimate_1 (hG : PrimeFamilyEstimates) (hPL : analytic_derivative_condition_3) {M n e m j : ℕ} {C : Pair (M + 1) n}
    {Z : SeparatingFormFamily n} (u : ConePolynomialData C Z) {A B : MvPolynomial (Fin (M + 1)) ℂ} {c Int_101 : ℝ}
    (hA : A.IsHomogeneous e) (hB : B.IsHomogeneous e) (hc : 0 ≤ c)
    (hBc : ∀ p ∈ Z.homogeneous_system_of_integral_extension, ∀ W, W = C.specialization_at_marked_point (Z.tangent_minor_cross_identity u.num 1 p) (fun j => Z.tangent_minor_cross_identity (u.lift j) 1 p) →
      exists_bounded_radical_certificate (Z.tangent_minor_cross_identity u.num 1 p) * sum_100 W ≤ Int_101 * (‖conjugate_dual_list_criterion u.coeff (Z.tangent_minor_cross_identity u.num 1 p) W‖ ^ 2 * (1 + exists_bounded_radical_certificate p.1)) ∧
      ‖conjugate_dual_list_criterion u.coeff (Z.tangent_minor_cross_identity u.num 1 p) W‖ ^ 2 * (1 + exists_bounded_radical_certificate p.1) ≤ Int_101 * (exists_bounded_radical_certificate (Z.tangent_minor_cross_identity u.num 1 p) * sum_100 W))
    (hcov : ∀ y ∈ C.homogeneous_system_of_integral_extension, MvPolynomial.eval y B ≠ 0 → ∃ p ∈ Z.homogeneous_system_of_integral_extension, y = y 0 • Z.tangent_minor_cross_identity u.num 1 p)
    (hbound : ∀ p ∈ Z.homogeneous_system_of_integral_extension, ‖MvPolynomial.eval (Z.tangent_minor_cross_identity u.num 1 p) A‖ ^ 2 *
        exists_bounded_radical_certificate (Z.tangent_minor_cross_identity u.num 1 p) ^ (((n + 1) * (C.k + 1) + 1) * m) ≤
      c * ‖MvPolynomial.eval (Z.tangent_minor_cross_identity u.num 1 p) B‖ ^ 2 * (1 + exists_bounded_radical_certificate p.1) ^ j)
    {y : Space_1 (M + 1)} {b : Fin n → Space_1 C.R} (hy : C.Dua_100 y b) (h_loc_8880 : MvPolynomial.eval y B ≠ 0) :
    ‖MvPolynomial.eval y A‖ ^ 2 * ‖conjugate_dual_list_criterion u.coeff y (C.specialization_at_marked_point y b)‖ ^ (2 * j) *
        exists_bounded_radical_certificate y ^ (((n + 1) * (C.k + 1) + 1) * m) ≤
      c * Int_101 ^ j * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * (((n + 1) * (C.k + 1) + 1) * m)) *
        (exists_bounded_radical_certificate y * sum_100 (C.specialization_at_marked_point y b)) ^ j := by
  obtain ⟨q, hq, polynomial_descent_of_dehomogenization⟩ := hcov y hy.1 h_loc_8880
  set x := Z.tangent_minor_cross_identity u.num 1 q with h_arg_1444
  set E := ((n + 1) * (C.k + 1) + 1) * m with hE
  have h_loc_19519 : MvPolynomial.eval y A = y 0 ^ e * MvPolynomial.eval x A := by
    rw [show MvPolynomial.eval y A = MvPolynomial.eval (y 0 • x) A from congrArg (MvPolynomial.eval · A) polynomial_descent_of_dehomogenization]
    exact eval_smul_of_homogeneous_ternary hA _ _
  have h_loc_24237 : MvPolynomial.eval y B = y 0 ^ e * MvPolynomial.eval x B := by
    rw [show MvPolynomial.eval y B = MvPolynomial.eval (y 0 • x) B from congrArg (MvPolynomial.eval · B) polynomial_descent_of_dehomogenization]
    exact eval_smul_of_homogeneous_ternary hB _ _
  have hn : exists_bounded_radical_certificate y = ‖y 0‖ ^ 2 * exists_bounded_radical_certificate x := by
    calc exists_bounded_radical_certificate y = exists_bounded_radical_certificate (y 0 • x) := congrArg exists_bounded_radical_certificate polynomial_descent_of_dehomogenization
      _ = _ := quadratic_value_smul_eq_sq_mul _ _
  have hb := hbound q hq
  have hpc := (radical_certificate_of_tangent_identity hG hPL u hBc hy hq polynomial_descent_of_dehomogenization).2
  have hs : 0 ≤ ‖conjugate_dual_list_criterion u.coeff y (C.specialization_at_marked_point y b)‖ ^ 2 * (1 + exists_bounded_radical_certificate q.1) := by
    have := hyperbolic_bound_nonneg q.1
    positivity
  calc ‖MvPolynomial.eval y A‖ ^ 2 * ‖conjugate_dual_list_criterion u.coeff y (C.specialization_at_marked_point y b)‖ ^ (2 * j) * exists_bounded_radical_certificate y ^ E
      = ((‖y 0‖ ^ e) ^ 2 * (‖y 0‖ ^ 2) ^ E * ‖conjugate_dual_list_criterion u.coeff y (C.specialization_at_marked_point y b)‖ ^ (2 * j)) *
          (‖MvPolynomial.eval x A‖ ^ 2 * exists_bounded_radical_certificate x ^ E) := by
        rw [h_loc_19519, hn, norm_mul, norm_pow]
        ring
    _ ≤ ((‖y 0‖ ^ e) ^ 2 * (‖y 0‖ ^ 2) ^ E * ‖conjugate_dual_list_criterion u.coeff y (C.specialization_at_marked_point y b)‖ ^ (2 * j)) *
          (c * ‖MvPolynomial.eval x B‖ ^ 2 * (1 + exists_bounded_radical_certificate q.1) ^ j) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = c * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) *
          (‖conjugate_dual_list_criterion u.coeff y (C.specialization_at_marked_point y b)‖ ^ 2 * (1 + exists_bounded_radical_certificate q.1)) ^ j := by
        rw [h_loc_24237, norm_mul, norm_pow, mul_pow (‖conjugate_dual_list_criterion u.coeff y (C.specialization_at_marked_point y b)‖ ^ 2), ← pow_mul]
        ring
    _ ≤ c * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) * (Int_101 * (exists_bounded_radical_certificate y * sum_100 (C.specialization_at_marked_point y b))) ^ j := by
        gcongr
    _ = c * Int_101 ^ j * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) * (exists_bounded_radical_certificate y * sum_100 (C.specialization_at_marked_point y b)) ^ j := by
        rw [mul_pow]
        ring

private theorem auxiliary_growth_inequality {m j δ K t E κ h_arg_8811 h_arg_14012 h_arg_7439 h_arg_9332 h_arg_1660 h_arg_5798 a P b c q : ℝ} (hE : E = (K + 1) * m)
    (ht : t = (1 + δ) * m - j) (exc_101 : 0 ≤ t) (hj : 0 ≤ j) (blo_104 : h_arg_5798 ≤ h_arg_7439) (hS : h_arg_5798 = a + j * P - b)
    (hP : h_arg_14012 + h_arg_8811 ≤ c + 2 * P + q) (hg : h_arg_8811 ≤ h_arg_9332) (hn : h_arg_14012 ≤ h_arg_1660) :
    m * ((1 + δ) * h_arg_8811 - (K - δ) * h_arg_14012) - (-E * h_arg_14012 + j * (c + q) - 2 * a + 2 * b + κ) ≤
      2 * h_arg_7439 + t * (h_arg_9332 + h_arg_1660) - κ := by
  subst hE ht
  linarith [mul_le_mul_of_nonneg_left hP hj, mul_le_mul_of_nonneg_left (add_le_add hg hn) exc_101]

set_option maxHeartbeats 400000 in
theorem basic_condition_holds_1 : basic_condition := by
  intro hL hD hG hPL M n e m j C Z u A B δ c hA hB hm hj hcov hbound p hp hAB
  obtain ⟨Int_101, hBc⟩ := u.compare
  set x := Z.tangent_minor_cross_identity u.num 1 p with h_arg_1444
  have hxb : C.Dua_100 x fun j => Z.tangent_minor_cross_identity (u.lift j) 1 p := (u.basis p hp).2
  have hx0 : x 0 = 1 := tangent_minor_eq_one u hp
  rw [map_mul] at hAB
  obtain ⟨hAx, h_loc_11024⟩ := mul_ne_zero_iff.1 hAB
  have hnx : 0 < exists_bounded_radical_certificate x := radical_bound_pos_of_unit hxb.1.1
  have hgp : 0 < sum_100 (C.specialization_at_marked_point x fun j => Z.tangent_minor_cross_identity (u.lift j) 1 p) := ((hG _ _).1 _).2.1.2 hxb.2
  have hnp : 0 < 1 + exists_bounded_radical_certificate p.1 := by linarith [hyperbolic_bound_nonneg p.1]
  set E := ((n + 1) * (C.k + 1) + 1) * m with hE
  have hc : 0 < c := by
    have h1 := hbound p hp
    have h2 : 0 < ‖MvPolynomial.eval x A‖ ^ 2 * exists_bounded_radical_certificate x ^ E := mul_pos (by positivity) (pow_pos hnx _)
    by_contra hc
    push Not at hc
    have : c * ‖MvPolynomial.eval x B‖ ^ 2 * (1 + exists_bounded_radical_certificate p.1) ^ j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc (by positivity)) (pow_nonneg hnp.le _)
    linarith
  have h_lt_387 : 0 < Int_101 := by
    have h1 := (hBc p hp _ rfl).1
    by_contra h
    push Not at h
    have : Int_101 * (‖conjugate_dual_list_criterion u.coeff x (C.specialization_at_marked_point x fun j => Z.tangent_minor_cross_identity (u.lift j) 1 p)‖ ^ 2 * (1 + exists_bounded_radical_certificate p.1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (mul_nonneg (by positivity) hnp.le)
    linarith [mul_pos hnx hgp]
  set κ := c * Int_101 ^ j with hκ
  have h_lt_659 : 0 < κ := mul_pos hc (pow_pos h_lt_387 _)
  set A₁ := -(E : ℝ) * Real.log (exists_bounded_radical_certificate x) + j * (Real.log Int_101 + Real.log (1 + exists_bounded_radical_certificate p.1)) -
    2 * Real.log ‖MvPolynomial.eval x A‖ + 2 * Real.log ‖MvPolynomial.eval x B‖ + Real.log κ with hA₁
  refine ⟨A₁ / m, ?_⟩
  intro X valuation_det_le_of_span hX hcb h_loc_24386 h_le_6741
  have nonvanishing_on_closed_ball_of_frequently : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := fun z hz => (h_le_6741 z hz).1.1
  set W : ℂ → Fin (n + 1) → Space_1 C.P := fun z => C.specialization_at_marked_point (X z) (valuation_det_le_of_span z) with h_loc_14994
  have hW : AnalyticOnNhd ℂ W (closedBall 0 1) := fun z hz => analytic_at_specialization C (hX z hz) (hcb z hz)
  have h_mem_2013 : ∀ z ∈ closedBall (0 : ℂ) 1, LinearIndependent ℂ (W z) := fun z hz => (h_le_6741 z hz).2
  have h_loc_8274 : ContinuousOn X (closedBall 0 1) := hX.continuousOn
  have h_cont_42 : ContinuousOn W (closedBall 0 1) := hW.continuousOn
  have h_loc_20819 : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  set S : ℂ → ℂ := fun z => MvPolynomial.eval (X z) A * conjugate_dual_list_criterion u.coeff (X z) (W z) ^ j /
    (MvPolynomial.eval (X z) B * X z 0 ^ E) with hS
  have hnum : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) A * conjugate_dual_list_criterion u.coeff (X z) (W z) ^ j)
      (closedBall 0 1) := fun z hz =>
    (analytic_at_mv_polynomial_eval_1 (hX z hz) A).mul ((analytic_at_coordinate_contraction u.coeff (hX z hz) (hW z hz)).pow j)
  have hden : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) B * X z 0 ^ E) (closedBall 0 1) := fun z hz =>
    (analytic_at_mv_polynomial_eval_1 (hX z hz) B).mul ((analytic_at_apply (hX z hz) 0).pow E)
  have h_loc_22687 : MeromorphicOn S (closedBall 0 1) := fun z hz =>
    (hnum z hz).meromorphicAt.div (hden z hz).meromorphicAt
  have hP0 := radical_certificate_of_tangent_identity hG hPL u hBc (y := X 0) (c := valuation_det_le_of_span 0) (h_le_6741 0 (by simp)) hp
    (by rw [h_loc_24386, hx0, one_smul])
  rw [h_loc_24386] at hP0
  have hg0 : 0 < sum_100 (C.specialization_at_marked_point x (valuation_det_le_of_span 0)) := by
    have h := ((hG _ _).1 _).2.1.2 (h_le_6741 0 (by simp)).2
    rwa [h_loc_24386] at h
  have h_ne_107 : conjugate_dual_list_criterion u.coeff x (C.specialization_at_marked_point x (valuation_det_le_of_span 0)) ≠ 0 := by
    intro h0
    have := hP0.1
    rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul, mul_zero] at this
    linarith [mul_pos hnx hg0]
  have h_loc_14399 : MvPolynomial.eval (X 0) B * X 0 0 ^ E ≠ 0 := by
    rw [h_loc_24386, hx0, one_pow, mul_one]; exact h_loc_11024
  have hS0 : AnalyticAt ℂ S 0 := (hnum 0 (by simp)).div (hden 0 (by simp)) h_loc_14399
  have h_ne_zero_21 : S 0 ≠ 0 := by
    simp only [hS, h_loc_14994, h_loc_24386]
    refine div_ne_zero (mul_ne_zero hAx (pow_ne_zero _ h_ne_107)) ?_
    rw [hx0, one_pow, mul_one]; exact h_loc_11024
  set Φ : ℂ → ℝ := fun z => κ * (exists_bounded_radical_certificate (X z) * sum_100 (W z)) ^ j / exists_bounded_radical_certificate (X z) ^ E with hΦ
  have h_mem_896 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖S z‖ ^ 2 ≤ Φ z := by
    intro z hz
    have hnz : 0 < exists_bounded_radical_certificate (X z) := radical_bound_pos_of_unit (nonvanishing_on_closed_ball_of_frequently z hz)
    have h_ne_zero_105 : 0 < sum_100 (W z) := ((hG _ _).1 _).2.1.2 (h_mem_2013 z hz)
    have h_le_7485 : 0 ≤ Φ z := by positivity
    by_cases h_mem_1702 : MvPolynomial.eval (X z) B = 0
    · simp [hS, h_mem_1702, h_le_7485]
    obtain ⟨q, hq, polynomial_descent_of_dehomogenization⟩ := hcov (X z) (h_le_6741 z hz).1 h_mem_1702
    have h_ne_zero_1067 : X z 0 ≠ 0 := by
      intro h0; apply nonvanishing_on_closed_ball_of_frequently z hz; rw [polynomial_descent_of_dehomogenization, h0, zero_smul]
    have qua_113 := homogeneous_derivative_estimate_1 hG hPL u hA hB hc.le hBc hcov hbound (h_le_6741 z hz) h_mem_1702
    have h_loc_9470 : 0 < ‖MvPolynomial.eval (X z) B * X z 0 ^ E‖ ^ 2 := by
      have : MvPolynomial.eval (X z) B * X z 0 ^ E ≠ 0 := mul_ne_zero h_mem_1702 (pow_ne_zero _ h_ne_zero_1067)
      positivity
    simp only [hS, hΦ, norm_div, div_pow]
    rw [div_le_div_iff₀ h_loc_9470 (pow_pos hnz _)]
    calc ‖MvPolynomial.eval (X z) A * conjugate_dual_list_criterion u.coeff (X z) (W z) ^ j‖ ^ 2 * exists_bounded_radical_certificate (X z) ^ E
        = ‖MvPolynomial.eval (X z) A‖ ^ 2 * ‖conjugate_dual_list_criterion u.coeff (X z) (W z)‖ ^ (2 * j) * exists_bounded_radical_certificate (X z) ^ E := by
          rw [norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm j 2]
      _ ≤ c * Int_101 ^ j * ‖MvPolynomial.eval (X z) B‖ ^ 2 * ‖X z 0‖ ^ (2 * E) * (exists_bounded_radical_certificate (X z) * sum_100 (W z)) ^ j := qua_113
      _ = κ * (exists_bounded_radical_certificate (X z) * sum_100 (W z)) ^ j * ‖MvPolynomial.eval (X z) B * X z 0 ^ E‖ ^ 2 := by
          rw [hκ, norm_mul, norm_pow]; ring
  set coordinate_sublattice_1 : ℂ → ℝ := fun z => Real.log ‖S z‖ with h_loc_3728
  set RationalMatrixFamilyBounds : ℂ → ℝ := fun z => Real.log (sum_100 (W z)) with h_loc_21703
  set BranchedFiberData : ℂ → ℝ := fun z => Real.log (exists_bounded_radical_certificate (X z)) with h_le_4045
  have h_mem_933 : ∀ z ∈ closedBall (0 : ℂ) 1, S z ≠ 0 →
      2 * coordinate_sublattice_1 z ≤ Real.log κ + j * (BranchedFiberData z + RationalMatrixFamilyBounds z) - E * BranchedFiberData z := by
    intro z hz h_loc_18029
    have hnz : 0 < exists_bounded_radical_certificate (X z) := radical_bound_pos_of_unit (nonvanishing_on_closed_ball_of_frequently z hz)
    have h_ne_zero_105 : 0 < sum_100 (W z) := ((hG _ _).1 _).2.1.2 (h_mem_2013 z hz)
    have h1 := Real.log_le_log (by positivity) (h_mem_896 z hz)
    rw [Real.log_pow, hΦ, Real.log_div (by positivity) (by positivity), Real.log_mul h_lt_659.ne' (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul hnz.ne' h_ne_zero_105.ne'] at h1
    simp only [h_loc_3728, h_le_4045, h_loc_21703]
    push_cast at h1 ⊢
    linarith
  have h_cont_125 : ContinuousOn RationalMatrixFamilyBounds (closedBall 0 1) := fun z hz =>
    (continuous_inner_product_bound.continuousAt.comp_continuousWithinAt (h_cont_42 z hz)).log
      (((hG _ _).1 _).2.1.2 (h_mem_2013 z hz)).ne'
  have h_cont_8 : ContinuousOn BranchedFiberData (closedBall 0 1) := fun z hz =>
    (continuous_complex_coordinate_function.continuousAt.comp_continuousWithinAt (h_loc_8274 z hz)).log (radical_bound_pos_of_unit (nonvanishing_on_closed_ball_of_frequently z hz)).ne'
  have h_integrable_41 : CircleIntegrable RationalMatrixFamilyBounds 0 1 := (h_cont_125.mono h_loc_20819).circleIntegrable zero_le_one
  have h_integrable_87 : CircleIntegrable BranchedFiberData 0 1 := (h_cont_8.mono h_loc_20819).circleIntegrable zero_le_one
  have h_integrable_90 : CircleIntegrable coordinate_sublattice_1 0 1 :=
    MeromorphicOn.circleIntegrable_log_norm fun z hz => h_loc_22687 z (h_loc_20819 (by simpa using hz))
  set K : ℝ := ((n : ℝ) + 1) * ((C.k : ℝ) + 1) with hK
  have h_loc_21441 : (fun z => C.box_approximation_bound δ 0 (X z) (valuation_det_le_of_span z)) = fun z => (1 + δ) * RationalMatrixFamilyBounds z - (K - δ) * BranchedFiberData z := by
    funext z; simp [Pair.box_approximation_bound, h_loc_21703, h_le_4045, h_loc_14994, hK]
  have h_integrable_22 : CircleIntegrable (fun z => C.box_approximation_bound δ 0 (X z) (valuation_det_le_of_span z)) 0 1 := by
    rw [h_loc_21441]
    exact (ContinuousOn.sub (continuousOn_const.mul h_cont_125) (continuousOn_const.mul h_cont_8)).mono h_loc_20819
      |>.circleIntegrable zero_le_one
  set t : ℝ := (1 + δ) * m - j with ht
  have exc_101 : 0 ≤ t := by rw [ht]; linarith
  have h_lt_203 : (0 : ℝ) < m := by exact_mod_cast hm
  have hlo_107 : (E : ℝ) = (K + 1) * m := by simp only [hE, hK]; push_cast; ring
  set R : ℂ → ℝ := fun z => (2 * coordinate_sublattice_1 z + t * (RationalMatrixFamilyBounds z + BranchedFiberData z) - Real.log κ) / m with hR
  have iR : CircleIntegrable R 0 1 := by
    have a1 : IntervalIntegrable (fun θ => coordinate_sublattice_1 (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := h_integrable_90
    have a2 : IntervalIntegrable (fun θ => RationalMatrixFamilyBounds (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := h_integrable_41
    have a3 : IntervalIntegrable (fun θ => BranchedFiberData (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := h_integrable_87
    exact (((a1.const_mul 2).add ((a2.add a3).const_mul t)).sub intervalIntegrable_const).div_const m
  have h_loc_14013 : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) 1), R z ≤ C.box_approximation_bound δ 0 (X z) (valuation_det_le_of_span z) := by
    have hH : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) (A * B)) (closedBall 0 1) := fun z hz =>
      analytic_at_mv_polynomial_eval_1 (hX z hz) _
    have h_ne_zero_173 : MvPolynomial.eval (X 0) (A * B) ≠ 0 := by rw [h_loc_24386, map_mul]; exact mul_ne_zero hAx h_loc_11024
    filter_upwards [eventually_ne_zero_on_circle hH h_ne_zero_173, self_mem_codiscreteWithin (sphere (0 : ℂ) 1)] with z hz hzs
    have hzb : z ∈ closedBall (0 : ℂ) 1 := h_loc_20819 hzs
    rw [map_mul] at hz
    obtain ⟨h_loc_7099, h_mem_1702⟩ := mul_ne_zero_iff.1 hz
    obtain ⟨q, hq, polynomial_descent_of_dehomogenization⟩ := hcov (X z) (h_le_6741 z hzb).1 h_mem_1702
    have h_ne_zero_1067 : X z 0 ≠ 0 := by
      intro h0; apply nonvanishing_on_closed_ball_of_frequently z hzb; rw [polynomial_descent_of_dehomogenization, h0, zero_smul]
    have hPz : conjugate_dual_list_criterion u.coeff (X z) (W z) ≠ 0 := by
      have hc1 := (radical_certificate_of_tangent_identity hG hPL u hBc (h_le_6741 z hzb) hq polynomial_descent_of_dehomogenization).1
      intro h0
      rw [show W z = C.specialization_at_marked_point (X z) (valuation_det_le_of_span z) from rfl] at h0
      rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul, mul_zero] at hc1
      linarith [mul_pos (radical_bound_pos_of_unit (nonvanishing_on_closed_ball_of_frequently z hzb)) (((hG _ _).1 _).2.1.2 (h_mem_2013 z hzb))]
    have h_loc_18029 : S z ≠ 0 :=
      div_ne_zero (mul_ne_zero h_loc_7099 (pow_ne_zero _ hPz)) (mul_ne_zero h_mem_1702 (pow_ne_zero _ h_ne_zero_1067))
    have h1 := h_mem_933 z hzb h_loc_18029
    have h2 : C.box_approximation_bound δ 0 (X z) (valuation_det_le_of_span z) = (1 + δ) * RationalMatrixFamilyBounds z - (K - δ) * BranchedFiberData z := congrFun h_loc_21441 z
    rw [h2, hR, div_le_iff₀ h_lt_203]
    rw [hlo_107] at h1
    linarith
  have h_loc_21451 := circle_average_mono_codiscrete iR h_integrable_22 h_loc_14013
  have hR' : Real.circleAverage R 0 1 = (2 * Real.circleAverage coordinate_sublattice_1 0 1 +
      t * (Real.circleAverage RationalMatrixFamilyBounds 0 1 + Real.circleAverage BranchedFiberData 0 1) - Real.log κ) / m :=
    circle_average_affine_combination h_integrable_90 h_integrable_41 h_integrable_87 2 t (Real.log κ) m
  have hnc : ContinuousOn (fun z => exists_bounded_radical_certificate (X z)) (closedBall 0 1) := continuous_complex_coordinate_function.comp_continuousOn h_loc_8274
  have mem_bot_of_is_algebraic : ContinuousOn (fun z => sum_100 (W z)) (closedBall 0 1) := continuous_inner_product_bound.comp_continuousOn h_cont_42
  have h_cont_19 : ContinuousOn Φ (closedBall 0 1) :=
    (continuousOn_const.mul ((hnc.mul mem_bot_of_is_algebraic).pow j)).div (hnc.pow E) fun z hz =>
      pow_ne_zero _ (radical_bound_pos_of_unit (nonvanishing_on_closed_ball_of_frequently z hz)).ne'
  obtain ⟨K', hK'⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn h_cont_19
  have h_le_6888 : ∃ K, ∀ z ∈ closedBall (0 : ℂ) 1, ‖S z‖ ≤ K := by
    refine ⟨max 1 K', fun z hz => ?_⟩
    by_cases h1 : ‖S z‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    · have h2 := h_mem_896 z hz
      have h3 := (Real.le_norm_self (Φ z)).trans (hK' z hz)
      nlinarith [le_max_right 1 K']
  have blo_104 : Real.log ‖S 0‖ ≤ Real.circleAverage coordinate_sublattice_1 0 1 := log_norm_center_le_circle_average h_loc_22687 hS0 h_ne_zero_21 h_le_6888
  have h_le_7775 : BranchedFiberData 0 ≤ Real.circleAverage BranchedFiberData 0 1 := analytic_disk_estimate hL hD hG hX nonvanishing_on_closed_ball_of_frequently
  have h_le_422 : RationalMatrixFamilyBounds 0 ≤ Real.circleAverage RationalMatrixFamilyBounds 0 1 := log_inner_bound_at_center hL hD hG hW h_mem_2013
  have h_loc_11618 : BranchedFiberData 0 = Real.log (exists_bounded_radical_certificate x) := by simp only [h_le_4045, h_loc_24386]
  have h_loc_8675 : Real.log ‖S 0‖ = Real.log ‖MvPolynomial.eval x A‖ +
      j * Real.log ‖conjugate_dual_list_criterion u.coeff x (C.specialization_at_marked_point x (valuation_det_le_of_span 0))‖ - Real.log ‖MvPolynomial.eval x B‖ := by
    have h_loc_22765 : S 0 = MvPolynomial.eval x A * conjugate_dual_list_criterion u.coeff x (C.specialization_at_marked_point x (valuation_det_le_of_span 0)) ^ j / MvPolynomial.eval x B := by
      simp only [hS, h_loc_14994, h_loc_24386, hx0, one_pow, mul_one]
    have h_ne_zero_861 : ‖MvPolynomial.eval x A‖ ≠ 0 := norm_ne_zero_iff.2 hAx
    have hB0 : ‖MvPolynomial.eval x B‖ ≠ 0 := norm_ne_zero_iff.2 h_loc_11024
    have h_le_3726 : ‖conjugate_dual_list_criterion u.coeff x (C.specialization_at_marked_point x (valuation_det_le_of_span 0))‖ ^ j ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 h_ne_107)
    rw [h_loc_22765, norm_div, norm_mul, norm_pow, Real.log_div (mul_ne_zero h_ne_zero_861 h_le_3726) hB0, Real.log_mul h_ne_zero_861 h_le_3726,
      Real.log_pow]
  have h_le_3446 : Real.log (exists_bounded_radical_certificate x) + Real.log (sum_100 (C.specialization_at_marked_point x (valuation_det_le_of_span 0))) ≤
      Real.log Int_101 + 2 * Real.log ‖conjugate_dual_list_criterion u.coeff x (C.specialization_at_marked_point x (valuation_det_le_of_span 0))‖ + Real.log (1 + exists_bounded_radical_certificate p.1) := by
    have h1 := Real.log_le_log (mul_pos hnx hg0) hP0.1
    rw [Real.log_mul hnx.ne' hg0.ne', Real.log_mul h_lt_387.ne' (by positivity),
      Real.log_mul (by positivity) hnp.ne', Real.log_pow] at h1
    push_cast at h1
    linarith
  have h_loc_173 : RationalMatrixFamilyBounds 0 = Real.log (sum_100 (C.specialization_at_marked_point x (valuation_det_le_of_span 0))) := by simp only [h_loc_21703, h_loc_14994, h_loc_24386]
  have h_loc_13517 : C.box_approximation_bound δ 0 x (valuation_det_le_of_span 0) = (1 + δ) * RationalMatrixFamilyBounds 0 - (K - δ) * BranchedFiberData 0 := by
    rw [← h_loc_24386]; exact congrFun h_loc_21441 0
  have key : m * ((1 + δ) * RationalMatrixFamilyBounds 0 - (K - δ) * BranchedFiberData 0) - A₁ ≤
      2 * Real.circleAverage coordinate_sublattice_1 0 1 + t * (Real.circleAverage RationalMatrixFamilyBounds 0 1 + Real.circleAverage BranchedFiberData 0 1) -
        Real.log κ := by
    rw [hA₁, ← h_loc_11618]
    rw [← h_loc_11618, ← h_loc_173] at h_le_3446
    exact auxiliary_growth_inequality hlo_107 ht exc_101 (Nat.cast_nonneg j) blo_104 h_loc_8675 h_le_3446 h_le_422 h_le_7775
  rw [h_loc_13517]
  calc (1 + δ) * RationalMatrixFamilyBounds 0 - (K - δ) * BranchedFiberData 0 - A₁ / m
      = (m * ((1 + δ) * RationalMatrixFamilyBounds 0 - (K - δ) * BranchedFiberData 0) - A₁) / m := by
        rw [sub_div, mul_div_cancel_left₀ _ h_lt_203.ne']
    _ ≤ (2 * Real.circleAverage coordinate_sublattice_1 0 1 + t * (Real.circleAverage RationalMatrixFamilyBounds 0 1 + Real.circleAverage BranchedFiberData 0 1) -
        Real.log κ) / m := div_le_div_of_nonneg_right key h_lt_203.le
    _ = Real.circleAverage R 0 1 := hR'.symm
    _ ≤ _ := h_loc_21451

end w_arith.Hyperbolic_1.Log_1
