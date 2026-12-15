import P.AevalPderivPolynomialAeval_M19077

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.recursive_degree_bound_1
open Finset Filter Topology Function Complex
open scoped Classical Real
variable {a n q m N K d R : ℕ} {p : ℕ → Polynomial ℂ} {ι : Type} {e : V a → ℂ} {z : V a} {j l : Fin a} {S : Finset (Fin a)} {C κ : ℝ} {ξ : ℂ}

abbrev U (a : ℕ) := WeightedColumnData (3 / 4) a
def height_estimate_of_quartic_duplication (e : V a → ℂ) (z : V a) (j : Fin a) (ξ : ℂ) : ℂ := e (update z j ξ)
def IsRelativeDerivation_1 (j : Fin a) (e : V a → ℂ) (z : V a) : ℂ := fderiv ℂ e z (Pi.single j 1)
def coordinate_polynomial_sum (N : ℕ) (p : ℕ → Polynomial ℂ) (j : Fin a) (e : V a → ℂ) (z : V a) : ℂ := polynomial_function_sum N p (height_estimate_of_quartic_duplication e z j) (z j)
theorem update_mem_of_im_gt (h : z ∈ U a) (j : Fin a) (x : -(3 / 4) < ξ.im) : update z j ξ ∈ U a := fun l => by
  by_cases c : l = j
  exacts [by subst c; simpa using x, by simpa [c] using h l]
theorem mab_100 (x : -(3 / 4) < ξ.im) : ∀ᶠ η in 𝓝 ξ, -(3 / 4) < η.im := (isOpen_lt continuous_const continuous_im).mem_nhds x
theorem analytic_at_coordinate_slice (o : AnalyticOnNhd ℂ e (U a)) (h : z ∈ U a) (j : Fin a) (x : -(3 / 4) < ξ.im) : AnalyticAt ℂ (height_estimate_of_quartic_duplication e z j) ξ :=
  (o _ (update_mem_of_im_gt h j x)).comp (analytic_at_coordinate_update z j ξ)
theorem coordinate_derivative_on_slice (o : AnalyticOnNhd ℂ e (U a)) (h : z ∈ U a) (j : Fin a) (x : -(3 / 4) < ξ.im) : HasDerivAt (height_estimate_of_quartic_duplication e z j) (height_estimate_of_quartic_duplication (IsRelativeDerivation_1 j e) z j ξ) ξ :=
  (o _ (update_mem_of_im_gt h j x)).differentiableAt.hasFDerivAt.comp_hasDerivAt ξ (hasDerivAt_update z j ξ)
theorem coordinate_derivative_analytic (o : AnalyticOnNhd ℂ e (U a)) : AnalyticOnNhd ℂ (IsRelativeDerivation_1 j e) (U a) := fun z h =>
  ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1 : V a)).analyticAt _).comp (o z h).fderiv
theorem iterated_deriv_sum_exp_polynomial (i : ℕ) (o : AnalyticOnNhd ℂ e (U a)) :
    AnalyticOnNhd ℂ ((IsRelativeDerivation_1 j)^[i] e) (U a) ∧ ∀ z ∈ U a, iteratedDeriv i (height_estimate_of_quartic_duplication e z j) (z j) = (IsRelativeDerivation_1 j)^[i] e z := by
  induction i generalizing e with
  | zero => exact ⟨o, fun z _ => by simp [height_estimate_of_quartic_duplication]⟩
  | succ i h =>
    refine ⟨(h (coordinate_derivative_analytic o)).1, fun z c => ?_⟩
    rw [iteratedDeriv_succ', iterate_succ_apply, ← (h (coordinate_derivative_analytic o)).2 z c]
    exact EventuallyEq.iteratedDeriv_eq i ((mab_100 (c j)).mono fun η x => (coordinate_derivative_on_slice o c j x).deriv)
theorem differential_operator_expansion (o : AnalyticOnNhd ℂ e (U a)) (h : z ∈ U a) : coordinate_polynomial_sum N p j e z = ∑ i ∈ range N, (p i).eval (z j) * (IsRelativeDerivation_1 j)^[i] e z := by
  unfold coordinate_polynomial_sum polynomial_function_sum; exact sum_congr rfl fun i _ => by rw [(iterated_deriv_sum_exp_polynomial i o).2 z h]
theorem differential_operator_analytic (o : AnalyticOnNhd ℂ e (U a)) : AnalyticOnNhd ℂ (coordinate_polynomial_sum N p j e) (U a) :=
  AnalyticOnNhd.congr is_open_weighted_columns (fun z h => Finset.analyticAt_fun_sum _ fun i _ =>
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt z).aeval_polynomial (p i)).mul ((iterated_deriv_sum_exp_polynomial i o).1 z h)) fun z h => (differential_operator_expansion o h).symm
theorem differential_operator_sum (s : Finset ι) (c : ι → ℂ) {g : ℂ → ℂ} {h : ι → ℂ → ℂ} (o : ∀ t ∈ s, AnalyticAt ℂ (h t) ξ)
    (u : ∀ᶠ η in 𝓝 ξ, g η = ∑ t ∈ s, c t * h t η) : polynomial_function_sum N p g ξ = ∑ t ∈ s, c t * polynomial_function_sum N p (h t) ξ := by
  simp only [polynomial_function_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [EventuallyEq.iteratedDeriv_eq i u, iteratedDeriv_fun_sum fun t x => (analyticAt_const.fun_mul (o t x)).contDiffAt, mul_sum]
  exact sum_congr rfl fun t _ => by rw [iteratedDeriv_const_mul_field]; ring
theorem differential_operator_sub {g h : ℂ → ℂ} (o : AnalyticAt ℂ g ξ) (o' : AnalyticAt ℂ h ξ) : polynomial_function_sum N p (g - h) ξ = polynomial_function_sum N p g ξ - polynomial_function_sum N p h ξ := by
  simp only [polynomial_function_sum, ← sum_sub_distrib, ← mul_sub, iteratedDeriv_sub o.contDiffAt o'.contDiffAt]
theorem quartic_height_polynomial_identity : height_estimate_of_quartic_duplication (coordinate_polynomial_sum N p j e) z j = polynomial_function_sum N p (height_estimate_of_quartic_duplication e z j) := funext fun ξ => by
  unfold height_estimate_of_quartic_duplication coordinate_polynomial_sum height_estimate_of_quartic_duplication; simp only [update_idem, update_self]
theorem slice_operator_update_commutes (c : l ≠ j) : coordinate_polynomial_sum N p l e (update z j ξ) = polynomial_function_sum N p (height_estimate_of_quartic_duplication e (update z j ξ) l) (z l) := by rw [coordinate_polynomial_sum, update_of_ne c]

theorem third_forward_diff (g : ℂ → ℂ) (ξ : ℂ) : (fwdDiff 1)^[3] g ξ = ∑ k : Fin 4, (![-1, 3, -3, 1] : Fin 4 → ℂ) k * g (ξ + (k : ℕ)) := by
  simp [fwdDiff, Fin.sum_univ_four, add_assoc]; ring_nf
def auxiliary_matrix_minor (S : Finset (Fin a)) : Set (V a) :=
  {z | ∀ l, (-(1 / 2) < (z l).im ∧ |(z l).re| ≤ 5) ∧ (l ∈ S → -(1 / 4) < (z l).im ∧ |(z l).re| < 1)}
def wt (K : ℕ) (S : Finset (Fin a)) (z : V a) : ℝ := Real.exp (2 * π * K * ∑ l ∈ Sᶜ, (z l).im)
theorem mem_open_of_mem_minor (h : z ∈ auxiliary_matrix_minor S) : z ∈ U a := fun l => lt_trans (by norm_num) (h l).1.1
theorem update_mem_coordinate_domain {S' : Finset (Fin a)} (h : z ∈ auxiliary_matrix_minor S) (u : S' ⊆ S) (x : -(1 / 2) < ξ.im) (y : |ξ.re| ≤ 5) (w : j ∈ S' → -(1 / 4) < ξ.im ∧ |ξ.re| < 1) :
    update z j ξ ∈ auxiliary_matrix_minor S' := fun l => by
  by_cases c : l = j
  · subst c; rw [update_self]; exact ⟨⟨x, y⟩, w⟩
  · rw [update_of_ne c]; exact ⟨(h l).1, fun t => (h l).2 (u t)⟩
theorem weight_update_formula (c : l ∉ S) : wt K S (update z l ξ) = wt K (insert l S) z * Real.exp (2 * π * K * ξ.im) := by
  rw [wt, wt, ← Real.exp_add, ← mul_add, compl_insert, ← sum_erase_add _ _ (mem_compl.2 c), update_self]
  congr 3
  exact sum_congr rfl fun t x => by rw [update_of_ne (ne_of_mem_erase x)]
structure PositiveTraceInvolution (K : ℕ) (S : Finset (Fin a)) (C : ℝ) (e : V a → ℂ) : Prop where
  ana_103 : AnalyticOnNhd ℂ e (U a)
  abs_val_form_le : ∀ j ∉ S, ∀ z ∈ U a, ∀ ξ : ℂ, -(3 / 4) < ξ.im → (fwdDiff 1)^[3] (height_estimate_of_quartic_duplication e z j) ξ = 0
  norm_sq_mul_pow_le_sum_of_squares : ∀ z ∈ auxiliary_matrix_minor S, ‖e z‖ ≤ C * wt K S z
  exists_eval_growth_lipschitz : ∀ j ∈ S, ∀ z ∈ auxiliary_matrix_minor S, ∀ ξ : ℂ, (z j).im ≤ ξ.im → |ξ.re| < 1 →
    ‖e (update z j ξ) - e z‖ ≤ C * wt K S z * Real.exp (-π * (z j).im) * ‖ξ - z j‖
theorem PositiveTraceInvolution.congr (h : PositiveTraceInvolution K S C e) {e' : V a → ℂ} (u : ∀ z ∈ U a, e z = e' z) : PositiveTraceInvolution K S C e' where
  ana_103 := h.ana_103.congr is_open_weighted_columns u
  abs_val_form_le j x z c ξ y := by
    rw [← h.abs_val_form_le j x z c ξ y, third_forward_diff, third_forward_diff]
    exact sum_congr rfl fun k _ => by rw [height_estimate_of_quartic_duplication, height_estimate_of_quartic_duplication, u _ (update_mem_of_im_gt c j (by simpa using y))]
  norm_sq_mul_pow_le_sum_of_squares z c := u z (mem_open_of_mem_minor c) ▸ h.norm_sq_mul_pow_le_sum_of_squares z c
  exists_eval_growth_lipschitz j x z c ξ y w := by rw [← u z (mem_open_of_mem_minor c), ← u _ (update_mem_of_im_gt (mem_open_of_mem_minor c) j ((mem_open_of_mem_minor c j).trans_le y))]; exact h.exists_eval_growth_lipschitz j x z c ξ y w
def One (K N : ℕ) (p : ℕ → Polynomial ℂ) (κ : ℝ) : Prop := ∀ (g : ℂ → ℂ) (B : ℝ), AnalyticOnNhd ℂ g {z | -(1 / 2) < z.im} →
  (∀ z : ℂ, -(1 / 2) < z.im → (fwdDiff 1)^[3] g z = 0) →
  (∀ z : ℂ, -(1 / 2) < z.im → |z.re| ≤ 5 → ‖g z‖ ≤ B * Real.exp (2 * π * K * z.im)) →
  ∀ z : ℂ, -(1 / 4) < z.im → |z.re| < 1 → ‖polynomial_function_sum N p g z‖ ≤ κ * B ∧ ‖deriv (polynomial_function_sum N p g) z‖ ≤ κ * B * Real.exp (-π * z.im)
theorem neg_three_quarters_lt_im (x : -(1 / 2) < ξ.im) : -(3 / 4) < ξ.im := lt_trans (by norm_num) x
theorem PositiveTraceInvolution.con_101 (o : One K N p κ) (h : PositiveTraceInvolution K S C e) (c : l ∉ S) : PositiveTraceInvolution K (insert l S) (κ * C) (coordinate_polynomial_sum N p l e) := by
  have key : ∀ z ∈ auxiliary_matrix_minor (insert l S), _ := fun z x => o (height_estimate_of_quartic_duplication e z l) (C * wt K (insert l S) z) (fun _ y => analytic_at_coordinate_slice h.ana_103 (mem_open_of_mem_minor x) l (neg_three_quarters_lt_im y))
    (fun _ y => h.abs_val_form_le l c z (mem_open_of_mem_minor x) _ (neg_three_quarters_lt_im y)) fun ξ y w => by
      rw [mul_assoc, ← weight_update_formula c]; exact h.norm_sq_mul_pow_le_sum_of_squares _ (update_mem_coordinate_domain x (subset_insert _ _) y w fun t => (c t).elim)
  have h_mem_318 : ∀ z ∈ auxiliary_matrix_minor (insert l S), _ := fun z x => (x l).2 (mem_insert_self l S)
  refine ⟨differential_operator_analytic h.ana_103, fun j x z u ξ y => ?_, fun z x => by rw [mul_assoc]; exact (key z x _ (h_mem_318 z x).1 (h_mem_318 z x).2).1, fun j x z u ξ y w => ?_⟩
  · have n : l ≠ j := fun t => x (t ▸ mem_insert_self _ _)
    rw [third_forward_diff]
    simp only [height_estimate_of_quartic_duplication, slice_operator_update_commutes n]
    rw [← differential_operator_sum (g := fun _ => 0) univ _ (fun k _ => analytic_at_coordinate_slice h.ana_103 (update_mem_of_im_gt u j (by simpa using y)) l (u l)) ((mab_100 (u l)).mono fun η t => by
      rw [← h.abs_val_form_le j (fun t => x (mem_insert_of_mem t)) _ (update_mem_of_im_gt u l t) ξ y, third_forward_diff]
      exact sum_congr rfl fun k _ => by rw [height_estimate_of_quartic_duplication, height_estimate_of_quartic_duplication, update_comm n])]
    simpa using differential_operator_sum (N := N) (p := p) (g := fun _ => 0) (ξ := z l) (∅ : Finset Unit) 0 (h := 0) (by simp) (by simp)
  by_cases n : l = j
  · subst n
    have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := height_estimate_of_quartic_duplication (coordinate_polynomial_sum N p l e) z l) (C := κ * (C * wt K (insert l S) z) * Real.exp (-π * (z l).im))
      (s := {η : ℂ | (z l).im ≤ η.im} ∩ ({η : ℂ | -1 < η.re} ∩ {η : ℂ | η.re < 1})) (x := z l) (y := ξ)
      (fun η t => (analytic_at_coordinate_slice (differential_operator_analytic h.ana_103) (mem_open_of_mem_minor u) l ((mem_open_of_mem_minor u l).trans_le t.1)).differentiableAt) (fun η t => by
        obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := key z u η ((h_mem_318 z u).1.trans_le t.1) (abs_lt.2 t.2)
        rw [quartic_height_polynomial_identity]
        exact mul_106.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, show (z l).im ≤ η.im from t.1]))
          ((norm_nonneg _).trans shifted_commutator_sandwich_eq_zero)))
      ((convex_halfSpace_im_ge _).inter ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _))) ⟨le_refl (z l).im, abs_lt.1 (h_mem_318 z u).2⟩ ⟨y, abs_lt.1 w⟩
    simpa only [height_estimate_of_quartic_duplication, update_eq_self, mul_assoc] using this
  have valuation_threshold_1 : j ∈ S := (mem_insert.1 x).resolve_left (Ne.symm n)
  have v := update_mem_of_im_gt (mem_open_of_mem_minor u) j ((mem_open_of_mem_minor u j).trans_le y)
  rw [slice_operator_update_commutes n, coordinate_polynomial_sum, ← differential_operator_sub (analytic_at_coordinate_slice h.ana_103 v l (mem_open_of_mem_minor u l)) (analytic_at_coordinate_slice h.ana_103 (mem_open_of_mem_minor u) l (mem_open_of_mem_minor u l))]
  refine (o _ (C * wt K (insert l S) z * Real.exp (-π * (z j).im) * ‖ξ - z j‖) (fun _ t => (analytic_at_coordinate_slice h.ana_103 v l (neg_three_quarters_lt_im t)).sub (analytic_at_coordinate_slice h.ana_103 (mem_open_of_mem_minor u) l (neg_three_quarters_lt_im t)))
    (fun η t => ?_) (fun η t r => ?_) _ (h_mem_318 z u).1 (h_mem_318 z u).2).1.trans_eq (by ring)
  · have a1 := h.abs_val_form_le l c _ v η (neg_three_quarters_lt_im t)
    have a2 := h.abs_val_form_le l c _ (mem_open_of_mem_minor u) η (neg_three_quarters_lt_im t)
    rw [third_forward_diff] at a1 a2 ⊢
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, a1, a2, sub_zero]
  · have := h.exists_eval_growth_lipschitz j valuation_threshold_1 _ (update_mem_coordinate_domain u (subset_insert _ _) t r (j := l) fun t => (c t).elim) ξ (by rwa [update_of_ne (Ne.symm n)]) w
    rw [update_of_ne (Ne.symm n), weight_update_formula c, update_comm n] at this
    exact this.trans_eq (by ring)
theorem PositiveTraceInvolution.fin (h : PositiveTraceInvolution K univ C e) (x : z ∈ PolarizedPeriodData a) : ‖e z‖ ≤ C ∧ ∀ j, ‖IsRelativeDerivation_1 j e z‖ ≤ C * Real.exp (-π * (z j).im) := by
  have u : z ∈ auxiliary_matrix_minor univ := fun l => ⟨⟨lt_trans (by norm_num) (x l).2, (x l).1.le.trans (by norm_num)⟩, fun _ => (x l).symm⟩
  have w : wt K univ z = 1 := by simp [wt]
  have b : ‖e z‖ ≤ C := by simpa [w] using h.norm_sq_mul_pow_le_sum_of_squares z u
  refine ⟨b, fun j => ?_⟩
  have d : HasDerivAt (fun ξ => height_estimate_of_quartic_duplication e z j (z j + ξ)) (IsRelativeDerivation_1 j e z) ((0 : ℝ) : ℂ) := by
    have := coordinate_derivative_on_slice h.ana_103 (mem_open_of_mem_minor u) j (mem_open_of_mem_minor u j)
    rw [height_estimate_of_quartic_duplication, update_eq_self] at this
    exact HasDerivAt.comp_const_add _ _ (by rwa [ofReal_zero, add_zero])
  refine d.comp_ofReal.le_of_lip' (mul_nonneg ((norm_nonneg _).trans b) (Real.exp_pos _).le) ?_
  have : ∀ᶠ t : ℝ in 𝓝 0, |(z j).re + t| < 1 := (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using (x j).1)
  filter_upwards [this] with t r
  simpa [height_estimate_of_quartic_duplication, w] using h.exists_eval_growth_lipschitz j (mem_univ j) z u (z j + t) (by simp) (by simpa using r)

variable {f : V a → V m} {G : V a → analytic_polynomial_indices n q} {v : Fin n → V a → ℂ}
def GeneralPosition_1 (f : V a → V m) (G : V a → analytic_polynomial_indices n q) (d : ℕ) (v : Fin n → V a → ℂ) : Prop :=
  ∃ A : Fin q → V a → ℂ, (∀ t, PadicComplexValuation d (U a) f (A t)) ∧ ∀ i, ∀ z ∈ U a, v i z = ∑ t, G z i t * A t z
variable (g : ∀ i k, AnalyticOnNhd ℂ (G · i k) (U a)) (mul_le_small_rpow : GeometricallyPrimeLinearPresentation R (U a) f) (auxiliary_polynomial_substitution_1 : DerivationEmbeddingInvariance R f G)
include g mul_le_small_rpow
theorem GeneralPosition_1.ana_103 (h : GeneralPosition_1 f G d v) (i : Fin n) : AnalyticOnNhd ℂ (v i) (U a) := h.elim fun _ h =>
  AnalyticOnNhd.congr is_open_weighted_columns (fun z c => Finset.analyticAt_fun_sum _ fun t _ => (g i t z c).mul ((h.1 t).ana_103 is_open_weighted_columns mul_le_small_rpow.1 z c)) fun z c => (h.2 i z c).symm
include auxiliary_polynomial_substitution_1
theorem GeneralPosition_1.analytic_comparison_of_trace (h : GeneralPosition_1 f G d v) : GeneralPosition_1 f G (d + R) fun i => IsRelativeDerivation_1 j (v i) := by
  obtain ⟨A, s, u⟩ := h
  obtain ⟨Ω, o, w⟩ := auxiliary_polynomial_substitution_1 j
  refine ⟨_, fun t => (PadicComplexValuation.pol_100 univ fun k _ => (s k).mul (o t k)).add ((s t).aev_100 is_open_weighted_columns mul_le_small_rpow j), fun i z c => ?_⟩
  show fderiv ℂ (v i) z (Pi.single j 1) = _
  rw [EventuallyEq.fderiv_eq (eventually_of_mem (is_open_weighted_columns.mem_nhds c) (u i)), (HasFDerivAt.fun_sum fun t _ =>
    (g i t z c).differentiableAt.hasFDerivAt.fun_mul ((s t).ana_103 is_open_weighted_columns mul_le_small_rpow.1 z c).differentiableAt.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, w z c, Matrix.mul_apply,
    mul_add, sum_add_distrib, mul_sum]
  rw [add_comm, sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem GeneralPosition_1.general_position_polynomial_transform (h : GeneralPosition_1 f G d v) (dp : ∀ i, (p i).natDegree ≤ 3) (coordinate_mul_j_mem_adjoin : PadicComplexValuation R (U a) f (· j)) : GeneralPosition_1 f G (d + (N + 3) * R) fun i => coordinate_polynomial_sum N p j (v i) := by
  have : ∀ k, GeneralPosition_1 f G (d + k * R) fun i => (IsRelativeDerivation_1 j)^[k] (v i) := fun k => by
    induction k with
    | zero => simpa using h
    | succ k u => simpa only [iterate_succ_apply', add_mul, one_mul, add_assoc] using u.analytic_comparison_of_trace g mul_le_small_rpow auxiliary_polynomial_substitution_1 (j := j)
  choose A s u using this
  refine ⟨_, fun t => PadicComplexValuation.pol_100 (range N) fun k x => ((coordinate_mul_j_mem_adjoin.map_pow_and_aeval_of_map_mul_right (dp k)).mul (s k t)).mono (by nlinarith [mem_range.1 x]), fun i z c => ?_⟩
  simp only [differential_operator_expansion (h.ana_103 g mul_le_small_rpow i) c, u _ i z c, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem prime_specialization_of_uniformizer (o : One K N p κ) (dp : ∀ i, (p i).natDegree ≤ 3) (chart_linear_comp_eq_transition : ∀ u : Polynomial ℂ, u.natDegree < 3 → ∀ ξ, polynomial_function_sum N p u.eval ξ = u.eval 0)
    (coordinate_mul_j_mem_adjoin : ∀ j, PadicComplexValuation R (U a) f (· j)) (h : GeneralPosition_1 f G d v) {θ : Fin n → V a → ℂ} (t : ∀ i z j, ∃ u : Polynomial ℂ, u.natDegree < 3 ∧ height_estimate_of_quartic_duplication (θ i) z j = u.eval)
    (b : ∀ i, PositiveTraceInvolution K ∅ C fun z => v i z - θ i z) (S : Finset (Fin a)) :
    ∃ v, GeneralPosition_1 f G (d + S.card * ((N + 3) * R)) v ∧ ∀ i, PositiveTraceInvolution K S (κ ^ S.card * C) fun z => v i z - θ i (S.piecewise 0 z) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨v, by simpa using h, by simpa using b⟩
  | insert l S c u =>
    obtain ⟨v, h, b⟩ := u
    rw [card_insert_of_notMem c, add_mul, one_mul, ← add_assoc, pow_succ', mul_assoc]
    refine ⟨_, h.general_position_polynomial_transform g mul_le_small_rpow auxiliary_polynomial_substitution_1 dp (coordinate_mul_j_mem_adjoin l), fun i => ((b i).con_101 o c).congr fun z x => ?_⟩
    obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := t i (S.piecewise 0 z) l
    have : height_estimate_of_quartic_duplication (fun z => v i z - θ i (S.piecewise 0 z)) z l = height_estimate_of_quartic_duplication (v i) z l - u.eval := funext fun ξ => by
      rw [← mem_subfield_of_algebraic_sequence]; simp only [height_estimate_of_quartic_duplication, Pi.sub_apply, update_piecewise_of_notMem _ _ _ c]
    rw [coordinate_polynomial_sum, this, differential_operator_sub (h := u.eval) (analytic_at_coordinate_slice (h.ana_103 g mul_le_small_rpow i) x l (x l)) (analyticAt_id.aeval_polynomial u), chart_linear_comp_eq_transition u u1, piecewise_insert, ← congrFun mem_subfield_of_algebraic_sequence 0]
    rfl

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.recursive_degree_bound_1
