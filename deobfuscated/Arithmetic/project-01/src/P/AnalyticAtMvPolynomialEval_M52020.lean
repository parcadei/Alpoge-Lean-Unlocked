import Mathlib
import P.RootPairingTrichotomy_M88794
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelGeometry.holds_for_admissible_forms

section Calculus
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

private lemma analytic_at_mv_polynomial_eval_1 {σ : Type} (f : E → σ → ℝ) (x : E)
    (hf : ∀ e, AnalyticAt ℝ (fun y => f y e) x) (P : MvPolynomial σ ℝ) :
    AnalyticAt ℝ (fun y => MvPolynomial.eval (f y) P) x := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (hf i)

private lemma analytic_at_log_polynomial_eval {σ : Type} (f : E → σ → ℝ) (x : E)
    (hf : ∀ e, AnalyticAt ℝ (fun y => f y e) x) (P : MvPolynomial σ ℝ)
    (hP : 0 < MvPolynomial.eval (f x) P) :
    AnalyticAt ℝ (fun y => Real.log (MvPolynomial.eval (f y) P)) x :=
  AnalyticAt.comp (f := fun y => MvPolynomial.eval (f y) P) (analyticAt_log hP)
    (analytic_at_mv_polynomial_eval_1 f x hf P)

private lemma abs_eval_le_of_coeff_bound_1 {σ : Type} (P : MvPolynomial σ ℝ) : ∃ (A : ℝ) (d : ℕ), 0 ≤ A ∧
    ∀ (x : σ → ℝ) (X : ℝ), 1 ≤ X → (∀ e, |x e| ≤ X) → |MvPolynomial.eval x P| ≤ A * X ^ d := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨|a|, 0, abs_nonneg a, fun x X _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨A, d, hA, h⟩ := hp
    obtain ⟨A', d', hA', h'⟩ := hq
    refine ⟨A + A', max d d', add_nonneg hA hA', fun x X hX hx => ?_⟩
    rw [MvPolynomial.eval_add, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ((h x X hX hx).trans ?_) ((h' x X hX hx).trans ?_))
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (le_max_left d d')) hA
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (le_max_right d d')) hA'
  | mul_X p i hp =>
    obtain ⟨A, d, hA, h⟩ := hp
    refine ⟨A, d + 1, hA, fun x X hX hx => ?_⟩
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_X, abs_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (h x X hX hx) (hx i) (abs_nonneg _)
      (mul_nonneg hA (pow_nonneg (zero_le_one.trans hX) d))

variable {m n m' n' : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private lemma linear_map_matrix_entry (L : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) (M : Matrix m n ℝ) (i : m')
    (j : n') : L M i j = ∑ k, ∑ l, M k l * L (single k l 1) i j := by
  conv_lhs => rw [matrix_eq_sum_single M]
  have hs : ∀ k l, single k l (M k l) = M k l • single k l (1 : ℝ) := fun k l => by
    ext a b
    by_cases h : k = a ∧ l = b <;> simp_all
  simp only [hs, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

private lemma matrix_analytic_on_linear_comp (L : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) (F : E → Matrix m n ℝ) (s : Set E)
    (hF : matrix_analytic_on ℝ F s) : matrix_analytic_on ℝ (fun x => L (F x)) s := by
  intro i j x hx
  have he : (fun y => L (F y) i j) = ∑ k, ∑ l, fun y => F y k l * L (single k l 1) i j := by
    ext y
    simp [linear_map_matrix_entry L (F y) i j, Finset.sum_apply]
  rw [he]
  exact Finset.analyticAt_sum _ fun k _ => Finset.analyticAt_sum _ fun l _ =>
    (hF k l x hx).mul analyticAt_const

private lemma directional_derivative_linear_comp (L : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) (F : E → Matrix m n ℝ) (x v : E)
    (hF : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) x) :
    matrix_directional_derivative ℝ (fun y => L (F y)) x v = L (matrix_directional_derivative ℝ F x v) := by
  ext i j
  have he : (fun y => L (F y) i j) = fun y => ∑ k, ∑ l, F y k l * L (single k l 1) i j :=
    funext fun y => linear_map_matrix_entry L (F y) i j
  have hd : HasFDerivAt (fun y => ∑ k, ∑ l, F y k l * L (single k l 1) i j)
      (∑ k, ∑ l, L (single k l 1) i j • fderiv ℝ (fun y => F y k l) x) x :=
    HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun l _ => (hF k l).hasFDerivAt.mul_const _
  rw [linear_map_matrix_entry L (matrix_directional_derivative ℝ F x v) i j]
  simp only [matrix_directional_derivative, of_apply, he, hd.fderiv, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul, mul_comm]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
private lemma directional_derivative_comp_1 (F : E' → Matrix m n ℝ) (τ : E → E') (x v : E)
    (hF : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) (τ x)) (hτ : DifferentiableAt ℝ τ x) :
    matrix_directional_derivative ℝ (fun y => F (τ y)) x v = matrix_directional_derivative ℝ F (τ x) (fderiv ℝ τ x v) := by
  ext i j
  have h := fderiv_comp x (hF i j) hτ
  simp only [matrix_directional_derivative, of_apply]
  exact congrArg (fun T => T v) h

end Calculus

theorem analytic_measure_norm_bound : finite_norm_bound_of_continuous := by
  intro _ complex_real_data hK1 g p r _ _ _ _ R B hB
  obtain ⟨hopen, h_lt_451, -⟩ := complex_real_data g
  obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial (coordinate_linear_map_2 g × coordinate_linear_map_2 g) ℝ, Q = Matrix.det (Matrix.of fun a b : r =>
      ∑ k, ∑ l, MvPolynomial.C (B k a) * R.Hp k l * MvPolynomial.C (B l b)) := ⟨_, rfl⟩
  have h_loc_17352 : ∀ J : upper_half_plane_relation g ℝ,
      MvPolynomial.eval (fun e => J e.1 e.2) Q = (Bᵀ * blo_100 R.Hp J * B).det := by
    intro J
    rw [hQ, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    ext a b
    simp [Matrix.mul_apply, Finset.sum_mul, blo_100]
    rw [Finset.sum_comm]
  have hpos : ∀ v ∈ weight_submonoid g, 0 < (Bᵀ * blo_100 R.Hp (lift_paired_indices v) * B).det := fun v wed_100 => by
    have h := (R.pos v wed_100).conjTranspose_mul_mul_same hB
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h.det_pos
  have mem_adjoint_orbit_approximation_1 : ∀ v ∈ weight_submonoid g, ∀ i j, AnalyticAt ℝ (fun w => blo_100 R.Hp (lift_paired_indices w) i j) v :=
    fun v wed_100 i j => by
      simp only [blo_100, of_apply]
      have h := analytic_at_mv_polynomial_eval_1 (E := invariant_forms_submodule g) (fun w e => lift_paired_indices w e.1 e.2) v (fun e => h_lt_451 e.1 e.2 v wed_100)
        (R.Hp i j)
      exact h
  have key : ∀ (τ : ℂ → invariant_forms_submodule g) (u : ℂ), AnalyticAt ℂ τ u → τ u ∈ weight_submonoid g →
      0 ≤ etale_solution_det (fun z => matrix_pair_invariant (blo_100 R.Hp (lift_paired_indices (τ z))) B) u ∧
      (etale_solution_det (fun z => matrix_pair_invariant (blo_100 R.Hp (lift_paired_indices (τ z))) B) u = 0 →
        ∃ C : Matrix r r ℝ, R.mal_100 (matrix_directional_derivative ℝ (fun z => lift_paired_indices (τ z)) u 1) * B = B * C) := by
    intro τ u hτ hu
    have exi_115 : ∀ᶠ z in 𝓝 u, AnalyticAt ℂ τ z ∧ τ z ∈ weight_submonoid g :=
      hτ.eventually_analyticAt.and (hτ.continuousAt.preimage_mem_nhds (hopen.mem_nhds hu))
    have h_mem_1880 : ∀ z, AnalyticAt ℂ τ z → τ z ∈ weight_submonoid g → ∀ i j,
        AnalyticAt ℝ (fun y => lift_paired_indices (τ y) i j) z := fun z hz hzs i j =>
      (h_lt_451 i j (τ z) hzs).comp (hz.restrictScalars (𝕜 := ℝ))
    have hAn : matrix_analytic_on ℝ (fun z => lift_paired_indices (τ z)) {u} := fun i j z hz => by
      rw [Set.mem_singleton_iff.mp hz]
      exact h_mem_1880 u hτ hu i j
    have hH : matrix_analytic_on ℝ (fun z => blo_100 R.Hp (lift_paired_indices (τ z))) {u} := fun i j z hz => by
      rw [Set.mem_singleton_iff.mp hz]
      exact (mem_adjoint_orbit_approximation_1 (τ u) hu i j).comp (hτ.restrictScalars (𝕜 := ℝ))
    have hrel : ∀ᶠ z in 𝓝 u, (blo_100 R.Hp (lift_paired_indices (τ z))).PosDef ∧ ∀ w : ℂ,
        matrix_directional_derivative ℝ (fun y => blo_100 R.Hp (lift_paired_indices (τ y))) z w =
          blo_100 R.Hp (lift_paired_indices (τ z)) * matrix_directional_derivative ℝ (fun y => R.mal_100 (lift_paired_indices (τ y))) z (I * w) := by
      filter_upwards [exi_115] with z ⟨hz, hzs⟩
      refine ⟨R.pos _ hzs, fun w => ?_⟩
      have h_diff_64 : DifferentiableAt ℝ τ z := (hz.restrictScalars (𝕜 := ℝ)).differentiableAt
      have hI : fderiv ℝ τ z (I * w) = I • fderiv ℝ τ z w := by
        rw [(hz.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
        simp only [ContinuousLinearMap.coe_restrictScalars']
        rw [← smul_eq_mul, map_smul]
      rw [directional_derivative_comp_1 (fun v => blo_100 R.Hp (lift_paired_indices v)) τ z w
          (fun i j => (mem_adjoint_orbit_approximation_1 _ hzs i j).differentiableAt) h_diff_64, R.aev_100 _ hzs,
        directional_derivative_linear_comp R.mal_100 (fun y => lift_paired_indices (τ y)) z (I * w)
          (fun i j => (h_mem_1880 z hz hzs i j).differentiableAt),
        directional_derivative_comp_1 lift_paired_indices τ z (I * w) (fun i j => (h_lt_451 i j _ hzs).differentiableAt) h_diff_64, hI]
    have hK : matrix_analytic_on ℝ (fun z => R.mal_100 (lift_paired_indices (τ z))) {u} := matrix_analytic_on_linear_comp R.mal_100 _ _ hAn
    obtain ⟨h0, h1⟩ := hK1 p r _ _ B u hH hK hrel hB
    refine ⟨h0, fun hl => ?_⟩
    obtain ⟨C, hC⟩ := h1 hl
    refine ⟨C, ?_⟩
    rwa [directional_derivative_linear_comp R.mal_100 (fun y => lift_paired_indices (τ y)) u 1
      (fun i j => (h_mem_1880 u hτ hu i j).differentiableAt)] at hC
  refine ⟨⟨fun v wed_100 => ?_, fun τ u hτ hu => (key τ u hτ hu).1, ?_⟩,
    fun τ u hτ hu hl => (key τ u hτ hu).2 hl⟩
  ·
    have he : (fun w => matrix_pair_invariant (blo_100 R.Hp (lift_paired_indices w)) B) =
        fun w => Real.log (MvPolynomial.eval (fun e => lift_paired_indices w e.1 e.2) Q) :=
      funext fun w => by rw [h_loc_17352]; rfl
    rw [he]
    have hp : 0 < MvPolynomial.eval (fun e => lift_paired_indices v e.1 e.2) Q := by
      rw [h_loc_17352]
      exact hpos v wed_100
    have h := analytic_at_log_polynomial_eval (E := invariant_forms_submodule g) (σ := coordinate_linear_map_2 g × coordinate_linear_map_2 g) (fun w e => lift_paired_indices w e.1 e.2) v
      (fun e => h_lt_451 e.1 e.2 v wed_100) Q
    exact h hp
  ·
    obtain ⟨A, d, hA, noe_100⟩ := abs_eval_le_of_coeff_bound_1 Q
    have exc_100 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨Real.log (A + 1) / Real.log 2 + d,
      add_nonneg (div_nonneg (Real.log_nonneg (by linarith)) exc_100.le) (Nat.cast_nonneg d),
      fun v wed_100 X hX blo_104 => ?_⟩
    have h_loc_24386 : 0 < X := by linarith
    have hb := noe_100 (fun e => lift_paired_indices v e.1 e.2) X (by linarith) (fun e => blo_104 e.1 e.2)
    rw [h_loc_17352] at hb
    have h_le_3053 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
    have hA1 : Real.log (A + 1) ≤ Real.log (A + 1) / Real.log 2 * Real.log X := by
      rw [div_mul_eq_mul_div, le_div_iff₀ exc_100]
      exact mul_le_mul_of_nonneg_left h_le_3053 (Real.log_nonneg (by linarith))
    calc matrix_pair_invariant (blo_100 R.Hp (lift_paired_indices v)) B = Real.log (Bᵀ * blo_100 R.Hp (lift_paired_indices v) * B).det := rfl
      _ ≤ Real.log ((A + 1) * X ^ d) := by
        refine Real.log_le_log (hpos v wed_100) ((le_abs_self _).trans (hb.trans ?_))
        exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h_loc_24386.le d)
      _ = Real.log (A + 1) + d * Real.log X := by
        rw [Real.log_mul (by linarith) (pow_pos h_loc_24386 d).ne', Real.log_pow]
      _ ≤ (Real.log (A + 1) / Real.log 2 + d) * Real.log X := by
        rw [add_mul]
        linarith

end SiegelGeometry.holds_for_admissible_forms
