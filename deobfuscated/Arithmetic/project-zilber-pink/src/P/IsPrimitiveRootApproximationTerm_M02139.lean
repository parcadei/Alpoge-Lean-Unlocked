import Mathlib
import P.LieRepresentationOfAdjointGeneration_M35830

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1
open Complex Metric

def complex_approximation_term (N : ℕ) : ℂ := exp (2 * Real.pi * I / N)
def complex_series_term_1 (N : ℕ) (m : ℕ) (s : ℂ) : ℂ := (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, (s * ((complex_approximation_term N) ^ m)⁻¹) ^ k
def complex_function_transform (N : ℕ) (g : ℂ → ℂ) (s : ℂ) : ℂ := ∑ m : Fin N, g (complex_approximation_term N ^ (m : ℕ)) * complex_series_term_1 N m s
def differential_expression_2 (e N : ℕ) (Ψ : (Fin e → ℂ) → ℂ) (x : Fin e → ℂ) : ℂ :=
  ∑ m : Fin e → Fin N, Ψ (fun j => complex_approximation_term N ^ (m j : ℕ)) * ∏ j, complex_series_term_1 N (m j) (x j)

theorem is_primitive_root_approximation_term {N : ℕ} (hN : 0 < N) : IsPrimitiveRoot (complex_approximation_term N) N :=
  Complex.isPrimitiveRoot_exp N hN.ne'

theorem norm_approximation_term_pow {N : ℕ} (hN : 0 < N) (m : ℕ) : ‖complex_approximation_term N ^ m‖ = 1 := by
  rw [norm_pow, (is_primitive_root_approximation_term hN).norm'_eq_one hN.ne', one_pow]

theorem norm_finite_average_le_one {N : ℕ} (hN : 0 < N) (m : ℕ) {s : ℂ} (hs : ‖s‖ ≤ 1) : ‖complex_series_term_1 N m s‖ ≤ 1 := by
  unfold complex_series_term_1
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have h1 : ‖∑ k ∈ Finset.range N, (s * ((complex_approximation_term N) ^ m)⁻¹) ^ k‖ ≤ N := by
    calc ‖∑ k ∈ Finset.range N, (s * ((complex_approximation_term N) ^ m)⁻¹) ^ k‖
        ≤ ∑ k ∈ Finset.range N, ‖(s * ((complex_approximation_term N) ^ m)⁻¹) ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          rw [norm_pow, norm_mul, norm_inv, norm_approximation_term_pow hN, inv_one, mul_one]
          exact pow_le_one₀ (norm_nonneg _) hs
      _ = N := by simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, (s * ((complex_approximation_term N) ^ m)⁻¹) ^ k‖ ≤ (N : ℝ)⁻¹ * N :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 := inv_mul_cancel₀ hN'.ne'

theorem root_pow_mod_order {N : ℕ} (hN : 0 < N) (k : ℕ) : complex_approximation_term N ^ k = complex_approximation_term N ^ (k % N) := by
  conv_lhs => rw [← Nat.div_add_mod k N, pow_add, pow_mul, (is_primitive_root_approximation_term hN).pow_eq_one, one_pow, one_mul]

theorem sum_root_quotients {N : ℕ} (hN : 0 < N) (a l : ℕ) (ha : a < N) (hl : l < N) :
    ∑ m : Fin N, (complex_approximation_term N ^ a * (complex_approximation_term N ^ l)⁻¹) ^ (m : ℕ) = if a = l then (N : ℂ) else 0 := by
  have hw0 : complex_approximation_term N ≠ 0 := by unfold complex_approximation_term; exact Complex.exp_ne_zero _
  rw [Fin.sum_univ_eq_sum_range (fun m => (complex_approximation_term N ^ a * (complex_approximation_term N ^ l)⁻¹) ^ m)]
  split_ifs with h
  · subst h
    rw [mul_inv_cancel₀ (pow_ne_zero _ hw0)]
    simp
  · have eva_108 : complex_approximation_term N ^ a * (complex_approximation_term N ^ l)⁻¹ ≠ 1 := by
      intro h1
      apply h
      have h2 : complex_approximation_term N ^ a = complex_approximation_term N ^ l := by
        have := congrArg (· * complex_approximation_term N ^ l) h1
        simpa [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hw0)] using this
      exact (is_primitive_root_approximation_term hN).pow_inj ha hl h2
    rw [geom_sum_eq eva_108]
    have ten_101 : (complex_approximation_term N ^ a * (complex_approximation_term N ^ l)⁻¹) ^ N = 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm a N, mul_comm l N, pow_mul, pow_mul,
        (is_primitive_root_approximation_term hN).pow_eq_one, one_pow, one_pow, inv_one, mul_one]
    rw [ten_101, sub_self, zero_div]

theorem root_interpolation_monomial {N : ℕ} (hN : 0 < N) (k : ℕ) (s : ℂ) :
    ∑ m : Fin N, (complex_approximation_term N ^ (m : ℕ)) ^ k * complex_series_term_1 N m s = s ^ (k % N) := by
  have hw0 : complex_approximation_term N ≠ 0 := by unfold complex_approximation_term; exact Complex.exp_ne_zero _
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have step : ∀ m : Fin N, (complex_approximation_term N ^ (m : ℕ)) ^ k * complex_series_term_1 N m s =
      (N : ℂ)⁻¹ * ∑ l ∈ Finset.range N, s ^ l * (complex_approximation_term N ^ (k % N) * (complex_approximation_term N ^ l)⁻¹) ^ (m : ℕ) := by
    intro m
    unfold complex_series_term_1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [← root_pow_mod_order hN k]
    rw [mul_pow, mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (m : ℕ) k,
      mul_comm (m : ℕ) l]
    ring
  rw [Finset.sum_congr rfl (fun m _ => step m), ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun l hl => by rw [sum_root_quotients hN (k % N) l (Nat.mod_lt _ hN) (Finset.mem_range.1 hl)])]
  rw [Finset.sum_eq_single (k % N)]
  · simp
    field_simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.mod_lt _ hN)) h

theorem differentiable_grid_interpolant (e N : ℕ) (Ψ : (Fin e → ℂ) → ℂ) : Differentiable ℂ (differential_expression_2 e N Ψ) := by
  unfold differential_expression_2 complex_series_term_1
  fun_prop

theorem exists_power_series_of_disk_bound {φ : ℂ → ℂ} {M : ℝ} (hφ : DifferentiableOn ℂ φ (ball 0 2))
    (hM : ∀ z ∈ ball (0 : ℂ) 2, ‖φ z‖ ≤ M) :
    ∃ a : ℕ → ℂ, (∀ k, ‖a k‖ ≤ M * (2 / 3) ^ k) ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → HasSum (fun k => z ^ k * a k) (φ z) := by
  set R : NNReal := ⟨3 / 2, by norm_num⟩ with hR
  have h_loc_16840 : (R : ℝ) = 3 / 2 := rfl
  have h_lt_205 : (0 : NNReal) < R := by
    rw [← NNReal.coe_lt_coe, h_loc_16840]; norm_num
  have hd : DifferentiableOn ℂ φ (closedBall 0 R) :=
    hφ.mono (closedBall_subset_ball (by rw [h_loc_16840]; norm_num))
  have hps := hd.hasFPowerSeriesOnBall h_lt_205
  have first_period_eq : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp))
  refine ⟨fun k => cauchyPowerSeries φ 0 R k (fun _ => 1), fun k => ?_, fun z hz => ?_⟩
  · have hint : ∫ θ : ℝ in (0)..2 * Real.pi, ‖φ (circleMap 0 R θ)‖ ≤ M * (2 * Real.pi) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi) (C := M)
        (f := fun θ => ‖φ (circleMap 0 R θ)‖) (fun θ _ => by
          rw [norm_norm]
          apply hM
          rw [mem_ball_zero_iff, norm_circleMap_zero, h_loc_16840]
          norm_num)
      calc _ ≤ ‖∫ θ : ℝ in (0)..2 * Real.pi, ‖φ (circleMap 0 R θ)‖‖ := Real.le_norm_self _
        _ ≤ M * |2 * Real.pi - 0| := h1
        _ = M * (2 * Real.pi) := by rw [sub_zero, abs_of_pos (by positivity)]
    have h_integrable_31 : |(R : ℝ)|⁻¹ = 2 / 3 := by rw [h_loc_16840]; norm_num
    calc ‖cauchyPowerSeries φ 0 R k (fun _ => 1)‖
        ≤ ‖cauchyPowerSeries φ 0 R k‖ * ∏ _i : Fin k, ‖(1 : ℂ)‖ := ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖cauchyPowerSeries φ 0 R k‖ := by simp
      _ ≤ ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in (0)..2 * Real.pi, ‖φ (circleMap 0 R θ)‖) * |(R : ℝ)|⁻¹ ^ k :=
          norm_cauchyPowerSeries_le _ _ _ _
      _ ≤ ((2 * Real.pi)⁻¹ * (M * (2 * Real.pi))) * (2 / 3) ^ k := by
          rw [h_integrable_31]; gcongr
      _ = M * (2 / 3) ^ k := by field_simp
  · have hz' : z ∈ Metric.eball (0 : ℂ) R := by
      rw [Metric.eball_coe, mem_ball_zero_iff, h_loc_16840]
      linarith
    have h1 := hps.hasSum hz'
    simp only [zero_add] at h1
    convert h1 using 1
    funext k
    have h2 := (cauchyPowerSeries φ 0 R k).map_smul_univ (fun _ => z) (fun _ => (1 : ℂ))
    simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
    rw [h2]

theorem interpolation_error_le {N : ℕ} (hN : 0 < N) {φ : ℂ → ℂ} {M : ℝ} (hφ : DifferentiableOn ℂ φ (ball 0 2))
    (hM : ∀ z ∈ ball (0 : ℂ) 2, ‖φ z‖ ≤ M) {s : ℂ} (hs : ‖s‖ ≤ 1) :
    ‖φ s - complex_function_transform N φ s‖ ≤ 8 * M * (8 / 9) ^ N := by
  obtain ⟨a, ha, hsum⟩ := exists_power_series_of_disk_bound hφ hM
  have first_period_eq : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp))
  have hI : HasSum (fun k => a k * s ^ (k % N)) (complex_function_transform N φ s) := by
    have h1 : ∀ m : Fin N, HasSum (fun k => (complex_approximation_term N ^ (m : ℕ)) ^ k * a k * complex_series_term_1 N m s)
        (φ (complex_approximation_term N ^ (m : ℕ)) * complex_series_term_1 N m s) :=
      fun m => (hsum _ (norm_approximation_term_pow hN m).le).mul_right _
    have h2 := hasSum_sum (s := Finset.univ) (fun m _ => h1 m)
    unfold complex_function_transform
    convert h2 using 1
    funext k
    rw [← root_interpolation_monomial hN k s, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => by ring)
  have hD := (hsum s hs).sub hI
  have hg : HasSum (fun k : ℕ => 2 * M * (8 / 9) ^ N * (3 / 4) ^ k) (2 * M * (8 / 9) ^ N * 4) := by
    have h1 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)).mul_left
      (2 * M * (8 / 9) ^ N)
    convert h1 using 1
    norm_num
  have hb : ∀ k, ‖s ^ k * a k - a k * s ^ (k % N)‖ ≤ 2 * M * (8 / 9) ^ N * (3 / 4) ^ k := by
    intro k
    by_cases hk : k < N
    · rw [Nat.mod_eq_of_lt hk, mul_comm (s ^ k), sub_self, norm_zero]
      positivity
    · replace hk := not_lt.1 hk
      have e1 : ‖s ^ k * a k - a k * s ^ (k % N)‖ ≤ 2 * (M * (2 / 3) ^ k) := by
        calc _ ≤ ‖s ^ k * a k‖ + ‖a k * s ^ (k % N)‖ := norm_sub_le _ _
          _ ≤ M * (2 / 3) ^ k + M * (2 / 3) ^ k := by
            gcongr
            · rw [norm_mul, norm_pow]
              exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hs)).trans (ha k)
            · rw [norm_mul, norm_pow]
              exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hs)).trans (ha k)
          _ = _ := by ring
      have e2 : (2 / 3 : ℝ) ^ k ≤ (8 / 9) ^ N * (3 / 4) ^ k := by
        calc (2 / 3 : ℝ) ^ k = (8 / 9) ^ k * (3 / 4) ^ k := by rw [← mul_pow]; norm_num
          _ ≤ (8 / 9) ^ N * (3 / 4) ^ k :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 8 / 9) (by norm_num) hk)
              (by positivity)
      calc _ ≤ 2 * (M * (2 / 3) ^ k) := e1
        _ ≤ 2 * (M * ((8 / 9) ^ N * (3 / 4) ^ k)) := by gcongr
        _ = _ := by ring
  calc ‖φ s - complex_function_transform N φ s‖ ≤ 2 * M * (8 / 9) ^ N * 4 := hD.norm_le_of_bounded hg hb
    _ = 8 * M * (8 / 9) ^ N := by ring

theorem perturbed_interpolation_error_le {N : ℕ} (hN : 0 < N) {g φ : ℂ → ℂ} {δ : ℝ} (hg : ∀ z, ‖g z‖ ≤ 1)
    (hφ : DifferentiableOn ℂ φ (ball 0 2)) (h_ne_zero_1036 : ∀ z ∈ ball (0 : ℂ) 2, ‖g z - φ z‖ ≤ δ) {s : ℂ} (hs : ‖s‖ < 1) :
    ‖g s - complex_function_transform N g s‖ ≤ (N + 1) * δ + 8 * (1 + δ) * (8 / 9) ^ N := by
  have hM : ∀ z ∈ ball (0 : ℂ) 2, ‖φ z‖ ≤ 1 + δ := fun z hz => by
    calc ‖φ z‖ = ‖g z - (g z - φ z)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖g z‖ + ‖g z - φ z‖ := norm_sub_le _ _
      _ ≤ 1 + δ := add_le_add (hg z) (h_ne_zero_1036 z hz)
  have det_eq_weight_two_minor : s ∈ ball (0 : ℂ) 2 := by rw [mem_ball_zero_iff]; linarith
  have h1 := interpolation_error_le hN hφ hM hs.le
  have h2 : ‖complex_function_transform N g s - complex_function_transform N φ s‖ ≤ N * δ := by
    unfold complex_function_transform
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ m : Fin N, ‖g (complex_approximation_term N ^ (m : ℕ)) * complex_series_term_1 N m s - φ (complex_approximation_term N ^ (m : ℕ)) * complex_series_term_1 N m s‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _m : Fin N, δ := Finset.sum_le_sum (fun m _ => by
          rw [← sub_mul, norm_mul]
          have hw : complex_approximation_term N ^ (m : ℕ) ∈ ball (0 : ℂ) 2 := by
            rw [mem_ball_zero_iff, norm_approximation_term_pow hN]; norm_num
          exact (mul_le_of_le_one_right (norm_nonneg _) (norm_finite_average_le_one hN m hs.le)).trans (h_ne_zero_1036 _ hw))
      _ = N * δ := by simp
  have h3 := h_ne_zero_1036 s det_eq_weight_two_minor
  calc ‖g s - complex_function_transform N g s‖ = ‖((g s - φ s) + (φ s - complex_function_transform N φ s)) - (complex_function_transform N g s - complex_function_transform N φ s)‖ := by
        congr 1; ring
    _ ≤ ‖(g s - φ s) + (φ s - complex_function_transform N φ s)‖ + ‖complex_function_transform N g s - complex_function_transform N φ s‖ := norm_sub_le _ _
    _ ≤ (‖g s - φ s‖ + ‖φ s - complex_function_transform N φ s‖) + ‖complex_function_transform N g s - complex_function_transform N φ s‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ (δ + 8 * (1 + δ) * (8 / 9) ^ N) + N * δ := by gcongr
    _ = _ := by ring

theorem grid_interpolant_cons {e N : ℕ} (Ψ : (Fin (e + 1) → ℂ) → ℂ) (x : Fin (e + 1) → ℂ) :
    differential_expression_2 (e + 1) N Ψ x = ∑ m0 : Fin N, complex_series_term_1 N m0 (x 0) *
      differential_expression_2 e N (fun y => Ψ (Fin.cons (complex_approximation_term N ^ (m0 : ℕ)) y)) (Fin.tail x) := by
  unfold differential_expression_2
  rw [← (Fin.consEquiv (fun _ => Fin N)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun m0 _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m' _ => ?_)
  rw [Fin.prod_univ_succ]
  have h1 : (fun j => complex_approximation_term N ^ ((Fin.consEquiv (fun _ => Fin N) (m0, m') j : Fin N) : ℕ)) =
      Fin.cons (complex_approximation_term N ^ (m0 : ℕ)) (fun j => complex_approximation_term N ^ (m' j : ℕ)) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [Fin.consEquiv]
  rw [h1]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Fin.tail]
  ring

theorem multivariate_interpolation_of_slice_bounds {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 ≤ δ) : ∀ (e : ℕ) (Ψ : (Fin e → ℂ) → ℂ), (∀ x, ‖Ψ x‖ ≤ 1) →
    (∀ x ∈ ball (0 : Fin e → ℂ) 2, ∀ j, ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball 0 2) ∧
      ∀ s ∈ ball (0 : ℂ) 2, ‖Ψ (Function.update x j s) - φ s‖ ≤ δ) →
    ∀ x : Fin e → ℂ, (∀ j, ‖x j‖ < 1) →
      ‖Ψ x - differential_expression_2 e N Ψ x‖ ≤ ((N : ℝ) + 1) ^ e * (((N : ℝ) + 1) * δ + 8 * (1 + δ) * (8 / 9) ^ N) := by
  intro e
  induction e with
  | zero =>
    intro Ψ _ _ x _
    have h1 : differential_expression_2 0 N Ψ x = Ψ x := by
      unfold differential_expression_2
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Fintype.sum_unique]
      congr 1
      funext j
      exact j.elim0
    rw [h1, sub_self, norm_zero]
    positivity
  | succ e ih =>
    intro Ψ hΨ h_loc_17868 x hx
    set A : ℝ := ((N : ℝ) + 1) * δ + 8 * (1 + δ) * (8 / 9) ^ N with hA
    have h_ne_zero_861 : 0 ≤ A := by positivity
    have hx2 : x ∈ ball (0 : Fin (e + 1) → ℂ) 2 := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]
      intro j
      linarith [hx j]
    obtain ⟨φ, hφ, h_ne_zero_1036⟩ := h_loc_17868 x hx2 0
    set g : ℂ → ℂ := fun s => Ψ (Fin.cons s (Fin.tail x)) with hg
    have hgu : ∀ s, g s = Ψ (Function.update x 0 s) := by
      intro s
      rw [hg]
      congr 1
      conv_rhs => rw [← Fin.cons_self_tail x]
      rw [Fin.update_cons_zero]
    have h1 : ‖g (x 0) - complex_function_transform N g (x 0)‖ ≤ A :=
      perturbed_interpolation_error_le hN (fun z => by rw [hgu]; exact hΨ _) hφ (fun z hz => by rw [hgu]; exact h_ne_zero_1036 z hz) (hx 0)
    have hgx : g (x 0) = Ψ x := by rw [hg]; simp only [Fin.cons_self_tail]
    set h_loc_7724 : Fin N → (Fin e → ℂ) → ℂ := fun m0 y => Ψ (Fin.cons (complex_approximation_term N ^ (m0 : ℕ)) y) with h_loc_20096
    have h2 : ∀ m0 : Fin N, ‖h_loc_7724 m0 (Fin.tail x) - differential_expression_2 e N (h_loc_7724 m0) (Fin.tail x)‖ ≤ ((N : ℝ) + 1) ^ e * A := by
      intro m0
      refine ih (h_loc_7724 m0) (fun y => hΨ _) (fun y hy j => ?_) (Fin.tail x) (fun j => hx j.succ)
      have hy2 : (Fin.cons (complex_approximation_term N ^ (m0 : ℕ)) y : Fin (e + 1) → ℂ) ∈ ball (0 : Fin (e + 1) → ℂ) 2 := by
        rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]
        rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)] at hy
        intro i
        refine Fin.cases ?_ (fun i' => ?_) i
        · rw [Fin.cons_zero, norm_approximation_term_pow hN]; norm_num
        · rw [Fin.cons_succ]; exact hy i'
      obtain ⟨φ', hφ', h_arg_10941⟩ := h_loc_17868 _ hy2 j.succ
      refine ⟨φ', hφ', fun s hs => ?_⟩
      have := h_arg_10941 s hs
      rwa [← Fin.cons_update] at this
    have hsplit := grid_interpolant_cons (N := N) Ψ x
    have hI : complex_function_transform N g (x 0) = ∑ m0 : Fin N, complex_series_term_1 N m0 (x 0) * h_loc_7724 m0 (Fin.tail x) := by
      unfold complex_function_transform
      refine Finset.sum_congr rfl (fun m0 _ => ?_)
      rw [hg, h_loc_20096]
      ring
    have hdiff : Ψ x - differential_expression_2 (e + 1) N Ψ x = (g (x 0) - complex_function_transform N g (x 0)) +
        ∑ m0 : Fin N, complex_series_term_1 N m0 (x 0) * (h_loc_7724 m0 (Fin.tail x) - differential_expression_2 e N (h_loc_7724 m0) (Fin.tail x)) := by
      rw [hsplit, hI, hgx]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hdiff]
    have h3 : ‖∑ m0 : Fin N, complex_series_term_1 N m0 (x 0) * (h_loc_7724 m0 (Fin.tail x) - differential_expression_2 e N (h_loc_7724 m0) (Fin.tail x))‖ ≤
        N * (((N : ℝ) + 1) ^ e * A) := by
      calc _ ≤ ∑ m0 : Fin N, ‖complex_series_term_1 N m0 (x 0) * (h_loc_7724 m0 (Fin.tail x) - differential_expression_2 e N (h_loc_7724 m0) (Fin.tail x))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _m0 : Fin N, ((N : ℝ) + 1) ^ e * A := Finset.sum_le_sum (fun m0 _ => by
            rw [norm_mul]
            exact (mul_le_of_le_one_left (norm_nonneg _) (norm_finite_average_le_one hN m0 (hx 0).le)).trans (h2 m0))
        _ = N * (((N : ℝ) + 1) ^ e * A) := by simp
    have h4 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ e := one_le_pow₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
    calc _ ≤ ‖g (x 0) - complex_function_transform N g (x 0)‖ + ‖∑ m0 : Fin N, complex_series_term_1 N m0 (x 0) *
            (h_loc_7724 m0 (Fin.tail x) - differential_expression_2 e N (h_loc_7724 m0) (Fin.tail x))‖ := norm_add_le _ _
      _ ≤ A + N * (((N : ℝ) + 1) ^ e * A) := add_le_add h1 h3
      _ ≤ ((N : ℝ) + 1) ^ e * A + N * (((N : ℝ) + 1) ^ e * A) := by nlinarith
      _ = ((N : ℝ) + 1) ^ (e + 1) * A := by ring

theorem exists_holomorphic_approx_of_slice_approx : polynomial_coefficient_condition_5 := by
  intro e ε hε
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one e (r := 8 / 9)
    (by rw [abs_of_pos (by norm_num)]; norm_num)
  have exi_115 : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ e * (8 / 9) ^ n < ε / (2 * 2 ^ e * 16) :=
    ht.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, h_loc_8214, hN1⟩ := (exi_115.and (Filter.eventually_ge_atTop 1)).exists
  have lie_103 : 0 < N := hN1
  have h_loc_1546 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set K : ℝ := ((N : ℝ) + 1) ^ e with hK
  have hK0 : 0 < K := by positivity
  set δ : ℝ := min 1 (ε / (2 * (K * ((N : ℝ) + 1)))) with hδ
  have h_lt_109 : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  refine ⟨δ, h_lt_109, fun Ψ hΨ h_loc_17868 => ⟨differential_expression_2 e N Ψ, (differentiable_grid_interpolant e N Ψ).differentiableOn, fun x hx => ?_⟩⟩
  have hxj : ∀ j, ‖x j‖ < 1 := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos] at hx
    exact hx
  have h1 := multivariate_interpolation_of_slice_bounds lie_103 h_lt_109.le e Ψ hΨ h_loc_17868 x hxj
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / (2 * (K * ((N : ℝ) + 1))) := min_le_right _ _
  have h_le_1590 : K ≤ 2 ^ e * (N : ℝ) ^ e := by
    rw [hK, ← mul_pow]
    gcongr
    linarith
  have e1 : K * ((N : ℝ) + 1) * δ ≤ ε / 2 := by
    calc K * ((N : ℝ) + 1) * δ ≤ K * ((N : ℝ) + 1) * (ε / (2 * (K * ((N : ℝ) + 1)))) := by gcongr
      _ = ε / 2 := by field_simp
  have e2 : 16 * K * (8 / 9 : ℝ) ^ N ≤ ε / 2 := by
    have h_loc_69 : (0 : ℝ) ≤ (8 / 9) ^ N := by positivity
    calc 16 * K * (8 / 9 : ℝ) ^ N ≤ 16 * (2 ^ e * (N : ℝ) ^ e) * (8 / 9) ^ N := by gcongr
      _ = 16 * 2 ^ e * ((N : ℝ) ^ e * (8 / 9) ^ N) := by ring
      _ ≤ 16 * 2 ^ e * (ε / (2 * 2 ^ e * 16)) := by gcongr
      _ = ε / 2 := by field_simp
  have h_loc_69 : (0 : ℝ) ≤ (8 / 9) ^ N := by positivity
  calc ‖Ψ x - differential_expression_2 e N Ψ x‖ ≤ K * (((N : ℝ) + 1) * δ + 8 * (1 + δ) * (8 / 9) ^ N) := h1
    _ ≤ K * ((N : ℝ) + 1) * δ + 16 * K * (8 / 9 : ℝ) ^ N := by
        have hh := mul_le_mul_of_nonneg_left hδ1 (by positivity : (0 : ℝ) ≤ 8 * K * (8 / 9) ^ N)
        have parabolic_lie_automorphism_exp_of_nilpotent_ad : K * (((N : ℝ) + 1) * δ + 8 * (1 + δ) * (8 / 9) ^ N) =
            K * ((N : ℝ) + 1) * δ + 8 * K * (8 / 9) ^ N + 8 * K * (8 / 9) ^ N * δ := by ring
        rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
        linarith
    _ ≤ ε := by linarith

end finite_scale_index.polynomial_differentiation_condition_1
