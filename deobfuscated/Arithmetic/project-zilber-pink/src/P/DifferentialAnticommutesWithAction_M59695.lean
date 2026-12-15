import P.ExistsUniformValuationBoundOfIsAlgebra_M77903
import P.AevalPderivPolynomialAeval_M19077
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.IsDependentOverSetMono_M79974
import P.ScaledMulMemFiltration_M32929

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticCoordinates_2
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix MvPolynomial Complex Filter Topology
open scoped Real
variable {D : IsHypersurfacePresentation} {a b r q m M R R' : ℕ}

theorem dot_mul_vec_nonneg_of_mem {y : complex_coordinate_condition D.n ℝ} (h : y ∈ D.X) (x : complex_coordinate_condition D.n ℝ) : 0 ≤ x ⬝ᵥ D.exists_exponential_summability y *ᵥ x :=
  (connectedComponentIn_subset _ _ h).2.posSemidef.dotProduct_mulVec_nonneg x
theorem vanishing_form_nonneg {y : complex_coordinate_condition D.n ℝ} (h : y ∈ D.X) (e : complex_coordinate_condition D.n ℂ) : 0 ≤ exi_107 D y e :=
  (add_nonneg (dot_mul_vec_nonneg_of_mem h fun i => (e i).re) (dot_mul_vec_nonneg_of_mem h fun i => (e i).im)).trans_eq (by
    simp [exi_107, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib])
theorem translated_threshold_of_le (h : TranslatedThresholdFamily D b) (l : b ≤ R) : TranslatedThresholdFamily D R where
  cont_diff_at_smul_fderiv_apply := ⟨le_trans h.cont_diff_at_smul_fderiv_apply.1 l, h.cont_diff_at_smul_fderiv_apply.2.1.trans l, fun i j k => (h.cont_diff_at_smul_fderiv_apply.2.2 i j k).trans (Nat.cast_le.2 l)⟩
  exists_scalar_matrix β z ρ u n t v x := by
    have p : ‖t - z‖ < ρ := mem_ball_iff_norm.1 v
    have k : (ρ / (ρ - ‖t - z‖)) ^ b ≤ (ρ / (ρ - ‖t - z‖)) ^ R :=
      pow_le_pow_right₀ ((one_le_div (sub_pos.2 p)).2 (sub_le_self _ (norm_nonneg _))) l
    exact (h.exists_scalar_matrix β z ρ u n t v x).imp
      (·.trans (mul_le_mul_of_nonneg_right k (dot_mul_vec_nonneg_of_mem (u (Metric.mem_ball_self ((norm_nonneg _).trans_lt p))) x)))
      (·.trans (mul_le_mul_of_nonneg_right k (dot_mul_vec_nonneg_of_mem (u v) x)))
  symmetric_transform_components y u y₁ v e := (h.symmetric_transform_components y u y₁ v e).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (vanishing_form_nonneg u _))
theorem lie_index_condition_mono {N : Fin a → complex_coordinate_condition D.n ℚ} (h : lie_index_condition R N) (l : R ≤ R') : lie_index_condition R' N :=
  ⟨h.1.trans l, fun i j => AckermannBounds_1.is_dependent_over_set_mono_1 (h.2.1 i j) l, h.2.2⟩
theorem quadratic_form_le_of_wronskian_bound {n : ℕ} {γ : matrix_transformation_group n} (h : Adj_101 R γ) (l : R ≤ R') : Adj_101 R' γ := fun i j =>
  (h i j).imp (·.trans (Nat.cast_le.2 l)) (·.trans (Nat.cast_le.2 l))
theorem compatible_valuation_family_antitone {P : matrix_transformation_group D.n} {c c' : ℝ} {y : complex_coordinate_condition D.n ℝ} (h : D.CompatibleValuationFamily P c y) (l : c' ≤ c) : D.CompatibleValuationFamily P c' y :=
  ⟨h.1, h.2.imp fun _ w => ⟨w.1, w.2.1, fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (w.2.2.1 i j), fun v =>
    (mul_le_mul_of_nonneg_right l (Finset.sum_nonneg fun i _ => mul_nonneg (w.2.1 i).le (sq_nonneg _))).trans (w.2.2.2 v)⟩⟩
theorem exponential_sub_one_cube_eq_zero {N : complex_coordinate_condition D.n ℚ} (h : ad D.L ℚ N * ad D.L ℚ N * ad D.L ℚ N = 0) : (D.e2 (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field N)) - 1) ^ 3 = 0 := by
  have e : ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field N)) = (Rat.castHom ℂ).mapMatrix (ad D.L ℚ N) := by
    ext i j; simp [ad, block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, Matrix.sum_apply]
  have z : ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field N)) ^ 3 = 0 := by rw [e, ← map_pow, pow_three', h, map_zero]
  rw [IsHypersurfacePresentation.e2]
  generalize ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field N)) = U at z
  rw [show 1 + U + (2 : ℂ)⁻¹ • U ^ 2 - 1 = U * (1 + (2 : ℂ)⁻¹ • U) by rw [mul_add, mul_one, mul_smul_comm, sq]; abel,
    ((Commute.one_right U).add_right ((Commute.refl U).smul_right _)).mul_pow, z, zero_mul]

section
variable {κ : Type} {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {c c' : ℕ → ℕ → ℕ}
theorem coordinate_complexity_transfer {𝔉 h_arg_7054 : complex_coordinate_condition D.n ℝ → Prop} (h : PolynomialMethods.F.coordinate_polynomial_complexity D θ 𝔉 c) (u : ∀ y, h_arg_7054 y → 𝔉 y) (l : ∀ δ e, c δ e ≤ c' δ e) :
    PolynomialMethods.F.coordinate_polynomial_complexity D θ h_arg_7054 c' := fun δ e W e0 w T S v t s k =>
  h δ e W e0 w T S v t (fun p x => ⟨(s p x).1, u _ (s p x).2.1, (s p x).2.2⟩)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 (l δ e)) (Real.rpow_nonneg (zero_le_one.trans t) _)).trans_lt k)
theorem coordinate_complexity_exists_finite {ι : Type} [Fintype ι] {𝔉 : ι → complex_coordinate_condition D.n ℝ → Prop} (h : ∀ i, PolynomialMethods.F.coordinate_polynomial_complexity D θ (𝔉 i) c) (k : Fintype.card ι ≤ R) :
    PolynomialMethods.F.coordinate_polynomial_complexity D θ (fun y => ∃ i, 𝔉 i y) fun δ e => R * c δ e := by
  classical
  intro δ e W e0 w T S v t s lt
  obtain ⟨i, hi⟩ : ∃ i, c δ e * T ^ (1 / (e : ℝ)) < (S.filter (𝔉 i)).card := by
    by_contra! n
    have h1 : S.card ≤ ∑ i, (S.filter (𝔉 i)).card := (Finset.card_le_card fun p x => (s p x).2.1.elim fun i z =>
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨x, z⟩⟩).trans Finset.card_biUnion_le
    have h2 : (S.card : ℝ) ≤ ∑ _i : ι, c δ e * T ^ (1 / (e : ℝ)) :=
      (Nat.cast_le.2 h1).trans ((Nat.cast_sum _ _).trans_le (Finset.sum_le_sum fun i _ => n i))
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h2
    refine lt.not_ge (h2.trans ?_)
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 k) (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (zero_le_one.trans t) _))
  obtain ⟨p, x, p', x', z⟩ := h i δ e W e0 w T _ v t
    (fun p x => let ⟨x, z⟩ := Finset.mem_filter.1 x; ⟨(s p x).1, z, (s p x).2.2⟩) hi
  exact ⟨p, (Finset.mem_filter.1 x).1, p', (Finset.mem_filter.1 x').1, z⟩
theorem polynomial_complexity_empty : PolynomialMethods.F.coordinate_polynomial_complexity D θ (fun _ => False) c :=
  coordinate_complexity_transfer (coordinate_complexity_exists_finite (R := 1) (c := c) (ι := Empty) (𝔉 := fun _ _ => False) (·.elim) (by simp)) (fun _ => False.elim) fun _ _ => (one_mul _).le
end

theorem valuation_refinement_mono_1 (k : ℕ) (l : a ≤ b) : exists_ring_maps_with_nilpotent_images k a ≤ exists_ring_maps_with_nilpotent_images k b := k.rec l fun _ => Nat.pow_le_pow_right two_pos
theorem valuation_refinement_mono_2 {j k : ℕ} (l : j ≤ k) : exists_ring_maps_with_nilpotent_images j a ≤ exists_ring_maps_with_nilpotent_images k a := monotone_nat_of_le_succ (f := (exists_ring_maps_with_nilpotent_images · a)) (fun _ => Nat.lt_two_pow_self.le) l
theorem refinement_mul {k : ℕ} (u : a ≤ exists_ring_maps_with_nilpotent_images k R) (v : b ≤ exists_ring_maps_with_nilpotent_images k R) : a * b ≤ exists_ring_maps_with_nilpotent_images (k + 2) R :=
  (Nat.mul_le_mul (u.trans Nat.lt_two_pow_self.le) (v.trans Nat.lt_two_pow_self.le)).trans ((pow_add _ _ _).ge.trans
    (Nat.pow_le_pow_right two_pos ((two_mul _).ge.trans (Nat.mul_le_pow (by decide) _))))
theorem sum_power_bound {B C : ℕ} {u v σ : ℝ} (u0 : 0 ≤ u) (v0 : 0 ≤ v) (s0 : 0 ≤ σ) (vector_submodule_of_matrix : 1 ≤ B) (hu : u ≤ B * Real.exp (B * σ))
    (wed_100 : v ≤ B * Real.exp (B * σ)) (h : (b * (3 * B)) ^ b ≤ C) (h' : b * B ≤ C) : exists_uniform_valuation_bound_of_is_algebraic b (u + v) ≤ C * Real.exp (C * σ) := by
  have o : 1 ≤ B * Real.exp (B * σ) := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 vector_submodule_of_matrix) (Real.one_le_exp (by positivity))
  calc exists_uniform_valuation_bound_of_is_algebraic b (u + v) ≤ (b * (3 * (B * Real.exp (B * σ)))) ^ b :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) b.cast_nonneg) b
    _ = ((b * (3 * B)) ^ b : ℕ) * Real.exp ((b * B : ℕ) * σ) := by
        push_cast; rw [mul_assoc (b : ℝ) B σ, Real.exp_nat_mul (B * σ) b, ← mul_pow]; congr 1; ring
    _ ≤ _ := mul_le_mul (Nat.cast_le.2 h) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h') s0)) (Real.exp_pos _).le
        C.cast_nonneg

theorem affine_height_le_of_pullback_vanishes : WeightedColumnData (3 / 4) a ⊆ WeightedColumnData 1 a := fun _ h j => lt_trans (by norm_num) (h j)
theorem uniform_arithmetic_bounds : PolarizedPeriodData a ⊆ WeightedColumnData (3 / 4) a := fun _ h j => lt_trans (by norm_num) (h j).2
theorem norm_eval_product_coeff (z : V a) (j : Fin a) : ‖eval_product_coeff_relation z j‖ = Real.exp (-(2 * π) * (z j).im) := by rw [eval_product_coeff_relation, norm_exp]; simp
theorem eval_product_mem_comparison {z : V a} (h : z ∈ WeightedColumnData (3 / 4) a) : eval_product_coeff_relation z ∈ BoundedMatrixComparison 900 a := fun j => ⟨exp_ne_zero _, by
  rw [norm_eval_product_coeff]
  have abv_100 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  have : Real.exp 1 ^ 6 ≤ 3 ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 6
  refine (Real.exp_le_exp.2 (show _ ≤ (6 : ℝ) by nlinarith [h j, Real.pi_le_four, Real.pi_pos])).trans_lt ?_
  linarith⟩
theorem maps_to_bounded_matrix_comparison : Set.MapsTo eval_product_coeff_relation (WeightedColumnData (3 / 4) a) (BoundedMatrixComparison 1000 a) := fun _ h => bounded_matrix_comparison_mono_1 (by norm_num) (eval_product_mem_comparison h)
theorem exists_lift_in_vertical_strip {x : V a} (h : x ∈ GeneratedFunctionAlgebra a) : ∃ z : V a, (∀ j, |(z j).re| < 1 ∧ 0 ≤ (z j).im) ∧ eval_product_coeff_relation z = x := by
  have p := Real.pi_pos
  refine ⟨fun j => ⟨arg (x j) / (2 * π), -Real.log ‖x j‖ / (2 * π)⟩, fun j => ⟨?_, ?_⟩, funext fun j => ?_⟩
  · show |arg (x j) / (2 * π)| < 1
    rw [abs_div, abs_of_pos Real.two_pi_pos, div_lt_one Real.two_pi_pos]
    linarith [abs_arg_le_pi (x j)]
  · exact div_nonneg (neg_nonneg.2 (Real.log_nonpos (norm_nonneg _) (h j).2)) Real.two_pi_pos.le
  · refine Eq.trans (congrArg exp (Complex.ext ?_ ?_)) (exp_log (h j).1)
    · simp [log_re]; field_simp
    · simp [log_im]; field_simp
def differential_anticommutes_with_action (z : V a) : V a →L[ℂ] V a := .pi fun j => eval_product_coeff_relation z j • (2 * π * I : ℂ) • .proj j
theorem has_deriv_at_product_coordinate (z : V a) : HasFDerivAt eval_product_coeff_relation (differential_anticommutes_with_action z) z := hasFDerivAt_pi.2 fun j => ((hasFDerivAt_apply j z).const_mul (2 * π * I : ℂ)).cexp
theorem analytic_at_product_coeff (z : V a) : AnalyticAt ℂ eval_product_coeff_relation z := analyticAt_pi_iff.2 fun j =>
  (analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt z)).cexp'
theorem differential_single (z : V a) (j : Fin a) : differential_anticommutes_with_action z (Pi.single j 1) = (2 * π * I * eval_product_coeff_relation z j) • Pi.single j 1 := funext fun i => by
  rcases eq_or_ne i j with rfl | h
  · simp [differential_anticommutes_with_action, mul_comm]
  · simp [differential_anticommutes_with_action, h]
theorem differential_injective (z : V a) : Function.Injective (differential_anticommutes_with_action z) := fun _ _ h => funext fun j =>
  mul_left_cancel₀ two_pi_I_ne_zero (mul_left_cancel₀ (exp_ne_zero _) (congrFun h j))
theorem eventually_ne_of_injective_fderiv {φ : V a → V r} {z : V a} (d : DifferentiableAt ℂ φ (eval_product_coeff_relation z)) (i : Function.Injective (fderiv ℂ φ (eval_product_coeff_relation z))) (v : V r) :
    ∀ᶠ w in 𝓝[≠] z, φ (eval_product_coeff_relation w) ≠ v :=
  (d.hasFDerivAt.comp z (has_deriv_at_product_coordinate z)).eventually_ne
    ((((fderiv ℂ φ (eval_product_coeff_relation z)).comp (differential_anticommutes_with_action z)).toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 (i.comp (differential_injective z)))).imp fun _ h => h.2)
theorem im_add_one_nonneg {z : V a} (u : z ∈ WeightedColumnData (3 / 4) a) (j : Fin a) : 0 ≤ (z j).im + 1 := by linarith [u j]
theorem exponential_bound_of_coefficient_estimate {z : V a} (u : z ∈ WeightedColumnData (3 / 4) a) {x : ℝ} (h : x * ∏ j, ‖eval_product_coeff_relation z j‖ ^ R ≤ R') (l : R' ≤ b) (l' : 8 * R ≤ b) :
    x ≤ b * Real.exp (b * ∑ j, ((z j).im + 1)) := by
  simp only [norm_eval_product_coeff, ← Real.exp_nat_mul, ← Real.exp_sum] at h
  rw [← le_mul_inv_iff₀ (Real.exp_pos _), ← Real.exp_neg] at h
  refine h.trans (mul_le_mul (Nat.cast_le.2 l) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le b.cast_nonneg)
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l') (im_add_one_nonneg u j))
  have : 2 * π * (z j).im ≤ 8 * ((z j).im + 1) := by nlinarith [im_add_one_nonneg u j, Real.pi_le_four, Real.pi_pos]
  have := mul_le_mul_of_nonneg_left this (R.cast_nonneg (α := ℝ))
  push_cast; linarith
theorem polynomial_growth_le_exponential {z : V a} (u : z ∈ WeightedColumnData (3 / 4) a) (v : ∀ j, |(z j).re| ≤ 1) (l : R * 3 ^ R ≤ b) (l' : R ≤ b) :
    R * (1 + ‖z‖) ^ R ≤ b * Real.exp (b * ∑ j, ((z j).im + 1)) := by
  have s0 : 0 ≤ ∑ j, ((z j).im + 1) := Finset.sum_nonneg fun j _ => im_add_one_nonneg u j
  have n : ‖z‖ ≤ 2 + ∑ j, ((z j).im + 1) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
    have := Finset.single_le_sum (f := fun j => (z j).im + 1) (fun j _ => im_add_one_nonneg u j) (Finset.mem_univ j)
    have : |(z j).im| ≤ (z j).im + 2 := abs_le.2 ⟨by linarith [u j], by linarith⟩
    linarith [norm_le_abs_re_add_abs_im (z j), v j]
  generalize ∑ j, ((z j).im + 1) = σ at s0 n
  calc R * (1 + ‖z‖) ^ R ≤ R * (3 * Real.exp σ) ^ R :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp σ]) R) R.cast_nonneg
    _ = (R * 3 ^ R : ℕ) * Real.exp (R * σ) := by push_cast; rw [Real.exp_nat_mul, mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul (Nat.cast_le.2 l) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l') s0)) (Real.exp_pos _).le
        b.cast_nonneg

theorem analytic_at_cone_coordinates {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (c : holds_after_finite_extension.HomogeneousConePresentation D) {y : E → complex_coordinate_condition D.n ℝ} {z : E} {f : complex_coordinate_condition D.n ℝ → ℂ}
    (u : ∀ᶠ w in 𝓝 z, y w ∈ D.X) (n : AnalyticAt ℂ (fun w => D.co D.y₀ (y w)) z) (h : analytic_matrix_data.analytic_at_point D f (y z)) :
    AnalyticAt ℂ (fun w => f (y w)) z := by
  obtain ⟨φ, p, k⟩ := h
  obtain ⟨L, hL⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have e : ∀ x ∈ D.X, L (D.co D.y₀ x) = c.cd x := fun x v => (congrArg L (c.bij.2 x v).2.2).symm.trans (LinearMap.congr_fun hL (c.cd x))
  have t : ContinuousAt y z := by
    refine ContinuousAt.congr (f := fun w => c.pt (L (D.co D.y₀ (y w)))) ?_ (u.mono fun w v => (congrArg c.pt (e _ v)).trans (c.bij.2 _ v).2.1)
    refine ContinuousAt.comp' (g := c.pt) (f := fun w => L (D.co D.y₀ (y w))) ?_
      (ContinuousAt.comp' (g := L) L.continuous_of_finiteDimensional.continuousAt n.continuousAt)
    exact (c.ana_103.1 _ ((e _ u.self_of_nhds).symm ▸ (c.bij.2 _ u.self_of_nhds).1)).continuousAt
  exact (AnalyticAt.comp (f := fun w => D.co D.y₀ (y w)) p n).congr (((tendsto_nhdsWithin_iff.2 ⟨t, u⟩).eventually k).mono fun w v => v.symm)

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticCoordinates_2
