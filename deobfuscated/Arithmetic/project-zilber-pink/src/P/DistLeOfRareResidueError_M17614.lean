import P.MatrixBoundsOfEntrywiseApprox_M81511
import P.IsDependentOverSetMono_M79974

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.recursive_degree_bound_1
open Finset Filter Topology Function Complex
open scoped Classical Real
variable {a n R : ℕ} {z : V a} {j : Fin a} {ξ : ℂ} {M T : InvolutionPreservingRepresentation n}

def has_normalized_inverse_data {l k : Type} (c : ℝ) (M : Matrix l k ℂ) : Prop := ∀ i j, ‖M i j‖ ≤ c
theorem has_normalized_inverse_data.mono {l k : Type} {c c' : ℝ} {M : Matrix l k ℂ} (h : has_normalized_inverse_data c M) (u : c ≤ c') : has_normalized_inverse_data c' M := fun i j => (h i j).trans u
theorem has_normalized_inverse_data.mul {l k : Type} {t : ℕ} {c c' : ℝ} {M : Matrix l (Fin t) ℂ} {M' : Matrix (Fin t) k ℂ} (h : has_normalized_inverse_data c M) (h' : has_normalized_inverse_data c' M') (u : t ≤ R)
    (p : 0 ≤ c) (p' : 0 ≤ c') : has_normalized_inverse_data (R * (c * c')) (M * M') := fun i j => by
  rw [Matrix.mul_apply]
  refine (norm_sum_le_of_le _ (n := fun _ => c * c') fun s _ => (norm_mul_le _ _).trans (mul_le_mul (h i s) (h' s j) (norm_nonneg _) p)).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 u) (mul_nonneg p p')
theorem bounded_one : has_normalized_inverse_data 1 (1 : InvolutionPreservingRepresentation n) := fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp
theorem analytic_at_matrix_mul_entry {l k : Type} {t : ℕ} {P : V a → Matrix l (Fin t) ℂ} {Q : V a → Matrix (Fin t) k ℂ} (p : ∀ i j, AnalyticAt ℂ (P · i j) z)
    (q : ∀ i j, AnalyticAt ℂ (Q · i j) z) (i : l) (j : k) : AnalyticAt ℂ (fun w => (P w * Q w) i j) z := by
  simp only [Matrix.mul_apply]; exact Finset.analyticAt_fun_sum _ fun s _ => (p i s).mul (q s j)
theorem analytic_at_matrix_transform (j : Fin a) : AnalyticAt ℂ (fun w : V a => w j) z := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt z
def determinant_product_equations (M : InvolutionPreservingRepresentation n) (ξ : ℂ) : InvolutionPreservingRepresentation n := 1 + ξ • M + (ξ * (ξ - 1) * 2⁻¹) • (M * M)
theorem determinant_product_equations_add (h : M ^ 3 = 0) (ξ η : ℂ) : determinant_product_equations M (ξ + η) = determinant_product_equations M ξ * determinant_product_equations M η := by
  have h3 : M * (M * M) = 0 := by rw [← h, pow_three]
  simp only [determinant_product_equations, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc, h3, mul_zero, smul_zero, add_zero]
  module
theorem commute_matrix_polynomial (h : Commute T M) (ξ : ℂ) : Commute T (determinant_product_equations M ξ) :=
  ((Commute.one_right _).add_right (h.smul_right _)).add_right ((h.mul_right h).smul_right _)
theorem norm_exp_partial_sum_le (b : ContainsSpecialLinear_1 R) (u : n ≤ R) (h : has_normalized_inverse_data (2 * R) M) {t : ℝ} (p : 0 ≤ t) (x : ‖ξ‖ ≤ 6 + t) : has_normalized_inverse_data (R ^ 4 * Real.exp (2 * t)) (determinant_product_equations M ξ) := fun i k => by
  have r : (65536 : ℝ) ≤ R := by exact_mod_cast b
  have s := Real.add_one_le_exp t
  have e : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [two_mul, Real.exp_add]
  generalize Real.exp t = σ at s e
  have x1 : ‖ξ‖ ≤ 7 * σ := by linarith
  have deformed_anticommutator : ‖ξ - 1‖ ≤ 7 * σ := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have s1 : 1 ≤ σ := by linarith
  have add_le_mul_add_div : (R : ℝ) ≤ R ^ 3 := le_self_pow₀ (by linarith) (by decide)
  have mixed_anticommutator_eq_scaled_delta : ‖ξ‖ * ‖M i k‖ ≤ 7 * (σ * σ) * (2 * R ^ 3) := mul_le_mul (by nlinarith) ((h i k).trans (by linarith)) (norm_nonneg _) (by positivity)
  have y2 : ‖ξ‖ * ‖ξ - 1‖ * 2⁻¹ * ‖(M * M) i k‖ ≤ 7 * σ * (7 * σ) * 2⁻¹ * (R * (2 * R * (2 * R))) := by
    gcongr; exact h.mul h u (by positivity) (by positivity) i k
  have frame_residual : 1 ≤ σ * σ * R ^ 3 := one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith)
  simp only [determinant_product_equations, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e]
  refine norm_add₃_le.trans ?_
  simp only [norm_mul, norm_inv, Complex.norm_ofNat]
  nlinarith [bounded_one i k]
theorem exists_aeval_compatible_specialization (b : ContainsSpecialLinear_1 R) (u : n ≤ R) {N : Fin a → InvolutionPreservingRepresentation n} (h : ∀ j, N j ^ 3 = 0 ∧ (∀ l, Commute (N j) (N l)) ∧ has_normalized_inverse_data (2 * R) (N j)) (S : Finset (Fin a)) :
    ∃ Θ : V a → InvolutionPreservingRepresentation n, (∀ z w, Θ (z + w) = Θ z * Θ w) ∧ (∀ j ξ, Θ (Pi.single j ξ) = if j ∈ S then determinant_product_equations (N j) ξ else 1) ∧ (∀ j z, Commute (N j) (Θ z)) ∧
      (∀ z i k, AnalyticAt ℂ (Θ · i k) z) ∧ Θ 0 = 1 ∧
        ∀ z (t : Fin a → ℝ), (∀ j, 0 ≤ t j ∧ ‖z j‖ ≤ 6 + t j) → has_normalized_inverse_data ((R ^ 5) ^ S.card * Real.exp (2 * ∑ j ∈ S, t j)) (Θ z) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, by simp, by simp, by simp, fun _ _ _ => analyticAt_const, rfl, fun _ _ _ => by simpa using bounded_one⟩
  | insert l S c v =>
    obtain ⟨Θ, h1, h2, h3, h4, h5, abv_100⟩ := v
    refine ⟨fun z => determinant_product_equations (N l) (z l) * Θ z, fun z w => ?_, fun j ξ => ?_, fun j z => (commute_matrix_polynomial ((h j).2.1 l) _).mul_right (h3 j z),
      fun z => analytic_at_matrix_mul_entry (fun i k => ?_) (h4 z), by simp [determinant_product_equations, h5], fun z t x => ?_⟩
    · simp only [Pi.add_apply, determinant_product_equations_add (h l).1, h1]
      exact (commute_matrix_polynomial (h3 l z).symm _).symm.mul_mul_mul_comm _ _
    · by_cases e : j = l
      · subst e; simp [h2, c]
      · simp [h2, e, Ne.symm e, show determinant_product_equations (N l) 0 = 1 by simp [determinant_product_equations]]
    · exact (analyticAt_const.add ((analytic_at_matrix_transform l).mul analyticAt_const)).add
        ((((analytic_at_matrix_transform l).mul ((analytic_at_matrix_transform l).sub analyticAt_const)).mul analyticAt_const).mul analyticAt_const)
    · refine ((norm_exp_partial_sum_le b u (h l).2.2 (x l).1 (x l).2).mul (abv_100 z t x) u (by positivity) (by positivity)).mono (le_of_eq ?_)
      rw [card_insert_of_notMem c, sum_insert c, mul_add, Real.exp_add]; ring
theorem dist_le_of_rare_residue_error {X : Type} {H : V a → X} (p : ∀ z ∈ U a, ∀ j, H (z + Pi.single j 1) = H z) (c : z ∈ U a) :
    ∃ w ∈ U a, (∀ j, (w j).im = (z j).im) ∧ (∀ j, |(w j).re| ≤ 1) ∧ H w = H z := by
  have u : ∀ k : V a, (∀ j, (k j).im = 0) → ∀ z ∈ U a, z + k ∈ U a := fun k x z y j => by simpa [x] using y j
  let Λ : AddSubgroup (V a) :=
    { carrier := {k | (∀ j, (k j).im = 0) ∧ ∀ z ∈ U a, H (z + k) = H z}
      zero_mem' := by simp
      add_mem' := fun x y => ⟨by simp [x.1, y.1], fun z c => by rw [← add_assoc, y.2 _ (u _ x.1 z c), x.2 z c]⟩
      neg_mem' := fun {k} x => ⟨by simp [x.1], fun z c => by rw [← x.2 _ (u (-k) (by simp [x.1]) z c), neg_add_cancel_right]⟩ }
  have k : ∑ j, (-round (z j).re) • (Pi.single j 1 : V a) ∈ Λ := Λ.sum_mem fun j _ => Λ.zsmul_mem
    ⟨fun l => by rw [Pi.single_apply]; split_ifs <;> rfl, fun z c => p z c j⟩ _
  refine ⟨_, u _ k.1 z c, fun j => by rw [Pi.add_apply, add_im, k.1, add_zero], fun j => ?_, k.2 z c⟩
  simpa [Finset.sum_apply, Pi.single_apply, ← sub_eq_add_neg] using (abs_sub_round (z j).re).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)
theorem frobenius_scaling_estimate (η : ℂ) : update z j (ξ + η) = update z j ξ + Pi.single j η := funext fun l => by
  by_cases c : l = j
  exacts [by subst c; simp, by simp [c]]
theorem evaluate_coordinate_update_matrix {W : V a → InvolutionPreservingRepresentation n} (p : ∀ z ∈ U a, W (z + Pi.single j 1) = T * W z) (c : z ∈ U a) (i k : Fin n) (r : ℕ) (x : -(3 / 4) < ξ.im) :
    (fwdDiff 1)^[r] (height_estimate_of_quartic_duplication (W · i k) z j) ξ = ((T - 1) ^ r * W (update z j ξ)) i k := by
  induction r generalizing ξ with
  | zero => simp [height_estimate_of_quartic_duplication]
  | succ r h =>
    rw [iterate_succ_apply', fwdDiff, h x, h (by simpa using x), frobenius_scaling_estimate, p _ (update_mem_of_im_gt c j x), pow_succ, mul_assoc, sub_mul, mul_sub, one_mul, Matrix.sub_apply]
theorem weighted_bounds_two_mul {Y : ℕ} (h : 10 ≤ Y) : 9 * (Y ^ 2 + 1) ≤ 2 ^ Y := by
  induction Y, h using Nat.le_induction with
  | base => norm_num
  | succ Y h u => rw [pow_succ 2]; nlinarith
open AckermannBounds_1 in
theorem exists_exponential_counting_parameters (b : ContainsSpecialLinear_1 R) (h : a ≤ R) : ∃ X L : ℕ, R ≤ X ∧ exists_ring_maps_with_nilpotent_images 3 (3 + 2 * R + 9) ≤ X ∧ (R ^ 5) ^ a ≤ X ∧ 3 ^ (8 * R ^ 2) ≤ X ∧
    X ^ (a + 13) * (9 * (L + 1)) ^ a ≤ 2 ^ L ∧ a * L * R + a * (R * R) + a * ((3 * (2 * R + 2) + 1 + 3) * R) ≤ A 1 R := by
  have b' : 65536 ≤ R := b
  have t : ∀ {x y}, x ≤ y → 2 ^ x ≤ exists_uniform_valuation_bound_of_is_algebraic y := fun l => pow_le_span_bounded_monomials (by omega) (by omega)
  have s := reduced_gram_coordinate_bound R
  have add_le_mul_add_div : R ^ 3 ≤ exists_uniform_valuation_bound_of_is_algebraic R := pow_le_span_bounded_monomials (by omega) (by omega)
  have polynomial_comparison : R ^ 5 ≤ exists_uniform_valuation_bound_of_is_algebraic R := pow_le_span_bounded_monomials (by omega) (by omega)
  have deformed_anticommutator : exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic R) ≤ exists_uniform_valuation_bound_of_is_algebraic^[4] R := iterate_le_iterate_of_le (k := 2) (by decide) R
  have x1 : exists_uniform_valuation_bound_of_is_algebraic R ≤ exists_uniform_valuation_bound_of_is_algebraic^[4] R := iterate_le_iterate_of_le (k := 1) (by decide) R
  have x0 := translated_subobject_le R
  have scaled_sq_le_base_constant : exists_uniform_valuation_bound_of_is_algebraic^[4] (exists_uniform_valuation_bound_of_is_algebraic^[4] R) ≤ A 1 R := special_linear_small_rank (k := 8) b
  have k : exists_ring_maps_with_nilpotent_images 3 (3 + 2 * R + 9) ≤ exists_uniform_valuation_bound_of_is_algebraic^[4] R := t (t (t (show 3 + 2 * R + 9 ≤ exists_uniform_valuation_bound_of_is_algebraic R by nlinarith)))
  generalize exists_uniform_valuation_bound_of_is_algebraic^[4] R = X at x1 deformed_anticommutator scaled_sq_le_base_constant k
  have z : X ^ (a + 13) ≤ exists_uniform_valuation_bound_of_is_algebraic X := pow_le_span_bounded_monomials (by omega) (by nlinarith)
  refine ⟨X, (exists_uniform_valuation_bound_of_is_algebraic X + R) ^ 2, x0.trans x1, k, (pow_le_span_bounded_monomials (by omega) (by omega)).trans deformed_anticommutator, (pow_le_span_bounded_monomials (by omega) (by nlinarith)).trans deformed_anticommutator, ?_, le_trans ?_ scaled_sq_le_base_constant⟩
  · refine (Nat.mul_le_mul (z.trans Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left (weighted_bounds_two_mul (by omega)) a)).trans ?_
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by nlinarith [Nat.mul_le_mul_left (exists_uniform_valuation_bound_of_is_algebraic X + R) h])
  · have mixed_anticommutator_eq_scaled_delta := translated_subobject_le X
    have y2 : exists_uniform_valuation_bound_of_is_algebraic X + R ≤ exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic X) := by nlinarith [reduced_gram_coordinate_bound (exists_uniform_valuation_bound_of_is_algebraic X)]
    have h_le_4472 : (exists_uniform_valuation_bound_of_is_algebraic X + R) ^ 2 ≤ exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic X)) := pow_le_span_bounded_monomials (by omega) (by omega)
    have distinguished_value_2 : 7 * R ≤ exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic X)) := le_trans (by nlinarith) h_le_4472
    show _ ≤ exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic X)))
    generalize (exists_uniform_valuation_bound_of_is_algebraic X + R) ^ 2 = L at h_le_4472
    generalize exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic X)) = W at h_le_4472 distinguished_value_2
    calc _ ≤ W * W * W + W * (W * W) + W * (W * W) := by gcongr <;> omega
      _ = 3 * W ^ 3 := by ring
      _ ≤ W * W ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := (pow_succ' W 3).ge.trans (pow_le_span_bounded_monomials (by omega) (by omega))

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.recursive_degree_bound_1
