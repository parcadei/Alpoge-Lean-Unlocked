import P.NormSqMulPowLeSumOfSquares_M43680
set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.arithmetic_lie_lift_expression_bound
open Matrix Complex is_admissible_matrix.galois_equivariant_correspondence_growth is_admissible_matrix.complex_span_of_rational_vectors

theorem log_height_zpow {k : Equ_100} [NumberField k] (x : k) (t : ℤ) :
    Height.logHeight₁ (x ^ t) = |(t : ℝ)| * Height.logHeight₁ x := by
  rcases Int.eq_nat_or_neg t with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, Height.logHeight₁_pow]; simp
  · rw [_root_.zpow_neg, zpow_natCast, Height.logHeight₁_inv, Height.logHeight₁_pow]; simp

theorem log_height_root_of_unity {k : Equ_100} [NumberField k] {x : k} {n : ℕ} (n0 : n ≠ 0) (h : x ^ n = 1) :
    Height.logHeight₁ x = 0 := by
  have := Height.logHeight₁_pow x n
  rw [h, Height.logHeight₁_one] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 n0)

theorem log_height_le_of_complex_height (h0 : integral_differential_tensor_lattice) {k : Equ_100} [NumberField k] (b : k) (X : ℝ) (hb : complex_vector_height ![1, (b : ℂ)] ≤ X) :
    Height.logHeight₁ b ≤ 4 * X * Module.finrank ℚ k := by
  let twm_100 : Fin 2 → k := ![1, b]
  let v2 : Fin 2 → ℂ := ![1, (b : ℂ)]
  have hw : ∀ q, ((twm_100 q : k) : ℂ) = v2 q := fun q => by fin_cases q <;> simp [twm_100, v2]
  let y : Fin 2 × Fin 2 → k := fun p => twm_100 p.1 / twm_100 p.2
  have polynomial_span_condition_holds : v2 ≠ 0 := fun h => by simpa [v2] using congrFun h 0
  have hy : ∀ p, ((y p : k) : ℂ) = definable_coordinate_bounds v2 p := fun p => by
    have := map_div₀ k.val (twm_100 p.1) (twm_100 p.2)
    simp only [IntermediateField.coe_val] at this
    simp only [y, definable_coordinate_bounds, this, hw]
  have h2 := ((h0.1 (Fin 2) v2).2.2.2 k y polynomial_span_condition_holds hy).2
  have hd : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have hs : Height.logHeight₁ b ≤ ∑ p, Height.logHeight₁ (y p) := by
    have e : y (1, 0) = b := by simp [y, twm_100]
    rw [← e]
    exact Finset.single_le_sum (f := fun p => Height.logHeight₁ (y p))
      (fun p _ => Height.zero_le_logHeight₁ _) (Finset.mem_univ _)
  have h3 : ∑ p, Height.logHeight₁ (y p) ≤ 4 * complex_vector_height v2 * Module.finrank ℚ k := by
    have e : ht y * Module.finrank ℚ k = ∑ p, Height.logHeight₁ (y p) := by
      rw [ht, div_mul_cancel₀ _ hd.ne']
    rw [← e]
    have : ht y ≤ 4 * complex_vector_height v2 := by
      have h5 := h2
      simp only [Fintype.card_fin] at h5
      norm_num at h5
      linarith
    exact mul_le_mul_of_nonneg_right this hd.le
  have h4 : 4 * complex_vector_height v2 * Module.finrank ℚ k ≤ 4 * X * Module.finrank ℚ k :=
    mul_le_mul_of_nonneg_right (by linarith) hd.le
  linarith

theorem number_field_of_valuation_conditions : integral_differential_tensor_lattice → siegel_family_number_field_valuation_condition → small_height_implies_bounded_torsion → galois_coordinate_condition := by
  intro h0 h_arg_6606 h_arg_14127 r
  obtain ⟨nat_matrix_to_real, hR⟩ := h_arg_6606 r
  obtain ⟨continuous_dbar_norm_sq_sum, hD⟩ := h_arg_14127
  refine ⟨(5 + continuous_dbar_norm_sq_sum) * nat_matrix_to_real + continuous_dbar_norm_sq_sum, ?_⟩
  intro k _ X z hX hz
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Module.finrank ℚ k := by
    have : 0 < Module.finrank ℚ k := Module.finrank_pos
    exact_mod_cast this
  have hX1 : 1 ≤ X := exists_normalized_moment_derivative.trans hX
  have hX2 : (1 : ℝ) ≤ X + 2 := by linarith
  let β : Fin r → k := fun j => ⟨SiegelGeometry.ex (z j), (hz j).1⟩
  have h_ne_zero_1056 : ∀ j, β j ≠ 0 := fun j h => by
    have h' : ((β j : k) : ℂ) = 0 := by rw [h]; rfl
    exact Complex.exp_ne_zero _ h'
  let pr : (Fin r → ℤ) → k := fun a => ∏ j, β j ^ a j
  let ν : (Fin r → ℤ) → ℝ := fun a => Height.logHeight₁ (pr a)
  have hne_102 : ∀ a, pr a ≠ 0 := fun a => Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (h_ne_zero_1056 j)
  have h_loc_5653 : ∀ a, 0 ≤ ν a := fun a => Height.zero_le_logHeight₁ _
  have h_loc_4376 : ∀ a (e : ℕ), (((pr a) ^ e : k) : ℂ) =
      Complex.exp (2 * Real.pi * I * (e * ∑ j, z j * (a j : ℂ))) := by
    intro a e
    have h1 : (((pr a) ^ e : k) : ℂ) = (∏ j, SiegelGeometry.ex (z j) ^ a j) ^ e := by
      have h2 := map_pow k.val (pr a) e
      simp only [IntermediateField.coe_val] at h2
      rw [h2]
      congr 1
      have h3 := map_prod k.val (fun j => β j ^ a j) Finset.univ
      simp only [IntermediateField.coe_val, map_zpow₀] at h3
      exact h3
    rw [h1]
    simp only [SiegelGeometry.ex, ← Complex.exp_int_mul, ← Complex.exp_sum, ← Complex.exp_nat_mul]
    congr 1
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hA : ∀ b (e : ℕ), pr b ^ e = 1 ↔ ∃ a : ℤ, (e : ℂ) * ∑ j, z j * (b j : ℂ) = a := by
    intro b e
    have key : pr b ^ e = 1 ↔ Complex.exp (2 * Real.pi * I * (e * ∑ j, z j * (b j : ℂ))) = 1 := by
      rw [← h_loc_4376 b e]
      exact ⟨fun h => by simp [h], fun h => Subtype.val_injective (h.trans (show (1 : ℂ) = ((1 : k) : ℂ) from rfl))⟩
    rw [key, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_⟩
      rw [mul_comm] at hm
      exact hm
    · rintro ⟨m, hm⟩
      exact ⟨m, by rw [hm]; ring⟩
  set X' : ℝ := (X + 2) ^ (4 + continuous_dbar_norm_sq_sum) with hX'
  have h_le_695 : 1 ≤ X' := one_le_pow₀ hX2
  have h_loc_1685 : ∀ a b, pr (a + b) = pr a * pr b := fun a b => by
    simp only [pr, Pi.add_apply]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => zpow_add₀ (h_ne_zero_1056 j) _ _
  have hsub : ∀ a b, ν (a + b) ≤ ν a + ν b := fun a b => by
    show Height.logHeight₁ (pr (a + b)) ≤ Height.logHeight₁ (pr a) + Height.logHeight₁ (pr b)
    rw [h_loc_1685]
    exact Height.logHeight₁_mul_le _ _
  have hhom : ∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a := fun t a => by
    show Height.logHeight₁ (pr (t • a)) = |(t : ℝ)| * Height.logHeight₁ (pr a)
    have e : pr (t • a) = pr a ^ t := by
      simp only [pr, Pi.smul_apply, smul_eq_mul, ← Finset.prod_zpow]
      exact Finset.prod_congr rfl fun j _ => by rw [mul_comm, _root_.zpow_mul]
    rw [e, log_height_zpow]
  have h_loc_13305 : ∀ i, ν (Pi.single i 1) ≤ X' := fun i => by
    have e : pr (Pi.single i 1) = β i := by
      simp only [pr]
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
      simp
    show Height.logHeight₁ (pr (Pi.single i 1)) ≤ X'
    rw [e]
    have h1 := log_height_le_of_complex_height h0 (β i) X (hz i).2
    have h2 : 4 * X * Module.finrank ℚ k ≤ 4 * X * X :=
      mul_le_mul_of_nonneg_left hX (by linarith)
    have h3 : 4 * X * X ≤ (X + 2) ^ 2 * (X + 2) ^ 2 := by
      rw [show 4 * X * X = 4 * (X * X) by ring]
      exact mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
    have h4 : (X + 2) ^ 2 * (X + 2) ^ 2 ≤ X' := by
      rw [← pow_add, hX']
      exact pow_le_pow_right₀ hX2 (by omega)
    linarith
  have h_mem_828 : ((Module.finrank ℚ k : ℝ) + 2) ^ continuous_dbar_norm_sq_sum ≤ X' :=
    (pow_le_pow_left₀ (by positivity) (by linarith) continuous_dbar_norm_sq_sum).trans (pow_le_pow_right₀ hX2 (by omega))
  have weight_difference_bound : ∀ a, ν a * X' < 1 → ν a = 0 := fun a h => by
    obtain ⟨e, he0, -, he⟩ := hD k (pr a) (hne_102 a) (by
      have := mul_le_mul_of_nonneg_left h_mem_828 (h_loc_5653 a)
      push_cast at this ⊢
      exact lt_of_le_of_lt this h)
    exact log_height_root_of_unity he0.ne' he
  have h_le_6454 : (X' + 1) ^ nat_matrix_to_real ≤ (X + 2) ^ ((5 + continuous_dbar_norm_sq_sum) * nat_matrix_to_real + continuous_dbar_norm_sq_sum) := by
    have a1 : X' + 1 ≤ (X + 2) ^ (5 + continuous_dbar_norm_sq_sum) := by
      have : (X + 2) ^ (5 + continuous_dbar_norm_sq_sum) = X' * (X + 2) := by
        rw [hX']
        ring
      rw [this]
      nlinarith
    calc (X' + 1) ^ nat_matrix_to_real ≤ ((X + 2) ^ (5 + continuous_dbar_norm_sq_sum)) ^ nat_matrix_to_real := pow_le_pow_left₀ (by linarith) a1 nat_matrix_to_real
      _ = (X + 2) ^ ((5 + continuous_dbar_norm_sq_sum) * nat_matrix_to_real) := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ hX2 (Nat.le_add_right _ _)
  intro n hn
  have form_nonneg_of_mem : ν n = 0 := by
    obtain ⟨e, a, he, h_loc_7203⟩ := hn
    have h1 := congrFun h_loc_7203 ()
    simp only [Pi.smul_apply, nsmul_eq_mul] at h1
    exact log_height_root_of_unity he.ne' ((hA n e).2 ⟨a (), h1⟩)
  obtain ⟨q, hq, hmem⟩ := hR ν X' h_le_695 hsub hhom h_loc_13305 weight_difference_bound n form_nonneg_of_mem
  refine ⟨q, hq, Submodule.span_mono ?_ hmem⟩
  rintro b ⟨analytic_polynomial_condition_of_special_linear, h_ne_zero_1195⟩
  refine ⟨fun j => (h_ne_zero_1195 j).trans h_le_6454, ?_⟩
  obtain ⟨e, he0, h_loc_19195, he⟩ := hD k (pr b) (hne_102 b) (by
    rw [show Height.logHeight₁ (pr b) = 0 from analytic_polynomial_condition_of_special_linear, zero_mul]
    exact one_pos)
  obtain ⟨m, hm⟩ := (hA b e).1 he
  refine ⟨e, fun _ => m, he0, ?_, ?_⟩
  · have h1 : (e : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + 2) ^ continuous_dbar_norm_sq_sum := by exact_mod_cast h_loc_19195
    exact h1.trans ((pow_le_pow_left₀ (by positivity) (by linarith)     continuous_dbar_norm_sq_sum).trans
      (pow_le_pow_right₀ hX2 (Nat.le_add_left _ _)))
  · funext u
    simp only [Pi.smul_apply, nsmul_eq_mul]
    exact hm

end is_admissible_matrix.arithmetic_lie_lift_expression_bound
