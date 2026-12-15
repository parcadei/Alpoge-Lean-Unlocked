module
public import P.IsFractionFieldImage_M05035

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

theorem two_le_product_of_one_le {X : ℕ} (hX : 2 ≤ X) {r : ℝ} (hr : 1 ≤ r) : 2 ≤ (X : ℝ) * r := by
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

theorem ring_hom_eq_aeval_variables {σ A : Type} [CommRing A] (f : MvPolynomial σ ℤ →+* A) (P : MvPolynomial σ ℤ) :
    f P = MvPolynomial.aeval (fun i => f (MvPolynomial.X i)) P := by
  induction P using MvPolynomial.induction_on
  · exact (RingHom.congr_fun (RingHom.ext_int (f.comp MvPolynomial.C) (algebraMap ℤ A)) _).trans
      (MvPolynomial.aeval_C _ _).symm
  · simp_all
  · simp_all

theorem norm_aeval_le_height_mul_pow {ι : Type} (P : MvPolynomial ι ℤ) (z : ι → ℂ) {R : ℝ} {a : ℕ}
    (hR : 1 ≤ R) (hz : ∀ i, ‖z i‖ ≤ R) (hP : P.totalDegree ≤ a) :
    ‖MvPolynomial.aeval z P‖ ≤ (coefficient_height P : ℝ) * R ^ a := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, coefficient_height, Nat.cast_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  have hd' : ∑ i ∈ d.support, d i ≤ a := (MvPolynomial.le_totalDegree hd).trans hP
  have hc : ∀ c : ℤ, ‖algebraMap ℤ ℂ c‖ = (c.natAbs : ℝ) := fun c => by
    simp [Nat.cast_natAbs]
  rw [norm_mul, norm_prod, hc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc ∏ i ∈ d.support, ‖z i ^ d i‖ = ∏ i ∈ d.support, ‖z i‖ ^ d i := by simp [norm_pow]
    _ ≤ ∏ i ∈ d.support, R ^ d i := by
      gcongr with i
      exact hz i
    _ = R ^ ∑ i ∈ d.support, d i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ R ^ a := pow_le_pow_right₀ hR hd'

namespace arithmetic_point_condition
variable {X a b s : ℕ} {y y' : integral_coordinate_family_1 s}

theorem mono (h : arithmetic_point_condition X a y) (hX : 2 ≤ X) (hab : a ≤ b) : arithmetic_point_condition X b y := by
  intro χ r hr ht
  exact (h χ r hr ht).trans (pow_le_pow_right₀ (by linarith [two_le_product_of_one_le hX hr]) hab)

theorem exi_106 (h : arithmetic_point_condition X b y) : arithmetic_point_condition X b (-y) := by
  intro χ r hr ht
  rw [map_neg, norm_neg]
  exact h χ r hr ht

theorem add (h : arithmetic_point_condition X a y) (h' : arithmetic_point_condition X b y') (hX : 2 ≤ X) : arithmetic_point_condition X (max a b + 1) (y + y') := by
  intro χ r hr ht
  have h2 := two_le_product_of_one_le hX hr
  have h1 : 1 ≤ (X : ℝ) * r := by linarith
  have e1 := (h χ r hr ht).trans (pow_le_pow_right₀ h1 (le_max_left a b))
  have e2 := (h' χ r hr ht).trans (pow_le_pow_right₀ h1 (le_max_right a b))
  have spe_100 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith : (0 : ℝ) ≤ X * r) (max a b))
  rw [map_add, pow_succ]
  linarith [norm_add_le (χ y) (χ y')]

theorem mul (h : arithmetic_point_condition X a y) (h' : arithmetic_point_condition X b y') : arithmetic_point_condition X (a + b) (y * y') := by
  intro χ r hr ht
  rw [map_mul, norm_mul, pow_add]
  exact mul_le_mul (h χ r hr ht) (h' χ r hr ht) (norm_nonneg _)
    (pow_nonneg (mul_nonneg (Nat.cast_nonneg X) (by linarith)) _)

theorem arithmetic_point_restrict_int (hX : 2 ≤ X) {P : integral_parameter_space s} (hP : projective_point_field_condition X b P) : arithmetic_point_condition X b (restrict_derivation_to_int P) := by
  intro χ r hr ht
  rw [show χ (restrict_derivation_to_int P) = _ from ring_hom_eq_aeval_variables (χ.comp restrict_derivation_to_int) P]
  refine (norm_aeval_le_height_mul_pow P _ hr ht hP.1).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hP.2) (pow_nonneg (by linarith) _)

theorem arithmetic_point_aeval (hX : 2 ≤ X) {ι : Type} {P : MvPolynomial ι ℤ} {v : ι → integral_coordinate_family_1 s} (hP : projective_point_field_condition X a P)
    (wed_100 : ∀ i, arithmetic_point_condition X b (v i)) : arithmetic_point_condition X (a + a * b) (MvPolynomial.aeval v P) := by
  intro χ r hr ht
  have h1 : 1 ≤ (X : ℝ) * r := by linarith [two_le_product_of_one_le hX hr]
  have hR : 1 ≤ ((X : ℝ) * r) ^ b := one_le_pow₀ h1
  have e : χ (MvPolynomial.aeval v P) = MvPolynomial.aeval (fun i => χ (v i)) P := by
    simpa using ring_hom_eq_aeval_variables (χ.comp (MvPolynomial.aeval v).toRingHom) P
  rw [e]
  refine (norm_aeval_le_height_mul_pow P _ hR (fun i => wed_100 i χ r hr ht) hP.1).trans ?_
  rw [pow_add, ← pow_mul, mul_comm b a]
  have h_loc_2332 : (coefficient_height P : ℝ) ≤ ((X : ℝ) * r) ^ a :=
    (by exact_mod_cast hP.2 : (coefficient_height P : ℝ) ≤ (X : ℝ) ^ a).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_right (Nat.cast_nonneg _) hr) a)
  exact mul_le_mul_of_nonneg_right h_loc_2332 (pow_nonneg (by linarith) _)

theorem arithmetic_point_map (h : arithmetic_point_condition X b y) (φ : integral_index_type s ≃ₐ[extension_index_2 s] integral_index_type s) (hφ : IsIntegral (integral_parameter_space s) (φ y)) :
    arithmetic_point_condition X b (⟨φ y, hφ⟩ : integral_coordinate_family_1 s) := by
  intro χ r hr ht
  let f : integral_coordinate_family_1 s →ₐ[integral_parameter_space s] integral_index_type s :=
    ((φ : integral_index_type s →ₐ[extension_index_2 s] integral_index_type s).restrictScalars (integral_parameter_space s)).comp
      (integralClosure (integral_parameter_space s) (integral_index_type s)).val
  let ψ : integral_coordinate_family_1 s →ₐ[integral_parameter_space s] integral_coordinate_family_1 s := f.codRestrict (integralClosure (integral_parameter_space s) (integral_index_type s)) fun w =>
    IsIntegral.map ((φ : integral_index_type s →ₐ[extension_index_2 s] integral_index_type s).restrictScalars (integral_parameter_space s)) w.2
  have hψ : ∀ p, ψ (restrict_derivation_to_int p) = restrict_derivation_to_int p := fun p => ψ.commutes p
  have := h (χ.comp (ψ : integral_coordinate_family_1 s →+* integral_coordinate_family_1 s)) r hr fun i => by
    show ‖χ (ψ (restrict_derivation_to_int (MvPolynomial.X i)))‖ ≤ r
    rw [hψ]
    exact ht i
  exact this

end arithmetic_point_condition

theorem integral_extension_condition_holds_2 : arithmetic_point_stability := by
  intro s X a b y y' hX
  exact ⟨fun h hab => h.mono hX hab, fun h => h.exi_106, fun h h' => h.add h' hX, fun h h' => h.mul h',
    fun P hP => arithmetic_point_condition.arithmetic_point_restrict_int hX hP, fun ι P v hP wed_100 => arithmetic_point_condition.arithmetic_point_aeval hX hP wed_100,
    fun φ hφ h => h.arithmetic_point_map φ hφ⟩

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
