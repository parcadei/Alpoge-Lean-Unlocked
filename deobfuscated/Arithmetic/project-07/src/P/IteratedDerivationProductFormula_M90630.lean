module
public import P.ExistsBoundedHomogeneousReduction_M48012

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
namespace intermediate_field_evaluation_condition_1
open Finset PowerSeries

variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem coeff_semilinear_degree_transfer (δ : R → R) (f : R) (m : ℕ) :
    coeff m (semilinear_degree_transfer δ f) = ((m.factorial : ℚ)⁻¹) • (fun g => δ g + f * g)^[m] 1 := by
  simp [semilinear_degree_transfer, coeff_mk]

theorem iterated_derivation_product_formula (δ : Derivation ℚ R R) (f g : R) (m : ℕ) :
    (fun h => δ h + (f + g) * h)^[m] 1 = ∑ weighted_polynomial_degree ∈ antidiagonal m,
      (m.choose weighted_polynomial_degree.1 : R) * ((fun h => δ h + f * h)^[weighted_polynomial_degree.1] 1 * (fun h => δ h + g * h)^[weighted_polynomial_degree.2] 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_antidiagonal_choose_succ_mul (fun i j => (fun h => δ h + f * h)^[i] 1 *
      (fun h => δ h + g * h)^[j] 1) m, Function.iterate_succ_apply', ih, map_sum, mul_sum, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun weighted_polynomial_degree hij => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    have hc : (m.choose weighted_polynomial_degree.2 : R) = m.choose weighted_polynomial_degree.1 := by
      rw [← hij, Nat.choose_symm_add]
    rw [hc, Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hδ : δ ((m.choose weighted_polynomial_degree.1 : R) * ((fun h => δ h + f * h)^[weighted_polynomial_degree.1] 1 * (fun h => δ h + g * h)^[weighted_polynomial_degree.2] 1)) =
        (m.choose weighted_polynomial_degree.1 : R) * δ ((fun h => δ h + f * h)^[weighted_polynomial_degree.1] 1 * (fun h => δ h + g * h)^[weighted_polynomial_degree.2] 1) := by
      rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    rw [hδ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem semilinear_degree_add (δ : Derivation ℚ R R) (f g : R) : semilinear_degree_transfer δ (f + g) = semilinear_degree_transfer δ f * semilinear_degree_transfer δ g := by
  ext m
  rw [coeff_mul, coeff_semilinear_degree_transfer, iterated_derivation_product_formula, smul_sum]
  refine sum_congr rfl fun weighted_polynomial_degree hij => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hij
  subst hij
  obtain ⟨i, j⟩ := weighted_polynomial_degree
  rw [coeff_semilinear_degree_transfer, coeff_semilinear_degree_transfer, smul_mul_smul_comm]
  rw [show ((i + j).choose i : R) * _ = (((i + j).choose i : ℕ) : ℚ) • _ by rw [Algebra.smul_def, map_natCast],
    smul_smul]
  congr 1
  have h := Nat.add_choose_mul_factorial_mul_factorial i j
  rw [← Nat.choose_symm_add] at h
  have hi : (i.factorial : ℚ) ≠ 0 := by positivity
  have hj : (j.factorial : ℚ) ≠ 0 := by positivity
  have hc : ((i + j).choose i : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  rw [← h]
  push_cast
  field_simp

theorem degree_transfer_of_deriv_eq_zero (δ : Derivation ℚ R R) (f : R) (hf : δ f = 0) : semilinear_degree_transfer δ f = parameter_series f := by
  have key : ∀ m, (fun g => δ g + f * g)^[m] 1 = f ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, Derivation.leibniz_pow, hf]
      simp [pow_succ']
  ext m
  rw [coeff_semilinear_degree_transfer, key, parameter_series, coeff_mk]

theorem iterate_twisted_derivation (δ : Derivation ℚ R R) (f z : R) (hz : δ z = f * z) (m : ℕ) :
    z * (fun g => δ g + f * g)^[m] 1 = δ^[m] z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, Derivation.leibniz, hz, smul_eq_mul,
      smul_eq_mul]
    ring

section Determinant

variable {R₀ : Type} [CommRing R₀] [Algebra ℚ R₀]

def coefficient_derivation (δ₀ : Derivation ℚ R₀ R₀) : Derivation ℚ R₀⟦X⟧ R₀⟦X⟧ :=
  Derivation.mk'
    { toFun := fun p => mk fun n => δ₀ (coeff n p)
      map_add' := fun p q => by ext n; simp
      map_smul' := fun c p => by ext n; simp }
    (fun p q => by
      ext n
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, coeff_mk]
      rw [map_add, mul_comm q, coeff_mul, coeff_mul, coeff_mul, map_sum, ← sum_add_distrib]
      refine sum_congr rfl fun weighted_polynomial_degree _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, coeff_mk, coeff_mk]
      ring)

theorem coeff_derivation_apply (δ₀ : Derivation ℚ R₀ R₀) (p : R₀⟦X⟧) (n : ℕ) :
    coeff n (coefficient_derivation δ₀ p) = δ₀ (coeff n p) := by
  simp [coefficient_derivation, coeff_mk]

def polynomial_derivation_1 (δ₀ : Derivation ℚ R₀ R₀) : Derivation ℚ R₀⟦X⟧ R₀⟦X⟧ :=
  (derivative (R := R₀)).restrictScalars ℚ - coefficient_derivation δ₀

theorem coeff_polynomial_derivation_1 (δ₀ : Derivation ℚ R₀ R₀) (p : R₀⟦X⟧) (n : ℕ) :
    coeff n (polynomial_derivation_1 δ₀ p) = coeff (n + 1) p * ((n : R₀) + 1) - δ₀ (coeff n p) := by
  simp [polynomial_derivation_1, coeff_derivative, coeff_derivation_apply]

theorem inv_succ_factorial_smul_mul_succ (x : R₀) (n : ℕ) :
    (((n + 1).factorial : ℚ)⁻¹ • x) * ((n : R₀) + 1) = ((n.factorial : ℚ)⁻¹) • x := by
  rw [show ((n : R₀) + 1) = algebraMap ℚ R₀ ((n : ℚ) + 1) by simp, mul_comm, ← Algebra.smul_def, smul_smul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

theorem mul_nat_succ_cancel {x y : R₀} {n : ℕ} (h : x * ((n : R₀) + 1) = y * ((n : R₀) + 1)) : x = y := by
  have hu : ((n : R₀) + 1) * algebraMap ℚ R₀ ((n : ℚ) + 1)⁻¹ = 1 := by
    rw [show ((n : R₀) + 1) = algebraMap ℚ R₀ ((n : ℚ) + 1) by simp, ← map_mul,
      mul_inv_cancel₀ (by positivity), map_one]
  calc x = x * ((n : R₀) + 1) * algebraMap ℚ R₀ ((n : ℚ) + 1)⁻¹ := by rw [mul_assoc, hu, mul_one]
    _ = y * ((n : R₀) + 1) * algebraMap ℚ R₀ ((n : ℚ) + 1)⁻¹ := by rw [h]
    _ = y := by rw [mul_assoc, hu, mul_one]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem map_transfer_matrix_derivation (δ : Derivation ℚ R R) (δ₀ : Derivation ℚ R₀ R₀) (Φ : R →+* Matrix ι ι R₀)
    (hΦ : ∀ g, Φ (δ g) = (Φ g).map δ₀) (f : R) :
    (Matrix.of fun a b => mk fun m => Φ (coeff m (semilinear_degree_transfer δ f)) a b).map (polynomial_derivation_1 δ₀) =
      (Φ f).map C * Matrix.of fun a b => mk fun m => Φ (coeff m (semilinear_degree_transfer δ f)) a b := by
  ext a b n
  rw [Matrix.map_apply, Matrix.of_apply, coeff_polynomial_derivation_1, Matrix.mul_apply, map_sum]
  simp only [Matrix.map_apply, Matrix.of_apply, coeff_C_mul, coeff_mk]
  rw [← Matrix.mul_apply, ← map_mul]
  simp only [coeff_semilinear_degree_transfer, Function.iterate_succ_apply', map_rat_smul, Matrix.smul_apply, map_add, hΦ, map_mul,
    Matrix.add_apply, Matrix.map_apply, mul_smul_comm, δ₀.map_smul]
  rw [inv_succ_factorial_smul_mul_succ, smul_add, add_sub_cancel_left]

theorem det_transfer_matrix (hD : det_derivation_eq_trace_mul_det) (δ : Derivation ℚ R R) (δ₀ : Derivation ℚ R₀ R₀)
    (Φ : R →+* Matrix ι ι R₀) (hΦ : ∀ g, Φ (δ g) = (Φ g).map δ₀) (f : R) :
    (Matrix.of fun a b => mk fun m => Φ (coeff m (semilinear_degree_transfer δ f)) a b).det = semilinear_degree_transfer δ₀ (Φ f).trace := by
  set Ψ : Matrix ι ι R₀⟦X⟧ := Matrix.of fun a b => mk fun m => Φ (coeff m (semilinear_degree_transfer δ f)) a b with hΨ
  have h_mem_781 := hD R₀⟦X⟧ (polynomial_derivation_1 δ₀) ι ((Φ f).map C) Ψ (map_transfer_matrix_derivation δ δ₀ Φ hΦ f)
  have trace_bound_of_entry_bounds : ((Φ f).map C).trace = C (Φ f).trace := by simp [Matrix.trace, map_sum]
  rw [trace_bound_of_entry_bounds] at h_mem_781
  have h0 : coeff 0 Ψ.det = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, RingHom.map_det]
    have : (constantCoeff (R := R₀)).mapMatrix Ψ = 1 := by
      ext a b
      simp [hΨ, coeff_semilinear_degree_transfer]
    rw [this, Matrix.det_one]
  have key : ∀ n, coeff n Ψ.det = ((n.factorial : ℚ)⁻¹) • (fun g => δ₀ g + (Φ f).trace * g)^[n] 1 := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have hn := congrArg (coeff n) h_mem_781
      rw [coeff_polynomial_derivation_1, coeff_C_mul, ih, sub_eq_iff_eq_add] at hn
      apply mul_nat_succ_cancel (n := n)
      rw [hn, inv_succ_factorial_smul_mul_succ, Function.iterate_succ_apply', smul_add, δ₀.map_smul, mul_smul_comm]
      abel
  ext n
  rw [key, coeff_semilinear_degree_transfer]

end Determinant

end intermediate_field_evaluation_condition_1

open intermediate_field_evaluation_condition_1 in
theorem intermediate_field_evaluation_holds : intermediate_field_evaluation_condition_1 := by
  intro hD R _ _ δ
  refine ⟨semilinear_degree_add δ, degree_transfer_of_deriv_eq_zero δ, fun f z m hz => ?_,
    fun R₀ ι _ _ _ _ δ₀ Φ hΦ f => det_transfer_matrix hD δ δ₀ Φ hΦ f⟩
  rw [coeff_semilinear_degree_transfer, mul_smul_comm, iterate_twisted_derivation δ f z hz]
end Corollaries_1.Curves_1
