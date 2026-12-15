module
public import P.GaloisApproximationBound_M15497

namespace Corollaries_1

open AbcStatement_1 UpperHalfPlane CongruenceSubgroup Complex
open scoped MatrixGroups ModularForm

private lemma has_sum_fourier_coefficients {M : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hf : has_fourier_coefficients f a) (τ : ℍ) :
    HasSum (fun n ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ) := by
  have h1 : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  convert ModularForm.hasSum_qExpansion f one_pos h1 τ using 2 with n
  rw [hf n]

private noncomputable def integral_polynomial_atlas (p : ℕ) (hp : 0 < p) (i : ℕ) (τ : ℍ) : ℍ :=
  UpperHalfPlane.mk (((τ : ℂ) + i) / p) (by
    rw [Complex.div_natCast_im]
    simpa using div_pos τ.im_pos (Nat.cast_pos.mpr hp))

private lemma coe_translated_prime_quotient (p : ℕ) (hp : 0 < p) (i : ℕ) (τ : ℍ) :
    (integral_polynomial_atlas p hp i τ : ℂ) = ((τ : ℂ) + i) / p := rfl

private lemma q_param_shift_div_prime_1 (p : ℕ) (hp : 0 < p) (i : ℕ) (τ : ℍ) :
    Function.Periodic.qParam 1 (integral_polynomial_atlas p hp i τ) =
      exp (2 * Real.pi * Complex.I * τ / p) * exp (2 * Real.pi * Complex.I / p) ^ i := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add, coe_translated_prime_quotient]
  congr 1
  push_cast
  field_simp

private lemma sum_shifted_q_param_pow (p : ℕ) (hp : 0 < p) (τ : ℍ) (n : ℕ) :
    ∑ i ∈ Finset.range p, Function.Periodic.qParam 1 (integral_polynomial_atlas p hp i τ) ^ n =
      if p ∣ n then p * Function.Periodic.qParam 1 τ ^ (n / p) else 0 := by
  have hζ : IsPrimitiveRoot (exp (2 * Real.pi * Complex.I / p)) p :=
    Complex.isPrimitiveRoot_exp p hp.ne'
  simp_rw [q_param_shift_div_prime_1, mul_pow, ← Finset.mul_sum, ← pow_mul, mul_comm _ n, pow_mul]
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := hn
    have h1 : exp (2 * Real.pi * Complex.I / p) ^ (p * m) = 1 := by
      rw [pow_mul, hζ.pow_eq_one, one_pow]
    have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    rw [h1]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.mul_div_cancel_left m hp]
    rw [mul_comm, Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 2
    field_simp
    push_cast
    ring
  · have eva_108 : exp (2 * Real.pi * Complex.I / p) ^ n ≠ 1 :=
      fun h ↦ hn (hζ.pow_eq_one_iff_dvd n |>.mp h)
    rw [geom_sum_eq eva_108, ← pow_mul, mul_comm n p, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div, mul_zero]

private lemma sum_translates_eq_eigenvalue {M : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ} (hf : has_fourier_coefficients f a)
    (p : ℕ) (hp : 0 < p) (e : ℤ) (he : ∀ n, a (p * n) = e * a n) (τ : ℍ) :
    ∑ i ∈ Finset.range p, f (integral_polynomial_atlas p hp i τ) = p * e * f τ := by
  have hsum := hasSum_sum fun i (_ : i ∈ Finset.range p) ↦
    has_sum_fourier_coefficients hf (integral_polynomial_atlas p hp i τ)
  simp_rw [← Finset.mul_sum, sum_shifted_q_param_pow] at hsum
  have hinj : Function.Injective (fun m : ℕ ↦ p * m) := fun x y h ↦ Nat.eq_of_mul_eq_mul_left hp h
  rw [← hinj.hasSum_iff] at hsum
  · have h2 : HasSum (fun m ↦ (p * e : ℂ) * ((a m : ℂ) * Function.Periodic.qParam 1 τ ^ m))
        (p * e * f τ) := (has_sum_fourier_coefficients hf τ).mul_left _
    refine hsum.unique (h2.congr_fun fun m ↦ ?_)
    simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_cancel_left m hp, he]
    push_cast
    ring
  · intro n hn
    have : ¬ p ∣ n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩
    simp [this]

private lemma modular_denominator_ne_zero_2 (p m : ℕ) (τ : ℍ) : (p : ℂ) * m * τ + 1 ≠ 0 := by
  intro h
  have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    Complex.one_im, mul_zero, zero_mul, add_zero] at has_fderiv_at_im_of_has_deriv_at
  have twisted_real_part_cosine_bound := congrArg Complex.re h
  rcases mul_eq_zero.mp has_fderiv_at_im_of_has_deriv_at with projection_intertwines_matrix | h_cont_127
  · simp [projection_intertwines_matrix] at twisted_real_part_cosine_bound
  · exact τ.im_pos.ne' h_cont_127

private def modular_lift_matrix (p m i : ℕ) : SL(2, ℤ) :=
  ⟨!![1 + (i : ℤ) * p * m, -((i : ℤ) ^ 2 * m); (p : ℤ) ^ 2 * m, 1 - (i : ℤ) * p * m], by
    simp only [Matrix.det_fin_two_of]
    ring⟩

private lemma shift_matrix_mem_gamma_zero (p m i : ℕ) : modular_lift_matrix p m i ∈ Gamma0 (p ^ 2 * m) := by
  have h : (((p ^ 2 * m : ℕ) : ℤ) : ZMod (p ^ 2 * m)) = 0 := by
    rw [Int.cast_natCast]
    exact ZMod.natCast_self _
  rw [Gamma0_mem]
  simpa [modular_lift_matrix] using h

private lemma shift_matrix_smul_eq_shift_smul (p m i : ℕ) (hp : 0 < p) (τ : ℍ) :
    modular_lift_matrix p m i • integral_polynomial_atlas p hp i τ =
      integral_polynomial_atlas p hp i (modular_matrix_2 (p * m) • τ) := by
  ext
  rw [coe_specialLinearGroup_apply, coe_translated_prime_quotient, coe_translated_prime_quotient,
    coe_specialLinearGroup_apply]
  simp only [modular_lift_matrix, modular_matrix_2, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]
  push_cast
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hd := modular_denominator_ne_zero_2 p m τ
  have h1 : (p : ℂ) ^ 2 * m * (((τ : ℂ) + i) / p) + (1 - i * p * m) = p * m * τ + 1 := by
    field_simp
    ring
  rw [h1]
  field_simp
  ring

private lemma denom_shift_matrix (p m i : ℕ) (hp : 0 < p) (τ : ℍ) :
    denom (modular_lift_matrix p m i) (integral_polynomial_atlas p hp i τ) = denom (modular_matrix_2 (p * m)) τ := by
  rw [ModularGroup.denom_apply, ModularGroup.denom_apply]
  simp [modular_lift_matrix, modular_matrix_2, coe_translated_prime_quotient]
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  field_simp
  ring

private lemma cusp_form_transform_lower_unipotent {p m : ℕ} (hp : 0 < p) {f : CuspForm (Gamma0 (p ^ 2 * m)) 2}
    {a : ℕ → ℤ} (hf : has_fourier_coefficients f a) {e : ℤ} (he0 : e ≠ 0) (he : ∀ n, a (p * n) = e * a n)
    (τ : ℍ) : f (modular_matrix_2 (p * m) • τ) = denom (modular_matrix_2 (p * m)) τ ^ (2 : ℤ) * f τ := by
  have h_loc_5629 : ∀ i, f (integral_polynomial_atlas p hp i (modular_matrix_2 (p * m) • τ)) =
      denom (modular_matrix_2 (p * m)) τ ^ (2 : ℤ) * f (integral_polynomial_atlas p hp i τ) := by
    intro i
    rw [← shift_matrix_smul_eq_shift_smul p m i hp τ,
      SlashInvariantForm.slash_action_eqn_SL'' f (shift_matrix_mem_gamma_zero p m i),
      denom_shift_matrix]
  have h := sum_translates_eq_eigenvalue hf p hp e he (modular_matrix_2 (p * m) • τ)
  simp_rw [h_loc_5629, ← Finset.mul_sum, sum_translates_eq_eigenvalue hf p hp e he τ] at h
  have hpe : (p : ℂ) * e ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') (Int.cast_ne_zero.mpr he0)
  apply mul_left_cancel₀ hpe
  rw [← h]
  ring

private def slash_stabilizer (f : ℍ → ℂ) : Subgroup SL(2, ℤ) where
  carrier := {γ | f ∣[(2 : ℤ)] γ = f}
  one_mem' := SlashAction.slash_one _ _
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq] at hg hh ⊢
    rw [SlashAction.slash_mul, hg, hh]
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    conv_lhs => rw [← hg]
    rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]

private lemma gamma_zero_le_cusp_form_stabilizer {M : ℕ} (f : CuspForm (Gamma0 M) 2) :
    Gamma0 M ≤ slash_stabilizer f := by
  intro γ hγ
  change (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f
  ext τ
  rw [ModularForm.SL_slash_apply, SlashInvariantForm.slash_action_eqn_SL'' f hγ, mul_comm,
    ← mul_assoc, ← zpow_add₀ (denom_ne_zero _ τ)]
  simp

private lemma lower_unipotent_mem_stabilizer_of_eigenvalue {p m : ℕ} (hp : 0 < p)
    {f : CuspForm (Gamma0 (p ^ 2 * m)) 2} {a : ℕ → ℤ} (hf : has_fourier_coefficients f a) {e : ℤ} (he0 : e ≠ 0)
    (he : ∀ n, a (p * n) = e * a n) : modular_matrix_2 (p * m) ∈ slash_stabilizer f := by
  change (f : ℍ → ℂ) ∣[(2 : ℤ)] modular_matrix_2 (p * m) = f
  ext τ
  rw [ModularForm.SL_slash_apply, cusp_form_transform_lower_unipotent hp hf he0 he, mul_comm, ← mul_assoc,
    ← zpow_add₀ (denom_ne_zero _ τ)]
  simp

public theorem weierstrass_modular_transformation : weierstrass_modular_condition := by
  intro h_loc_21587 h_arg_3926 a M p e hp h_loc_11777 he0 he hsq
  obtain ⟨m, rfl⟩ := hsq
  obtain ⟨hM, ⟨f, hf⟩, stable_subspace_of_commuting_span⟩ := h_loc_11777
  have hp0 := hp.pos
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hM
  have height_ratio_le : p ^ 2 * m / p = p * m := by
    rw [pow_two, mul_assoc, Nat.mul_div_cancel_left _ hp0]
  refine stable_subspace_of_commuting_span p hp (Dvd.intro (p * m) (by ring)) ?_
  rw [height_ratio_le]
  refine h_loc_21587 (p ^ 2 * m) (p * m) f a hM (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hp.ne_zero hm))
    hf fun γ hγ ↦ ?_
  rw [← h_arg_3926 (p * m) p hp, show p * (p * m) = p ^ 2 * m by ring] at hγ
  exact sup_le (gamma_zero_le_cusp_form_stabilizer f)
    (Subgroup.zpowers_le.mpr (lower_unipotent_mem_stabilizer_of_eigenvalue hp0 hf he0 he)) hγ

end Corollaries_1
