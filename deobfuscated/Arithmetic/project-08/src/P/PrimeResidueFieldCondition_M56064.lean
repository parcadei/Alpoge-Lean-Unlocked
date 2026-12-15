module
public import P.NumberFieldLocalEstimate_M69495
public import P.ExistsAnalyticInverseAdd_M01142

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 UpperHalfPlane Matrix CongruenceSubgroup Filter Topology Metric
open scoped MatrixGroups ModularForm
open HalfPlaneDifferentiability


private lemma HalfPlaneDifferentiability.complex_subring_condition.congr {R : Subring ℂ} {f g : ℂ → ℂ} (h : complex_subring_condition R f)
    (hfg : ∀ x, f x = g x) : complex_subring_condition R g := by
  have : f = g := funext hfg
  exact this ▸ h

private noncomputable abbrev prime_complex_parameter (p : ℕ) [Fact p.Prime] : ℂ :=
  (ZMod.stdAddChar (1 : ZMod p) : ℂ)

private lemma prime_parameter_mem_subring (p : ℕ) [Fact p.Prime] : prime_complex_parameter p ∈ prime_complex_subring p :=
  Subring.subset_closure (Set.mem_singleton _)

private lemma norm_prime_complex_parameter (p : ℕ) [Fact p.Prime] : ‖prime_complex_parameter p‖ = 1 := by
  rw [prime_complex_parameter, ZMod.stdAddChar_apply]
  simp

private lemma prime_parameter_pow (p : ℕ) [Fact p.Prime] : prime_complex_parameter p ^ p = 1 := by
  rw [prime_complex_parameter, std_add_char_one_eq_exp, ← Complex.exp_nat_mul]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [show (p : ℂ) * (2 * Real.pi * Complex.I / p) = 2 * Real.pi * Complex.I by field_simp]
  exact Complex.exp_two_pi_mul_I

private noncomputable def torsion_residue_factor (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (x : ℂ) : ℂ :=
  if a 0 = 0 then
    ((p : ℂ) ^ 12)⁻¹ * (complex_parameter_1 (x ^ p) ^ (24 * p) * (complex_parameter_1 (x ^ (p * p)) ^ 24)⁻¹)
  else prime_complex_parameter p ^ ((a 1 / a 0).val * (p - 1)) * x ^ (p * p - 1) *
    complex_parameter_1 (x ^ p) ^ (24 * p) *
      (complex_parameter_1 (prime_complex_parameter p ^ (a 1 / a 0).val * x) ^ 24)⁻¹

private lemma scaled_series_integrality (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) :
    complex_subring_condition (prime_complex_subring p) (fun x => (p : ℂ) ^ 12 * torsion_residue_factor p a x) := by
  set R := prime_complex_subring p
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp0 : ((p : ℂ) ^ 12) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hP := analytic_factor_power_properties R hp1
  have hP2 := analytic_factor_power_properties R (Nat.one_le_iff_ne_zero.mpr (by positivity) : 1 ≤ p * p)
  have h_loc_18163 : ((p : ℂ) ^ 12) ∈ R := Subring.pow_mem _ (natCast_mem R p) _
  by_cases ha : a 0 = 0
  · have hinv := (hP2.1.pow 24).exi_104 (fun x hx => pow_ne_zero _ (hP2.2.1 x hx))
      (by simp [hP2.2.2])
    refine ((hP.1.pow (24 * p)).mul hinv).congr fun x => ?_
    simp only [torsion_residue_factor, ite_eq_left ha]
    rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
  · set ζ := prime_complex_parameter p
    set b := (a 1 / a 0).val
    have hζ : ζ ^ b ∈ R := Subring.pow_mem _ (prime_parameter_mem_subring p) _
    have hζ1 : ‖ζ ^ b‖ = 1 := by rw [norm_pow, norm_prime_complex_parameter, one_pow]
    have hQ := rotated_series_unit_disk_properties hζ hζ1
    have hinv := (hQ.1.pow 24).exi_104 (fun x hx => pow_ne_zero _ (hQ.2.1 x hx))
      (show complex_parameter_1 (ζ ^ b * 0) ^ 24 = 1 by rw [hQ.2.2, one_pow])
    have hc : (p : ℂ) ^ 12 * ζ ^ (b * (p - 1)) ∈ R :=
      Subring.mul_mem _ h_loc_18163 (Subring.pow_mem _ (prime_parameter_mem_subring p) _)
    refine ((((constant_subring_condition hc).mul (integral_coeff_pow R (p * p - 1))).mul
      (hP.1.pow (24 * p))).mul hinv).congr fun x => ?_
    simp only [torsion_residue_factor, ite_eq_right ha]
    ring

private lemma exists_integral_expansion_with_constant (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) :
    ∃ c : ℕ → ℂ, (∀ x : ℂ, ‖x‖ < 1 → HasSum (fun m => c m * x ^ m) (torsion_residue_factor p a x)) ∧
      (∀ m, (p : ℂ) ^ 12 * c m ∈ prime_complex_subring p) ∧
      c 0 = if a 0 = 0 then ((p : ℂ) ^ 12)⁻¹ else 0 := by
  have hp0 : ((p : ℂ) ^ 12) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h := scaled_series_integrality p a
  refine ⟨fun m => ((p : ℂ) ^ 12)⁻¹ * transform_polynomial_atlas (fun x => (p : ℂ) ^ 12 * torsion_residue_factor p a x) m,
    fun x hx => ?_, fun m => ?_, ?_⟩
  · have := (h.power_series_radius_estimate hx).mul_left ((p : ℂ) ^ 12)⁻¹
    simp only [← mul_assoc, inv_mul_cancel₀ hp0, one_mul] at this
    simpa only [mul_assoc] using this
  · rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul]; exact h.2 m
  · simp only [transform_polynomial_atlas, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      ← mul_assoc, inv_mul_cancel₀ hp0, one_mul, torsion_residue_factor]
    split_ifs with ha
    · simp [(analytic_factor_power_properties ⊥ (by omega : 1 ≤ p)).2.2,
        (analytic_factor_power_properties ⊥ (Nat.one_le_iff_ne_zero.mpr (by positivity) : 1 ≤ p * p)).2.2]
    · have : 4 ≤ p * p := by nlinarith
      have : p * p - 1 ≠ 0 := by omega
      simp [zero_pow this]

private lemma q_parameter_eq_level_power (p : ℕ) [Fact p.Prime] (τ : ℍ) :
    Function.Periodic.qParam 1 (τ : ℂ) = Function.Periodic.qParam p (τ : ℂ) ^ p := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma q_parameter_dilation (p : ℕ) [Fact p.Prime] (τ : ℍ) :
    Function.Periodic.qParam 1 ((positive_level_constant p • τ : ℍ) : ℂ) =
      Function.Periodic.qParam p (τ : ℂ) ^ (p * p) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [UpperHalfPlane.coe_pos_real_smul]
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, positive_level_constant]
  congr 1
  simp only [Complex.real_smul]
  push_cast
  field_simp

private lemma q_parameter_translation (p : ℕ) [Fact p.Prime] (τ : ℍ) (b : ℕ) :
    Function.Periodic.qParam 1 ((positive_prime_constant p • ((b : ℝ) +ᵥ τ) : ℍ) : ℂ) =
      prime_complex_parameter p ^ b * Function.Periodic.qParam p (τ : ℂ) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [UpperHalfPlane.coe_pos_real_smul, UpperHalfPlane.coe_vadd, prime_complex_parameter, std_add_char_one_eq_exp]
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add, positive_prime_constant]
  congr 1
  simp only [Complex.real_smul]
  push_cast
  field_simp

private lemma modular_value_eq_q_expansion (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (τ : ℍ) :
    ModularForm.discriminant τ ^ (p - 1) * torsion_value τ a =
      torsion_residue_factor p a (Function.Periodic.qParam p (τ : ℂ)) := by
  set x := Function.Periodic.qParam p (τ : ℂ) with hx
  have hx0 : x ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hxn : ‖x‖ < 1 := Function.Periodic.norm_qParam_lt_one
    (by exact_mod_cast (Fact.out : p.Prime).pos) (by simpa using τ.im_pos)
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hΔ := discriminant_q_product_1 τ
  rw [q_parameter_eq_level_power p τ] at hΔ
  have number_field_polynomial_4 := (analytic_factor_power_properties ⊥ (by omega : 1 ≤ p)).2.1 x hxn
  unfold torsion_value torsion_residue_factor
  split_ifs with ha
  · have h_loc_22085 := discriminant_q_product_1 (positive_level_constant p • τ)
    rw [q_parameter_dilation p τ] at h_loc_22085
    have double_block_equiv_1 := (analytic_factor_power_properties ⊥ (by nlinarith : 1 ≤ p * p)).2.1 x hxn
    rw [hΔ, h_loc_22085, ← hx, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hp1, mul_pow,
      pow_mul x p p, pow_mul (complex_parameter_1 (x ^ p)) 24 p, ← pow_mul x p p]
    have hy : (x ^ p) ^ p ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hx0)
    field_simp
  · set b := (a 1 / a 0).val
    have h_loc_12244 := discriminant_q_product_1 (positive_prime_constant p • ((b : ℝ) +ᵥ τ))
    rw [q_parameter_translation p τ b] at h_loc_12244
    have hζ1 : ‖prime_complex_parameter p ^ b‖ = 1 := by rw [norm_pow, norm_prime_complex_parameter, one_pow]
    have specialize_rename_eq_aeval := (rotated_series_unit_disk_properties (R := ⊤) (Subring.mem_top _) hζ1).2.1 x hxn
    have prime_measure_eq_1 : prime_complex_parameter p ^ b ≠ 0 := by
      intro h; rw [h, norm_zero] at hζ1; exact zero_ne_one hζ1
    rw [hΔ, h_loc_12244, ← hx, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hp1, mul_pow,
      pow_mul (complex_parameter_1 (x ^ p)) 24 p]
    have hw : prime_complex_parameter p ^ b * prime_complex_parameter p ^ (b * (p - 1)) = 1 := by
      have hb : b + b * (p - 1) = p * b := by zify [hp1]; ring
      rw [← pow_add, hb, pow_mul, prime_parameter_pow, one_pow]
    have hX : x * x ^ (p * p - 1) = (x ^ p) ^ p := by
      rw [← pow_succ', ← pow_mul, Nat.sub_add_cancel (by nlinarith)]
    rw [← hX]
    field_simp
    rw [hw]

private lemma discriminant_transform (M : SL(2, ℤ)) {w z : ℍ}
    (h : (w : ℂ) * ((M 1 0 : ℂ) * z + M 1 1) = (M 0 0 : ℂ) * z + M 0 1) :
    ModularForm.discriminant w = ((M 1 0 : ℂ) * z + M 1 1) ^ 12 * ModularForm.discriminant z := by
  have hd : ((M 1 0 : ℂ) * z + M 1 1) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero (M : GL (Fin 2) ℝ) z
    simpa [UpperHalfPlane.denom] using this
  have hw : w = M • z := by
    ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, eq_div_iff (by simpa using hd)]
    simpa using h
  have hinv : (⇑CuspForm.discriminant ∣[(12 : ℤ)] M) = ⇑CuspForm.discriminant :=
    SlashInvariantForm.slash_action_eqn CuspForm.discriminant _ ⟨M, rfl⟩
  have hz := congr_fun hinv z
  rw [ModularForm.SL_slash_apply] at hz
  simp only [CuspForm.coe_discriminant] at hz
  rw [hw]
  have hd' : UpperHalfPlane.denom (M : GL (Fin 2) ℝ) z = (M 1 0 : ℂ) * z + M 1 1 := by
    simp [UpperHalfPlane.denom]
  rw [hd', _root_.zpow_neg, zpow_ofNat] at hz
  rw [← hz]
  field_simp

private lemma discriminant_translate {w z : ℍ} (t : ℤ) (h : (w : ℂ) = z + t) :
    ModularForm.discriminant w = ModularForm.discriminant z := by
  have := discriminant_transform (⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩ : SL(2, ℤ))
    (w := w) (z := z) (by simp [h])
  simpa using this

private lemma coe_prime_dilation (p : ℕ) [Fact p.Prime] (τ : ℍ) :
    ((positive_level_constant p • τ : ℍ) : ℂ) = p * τ := by
  rw [UpperHalfPlane.coe_pos_real_smul]
  simp [positive_level_constant, Complex.real_smul]

private lemma prime_scaling_vadd_coe (p : ℕ) [Fact p.Prime] (τ : ℍ) (b : ℝ) :
    ((positive_prime_constant p • (b +ᵥ τ) : ℍ) : ℂ) = (b + τ) / p := by
  rw [UpperHalfPlane.coe_pos_real_smul, UpperHalfPlane.coe_vadd]
  simp [positive_prime_constant, Complex.real_smul, div_eq_inv_mul]
  ring

private noncomputable def top_differential_form (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) : ℍ → ℂ :=
  fun τ => ModularForm.discriminant τ ^ (p - 1) * torsion_value τ a

private lemma top_form_slash_translation (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) :
    top_differential_form p a ∣[((12 * (p - 1) : ℕ) : ℤ)] ModularGroup.T =
      top_differential_form p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T).1) := by
  have wed_100 : a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T).1 =
      ![a 0, a 0 + a 1] := by
    ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ModularGroup.coe_T]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  funext τ
  rw [ModularForm.SL_slash_apply, wed_100]
  have hd : UpperHalfPlane.denom (ModularGroup.T : GL (Fin 2) ℝ) τ = 1 := by
    simp [UpperHalfPlane.denom, ModularGroup.coe_T]
  rw [hd, _root_.one_zpow, mul_one, UpperHalfPlane.modular_T_smul]
  have h1 : ModularForm.discriminant ((1 : ℝ) +ᵥ τ) = ModularForm.discriminant τ :=
    discriminant_translate 1 (by simp [UpperHalfPlane.coe_vadd]; ring)
  by_cases ha : a 0 = 0
  · simp only [top_differential_form, torsion_value, h1, Matrix.cons_val_zero, Matrix.cons_val_one, ha, ite_true]
    rw [discriminant_translate (w := positive_level_constant p • ((1 : ℝ) +ᵥ τ)) (z := positive_level_constant p • τ) p
      (by simp only [coe_prime_dilation, UpperHalfPlane.coe_vadd]; push_cast; ring)]
  · simp only [top_differential_form, torsion_value, h1, Matrix.cons_val_zero, Matrix.cons_val_one, ha, ite_false]
    set b := (a 1 / a 0).val
    set b' := ((a 0 + a 1) / a 0).val
    have hb : ((b + 1 : ℕ) : ZMod p) = (b' : ZMod p) := by
      simp only [b, b', ZMod.natCast_val, ZMod.cast_id', id, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    have hdvd : (p : ℤ) ∣ ((b + 1 : ℕ) : ℤ) - (b' : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast at hb ⊢
      rw [hb, sub_self]
    obtain ⟨t, ht⟩ := hdvd
    rw [discriminant_translate (w := positive_prime_constant p • ((b : ℝ) +ᵥ ((1 : ℝ) +ᵥ τ)))
      (z := positive_prime_constant p • ((b' : ℝ) +ᵥ τ)) t (by
        simp only [prime_scaling_vadd_coe, UpperHalfPlane.coe_vadd]
        have ht' : ((b : ℂ) + 1) - b' = p * t := by exact_mod_cast ht
        field_simp
        push_cast
        linear_combination ht')]

private lemma cancel_weight_twelve_factors {p : ℕ} {τ D X Y : ℂ} (hτ : τ ≠ 0) (hY : Y ≠ 0)
    (hX : X = τ ^ 12 * Y) :
    (τ ^ 12 * D) ^ (p - 1) * (τ ^ 12 * D / X) * τ ^ (-((12 * (p - 1) : ℕ) : ℤ)) =
      D ^ (p - 1) * (D / Y) := by
  subst hX
  rw [_root_.zpow_neg, zpow_natCast, mul_pow, pow_mul]
  field_simp

private lemma top_form_slash_inversion (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (ha0 : a ≠ 0) :
    top_differential_form p a ∣[((12 * (p - 1) : ℕ) : ℤ)] ModularGroup.S =
      top_differential_form p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S).1) := by
  have wed_100 : a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S).1 =
      ![a 1, -a 0] := by
    ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ModularGroup.coe_S]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  funext τ
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  rw [ModularForm.SL_slash_apply, wed_100]
  have hd : UpperHalfPlane.denom (ModularGroup.S : GL (Fin 2) ℝ) τ = τ := by
    simp [UpperHalfPlane.denom, ModularGroup.coe_S]
  have hs : ((ModularGroup.S • τ : ℍ) : ℂ) = -(τ : ℂ)⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]; simp [inv_neg]
  have h_le_6942 : ModularForm.discriminant (ModularGroup.S • τ) = (τ : ℂ) ^ 12 *
      ModularForm.discriminant τ := by
    have := discriminant_transform ModularGroup.S (w := ModularGroup.S • τ) (z := τ)
      (by rw [hs]; simp [ModularGroup.coe_S]; field_simp)
    simpa [ModularGroup.coe_S] using this
  rw [hd]
  simp only [top_differential_form, torsion_value, h_le_6942, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases ha : a 0 = 0
  · have harnack_imaginary_part : a 1 ≠ 0 := by
      intro h; apply ha0; ext i; fin_cases i <;> simp [ha, h]
    simp only [ha, harnack_imaginary_part, ite_true, ite_false, neg_zero, zero_div, ZMod.val_zero, Nat.cast_zero]
    refine cancel_weight_twelve_factors hτ (ModularForm.discriminant_ne_zero _) ?_
    set z := positive_prime_constant p • ((0 : ℝ) +ᵥ τ)
    have hz : (z : ℂ) = τ / p := by rw [prime_scaling_vadd_coe]; simp
    have := discriminant_transform ModularGroup.S (w := positive_level_constant p • ModularGroup.S • τ) (z := z)
      (by rw [coe_prime_dilation, hs, hz]; simp [ModularGroup.coe_S]; field_simp)
    simp only [ModularGroup.coe_S] at this
    rw [this]
    simp [hz]
    field_simp
  · simp only [ha, ite_false]
    by_cases harnack_imaginary_part : a 1 = 0
    · simp only [harnack_imaginary_part, ite_true, zero_div, ZMod.val_zero, Nat.cast_zero]
      refine cancel_weight_twelve_factors hτ (mul_ne_zero (pow_ne_zero _ hp)
        (ModularForm.discriminant_ne_zero _)) ?_
      have := discriminant_transform ModularGroup.S
        (w := positive_prime_constant p • ((0 : ℝ) +ᵥ ModularGroup.S • τ)) (z := positive_level_constant p • τ)
        (by
          rw [prime_scaling_vadd_coe, coe_prime_dilation, hs]; simp [ModularGroup.coe_S]
          field_simp)
      simp only [ModularGroup.coe_S] at this
      rw [this]
      rw [coe_prime_dilation]
      simp
      ring
    · simp only [harnack_imaginary_part, ite_false]
      set b := (a 1 / a 0).val
      set b' := (-a 0 / a 1).val
      have hb : ((b * b' + 1 : ℕ) : ZMod p) = 0 := by
        simp only [b, b', Nat.cast_add, Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id', id,
          Nat.cast_one]
        field_simp
        ring
      obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hb
      have hM : ((b : ℤ) * -(b' : ℤ)) - (-(t : ℤ)) * p = 1 := by
        have : ((b * b' + 1 : ℕ) : ℤ) = p * t := by exact_mod_cast ht
        push_cast at this
        linarith
      let M : SL(2, ℤ) := ⟨!![(b : ℤ), -(t : ℤ); (p : ℤ), -(b' : ℤ)], by
        simp [Matrix.det_fin_two]; linarith⟩
      refine cancel_weight_twelve_factors hτ (ModularForm.discriminant_ne_zero _) ?_
      have hz : ((positive_prime_constant p • ((b' : ℝ) +ᵥ τ) : ℍ) : ℂ) = (b' + τ) / p := by
        rw [prime_scaling_vadd_coe]; push_cast; ring
      have ht' : (b : ℂ) * b' + 1 = p * t := by exact_mod_cast ht
      have := discriminant_transform M (w := positive_prime_constant p • ((b : ℝ) +ᵥ ModularGroup.S • τ))
        (z := positive_prime_constant p • ((b' : ℝ) +ᵥ τ))
        (by
          rw [prime_scaling_vadd_coe, hs, hz]
          simp [M]
          field_simp
          linear_combination (-(τ : ℂ)) * ht')
      rw [this]
      simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
        Int.cast_natCast, hz, Int.cast_neg, mul_eq_mul_right_iff, M]
      left
      field_simp
      ring

private lemma special_linear_val_mul {p : ℕ} (g h : SL(2, ZMod p)) : (g * h).1 = g.1 * h.1 := rfl

private lemma special_linear_val_one {p : ℕ} : (1 : SL(2, ZMod p)).1 = 1 := rfl

private lemma vec_mul_reduced_sl_ne_zero (p : ℕ) [Fact p.Prime] {a : Fin 2 → ZMod p} (ha : a ≠ 0)
    (γ : SL(2, ℤ)) : a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1 ≠ 0 := by
  intro h
  apply ha
  set g := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
  have : a = (a ᵥ* g.1) ᵥ* (g⁻¹).1 := by
    rw [Matrix.vecMul_vecMul, ← special_linear_val_mul, mul_inv_cancel, special_linear_val_one, Matrix.vecMul_one]
  rw [this, h, Matrix.zero_vecMul]

private def prime_modular_subgroup (p : ℕ) [Fact p.Prime] : Subgroup SL(2, ℤ) where
  carrier := {γ | ∀ a : Fin 2 → ZMod p, a ≠ 0 →
    top_differential_form p a ∣[((12 * (p - 1) : ℕ) : ℤ)] γ =
      top_differential_form p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)}
  one_mem' := fun a _ => by simp
  mul_mem' := by
    intro γ δ hγ hδ a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [SlashAction.slash_mul, hγ a ha, hδ _ (vec_mul_reduced_sl_ne_zero p ha γ), map_mul,
      special_linear_val_mul, Matrix.vecMul_vecMul]
  inv_mem' := by
    intro γ hγ a ha
    simp only [Set.mem_ofPred_eq] at *
    set a' := a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ⁻¹).1
    have ha' : a' ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1 = a := by
      rw [Matrix.vecMul_vecMul, ← special_linear_val_mul, ← map_mul, inv_mul_cancel, map_one, special_linear_val_one,
        Matrix.vecMul_one]
    have h := hγ a' (vec_mul_reduced_sl_ne_zero p ha _)
    rw [ha'] at h
    rw [← h, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]

private lemma prime_level_subgroup_eq_top (p : ℕ) [Fact p.Prime] : prime_modular_subgroup p = ⊤ := by
  rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  rintro γ (rfl | rfl)
  · exact fun a ha => top_form_slash_inversion p a ha
  · exact fun a _ => top_form_slash_translation p a

theorem prime_residue_field_condition_1 : number_field_local_condition_16 := by
  intro h_arg_14827 p _ five_le_prime_1
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := fun a => exists_integral_expansion_with_constant p a
  choose c h_le_7693 h_loc_19787 hc0 using parabolic_lie_automorphism_exp_of_nilpotent_ad
  have h_le_562 : ∀ (a : Fin 2 → ZMod p) (γ : SL(2, ℤ)), a ≠ 0 →
      top_differential_form p a ∣[((12 * (p - 1) : ℕ) : ℤ)] γ =
        top_differential_form p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) :=
    fun a γ ha => (prime_level_subgroup_eq_top p ▸ Subgroup.mem_top γ : γ ∈ prime_modular_subgroup p) a ha
  have complex_function_pairing : ∀ a : Fin 2 → ZMod p, ∃ g : ModularForm (Gamma p) ((12 * (p - 1) : ℕ) : ℤ),
      a ≠ 0 → ⇑g = top_differential_form p a ∧ qExpansion p g = PowerSeries.mk (c a) := by
    intro a
    by_cases ha : a = 0
    · exact ⟨0, fun h => absurd ha h⟩
    have hsum : ∀ (γ : SL(2, ℤ)) (τ : ℍ), HasSum (fun m =>
        c (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) m *
          Function.Periodic.qParam (p : ℕ) τ ^ m)
        (top_differential_form p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ) := by
      intro γ τ
      rw [top_differential_form, modular_value_eq_q_expansion]
      exact h_le_7693 _ _ (Function.Periodic.norm_qParam_lt_one
        (by exact_mod_cast (Fact.out : p.Prime).pos) (by simpa using τ.im_pos))
    have h_loc_6759 : ∀ γ δ : SL(2, ℤ),
        top_differential_form p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) ∣[
          ((12 * (p - 1) : ℕ) : ℤ)] δ =
        top_differential_form p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (γ * δ)).1) := by
      intro γ δ
      rw [h_le_562 _ _ (vec_mul_reduced_sl_ne_zero p ha γ), map_mul, special_linear_val_mul, Matrix.vecMul_vecMul]
    have h_loc_13319 : ∀ γ ∈ CongruenceSubgroup.Gamma p,
        top_differential_form p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) =
        top_differential_form p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) 1).1) := by
      intro γ hγ
      have h1 : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ = 1 :=
        CongruenceSubgroup.Gamma_mem'.mp hγ
      rw [h1, map_one]
    obtain ⟨g, hg1, hg2⟩ := h_arg_14827 p ((12 * (p - 1) : ℕ) : ℤ)
      (fun γ => top_differential_form p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1))
      (fun γ => c (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1))
      (Fact.out : p.Prime).one_lt.le hsum h_loc_6759 h_loc_13319
    refine ⟨g, fun _ => ⟨by simpa [special_linear_val_one] using hg1, ?_⟩⟩
    have := (hg2 1).2
    simpa [special_linear_val_one] using this
  choose e he using complex_function_pairing
  refine ⟨e, fun a τ ha => ?_, fun a γ ha => ?_, fun a i ha => ?_, fun a ha => ?_⟩
  · rw [(he a ha).1]; rfl
  · rw [(he a ha).1, (he _ (vec_mul_reduced_sl_ne_zero p ha γ)).1]
    exact h_le_562 a γ ha
  · rw [(he a ha).2, PowerSeries.coeff_mk]
    exact h_loc_19787 a i
  · rw [(he a ha).2, PowerSeries.coeff_mk]
    exact hc0 a

end Corollaries_1
