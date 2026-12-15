module
public import P.ExistsBoundedIntegerLift_M80520
public import P.FactorCoeffAbsLe_M15746

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement_1

def field_height_bound_1 (e H : ℕ) : ℕ := 2 ^ e * (e + 1) * H ^ 3

theorem height_bound_mono {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    field_height_bound_1 e H ≤ field_height_bound_1 e' H' :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) he) (by omega)) (Nat.pow_le_pow_left hH 3)

private theorem primrec_two_pow : Primrec fun e : ℕ => 2 ^ e := by
  have h := Primrec.nat_iterate (f := fun e : ℕ => e) (g := fun _ : ℕ => 1) (h := fun _ x : ℕ => 2 * x)
    Primrec.id (Primrec.const 1) (Primrec.nat_mul.comp₂ (Primrec₂.const 2) Primrec₂.right)
  refine h.of_eq fun e => ?_
  induction e with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

theorem primrec_quotient_bound : Primrec₂ field_height_bound_1 := by
  have hH : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have h := Primrec.nat_mul.comp (Primrec.nat_mul.comp (primrec_two_pow.comp Primrec.fst)
    (Primrec.succ.comp Primrec.fst)) (Primrec.nat_mul.comp (Primrec.nat_mul.comp hH hH) hH)
  exact h.of_eq fun p => by simp only [field_height_bound_1, Nat.succ_eq_add_one]; ring

private theorem exists_bounded_integer_polynomial_lift {P : ℚ[X]} {e H : ℕ} (h : degree_and_integral_coeff_bounds P e H) :
    ∃ A : ℤ[X], A.map (Int.castRingHom ℚ) = P ∧ ∀ i, |A.coeff i| ≤ (H : ℤ) := by
  obtain ⟨A, hA⟩ := (mem_lifts P).1 ((lifts_iff_coeff_lifts (f := Int.castRingHom ℚ) P).2 fun n => by
    obtain ⟨z, -, hz⟩ := h.2 n
    exact ⟨z, by simpa using hz⟩)
  refine ⟨A, hA, fun i => ?_⟩
  obtain ⟨z, h_mem_2001, hz⟩ := h.2 i
  have hc := congrArg (fun p => p.coeff i) hA
  simp only [coeff_map, eq_intCast] at hc
  have : A.coeff i = z := by exact_mod_cast hc.trans hz.symm
  rw [this]
  exact h_mem_2001

theorem quotient_bounds_of_mul_eq {f q G : ℚ[X]} {e H : ℕ} (hne_106 : G ≠ 0) (hf : rational_polynomial_bounds f e H) (hG : rational_polynomial_bounds G e H)
    (h : f * q = G) : rational_polynomial_bounds q e (field_height_bound_1 e H) := by
  obtain ⟨a, ha0, h_mem_2390, hfz⟩ := hf
  obtain ⟨b, analytic_polynomial_condition_of_special_linear, h_mem_1670, h_loc_3456⟩ := hG
  obtain ⟨F, hF, hFH⟩ := exists_bounded_integer_polynomial_lift hfz
  obtain ⟨B, hB, h_lt_921⟩ := exists_bounded_integer_polynomial_lift h_loc_3456
  set φ := Int.castRingHom ℚ
  have hφ : Function.Injective φ := Int.cast_injective
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha0.ne'
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast analytic_polynomial_condition_of_special_linear.ne'
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by rintro rfl; exact hne_106 (by simp [← h])
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (C_ne_zero.2 ha') eq_zero_of_rat_mul_integral (by rw [← hF, Polynomial.map_zero])
  have hB0 : B ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (C_ne_zero.2 hb') hne_106 (by rw [← hB, Polynomial.map_zero])
  set κ := F.content
  set F₀ := F.primPart
  have h_loc_8506 : κ ≠ 0 := fun h0 => hF0 (content_eq_zero_iff.1 h0)
  have h_le_7947 : 0 ≤ κ := Int.nonneg_of_normalize_eq_self normalize_content
  have h_ne_zero_1210 : F₀.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφ).2 (primPart_ne_zero F)
  have e1 : F.map φ = C (κ : ℚ) * F₀.map φ := by
    conv_lhs => rw [eq_C_content_mul_primPart F]
    simp [φ]
    rfl
  have period_pairing_add_left_1 : f = C ((κ : ℚ) / a) * F₀.map φ := by
    have hc : C (a : ℚ) * f = C (κ : ℚ) * F₀.map φ := by rw [← hF, e1]
    calc f = C ((a : ℚ)⁻¹) * (C (a : ℚ) * f) := by
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ ha', C_1, one_mul]
      _ = _ := by rw [hc, ← mul_assoc, ← C_mul, div_eq_inv_mul]
  have height_ratio_le : B.map φ = F₀.map φ * (C ((κ : ℚ) * b / a) * q) := by
    rw [hB, ← h, period_pairing_add_left_1, show (κ : ℚ) * b / a = κ / a * b by ring, C_mul]
    ring
  obtain ⟨R, hR⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast F₀ B (isPrimitive_primPart F)).2
    ⟨_, height_ratio_le⟩
  have hR' : R.map φ = C ((κ : ℚ) * b / a) * q :=
    mul_left_cancel₀ h_ne_zero_1210 (by rw [← Polynomial.map_mul, ← hR, height_ratio_le])
  have hlo_118 : R ≠ 0 := by rintro rfl; exact hB0 (by rw [hR, mul_zero])
  have h_loc_8252 : B.natDegree ≤ e := by
    have := h_loc_3456.1
    rwa [← hB, natDegree_map_eq_of_injective hφ] at this
  have h_loc_23105 : R.natDegree ≤ e := by
    have := natDegree_mul (primPart_ne_zero F) hlo_118
    rw [← hR] at this
    omega
  have h_le_7734 : κ.natAbs ≤ H := by
    have hd : κ.natAbs ∣ F.leadingCoeff.natAbs := Int.natAbs_dvd_natAbs.2 (content_dvd_coeff _)
    have hl : (F.leadingCoeff.natAbs : ℤ) ≤ H := by
      rw [← Int.abs_eq_natAbs]
      exact hFH _
    have hlo_200 : 0 < F.leadingCoeff.natAbs := Int.natAbs_pos.2 (leadingCoeff_ne_zero.2 hF0)
    exact (Nat.le_of_dvd hlo_200 hd).trans (by exact_mod_cast hl)
  have h_loc_11424 : ((κ.natAbs : ℕ) : ℚ) = κ := by
    rw [Nat.cast_natAbs, abs_of_nonneg h_le_7947]
  have key : C (((κ.natAbs * b : ℕ)) : ℚ) * q = C (a : ℚ) * R.map φ := by
    rw [hR', ← mul_assoc, ← C_mul]
    congr 2
    push_cast
    rw [h_loc_11424]
    field_simp
  have hle_101 : 1 ≤ H := by omega
  have hM1 : 1 ≤ 2 ^ e * (e + 1) * H := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hQ : field_height_bound_1 e H = 2 ^ e * (e + 1) * H * H * H := by
    simp only [field_height_bound_1]
    ring
  refine ⟨κ.natAbs * b, Nat.mul_pos (Int.natAbs_pos.2 h_loc_8506) analytic_polynomial_condition_of_special_linear, ?_, ?_, fun i => ?_⟩
  · rw [hQ]
    have h1 : κ.natAbs * b ≤ H * H := Nat.mul_le_mul h_le_7734 h_mem_1670
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul hM1 (le_refl H)) (le_refl H)
    rw [one_mul] at h2
    exact h1.trans h2
  · rw [key]
    exact (natDegree_C_mul_le _ _).trans ((natDegree_map_eq_of_injective hφ R).le.trans h_loc_23105)
  · refine ⟨a * R.coeff i, ?_, ?_⟩
    · have h_integrable_31 := factor_coeff_abs_le (A := R) (B := F₀) hB0 (by rw [hR, mul_comm]) h_loc_8252 h_lt_921 i
      rw [abs_mul, Nat.abs_cast]
      have h_loc_13571 : (a : ℤ) * ((2 ^ e * (e + 1) * H : ℕ) : ℤ) ≤ (field_height_bound_1 e H : ℤ) := by
        have hn : a * (2 ^ e * (e + 1) * H) ≤ field_height_bound_1 e H := by
          rw [hQ]
          calc a * (2 ^ e * (e + 1) * H) ≤ H * (2 ^ e * (e + 1) * H) := Nat.mul_le_mul_right _ h_mem_2390
            _ = 2 ^ e * (e + 1) * H * H * 1 := by ring
            _ ≤ 2 ^ e * (e + 1) * H * H * H := Nat.mul_le_mul_left _ hle_101
        exact_mod_cast hn
      exact (mul_le_mul_of_nonneg_left h_integrable_31 (by positivity)).trans h_loc_13571
    · rw [key, coeff_C_mul, coeff_map]
      simp [φ]

end Corollaries_1
