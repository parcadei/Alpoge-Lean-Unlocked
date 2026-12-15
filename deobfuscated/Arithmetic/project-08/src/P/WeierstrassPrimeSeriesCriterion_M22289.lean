module
public import P.QuotientCurveInvariantsAtSpecialJ_M37975

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 PowerSeries WeierstrassCurve


private lemma trunc_two_of_constant_zero {K : Type} [Field K] (φ : K⟦X⟧) (h : constantCoeff φ = 0) :
    trunc 2 φ = Polynomial.C (coeff 1 φ) * Polynomial.X := by
  ext m
  rw [coeff_trunc, Polynomial.coeff_C_mul_X]
  rcases m with _ | _ | m
  · simp [h]
  · simp
  · simp

private lemma of_power_series_ne_zero {K : Type} [Field K] {f : K⟦X⟧} (h : constantCoeff f ≠ 0) :
    HahnSeries.ofPowerSeries ℤ K f ≠ 0 := by
  intro h0
  apply h
  have : f = 0 := HahnSeries.ofPowerSeries_injective (by rw [h0, map_zero])
  simp [this]

open Classical in
private lemma isogeny_c_four_formula {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (p : ℕ) (T : W.toAffine.Point) : (quotient_weierstrass_curve W p T).c₄ = W.c₄ +
      120 * ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄) := by
  simp only [quotient_weierstrass_curve, affine_point_value_1, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄]
  field_simp
  ring

open Classical in
private lemma point_value_of_quotient_discriminant {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) (hΔ : W.Δ ≠ 0) (hp : 1 ≤ p)
    (h : (quotient_weierstrass_curve W p T).Δ * (∏ k ∈ Finset.Ico 1 p, twoCubic_1 W ((k • T).xRep 0)) ^ 2 =
      W.Δ ^ p) :
    weierstrass_point_value W p T = (quotient_weierstrass_curve W p T).c₄ ^ 3 / (quotient_weierstrass_curve W p T).Δ := by
  have hp' : W.Δ ^ p ≠ 0 := pow_ne_zero _ hΔ
  have hD : (quotient_weierstrass_curve W p T).Δ ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at h
    exact hp' h.symm
  have hP : (∏ k ∈ Finset.Ico 1 p, twoCubic_1 W ((k • T).xRep 0)) ^ 2 ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at h
    exact hp' h.symm
  have ten_101 : W.Δ ^ (p - 1) * W.Δ = W.Δ ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp]
  unfold weierstrass_point_value torsion_point_invariant
  rw [← isogeny_c_four_formula]
  field_simp
  rw [mul_assoc _ (W.Δ ^ (p - 1)), ten_101, ← h]
  ring

open Classical in
private lemma quotient_discriminant_ne_zero {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) (hΔ : W.Δ ≠ 0)
    (h : (quotient_weierstrass_curve W p T).Δ * (∏ k ∈ Finset.Ico 1 p, twoCubic_1 W ((k • T).xRep 0)) ^ 2 =
      W.Δ ^ p) : (quotient_weierstrass_curve W p T).Δ ≠ 0 := by
  rintro h0
  rw [h0, zero_mul] at h
  exact pow_ne_zero _ hΔ h.symm

private lemma laurent_discriminant_at_elliptic_value (K : Type) [Field K] :
    (laurent_curve K 1728).c₄ = 1296 ∧ (laurent_curve K 1728).Δ =
      1259712 * (1 - HahnSeries.ofPowerSeries ℤ K X ^ 2) := by
  refine ⟨?_, ?_⟩ <;>
    simp [laurent_curve, weierstrass_curve_of_j_parameter, WeierstrassCurve.c₄, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
      ← HahnSeries.ofPowerSeries_X] <;> ring

private lemma j_shift_eq_x_sq_mul (K : Type) [Field K] [CharZero K] :
    jInv_1 (laurent_curve K 1728) - ((1728 : ℤ) : LaurentSeries K) =
      HahnSeries.ofPowerSeries ℤ K (X ^ 2 * (1728 * (1 - X ^ 2)⁻¹)) := by
  have h1 : constantCoeff (1 - X ^ 2 : K⟦X⟧) ≠ 0 := by simp
  have hu := of_power_series_ne_zero h1
  have hinv : HahnSeries.ofPowerSeries ℤ K ((1 - X ^ 2)⁻¹) =
      (HahnSeries.ofPowerSeries ℤ K (1 - X ^ 2))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, PowerSeries.inv_mul_cancel _ h1, map_one])
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  obtain ⟨hc, hΔ⟩ := laurent_discriminant_at_elliptic_value K
  simp only [map_sub, map_one, map_pow] at hu hinv
  unfold jInv_1
  rw [hc, hΔ, map_mul, map_pow, map_mul, hinv]
  simp only [map_ofNat, Int.cast_ofNat]
  field_simp
  ring

private lemma quotient_j_at_elliptic_square {K : Type} [Field K] [CharZero K] (p : ℕ) (a b : ℤ) (θ' : K)
    (T : (laurent_curve K 1728).toAffine.Point) (φ C A : K⟦X⟧) (hp : (p : K) ≠ 0)
    (hQ : weierstrass_point_value (laurent_curve K 1728) p T =
      (quotient_weierstrass_curve (laurent_curve K 1728) p T).c₄ ^ 3 /
        (quotient_weierstrass_curve (laurent_curve K 1728) p T).Δ)
    (hD : (quotient_weierstrass_curve (laurent_curve K 1728) p T).Δ ≠ 0)
    (hC : (quotient_weierstrass_curve (laurent_curve K 1728) p T).c₄ = HahnSeries.ofPowerSeries ℤ K C)
    (hA : (quotient_weierstrass_curve (laurent_curve K 1728) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A)
    (hab : (a : K) ^ 2 + b ^ 2 = p) (h_loc_10794 : θ' ^ 2 + 1 = 0)
    (analytic_geometry : constantCoeff C = (a + b * θ') ^ 4 * 1296) (h_ne_zero_861 : constantCoeff A = 0)
    (hrel : (p : K) * 1296 ^ 2 * coeff 1 A = constantCoeff C ^ 2 * 46656)
    (hφ : laurent_point_series_condition p 1728 T φ) : coeff 1 φ * p ^ 2 = (a + b * θ') ^ 4 := by
  obtain ⟨h_le_170, h_le_1800⟩ := hφ
  obtain ⟨g, hg⟩ := h_le_1800 2
  rw [trunc_two_of_constant_zero φ h_le_170, j_shift_eq_x_sq_mul] at hg
  have h_loc_21985 : 1728 * (quotient_weierstrass_curve (laurent_curve K 1728) p T).Δ =
      HahnSeries.ofPowerSeries ℤ K (C ^ 3 - A ^ 2) := by
    rw [WeierstrassCurve.c_relation, hC, hA, map_sub, map_pow, map_pow]
  have group_admissibility : weierstrass_point_value (laurent_curve K 1728) p T *
      HahnSeries.ofPowerSeries ℤ K (C ^ 3 - A ^ 2) = 1728 * HahnSeries.ofPowerSeries ℤ K C ^ 3 := by
    rw [← h_loc_21985, hQ, hC]
    field_simp
  obtain ⟨A', rfl⟩ := X_dvd_iff.mpr h_ne_zero_861
  have key : (1728 * C ^ 3 - 1728 * (C ^ 3 - (X * A') ^ 2) -
      PowerSeries.C (coeff 1 φ) * (X ^ 2 * (1728 * (1 - X ^ 2)⁻¹)) * (C ^ 3 - (X * A') ^ 2) :
        K⟦X⟧) =
      (X ^ 2 * (1728 * (1 - X ^ 2)⁻¹)) ^ 2 * g * (C ^ 3 - (X * A') ^ 2) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    simp only [map_sub, map_mul, map_pow, map_ofNat] at hg group_admissibility ⊢
    simp only [Polynomial.aeval_C, Polynomial.aeval_X, Int.cast_ofNat,
      HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply] at hg
    linear_combination (HahnSeries.ofPowerSeries ℤ K C ^ 3 -
      (HahnSeries.ofPowerSeries ℤ K X * HahnSeries.ofPowerSeries ℤ K A') ^ 2) * hg - group_admissibility
  have h3 : (X : K⟦X⟧) ^ 2 * (1728 * A' ^ 2 -
      PowerSeries.C (coeff 1 φ) * (1728 * (1 - X ^ 2)⁻¹) * (C ^ 3 - X ^ 2 * A' ^ 2) -
      X ^ 2 * (1728 * (1 - X ^ 2)⁻¹) ^ 2 * g * (C ^ 3 - X ^ 2 * A' ^ 2)) = 0 := by
    linear_combination key
  have h4 := (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 X_ne_zero)
  have h5 := congrArg constantCoeff h4
  simp only [map_sub, map_mul, map_pow, constantCoeff_C, constantCoeff_inv, constantCoeff_one,
    constantCoeff_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, inv_one,
    mul_one, zero_mul, constantCoeff_zero] at h5
  rw [show constantCoeff (1728 : K⟦X⟧) = 1728 from map_ofNat _ _] at h5
  have abv_100 : coeff 1 (X * A') = constantCoeff A' := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  rw [abv_100] at hrel
  have hκ : ((a : K) + b * θ') ≠ 0 := by
    intro h0
    have hn : ((a : K) + b * θ') * (a - b * θ') = p := by linear_combination hab - (b : K) ^ 2 * h_loc_10794
    rw [h0, zero_mul] at hn
    exact hp hn.symm
  have h_ne_zero_802 : constantCoeff C ≠ 0 := by
    rw [analytic_geometry]
    exact mul_ne_zero (pow_ne_zero _ hκ) (by norm_num)
  apply mul_left_cancel₀ (show (constantCoeff C ^ 3 * 1296 ^ 4 : K) ≠ 0 from
    mul_ne_zero (pow_ne_zero _ h_ne_zero_802) (by norm_num))
  linear_combination (-(1296 ^ 4 * (p : K) ^ 2) / 1728) * h5 +
    ((p : K) * 1296 ^ 2 * constantCoeff A' + constantCoeff C ^ 2 * 46656) * hrel +
    constantCoeff C ^ 3 * 46656 ^ 2 * analytic_geometry

private lemma laurent_discriminant_at_zero (K : Type) [Field K] :
    (laurent_curve K 0).c₄ = 1296 * HahnSeries.ofPowerSeries ℤ K X ∧ (laurent_curve K 0).Δ =
      1259712 * (HahnSeries.ofPowerSeries ℤ K X ^ 3 - 1) := by
  refine ⟨?_, ?_⟩ <;>
    simp [laurent_curve, weierstrass_curve_of_j_parameter, WeierstrassCurve.c₄, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
      ← HahnSeries.ofPowerSeries_X] <;> ring

private lemma j_eq_x_cube_mul (K : Type) [Field K] [CharZero K] :
    jInv_1 (laurent_curve K 0) - ((0 : ℤ) : LaurentSeries K) =
      HahnSeries.ofPowerSeries ℤ K (X ^ 3 * -(1728 * (1 - X ^ 3)⁻¹)) := by
  have h1 : constantCoeff (1 - X ^ 3 : K⟦X⟧) ≠ 0 := by simp
  have hu := of_power_series_ne_zero h1
  have hinv : HahnSeries.ofPowerSeries ℤ K ((1 - X ^ 3)⁻¹) =
      (HahnSeries.ofPowerSeries ℤ K (1 - X ^ 3))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, PowerSeries.inv_mul_cancel _ h1, map_one])
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  obtain ⟨hc, hΔ⟩ := laurent_discriminant_at_zero K
  simp only [map_sub, map_one, map_pow] at hu hinv
  have hu' : HahnSeries.ofPowerSeries ℤ K X ^ 3 - 1 ≠ 0 := by
    intro h0
    apply hu
    linear_combination -h0
  unfold jInv_1
  rw [hc, hΔ, map_mul, map_pow, map_neg, map_mul, hinv]
  simp only [map_ofNat, Int.cast_zero, sub_zero]
  field_simp
  ring

private lemma quotient_j_at_elliptic_cube {K : Type} [Field K] [CharZero K] (p : ℕ) (a b : ℤ) (θ' : K)
    (T : (laurent_curve K 0).toAffine.Point) (φ C A : K⟦X⟧) (hp : (p : K) ≠ 0)
    (hQ : weierstrass_point_value (laurent_curve K 0) p T =
      (quotient_weierstrass_curve (laurent_curve K 0) p T).c₄ ^ 3 /
        (quotient_weierstrass_curve (laurent_curve K 0) p T).Δ)
    (hD : (quotient_weierstrass_curve (laurent_curve K 0) p T).Δ ≠ 0)
    (hC : (quotient_weierstrass_curve (laurent_curve K 0) p T).c₄ = HahnSeries.ofPowerSeries ℤ K C)
    (hA : (quotient_weierstrass_curve (laurent_curve K 0) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A)
    (hab : (a : K) ^ 2 - a * b + b ^ 2 = p) (h_loc_10794 : θ' ^ 2 + θ' + 1 = 0)
    (analytic_geometry : constantCoeff C = 0) (h_ne_zero_861 : constantCoeff A = (a + b * θ') ^ 6 * 46656)
    (hrel : (p : K) * 46656 * coeff 1 C = constantCoeff A * 1296)
    (hφ : laurent_point_series_condition p 0 T φ) : coeff 1 φ * p ^ 3 = (a + b * θ') ^ 6 := by
  obtain ⟨h_le_170, h_le_1800⟩ := hφ
  obtain ⟨g, hg⟩ := h_le_1800 2
  rw [trunc_two_of_constant_zero φ h_le_170, j_eq_x_cube_mul] at hg
  have h_loc_21985 : 1728 * (quotient_weierstrass_curve (laurent_curve K 0) p T).Δ =
      HahnSeries.ofPowerSeries ℤ K (C ^ 3 - A ^ 2) := by
    rw [WeierstrassCurve.c_relation, hC, hA, map_sub, map_pow, map_pow]
  have group_admissibility : weierstrass_point_value (laurent_curve K 0) p T *
      HahnSeries.ofPowerSeries ℤ K (C ^ 3 - A ^ 2) = 1728 * HahnSeries.ofPowerSeries ℤ K C ^ 3 := by
    rw [← h_loc_21985, hQ, hC]
    field_simp
  obtain ⟨C', rfl⟩ := X_dvd_iff.mpr analytic_geometry
  have key : (1728 * (X * C') ^ 3 -
      PowerSeries.C (coeff 1 φ) * (X ^ 3 * -(1728 * (1 - X ^ 3)⁻¹)) * ((X * C') ^ 3 - A ^ 2) :
        K⟦X⟧) =
      (X ^ 3 * -(1728 * (1 - X ^ 3)⁻¹)) ^ 2 * g * ((X * C') ^ 3 - A ^ 2) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    simp only [map_sub, map_mul, map_pow, map_neg, map_ofNat] at hg group_admissibility ⊢
    simp only [Polynomial.aeval_C, Polynomial.aeval_X, Int.cast_zero, sub_zero,
      HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply] at hg
    linear_combination ((HahnSeries.ofPowerSeries ℤ K X * HahnSeries.ofPowerSeries ℤ K C') ^ 3 -
      HahnSeries.ofPowerSeries ℤ K A ^ 2) * hg - group_admissibility
  have h3 : (X : K⟦X⟧) ^ 3 * (1728 * C' ^ 3 -
      PowerSeries.C (coeff 1 φ) * -(1728 * (1 - X ^ 3)⁻¹) * (X ^ 3 * C' ^ 3 - A ^ 2) -
      X ^ 3 * (-(1728 * (1 - X ^ 3)⁻¹)) ^ 2 * g * (X ^ 3 * C' ^ 3 - A ^ 2)) = 0 := by
    linear_combination key
  have h4 := (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 X_ne_zero)
  have h5 := congrArg constantCoeff h4
  simp only [mul_neg, neg_mul, sub_neg_eq_add, even_two, Even.neg_pow, map_sub, map_add, map_mul,
    map_pow, constantCoeff_C, constantCoeff_inv, constantCoeff_one, constantCoeff_X, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, inv_one, mul_one, zero_mul,
    zero_sub, neg_zero, constantCoeff_zero] at h5
  rw [show constantCoeff (1728 : K⟦X⟧) = 1728 from map_ofNat _ _] at h5
  have abv_100 : coeff 1 (X * C') = constantCoeff C' := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  rw [abv_100] at hrel
  have hκ : ((a : K) + b * θ') ≠ 0 := by
    intro h0
    have hn : ((a : K) + b * θ') * (a - b - b * θ') = p := by
      linear_combination hab - (b : K) ^ 2 * h_loc_10794
    rw [h0, zero_mul] at hn
    exact hp hn.symm
  have h_loc_19417 : constantCoeff A ≠ 0 := by
    rw [h_ne_zero_861]
    exact mul_ne_zero (pow_ne_zero _ hκ) (by norm_num)
  apply mul_left_cancel₀ (show (constantCoeff A ^ 2 * 46656 ^ 3 : K) ≠ 0 from
    mul_ne_zero (pow_ne_zero _ h_loc_19417) (by norm_num))
  linear_combination (-(46656 ^ 3 * (p : K) ^ 3) / 1728) * h5 +
    (((p : K) * 46656 * constantCoeff C') ^ 2 +
      (p : K) * 46656 * constantCoeff C' * (constantCoeff A * 1296) +
      (constantCoeff A * 1296) ^ 2) * hrel +
    constantCoeff A ^ 2 * 1296 ^ 3 * h_ne_zero_861

theorem weierstrass_prime_series_criterion : prime_curve_series_condition := by
  intro group_admissibility h_le_784 K _ _ p j₀ a b l θ T x₁ h_arg_11591 φ hp five_le_prime_1 h_exists_154 hT hx₁ hxl h_loc_21134 hφ
  obtain ⟨C, A, θ', hC, hA, h_mem_2233⟩ := h_le_784 K p j₀ a b l θ T x₁ h_arg_11591 hp five_le_prime_1 h_exists_154 hT hx₁ hxl h_loc_21134
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  have h_loc_21698 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rcases h_mem_2233 with ⟨rfl, h_loc_10794, analytic_geometry, h_ne_zero_861, hrel⟩ | ⟨rfl, h_loc_10794, analytic_geometry, h_ne_zero_861, hrel⟩
  · have hΔ : (laurent_curve K 1728).Δ ≠ 0 := by
      rw [(laurent_discriminant_at_elliptic_value K).2]
      refine mul_ne_zero (by norm_num) ?_
      have := of_power_series_ne_zero (K := K) (f := 1 - X ^ 2) (by simp)
      simpa using this
    have hV := group_admissibility (LaurentSeries K) (laurent_curve K 1728) p T hΔ hp five_le_prime_1 hT
    have hab : a ^ 2 + b ^ 2 = (p : ℤ) := by
      rcases h_exists_154.1 with ⟨_, _, h, _⟩ | ⟨h, _⟩
      · exact h
      · norm_num at h
    refine ⟨a, b, θ', Or.inl ⟨rfl, h_loc_10794, hab, ?_⟩⟩
    exact quotient_j_at_elliptic_square p a b θ' T φ C A h_loc_21698 (point_value_of_quotient_discriminant _ p T hΔ hp.one_lt.le hV)
      (quotient_discriminant_ne_zero _ p T hΔ hV) hC hA (by exact_mod_cast hab) h_loc_10794 analytic_geometry h_ne_zero_861 hrel hφ
  · have hΔ : (laurent_curve K 0).Δ ≠ 0 := by
      rw [(laurent_discriminant_at_zero K).2]
      refine mul_ne_zero (by norm_num) ?_
      have := of_power_series_ne_zero (K := K) (f := X ^ 3 - 1) (by simp)
      simpa using this
    have hV := group_admissibility (LaurentSeries K) (laurent_curve K 0) p T hΔ hp five_le_prime_1 hT
    have hab : a ^ 2 - a * b + b ^ 2 = (p : ℤ) := by
      rcases h_exists_154.1 with ⟨h, _⟩ | ⟨_, _, h, _⟩
      · norm_num at h
      · exact h
    refine ⟨a, b, θ', Or.inr ⟨rfl, h_loc_10794, hab, ?_⟩⟩
    exact quotient_j_at_elliptic_cube p a b θ' T φ C A h_loc_21698 (point_value_of_quotient_discriminant _ p T hΔ hp.one_lt.le hV)
      (quotient_discriminant_ne_zero _ p T hΔ hV) hC hA (by exact_mod_cast hab) h_loc_10794 analytic_geometry h_ne_zero_861 hrel hφ

end Corollaries_1
