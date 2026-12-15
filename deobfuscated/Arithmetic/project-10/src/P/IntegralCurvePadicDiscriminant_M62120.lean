module

public import P.SomeMemNonsingularPointsIff_M46548

@[expose] public section

namespace Corollaries_1

open Corollaries_1.ConductorCount_1 WeierstrassCurve

private abbrev integral_weierstrass_curve : WeierstrassCurve ℤ := ⟨0, -1, 1, -10, -20⟩

private theorem integral_curve_padic_discriminant (p : ℕ) [Fact p.Prime] :
    (integral_weierstrass_curve.baseChange ℤ_[p]).Δ = ((-11 ^ 5 : ℤ) : ℤ_[p]) := by
  simp [baseChange, Δ, b₂, b₄, b₆, b₈]
  norm_num

private theorem c_four_base_change (p : ℕ) [Fact p.Prime] :
    (integral_weierstrass_curve.baseChange ℤ_[p]).c₄ = ((496 : ℤ) : ℤ_[p]) := by
  simp [baseChange, c₄, b₂, b₄]
  norm_num

private theorem good_reduction_away_from_eleven (p : ℕ) [hp : Fact p.Prime] (h : p ≠ 11) :
    has_reduction_type (integral_weierstrass_curve.baseChange ℤ_[p]) (.h_arg_4673 0) := by
  refine ⟨by simp, ?_, Or.inl rfl⟩
  rw [integral_curve_padic_discriminant, zero_add, pow_one, ← PadicInt.norm_lt_one_iff_dvd,
    PadicInt.norm_int_lt_one_iff_dvd, dvd_neg]
  intro hd
  exact h ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).1
    (hp.out.dvd_of_dvd_pow (n := 5) (by exact_mod_cast hd)))

private theorem multiplicative_reduction_at_eleven [Fact (Nat.Prime 11)] :
    has_reduction_type (integral_weierstrass_curve.baseChange ℤ_[11]) (.h_arg_4673 5) := by
  refine ⟨?_, ?_, Or.inr ?_⟩
  · rw [integral_curve_padic_discriminant, PadicInt.pow_p_dvd_int_iff]
    exact ⟨-1, by norm_num⟩
  · rw [integral_curve_padic_discriminant, PadicInt.pow_p_dvd_int_iff]
    norm_num
  · rw [c_four_base_change, ← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_int_lt_one_iff_dvd]
    norm_num

private theorem base_change_eleven [Fact (Nat.Prime 11)] :
    (integral_weierstrass_curve.baseChange ℤ_[11]).baseChange ℚ_[11] = ⟨0, -1, 1, -10, -20⟩ := by
  ext <;> simp [baseChange] <;> rfl

section Points

variable {F : Type*} [Field F] [CharZero F] {W : WeierstrassCurve F}

private theorem five_pair_nonsingular (hW : W = ⟨0, -1, 1, -10, -20⟩) :
    W.toAffine.Nonsingular 5 5 := by
  subst hW
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  norm_num

variable [DecidableEq F]

private theorem five_smul_explicit_point_eq_zero (hW : W = ⟨0, -1, 1, -10, -20⟩) :
    5 • Affine.Point.some 5 5 (five_pair_nonsingular hW) = 0 := by
  subst hW
  have hQ : (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve F).toAffine.Nonsingular 16 (-61) := by
    rw [Affine.nonsingular_iff, Affine.equation_iff]
    norm_num
  have hy₁ : (5 : F) ≠ (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve F).toAffine.negY 5 5 := by
    simp [Affine.negY]
    norm_num
  have hy₂ : (-61 : F) ≠ (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve F).toAffine.negY 16 (-61) := by
    simp [Affine.negY]
    norm_num
  have h₂ : Affine.Point.some 5 5 (five_pair_nonsingular rfl) +
      Affine.Point.some 5 5 (five_pair_nonsingular rfl) = Affine.Point.some 16 (-61) hQ := by
    rw [Affine.Point.add_self_of_Y_ne hy₁, Affine.Point.some.injEq,
      Affine.slope_of_Y_ne rfl hy₁]
    simp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY]
    norm_num
  have h₄ : Affine.Point.some 16 (-61) hQ + .some 16 (-61) hQ =
      -Affine.Point.some 5 5 (five_pair_nonsingular rfl) := by
    rw [Affine.Point.add_self_of_Y_ne hy₂, Affine.Point.neg_some, Affine.Point.some.injEq,
      Affine.slope_of_Y_ne rfl hy₂]
    simp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY]
    norm_num
  set P := Affine.Point.some 5 5 (five_pair_nonsingular (F := F) rfl)
  have h₅ : 5 • P = (P + P) + (P + P) + P := by abel
  rw [h₅, h₂, h₄, neg_add_cancel]

end Points

private theorem explicit_point_condition_at_eleven [Fact (Nat.Prime 11)] :
    padic_point_condition_1 (integral_weierstrass_curve.baseChange ℤ_[11]) 5 5 := by
  have hdvd (n : ℕ) (h : 11 ∣ n) : ‖(n : ℚ_[11])‖ < 1 := Padic.norm_natCast_lt_one_iff.2 h
  have hlo_156 : ((10 : ℤ_[11]) : ℚ_[11]) = 10 := PadicInt.coe_natCast 10
  refine ⟨by simpa using Padic.norm_int_le_one (p := 11) 5, ?_, ?_⟩
  · convert hdvd 11 dvd_rfl using 2
    simp [baseChange]
    norm_num
  · rw [← norm_neg]
    convert hdvd 55 (by norm_num) using 2
    simp [baseChange, hlo_156]
    norm_num

private theorem local_index_at_eleven_eq_five [Fact (Nat.Prime 11)] (hclosed : sharp_szpiro_auxiliary_condition)
    (ind_103 : sharp_szpiro_uniform_bound) : localIndex_1 (integral_weierstrass_curve.baseChange ℤ_[11]) = 5 := by
  classical
  obtain ⟨h₁, h₅⟩ := ind_103 11 _ 5 multiplicative_reduction_at_eleven
  set W := integral_weierstrass_curve.baseChange ℤ_[11]
  set H := AddSubgroup.closure (nonsingularPoints_1 W)
  have hΔ : W.Δ ≠ 0 := by simp [W, integral_curve_padic_discriminant]
  set P := Affine.Point.some 5 5 (five_pair_nonsingular base_change_eleven)
  have hP : P ∉ H := by
    rw [← SetLike.mem_coe, hclosed 11 W hΔ,
      some_mem_nonsingular_points_iff W (five_pair_nonsingular base_change_eleven)]
    exact not_not.2 explicit_point_condition_at_eleven
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h_loc_11950 : addOrderOf (P : _ ⧸ H) = 5 := by
    apply addOrderOf_eq_prime
    · rw [← QuotientAddGroup.mk_nsmul, five_smul_explicit_point_eq_zero base_change_eleven,
        QuotientAddGroup.mk_zero]
    · rwa [Ne, QuotientAddGroup.eq_zero_iff]
  have hdvd : 5 ∣ localIndex_1 W := h_loc_11950 ▸ addOrderOf_dvd_natCard _
  have := Nat.le_of_dvd h₁ hdvd
  simp only [le_max_iff] at h₅
  omega

theorem integral_curve_reduction_criterion : weierstrass_reduction_hypothesis_4 := by
  intro hclosed ind_103
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have eva_108 (p : ℕ) [Fact p.Prime] (h : p ≠ 11) :
      localIndex_1 (integral_weierstrass_curve.baseChange ℤ_[p]) = 1 := by
    have := ind_103 p _ 0 (good_reduction_away_from_eleven p h)
    simp only [le_max_iff] at this
    omega
  unfold prime_curve_bound tamagawaProduct_1
  rw [finprod_eq_single _ ⟨11, by norm_num⟩]
  · exact local_index_at_eleven_eq_five hclosed ind_103
  · rintro ⟨q, hq⟩ h_arg_3108
    have : Fact q.Prime := ⟨hq⟩
    exact eva_108 q fun h => h_arg_3108 (Subtype.ext h)

end Corollaries_1
