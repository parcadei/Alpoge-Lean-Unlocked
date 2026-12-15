module
public import P.QuotientCurveInvariantsAtSpecialJ_M37975

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 PowerSeries WeierstrassCurve

open Classical in
private lemma quotient_curve_c_four {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (p : ℕ) (T : W.toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    (quotient_weierstrass_curve W p T).c₄ =
      -48 * W.a₄ + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + 2 * W.a₄) := by
  simp only [quotient_weierstrass_curve, affine_point_value_1, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, h₁, h₂, h₃]
  ring_nf

open Classical in
private lemma quotient_curve_c_six {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (p : ℕ) (T : W.toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    (quotient_weierstrass_curve W p T).c₆ = -864 * W.a₆ + 3024 * ∑ k ∈ Finset.Ico 1 p,
      (10 * (k • T).xRep 0 ^ 3 + 6 * W.a₄ * (k • T).xRep 0 + 4 * W.a₆) := by
  simp only [quotient_weierstrass_curve, torsion_point_parameter, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, h₁, h₂, h₃]
  ring_nf

private noncomputable def weierstrass_series (K : Type) [Field K] (j₀ : ℤ) : K⟦X⟧ :=
  if j₀ = 1728 then -27 else -27 * X

private noncomputable def laurent_curve_series (K : Type) [Field K] (j₀ : ℤ) : K⟦X⟧ :=
  if j₀ = 1728 then -54 * X else -54

private lemma laurent_curve_coefficients (K : Type) [Field K] (j₀ : ℤ) :
    (laurent_curve K j₀).a₁ = 0 ∧ (laurent_curve K j₀).a₂ = 0 ∧
      (laurent_curve K j₀).a₃ = 0 ∧
      (laurent_curve K j₀).a₄ = HahnSeries.ofPowerSeries ℤ K (weierstrass_series K j₀) ∧
      (laurent_curve K j₀).a₆ = HahnSeries.ofPowerSeries ℤ K (laurent_curve_series K j₀) := by
  unfold laurent_curve weierstrass_curve_of_j_parameter weierstrass_series laurent_curve_series
  split_ifs <;> simp [HahnSeries.ofPowerSeries_X, map_ofNat]

private lemma curve_parameter_constant_coeffs (K : Type) [Field K] (j₀ : ℤ) :
    (weierstrass_curve_of_j_parameter j₀ (0 : K)).a₁ = 0 ∧ (weierstrass_curve_of_j_parameter j₀ (0 : K)).a₂ = 0 ∧
      (weierstrass_curve_of_j_parameter j₀ (0 : K)).a₃ = 0 ∧
      (weierstrass_curve_of_j_parameter j₀ (0 : K)).a₄ = constantCoeff (weierstrass_series K j₀) ∧
      (weierstrass_curve_of_j_parameter j₀ (0 : K)).a₆ = constantCoeff (laurent_curve_series K j₀) := by
  unfold weierstrass_curve_of_j_parameter weierstrass_series laurent_curve_series
  split_ifs <;> simp [map_ofNat]

open Classical in
private lemma quotient_curve_of_power_series {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (T : (laurent_curve K j₀).toAffine.Point) (T₀ : (weierstrass_curve_of_j_parameter j₀ (0 : K)).toAffine.Point)
    (xs : ℕ → K⟦X⟧)
    (hxs : ∀ k : ℕ, 0 < k → k < p → (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (xs k))
    (h_arg_2346 : ∀ k : ℕ, 0 < k → k < p → constantCoeff (xs k) = (k • T₀).xRep 0) (C A : K⟦X⟧)
    (hC : (quotient_weierstrass_curve (laurent_curve K j₀) p T).c₄ = HahnSeries.ofPowerSeries ℤ K C)
    (hA : (quotient_weierstrass_curve (laurent_curve K j₀) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A) :
    constantCoeff C = (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter j₀ (0 : K)) p T₀).c₄ ∧
      constantCoeff A = (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter j₀ (0 : K)) p T₀).c₆ := by
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := laurent_curve_coefficients K j₀
  obtain ⟨g₁, g₂, g₃, g₄, h_arg_9140⟩ := curve_parameter_constant_coeffs K j₀
  have hC' : C = -48 * weierstrass_series K j₀ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * xs k ^ 2 + 2 * weierstrass_series K j₀) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    have hsum : ∑ k ∈ Finset.Ico 1 p,
        (6 * (k • T).xRep 0 ^ 2 + 2 * HahnSeries.ofPowerSeries ℤ K (weierstrass_series K j₀)) =
        ∑ k ∈ Finset.Ico 1 p, (6 * HahnSeries.ofPowerSeries ℤ K (xs k) ^ 2 +
          2 * HahnSeries.ofPowerSeries ℤ K (weierstrass_series K j₀)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
      rw [hxs k hk₁ hk₂]
    rw [← hC, quotient_curve_c_four _ p T h₁ h₂ h₃, h₄, hsum]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
  have hA' : A = -864 * laurent_curve_series K j₀ + 3024 * ∑ k ∈ Finset.Ico 1 p,
      (10 * xs k ^ 3 + 6 * weierstrass_series K j₀ * xs k + 4 * laurent_curve_series K j₀) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    have hsum : ∑ k ∈ Finset.Ico 1 p, (10 * (k • T).xRep 0 ^ 3 +
        6 * HahnSeries.ofPowerSeries ℤ K (weierstrass_series K j₀) * (k • T).xRep 0 +
        4 * HahnSeries.ofPowerSeries ℤ K (laurent_curve_series K j₀)) =
        ∑ k ∈ Finset.Ico 1 p, (10 * HahnSeries.ofPowerSeries ℤ K (xs k) ^ 3 +
          6 * HahnSeries.ofPowerSeries ℤ K (weierstrass_series K j₀) * HahnSeries.ofPowerSeries ℤ K (xs k) +
          4 * HahnSeries.ofPowerSeries ℤ K (laurent_curve_series K j₀)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
      rw [hxs k hk₁ hk₂]
    rw [← hA, quotient_curve_c_six _ p T h₁ h₂ h₃, h₄, h₆, hsum]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
  have hs₀ : ∀ f : K → K, ∑ k ∈ Finset.Ico 1 p, f (constantCoeff (xs k)) =
      ∑ k ∈ Finset.Ico 1 p, f ((k • T₀).xRep 0) := fun f =>
    Finset.sum_congr rfl fun k hk => by
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
      rw [h_arg_2346 k hk₁ hk₂]
  refine ⟨?_, ?_⟩
  · rw [hC', quotient_curve_c_four _ p T₀ g₁ g₂ g₃, g₄]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
    rw [hs₀ fun x => 6 * x ^ 2 + 2 * constantCoeff (weierstrass_series K j₀)]
  · rw [hA', quotient_curve_c_six _ p T₀ g₁ g₂ g₃, g₄, h_arg_9140]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
    rw [hs₀ fun x => 10 * x ^ 3 + 6 * constantCoeff (weierstrass_series K j₀) * x +
      4 * constantCoeff (laurent_curve_series K j₀)]

private lemma parameter_mod_prime_ne_zero {K : Type} [Field K] {p : ℕ} {j₀ a b : ℤ} {l : ℕ} {θ : K}
    (hp : p.Prime) (h : weierstrass_parameter_condition p j₀ a b l θ) : l % p ≠ 0 := by
  intro h0
  have hdvd : (p : ℤ) ∣ (l : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h0)
  have hsq : (p : ℤ) ∣ (l : ℤ) ^ 2 := dvd_pow hdvd two_ne_zero
  have bounded_field_representation_one : (p : ℤ) ∣ 1 := by
    rcases h.1 with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
    · exact (dvd_add_right hsq).mp h
    · exact (dvd_add_right (dvd_add hsq hdvd)).mp h
  have : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using bounded_field_representation_one)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

open Classical in
theorem weierstrass_parameter_criterion : prime_curve_parameter_condition := by
  intro h_arg_10954 h_arg_7275 h_arg_5086 K _ _ p j₀ a b l θ T x₁ h_arg_11591 hp five_le_prime_1 h_exists_154 hT hx₁ h_arg_3722 h_loc_21134
  obtain ⟨T₀, hT₀, hmul⟩ := h_arg_10954 K j₀ p T x₁ hp five_le_prime_1 hT hx₁
  choose! xs hxs h_arg_2346 using hmul
  have h1 : xs 1 = x₁ := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    rw [← hxs 1 one_pos hp.one_lt, one_nsmul, hx₁]
  have hk := parameter_mod_prime_ne_zero hp h_exists_154
  have hk₀ : 0 < l % p := Nat.pos_of_ne_zero hk
  have hkp : l % p < p := Nat.mod_lt l hp.pos
  have h_loc_4601 : l • T = (l % p) • T := by
    have := (mod_addOrderOf_nsmul T l).symm
    rwa [hT] at this
  have h_loc_21613 : l • T₀ = (l % p) • T₀ := by
    have := (mod_addOrderOf_nsmul T₀ l).symm
    rwa [hT₀] at this
  have hxl : xs (l % p) = h_arg_11591 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    rw [← hxs _ hk₀ hkp, ← h_loc_4601, h_arg_3722]
  have h_loc_18654 : (l • T₀).xRep 0 = weierstrass_coordinate_1 j₀ θ (T₀.xRep 0) := by
    rw [h_loc_21613, ← h_arg_2346 _ hk₀ hkp, hxl, h_loc_21134, ← h1, h_arg_2346 1 one_pos hp.one_lt, one_nsmul]
  obtain ⟨θ', h_loc_10794⟩ := h_arg_7275 K p j₀ a b l θ T₀ hp five_le_prime_1 h_exists_154 hT₀ h_loc_18654
  obtain ⟨C, A, hC, hA, h1728, h0⟩ := h_arg_5086 K p j₀ a b l θ T x₁ h_arg_11591 hp five_le_prime_1 h_exists_154 hT hx₁ h_arg_3722 h_loc_21134
    fun k hk hkp => ⟨xs k, hxs k hk hkp⟩
  obtain ⟨h_loc_19548, h_loc_24499⟩ := quotient_curve_of_power_series j₀ p T T₀ xs hxs h_arg_2346 C A hC hA
  refine ⟨C, A, θ', hC, hA, ?_⟩
  rcases h_loc_10794 with ⟨hj, h_arg_4560, hc₄, h_loc_21644⟩ | ⟨hj, h_arg_4560, hc₄, h_loc_21644⟩
  · exact Or.inl ⟨hj, h_arg_4560, h_loc_19548.trans hc₄, h_loc_24499.trans h_loc_21644, h1728 hj⟩
  · exact Or.inr ⟨hj, h_arg_4560, h_loc_19548.trans hc₄, h_loc_24499.trans h_loc_21644, h0 hj⟩

end Corollaries_1
