module
public import P.CurveLocalCondition_M47329
public import P.ConstantCoeffMap_M64465
public import P.PowDvdEvalSubTruncEval_M83008

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

private theorem map_weierstrass_curve_of_j_parameter {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (t : R) : (weierstrass_curve_of_j_parameter j₀ t).map f = weierstrass_curve_of_j_parameter j₀ (f t) := by
  unfold weierstrass_curve_of_j_parameter
  split_ifs <;> ext <;> simp [WeierstrassCurve.map, map_ofNat]

private theorem map_parameter_pre_psi {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (j₀ : ℤ) (t : R) (n : ℤ) :
    ((weierstrass_curve_of_j_parameter j₀ t).preΨ n).map f = (weierstrass_curve_of_j_parameter j₀ (f t)).preΨ n := by
  rw [← WeierstrassCurve.map_preΨ, map_weierstrass_curve_of_j_parameter]

private def j_parameter_expression {R : Type} [CommRing R] (j₀ : ℤ) (t : R) : R :=
  if j₀ = 1728 then 1 - t ^ 2 else t ^ 3 - 1

private def j_invariant_bound (j₀ : ℤ) : ℕ := if j₀ = 1728 then 2 else 3

private theorem map_j_parameter {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (j₀ : ℤ) (t : R) : f (j_parameter_expression j₀ t) = j_parameter_expression j₀ (f t) := by
  unfold j_parameter_expression
  split_ifs <;> simp

private theorem parameter_discriminant_formula {R : Type} [CommRing R] (j₀ : ℤ) (t : R) :
    (weierstrass_curve_of_j_parameter j₀ t).Δ = 1259712 * j_parameter_expression j₀ t := by
  unfold weierstrass_curve_of_j_parameter j_parameter_expression
  split_ifs <;> simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring

private theorem parameter_curve_c_four {R : Type} [CommRing R] (j₀ : ℤ) (t : R) :
    (weierstrass_curve_of_j_parameter j₀ t).c₄ = if j₀ = 1728 then 1296 else 1296 * t := by
  unfold weierstrass_curve_of_j_parameter
  split_ifs <;> simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄] <;> ring

private theorem j_sub_factorization {K : Type} [Field K] (j₀ : ℤ) (t : K)
    (hj : j₀ = 0 ∨ j₀ = 1728) (hd : j_parameter_expression j₀ t ≠ 0) (hΔ : (weierstrass_curve_of_j_parameter j₀ t).Δ ≠ 0) :
    jInv_1 (weierstrass_curve_of_j_parameter j₀ t) - j₀ = 1728 * t ^ j_invariant_bound j₀ / j_parameter_expression j₀ t := by
  rw [jInv_1, div_sub' hΔ, div_eq_div_iff hΔ hd, parameter_discriminant_formula, parameter_curve_c_four]
  rcases hj with rfl | rfl <;> simp [j_invariant_bound, j_parameter_expression] <;> ring

private def weierstrass_sequence_coeff {R : Type} [CommRing R] (W : WeierstrassCurve R) (p : ℕ)
    (x : ℕ → R) : R :=
  (W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) ^ 3 *
    (∏ k ∈ Finset.Ico 1 p, twoCubic_1 W (x k)) ^ 2

private theorem map_weierstrass_coordinate_expression {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (W : WeierstrassCurve R) (p : ℕ) (x : ℕ → R) :
    f (weierstrass_sequence_coeff W p x) = weierstrass_sequence_coeff (W.map f) p (fun k => f (x k)) := by
  simp [weierstrass_sequence_coeff, twoCubic_1, map_sum, map_prod, map_ofNat]

private theorem weierstrass_finite_expression_congr {R : Type} [CommRing R] (W : WeierstrassCurve R) (p : ℕ)
    {x y : ℕ → R} (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) :
    weierstrass_sequence_coeff W p x = weierstrass_sequence_coeff W p y := by
  unfold weierstrass_sequence_coeff
  rw [Finset.sum_congr rfl fun k hk => by rw [h k hk],
    Finset.prod_congr rfl fun k hk => by rw [h k hk]]

private theorem point_value_of_quotient_discriminant {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (hp : 1 ≤ p) (T : W.toAffine.Point) :
    weierstrass_point_value W p T = weierstrass_sequence_coeff W p (fun k => (k • T).xRep 0) / W.Δ ^ p := by
  unfold weierstrass_point_value torsion_point_invariant weierstrass_sequence_coeff
  rw [mul_div_assoc', div_div, ← pow_succ, Nat.sub_add_cancel hp]

private theorem j_parameter_and_discriminant_units {R : Type} [CommRing R] (j₀ : ℤ) (abv_100 : IsUnit (6 : R)) :
    IsUnit (j_parameter_expression j₀ (X : R⟦X⟧)) ∧ IsUnit (weierstrass_curve_of_j_parameter j₀ (X : R⟦X⟧)).Δ := by
  have h2 : IsUnit (2 : R) :=
    isUnit_of_mul_isUnit_left (by norm_num; exact abv_100 : IsUnit ((2 : R) * 3))
  have h3 : IsUnit (3 : R) :=
    isUnit_of_mul_isUnit_right (by norm_num; exact abv_100 : IsUnit ((2 : R) * 3))
  have hc : IsUnit (1259712 : R) := by
    rw [show (1259712 : R) = 2 ^ 6 * 3 ^ 9 by norm_num]; exact (h2.pow 6).mul (h3.pow 9)
  have h_le_1245 : IsUnit (j_parameter_expression j₀ (X : R⟦X⟧)) := by
    rw [isUnit_iff_constantCoeff, map_j_parameter, constantCoeff_X]
    unfold j_parameter_expression
    split_ifs <;> simp
  exact ⟨h_le_1245, by rw [parameter_discriminant_formula]; exact (hc.map (PowerSeries.C (R := R))).mul h_le_1245⟩

private theorem mem_maximal_ideal_of_valuation_lt_one {L : Type} [Field L] {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (a : v.valuationSubring) (h : v a < 1) :
    a ∈ IsLocalRing.maximalIdeal v.valuationSubring := by
  rintro ⟨u, rfl⟩
  have h1 : v ((u : v.valuationSubring) : L) *
      v (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) : L) = 1 := by
    have e : ((u : v.valuationSubring) : L) *
        (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) : L) = 1 :=
      congrArg (fun x : v.valuationSubring => (x : L)) u.mul_inv
    rw [← map_mul, e, map_one]
  have h2 : v (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) : L) ≤ 1 :=
    (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring)).2
  exact absurd h1 (lt_of_le_of_lt (mul_le_of_le_one_right' h2) h).ne

private theorem is_unit_of_valuation_eq_one {L : Type} [Field L] {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (a : v.valuationSubring)
    (h : v a = 1) : IsUnit a := by
  have ha : (a : L) ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact zero_ne_one h
  have hinv : (a : L)⁻¹ ∈ v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, h, inv_one]
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
  simp [ha]

private noncomputable def valuation_power_series_to_laurent {L : Type} [Field L] (A : ValuationSubring L) :
    A⟦X⟧ →+* LaurentSeries L :=
  (HahnSeries.ofPowerSeries ℤ L).comp (PowerSeries.map (algebraMap A L))

private theorem valuation_series_map_injective {L : Type} [Field L] (A : ValuationSubring L) :
    Function.Injective (valuation_power_series_to_laurent A) := by
  intro a b h
  unfold valuation_power_series_to_laurent at h
  rw [RingHom.comp_apply, RingHom.comp_apply] at h
  exact PowerSeries.map_injective _ (fun x y hxy => Subtype.ext hxy)
    (HahnSeries.ofPowerSeries_injective h)

private theorem valuation_power_series_to_laurent_var {L : Type} [Field L] (A : ValuationSubring L) :
    valuation_power_series_to_laurent A X = HahnSeries.single 1 1 := by
  simp [valuation_power_series_to_laurent, HahnSeries.ofPowerSeries_X]

private theorem nsmul_ne_zero_and_annihilated {G : Type} [AddCommGroup G] {P : G} {p k : ℕ} (hP : addOrderOf P = p)
    (hk : 0 < k) (hkp : k < p) : k • P ≠ 0 ∧ p • (k • P) = 0 := by
  refine ⟨nsmul_ne_zero_of_lt_addOrderOf hk.ne' (hP ▸ hkp), ?_⟩
  rw [← mul_nsmul, mul_comm, mul_nsmul, ← hP, addOrderOf_nsmul_eq_zero, nsmul_zero]

private theorem local_parameter_discriminant_condition {L : Type} [Field L] [CharZero L]
    (A : ValuationSubring L) (hDiv : odd_torsion_iff_pre_psi_vanishes)
    (j₀ : ℤ) (p : ℕ) (hp : p.Prime) (five_le_prime_1 : 5 ≤ p) (t₀ : A)
    (ht₀ : t₀ ∈ IsLocalRing.maximalIdeal A)
    (h_loc_20836 : (weierstrass_curve_of_j_parameter j₀ (t₀ : L)).Δ ≠ 0)
    (h_ne_zero_1092 : (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ≠ 0)
    (ThetaTransformationLaw : (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries L)).toAffine.Point)
    (h_finite_34 : addOrderOf ThetaTransformationLaw = p) (T : (weierstrass_curve_of_j_parameter j₀ (t₀ : L)).toAffine.Point)
    (hT : addOrderOf T = p) (k : ℕ) (hk : 0 < k) (hkp : k < p) (ξ : A⟦X⟧)
    (hξ : (k • ThetaTransformationLaw).xRep 0 = valuation_power_series_to_laurent A ξ) (y : A)
    (hy : (k • T).xRep 0 = y)
    (hya : y - constantCoeff ξ ∈ IsLocalRing.maximalIdeal A)
    (has_deriv_at_radial_eval : IsUnit (((weierstrass_curve_of_j_parameter j₀ (0 : A)).preΨ p).derivative.eval
      (constantCoeff ξ))) (n : ℕ) :
    t₀ ^ n ∣ y - (trunc n ξ).eval t₀ := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨h_arg_14432, h_arg_8586⟩ := nsmul_ne_zero_and_annihilated h_finite_34 hk hkp
  obtain ⟨h_mem_1543, hpT⟩ := nsmul_ne_zero_and_annihilated hT hk hkp
  set f := (weierstrass_curve_of_j_parameter j₀ (Polynomial.X : Polynomial A)).preΨ p with hf
  refine series_root_constant_coeff f (constantCoeff ξ) ?_ rfl ?_ ht₀ hya ?_ n
  · rw [hf, map_parameter_pre_psi, Polynomial.coe_evalRingHom, Polynomial.eval_X]
    exact has_deriv_at_radial_eval
  · apply valuation_series_map_injective
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, hf, map_parameter_pre_psi]
    have hX : ((valuation_power_series_to_laurent A).comp Polynomial.coeToPowerSeries.ringHom)
        Polynomial.X = HahnSeries.single 1 1 := by
      rw [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
        valuation_power_series_to_laurent_var]
    rw [hX, ← hξ]
    have hpf : ((p : ℕ) : LaurentSeries L) ≠ 0 := by
      rw [← map_natCast (HahnSeries.C : L →+* LaurentSeries L)]
      exact (map_ne_zero_iff _ HahnSeries.C_injective).mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
    exact (hDiv _ _ (k • ThetaTransformationLaw) p h_ne_zero_1092 hodd hpf h_arg_14432).mp h_arg_8586
  · apply (fun a b (h : algebraMap A L a = algebraMap A L b) =>
      Subtype.ext h)
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, hf, map_parameter_pre_psi]
    have hX : ((algebraMap A L).comp (Polynomial.evalRingHom t₀))
        Polynomial.X = (t₀ : L) := by simp
    rw [hX, show algebraMap A L y = (k • T).xRep 0 from hy.symm]
    exact (hDiv _ _ (k • T) p h_loc_20836 hodd (Nat.cast_ne_zero.mpr hp.ne_zero) h_mem_1543).mp hpT

private theorem laurent_point_series_condition_1 {L : Type} [Field L] (A : ValuationSubring L)
    (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (p : ℕ) (hp : p.Prime)
    (abv_100 : IsUnit (6 : A))
    (ThetaTransformationLaw : (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries L)).toAffine.Point)
    (ξ : ℕ → A⟦X⟧) (hξ : ∀ k, 0 < k → k < p → (k • ThetaTransformationLaw).xRep 0 = valuation_power_series_to_laurent A (ξ k))
    (ana_102 : A⟦X⟧) (hDA : ana_102 * j_parameter_expression j₀ (X : A⟦X⟧) = 1728 * X ^ j_invariant_bound j₀)
    (ψ : A⟦X⟧) (μ : ℕ) (g : L⟦X⟧)
    (hg : weierstrass_point_value (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries L)) p ThetaTransformationLaw - j₀ -
        Polynomial.aeval (jInv_1 (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀)
          (trunc μ (PowerSeries.map (algebraMap A L) ψ)) =
      (jInv_1 (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀) ^ μ *
        HahnSeries.ofPowerSeries ℤ L g) :
    ∀ i < j_invariant_bound j₀ * μ, coeff i (weierstrass_sequence_coeff (weierstrass_curve_of_j_parameter j₀ (X : A⟦X⟧)) p ξ -
      (weierstrass_curve_of_j_parameter j₀ (X : A⟦X⟧)).Δ ^ p * ((j₀ : A⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C ana_102)) =
        0 := by
  intro i hi
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hinj : Function.Injective (algebraMap A L) := fun a b h => Subtype.ext h
  obtain ⟨h_le_1245, h_le_6715⟩ := j_parameter_and_discriminant_units j₀ abv_100
  obtain ⟨eval_optional_coordinate, h_le_6360⟩ : ∃ W : WeierstrassCurve A⟦X⟧, W = weierstrass_curve_of_j_parameter j₀ (X : A⟦X⟧) := ⟨_, rfl⟩
  rw [← h_le_6360]
  rw [← h_le_6360] at h_le_6715
  have h_loc_15480 : eval_optional_coordinate.map (valuation_power_series_to_laurent A) = weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries L) := by
    rw [h_le_6360, map_weierstrass_curve_of_j_parameter, valuation_power_series_to_laurent_var]
  have h_ne_zero_1092 : (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ = valuation_power_series_to_laurent A eval_optional_coordinate.Δ := by
    rw [← WeierstrassCurve.map_Δ, h_loc_15480]
  have h_loc_18802 : (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ≠ 0 := by
    rw [h_ne_zero_1092]; exact (map_ne_zero_iff _ (valuation_series_map_injective A)).mpr h_le_6715.ne_zero
  have hsF : j_parameter_expression j₀ (HahnSeries.single 1 1 : LaurentSeries L) =
      valuation_power_series_to_laurent A (j_parameter_expression j₀ (X : A⟦X⟧)) := by
    rw [map_j_parameter, valuation_power_series_to_laurent_var]
  have h_ne_zero_619 : j_parameter_expression j₀ (HahnSeries.single 1 1 : LaurentSeries L) ≠ 0 := by
    rw [hsF]; exact (map_ne_zero_iff _ (valuation_series_map_injective A)).mpr h_le_1245.ne_zero
  have h_ne_zero_1153 : jInv_1 (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀ =
      valuation_power_series_to_laurent A ana_102 := by
    rw [j_sub_factorization j₀ _ hj h_ne_zero_619 h_loc_18802, div_eq_iff h_ne_zero_619, hsF, ← map_mul, hDA, map_mul,
      map_pow, valuation_power_series_to_laurent_var, map_ofNat]
  have hQ : weierstrass_point_value (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries L)) p ThetaTransformationLaw *
      (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ^ p =
        valuation_power_series_to_laurent A (weierstrass_sequence_coeff eval_optional_coordinate p ξ) := by
    rw [point_value_of_quotient_discriminant _ p hp1, div_mul_cancel₀ _ (pow_ne_zero _ h_loc_18802), map_weierstrass_coordinate_expression,
      h_loc_15480]
    exact weierstrass_finite_expression_congr _ p fun k hk => by
      rw [Finset.mem_Ico] at hk; exact hξ k (by omega) hk.2
  have hE : Polynomial.aeval (valuation_power_series_to_laurent A ana_102) (trunc μ (PowerSeries.map (algebraMap A L) ψ)) =
      valuation_power_series_to_laurent A ((trunc μ ψ).eval₂ PowerSeries.C ana_102) := by
    rw [trunc_map, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
    congr 1
    refine RingHom.ext fun a => ?_
    simp only [valuation_power_series_to_laurent, RingHom.comp_apply, PowerSeries.map_C, HahnSeries.ofPowerSeries_C]
    simp [HahnSeries.algebraMap_apply', HahnSeries.ofPowerSeries_C]
  rw [h_ne_zero_1153, hE] at hg
  obtain ⟨matrix_relation_complexity_bound, hdU⟩ := h_le_1245
  have h_loc_21218 : ana_102 = 1728 * X ^ j_invariant_bound j₀ * ((matrix_relation_complexity_bound⁻¹ : (A⟦X⟧)ˣ) : A⟦X⟧) := by
    rw [← hDA, ← hdU, mul_assoc, Units.mul_inv, mul_one]
  obtain ⟨V, hV⟩ : ∃ V : A⟦X⟧, V = (1728 * ((matrix_relation_complexity_bound⁻¹ : (A⟦X⟧)ˣ) : A⟦X⟧)) ^ μ * eval_optional_coordinate.Δ ^ p :=
    ⟨_, rfl⟩
  have h_loc_11574 : ana_102 ^ μ * eval_optional_coordinate.Δ ^ p = X ^ (j_invariant_bound j₀ * μ) * V := by
    rw [hV, h_loc_21218, pow_mul]; ring
  obtain ⟨B, h_arg_4920⟩ : ∃ B : A⟦X⟧, B = weierstrass_sequence_coeff eval_optional_coordinate p ξ -
      eval_optional_coordinate.Δ ^ p * ((j₀ : A⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C ana_102) := ⟨_, rfl⟩
  rw [← h_arg_4920]
  have hB : valuation_power_series_to_laurent A B = valuation_power_series_to_laurent A (ana_102 ^ μ * eval_optional_coordinate.Δ ^ p) * HahnSeries.ofPowerSeries ℤ L g := by
    rw [h_arg_4920, map_sub, map_mul, map_pow, map_add, map_intCast, ← hQ, ← h_ne_zero_1092, map_mul, map_pow,
      map_pow, ← h_ne_zero_1092]
    linear_combination ((weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ^ p) * hg
  have is_unit_of_matrix_base_change : PowerSeries.map (algebraMap A L) B =
      X ^ (j_invariant_bound j₀ * μ) * (PowerSeries.map (algebraMap A L) V * g) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [h_loc_11574] at hB
    change HahnSeries.ofPowerSeries ℤ L (PowerSeries.map (algebraMap A L) B) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.map (algebraMap A L) (X ^ (j_invariant_bound j₀ * μ) * V)) *
        HahnSeries.ofPowerSeries ℤ L g at hB
    rw [hB, ← map_mul]
    congr 1
    rw [map_mul, map_pow, PowerSeries.map_X, mul_assoc]
  have hdvd : (X : L⟦X⟧) ^ (j_invariant_bound j₀ * μ) ∣ PowerSeries.map (algebraMap A L) B := ⟨_, is_unit_of_matrix_base_change⟩
  have h0 := PowerSeries.X_pow_dvd_iff.mp hdvd i hi
  rw [coeff_map] at h0
  exact hinj (by rw [h0, map_zero])

private theorem j_parameter_series_identity {R : Type} [CommRing R] (j₀ : ℤ) (p : ℕ) (t₀ : R)
    (ξ : ℕ → R⟦X⟧) (y : ℕ → R)
    (hy : ∀ k, 0 < k → k < p → ∀ n, t₀ ^ n ∣ y k - (trunc n (ξ k)).eval t₀)
    (ana_102 : R⟦X⟧) (hDA : ana_102 * j_parameter_expression j₀ (X : R⟦X⟧) = 1728 * X ^ j_invariant_bound j₀)
    (D₀ : R) (h_loc_8654 : D₀ * j_parameter_expression j₀ t₀ = 1728 * t₀ ^ j_invariant_bound j₀)
    (hd₀ : IsUnit (j_parameter_expression j₀ t₀)) (ψ : R⟦X⟧) (μ : ℕ)
    (hB : ∀ i < j_invariant_bound j₀ * μ, coeff i (weierstrass_sequence_coeff (weierstrass_curve_of_j_parameter j₀ (X : R⟦X⟧)) p ξ -
      (weierstrass_curve_of_j_parameter j₀ (X : R⟦X⟧)).Δ ^ p * ((j₀ : R⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C ana_102)) = 0) :
    t₀ ^ (j_invariant_bound j₀ * μ) ∣ weierstrass_sequence_coeff (weierstrass_curve_of_j_parameter j₀ t₀) p y -
      (weierstrass_curve_of_j_parameter j₀ t₀).Δ ^ p * ((j₀ : R) + (trunc μ ψ).eval D₀) := by
  obtain ⟨n, hn⟩ : ∃ n, n = j_invariant_bound j₀ * μ := ⟨_, rfl⟩
  rw [← hn] at hB ⊢
  obtain ⟨B, h_arg_4920⟩ : ∃ B, B = weierstrass_sequence_coeff (weierstrass_curve_of_j_parameter j₀ (X : R⟦X⟧)) p ξ -
      (weierstrass_curve_of_j_parameter j₀ (X : R⟦X⟧)).Δ ^ p * ((j₀ : R⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C ana_102) :=
    ⟨_, rfl⟩
  rw [← h_arg_4920] at hB
  have hB0 : witt_unit_substitution t₀ n B = 0 := by
    have trace_bound_of_entry_bounds : trunc n B = 0 := by
      ext i
      rw [coeff_trunc, Polynomial.coeff_zero]
      split_ifs with hi
      · exact hB i hi
      · rfl
    rw [witt_substitution_eq_trunc_eval, trace_bound_of_entry_bounds, Polynomial.eval_zero, map_zero]
  have h_loc_11649 : (weierstrass_curve_of_j_parameter j₀ (X : R⟦X⟧)).map (witt_unit_substitution t₀ n) =
      (weierstrass_curve_of_j_parameter j₀ t₀).map (Ideal.Quotient.mk (Ideal.span {t₀ ^ n})) := by
    rw [map_weierstrass_curve_of_j_parameter, map_weierstrass_curve_of_j_parameter, witt_substitution_x]
  have h_loc_10363 : witt_unit_substitution t₀ n (weierstrass_sequence_coeff (weierstrass_curve_of_j_parameter j₀ (X : R⟦X⟧)) p ξ) =
      Ideal.Quotient.mk _ (weierstrass_sequence_coeff (weierstrass_curve_of_j_parameter j₀ t₀) p y) := by
    rw [map_weierstrass_coordinate_expression, h_loc_11649, map_weierstrass_coordinate_expression]
    refine weierstrass_finite_expression_congr _ _ fun k hk => ?_
    obtain ⟨val_151, hkp⟩ := Finset.mem_Ico.mp hk
    rw [witt_substitution_eq_trunc_eval]
    exact quotient_eq_of_pow_dvd_sub (dvd_sub_comm.mp (hy k val_151 hkp n))
  have hΔ : witt_unit_substitution t₀ n (weierstrass_curve_of_j_parameter j₀ (X : R⟦X⟧)).Δ =
      Ideal.Quotient.mk _ (weierstrass_curve_of_j_parameter j₀ t₀).Δ := by
    rw [← WeierstrassCurve.map_Δ, h_loc_11649, WeierstrassCurve.map_Δ]
  have hden : witt_unit_substitution t₀ n (j_parameter_expression j₀ (X : R⟦X⟧)) =
      Ideal.Quotient.mk _ (j_parameter_expression j₀ t₀) := by
    rw [map_j_parameter, map_j_parameter, witt_substitution_x]
  have h_loc_5660 : witt_unit_substitution t₀ n ana_102 = Ideal.Quotient.mk _ D₀ := by
    have h1 : witt_unit_substitution t₀ n ana_102 * witt_unit_substitution t₀ n (j_parameter_expression j₀ (X : R⟦X⟧)) =
        Ideal.Quotient.mk (Ideal.span {t₀ ^ n}) D₀ *
          Ideal.Quotient.mk _ (j_parameter_expression j₀ t₀) := by
      rw [← map_mul, hDA, ← map_mul, h_loc_8654, map_mul, map_mul, map_pow, map_pow,
        witt_substitution_x, map_ofNat, map_ofNat]
    rw [hden] at h1
    exact (hd₀.map _).mul_left_inj.mp h1
  have hC : (witt_unit_substitution t₀ n).comp (PowerSeries.C (R := R)) =
      Ideal.Quotient.mk (Ideal.span {t₀ ^ n}) := RingHom.ext (witt_substitution_constant t₀ n)
  have exi_115 : witt_unit_substitution t₀ n ((trunc μ ψ).eval₂ PowerSeries.C ana_102) =
      Ideal.Quotient.mk _ ((trunc μ ψ).eval D₀) := by
    rw [Polynomial.hom_eval₂, h_loc_5660, hC, Polynomial.eval₂_at_apply]
  rw [h_arg_4920, map_sub, map_mul, map_pow, map_add, map_intCast, h_loc_10363, hΔ, exi_115] at hB0
  apply pow_dvd_sub_of_quotient_eq
  rw [map_mul, map_pow, map_add, map_intCast]
  exact sub_eq_zero.mp hB0

private theorem local_parameter_unit_condition {L : Type} [Field L] [CharZero L] (A : ValuationSubring L)
    (hDiv : odd_torsion_iff_pre_psi_vanishes) (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (p : ℕ) (hp : p.Prime)
    (five_le_prime_1 : 5 ≤ p) (abv_100 : IsUnit (6 : A)) (t₀ : A) (ht₀ : t₀ ∈ IsLocalRing.maximalIdeal A)
    (ThetaTransformationLaw : (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries L)).toAffine.Point)
    (h_finite_34 : addOrderOf ThetaTransformationLaw = p) (T : (weierstrass_curve_of_j_parameter j₀ (t₀ : L)).toAffine.Point)
    (hT : addOrderOf T = p) (ξ : ℕ → A⟦X⟧) (y : ℕ → A)
    (hξ : ∀ k, 0 < k → k < p → (k • ThetaTransformationLaw).xRep 0 = valuation_power_series_to_laurent A (ξ k))
    (hy : ∀ k, 0 < k → k < p → (k • T).xRep 0 = y k)
    (hya : ∀ k, 0 < k → k < p → y k - constantCoeff (ξ k) ∈ IsLocalRing.maximalIdeal A)
    (has_deriv_at_radial_eval : ∀ k, 0 < k → k < p → IsUnit (((weierstrass_curve_of_j_parameter j₀ (0 : A)).preΨ p).derivative.eval
      (constantCoeff (ξ k))))
    (ψ : A⟦X⟧) (μ : ℕ) (g : L⟦X⟧)
    (hg : weierstrass_point_value (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries L)) p ThetaTransformationLaw - j₀ -
        Polynomial.aeval (jInv_1 (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀)
          (trunc μ (PowerSeries.map (algebraMap A L) ψ)) =
      (jInv_1 (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀) ^ μ *
        HahnSeries.ofPowerSeries ℤ L g) :
    ∃ c : A, (weierstrass_curve_of_j_parameter j₀ (t₀ : L)).Δ ^ p * (weierstrass_point_value (weierstrass_curve_of_j_parameter j₀ (t₀ : L)) p T - j₀ -
      (trunc μ (PowerSeries.map (algebraMap A L) ψ)).eval (jInv_1 (weierstrass_curve_of_j_parameter j₀ (t₀ : L)) - j₀)) =
      (t₀ : L) ^ (j_invariant_bound j₀ * μ) * c := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hinj : Function.Injective (algebraMap A L) := fun a b h => Subtype.ext h
  obtain ⟨h_le_1245, h_le_6715⟩ := j_parameter_and_discriminant_units j₀ abv_100
  obtain ⟨matrix_relation_complexity_bound, hdU⟩ := h_le_1245
  have hd₀ : IsUnit (j_parameter_expression j₀ t₀) := by
    have hm : ∀ n : ℕ, 0 < n → t₀ ^ n ∈ nonunits A := fun n hn =>
      (IsLocalRing.mem_maximalIdeal _).mp (Ideal.pow_mem_of_mem _ ht₀ n hn)
    unfold j_parameter_expression
    split_ifs
    · exact IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (hm 2 two_pos)
    · rw [← neg_sub]
      exact (IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (hm 3 three_pos)).neg
  obtain ⟨h_arg_511, h_arg_7731⟩ := id hd₀
  obtain ⟨ana_102, hDA⟩ : ∃ D : A⟦X⟧,
      D = (1728 : A⟦X⟧) * X ^ j_invariant_bound j₀ * ((matrix_relation_complexity_bound⁻¹ : (A⟦X⟧)ˣ) : A⟦X⟧) := ⟨_, rfl⟩
  have h_loc_17396 : ana_102 * j_parameter_expression j₀ (X : A⟦X⟧) = 1728 * X ^ j_invariant_bound j₀ := by
    rw [hDA, ← hdU, mul_assoc, Units.inv_mul, mul_one]
  obtain ⟨D₀, h_loc_8654⟩ : ∃ D : A, D = (1728 : A) * t₀ ^ j_invariant_bound j₀ * ((h_arg_511⁻¹ : Aˣ) : A) :=
    ⟨_, rfl⟩
  have h_loc_16707 : D₀ * j_parameter_expression j₀ t₀ = 1728 * t₀ ^ j_invariant_bound j₀ := by
    rw [h_loc_8654, ← h_arg_7731, mul_assoc, Units.inv_mul, mul_one]
  have hB := laurent_point_series_condition_1 A j₀ hj p hp abv_100 ThetaTransformationLaw ξ hξ ana_102 h_loc_17396 ψ μ g hg
  have h_le_6417 : j_parameter_expression j₀ (t₀ : L) = algebraMap A L (j_parameter_expression j₀ t₀) :=
    (map_j_parameter (algebraMap A L) j₀ t₀).symm
  have h_loc_985 : j_parameter_expression j₀ (t₀ : L) ≠ 0 := by
    rw [h_le_6417]; exact (map_ne_zero_iff _ hinj).mpr hd₀.ne_zero
  have h_loc_20836 : (weierstrass_curve_of_j_parameter j₀ (t₀ : L)).Δ ≠ 0 := by
    rw [parameter_discriminant_formula]; exact mul_ne_zero (by norm_num) h_loc_985
  have h_loc_18802 : (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ≠ 0 := by
    rw [← valuation_power_series_to_laurent_var, ← map_weierstrass_curve_of_j_parameter, WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ (valuation_series_map_injective A)).mpr h_le_6715.ne_zero
  have hy' : ∀ k, 0 < k → k < p → ∀ n, t₀ ^ n ∣ y k - (trunc n (ξ k)).eval t₀ :=
    fun k hk hkp n => local_parameter_discriminant_condition A hDiv j₀ p hp five_le_prime_1 t₀ ht₀ h_loc_20836 h_loc_18802 ThetaTransformationLaw h_finite_34 T hT k hk
      hkp (ξ k) (hξ k hk hkp) (y k) (hy k hk hkp) (hya k hk hkp) (has_deriv_at_radial_eval k hk hkp) n
  obtain ⟨c, hc'⟩ := j_parameter_series_identity j₀ p t₀ ξ y hy' ana_102 h_loc_17396 D₀ h_loc_16707 hd₀ ψ μ hB
  refine ⟨c, ?_⟩
  have h_loc_23034 := congrArg (algebraMap A L) hc'
  rw [map_sub, map_mul, map_pow, map_add, map_intCast, map_weierstrass_coordinate_expression, map_weierstrass_curve_of_j_parameter,
    ← WeierstrassCurve.map_Δ, map_weierstrass_curve_of_j_parameter, ← Polynomial.eval_map_apply, map_mul, map_pow]
    at h_loc_23034
  have h_loc_21805 : weierstrass_sequence_coeff (weierstrass_curve_of_j_parameter j₀ (algebraMap A L t₀)) p (fun k => algebraMap A L (y k)) =
      weierstrass_point_value (weierstrass_curve_of_j_parameter j₀ (t₀ : L)) p T * (weierstrass_curve_of_j_parameter j₀ (t₀ : L)).Δ ^ p := by
    rw [point_value_of_quotient_discriminant _ p hp1, div_mul_cancel₀ _ (pow_ne_zero _ h_loc_20836)]
    exact weierstrass_finite_expression_congr _ p fun k hk => by
      rw [Finset.mem_Ico] at hk; exact (hy k (by omega) hk.2).symm
  have h_loc_18506 : algebraMap A L D₀ = jInv_1 (weierstrass_curve_of_j_parameter j₀ (t₀ : L)) - j₀ := by
    rw [j_sub_factorization j₀ _ hj h_loc_985 h_loc_20836, eq_div_iff h_loc_985, h_le_6417, ← map_mul, h_loc_16707, map_mul,
      map_pow, map_ofNat]
    rfl
  rw [trunc_map, ← h_loc_18506]
  simp only [ValuationSubring.algebraMap_apply] at h_loc_23034 h_loc_21805 ⊢
  linear_combination h_loc_23034 - h_loc_21805

private theorem right_eq_one_of_mul_eq_one {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : a = 1 ∧ b = 1 := by
  refine ⟨le_antisymm ha ?_, le_antisymm hb ?_⟩
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ a * 1 := by gcongr
      _ = a := mul_one a
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ 1 * b := by gcongr
      _ = b := one_mul b

private theorem finite_place_valuation_nat_cast_le_one {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n]
  exact w.valuation_le_one _

private theorem valuation_modular_constants {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L 6 = 1 ∧ w.valuation L 1728 = 1 ∧ w.valuation L 1259712 = 1 := by
  have abv_100 := finite_place_valuation_nat_cast_le_one w 6
  push_cast at abv_100
  have eval_zero_combination_eq_sq := (right_eq_one_of_mul_eq_one abv_100 (finite_place_valuation_nat_cast_le_one w p) (by rw [← map_mul, h])).1
  have h2 := finite_place_valuation_nat_cast_le_one w 2
  have h3 := finite_place_valuation_nat_cast_le_one w 3
  push_cast at h2 h3
  obtain ⟨e2, spe_100⟩ := right_eq_one_of_mul_eq_one h2 h3 (by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, eval_zero_combination_eq_sq])
  refine ⟨eval_zero_combination_eq_sq, ?_, ?_⟩
  · rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, e2, spe_100]; simp
  · rw [show (1259712 : L) = 2 ^ 6 * 3 ^ 9 by norm_num, map_mul, map_pow, map_pow, e2, spe_100]; simp

private theorem valuation_j_parameter_eq_one {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (j₀ : ℤ) (t₀ : L) (ht : w.valuation L t₀ < 1) :
    w.valuation L (j_parameter_expression j₀ t₀) = 1 := by
  unfold j_parameter_expression
  split_ifs
  · exact Valuation.map_one_sub_of_lt _ (by
      rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num))
  · rw [← neg_sub, Valuation.map_neg]
    exact Valuation.map_one_sub_of_lt _ (by
      rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num))

private theorem exists_series_lift_of_coeff_le_one {L : Type} [Field L] {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (φ : L⟦X⟧)
    (h : ∀ n, v (coeff n φ) ≤ 1) :
    ∃ ψ : v.valuationSubring⟦X⟧, PowerSeries.map (algebraMap v.valuationSubring L) ψ = φ := by
  refine ⟨PowerSeries.mk fun n => ⟨coeff n φ, h n⟩, ?_⟩
  ext n
  simp [coeff_map]

theorem dedekind_weierstrass_relation : curve_global_condition := by
  intro hDiv h_le_5388 h_arg_3148 hInt L _ _ w j₀ a b l θ t₀ p T P₀ hp five_le_prime_1 hprime h_loc_6545 ht₀ hT hP₀ h_loc_21134
    h_loc_8553 has_deriv_at_radial_eval
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    rcases hprime.1 with h | h
    exacts [Or.inr h.1, Or.inl h.1]
  obtain ⟨abv_100, h1728, h_arg_14083⟩ := valuation_modular_constants w p h_loc_6545
  obtain ⟨ThetaTransformationLaw, x, h_finite_34, hx⟩ := h_le_5388 L j₀ p P₀ hj hp five_le_prime_1 hP₀
  have mat_106 : ¬ (p : ℤ) ∣ (l : ℤ) := by
    intro hdvd
    have hp1 : (p : ℤ) ∣ 1 := by
      rcases hprime.1 with h | h
      · have := h.2.2.2
        rwa [(Int.dvd_add_right (dvd_pow hdvd two_ne_zero))] at this
      · have := h.2.2.2
        rwa [(Int.dvd_add_right (dvd_add (dvd_pow hdvd two_ne_zero) hdvd))] at this
    have := Int.eq_one_of_dvd_one (by positivity) hp1
    exact hp.one_lt.ne' (by exact_mod_cast this)
  obtain ⟨m, hm⟩ : ∃ m, m = l % p := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := by
    intro h
    rw [hm] at h
    exact mat_106 (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h))
  have hmp : m < p := hm ▸ Nat.mod_lt _ hp.pos
  have h_loc_12838 : l • ThetaTransformationLaw = m • ThetaTransformationLaw := by rw [hm, ← h_finite_34, mod_addOrderOf_nsmul]
  have h_loc_11775 : l • P₀ = m • P₀ := by rw [hm, ← hP₀, mod_addOrderOf_nsmul]
  obtain ⟨hx1, hc1, -⟩ := hx 1 one_pos hp.one_lt
  obtain ⟨hxm, commute_adjoin_of_commute_pow, -⟩ := hx m (Nat.pos_of_ne_zero hm0) hmp
  obtain ⟨u, φ, hu, hφ, hg⟩ := h_arg_3148 L p j₀ a b l θ ThetaTransformationLaw (x 1) (x m) hp five_le_prime_1 hprime h_finite_34
    (by rw [← hx1, one_nsmul]) (by rw [h_loc_12838, hxm]) (by rw [commute_adjoin_of_commute_pow, hc1, ← h_loc_11775, h_loc_21134, one_nsmul])
  have h_loc_15437 := hInt L w p j₀ u φ hp five_le_prime_1 h_loc_6545 hu hφ
  refine ⟨u, φ, hu, hφ, fun μ => ⟨h_loc_15437 μ, ?_⟩⟩
  obtain ⟨g, hg⟩ := hg μ
  have h_loc_7920 : ∀ k, 0 < k → k < p → ∀ n, w.valuation L (coeff n (x k)) ≤ 1 := fun k hk hkp =>
    (hx k hk hkp).2.2 inferInstance w h_loc_6545 (fun i hi hip => (h_loc_8553 i hi hip).1)
  have hlift : ∀ k, ∃ ξ : (w.valuation L).valuationSubring⟦X⟧, 0 < k → k < p →
      PowerSeries.map (algebraMap (w.valuation L).valuationSubring L) ξ = x k := by
    intro k
    by_cases h : 0 < k ∧ k < p
    · obtain ⟨ξ, hξ⟩ := exists_series_lift_of_coeff_le_one _ (x k) (h_loc_7920 k h.1 h.2)
      exact ⟨ξ, fun _ _ => hξ⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose ξ hξ using hlift
  have h_exists_123 : ∀ k, ∃ y : (w.valuation L).valuationSubring, 0 < k → k < p →
      (y : L) = (k • T).xRep 0 := by
    intro k
    by_cases h : 0 < k ∧ k < p
    · obtain ⟨h1, h2⟩ := h_loc_8553 k h.1 h.2
      have wed_100 : w.valuation L ((k • T).xRep 0) ≤ 1 := by
        rw [show (k • T).xRep 0 = ((k • T).xRep 0 - (k • P₀).xRep 0) + (k • P₀).xRep 0 by ring]
        exact (Valuation.map_add _ _ _).trans (max_le h2.le h1)
      exact ⟨⟨_, wed_100⟩, fun _ _ => rfl⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose y hy using h_exists_123
  obtain ⟨ψ, hψ⟩ := exists_series_lift_of_coeff_le_one _ φ h_loc_15437
  rw [← hψ] at hg
  have hcc : ∀ k, 0 < k → k < p →
      ((constantCoeff (ξ k) : (w.valuation L).valuationSubring) : L) = (k • P₀).xRep 0 := by
    intro k hk hkp
    rw [← (hx k hk hkp).2.1, ← hξ k hk hkp, constant_coeff_map_3]
    rfl
  have h_loc_4459 : IsUnit (6 : (w.valuation L).valuationSubring) := by
    refine is_unit_of_valuation_eq_one _ _ ?_
    rw [← ValuationSubring.algebraMap_apply, map_ofNat, abv_100]
  obtain ⟨c, hc⟩ := local_parameter_unit_condition (w.valuation L).valuationSubring hDiv j₀ hj p hp five_le_prime_1 h_loc_4459
    ⟨t₀, ht₀.le⟩ (mem_maximal_ideal_of_valuation_lt_one _ _ ht₀) ThetaTransformationLaw h_finite_34 T hT ξ y
    (fun k hk hkp => by
      simp only [valuation_power_series_to_laurent, RingHom.comp_apply, hξ k hk hkp]
      exact (hx k hk hkp).1)
    (fun k hk hkp => (hy k hk hkp).symm)
    (fun k hk hkp => by
      refine mem_maximal_ideal_of_valuation_lt_one _ _ ?_
      have e : (((y k - constantCoeff (ξ k) : (w.valuation L).valuationSubring)) : L) =
          (k • T).xRep 0 - (k • P₀).xRep 0 := by
        rw [← hy k hk hkp, ← hcc k hk hkp]
        rfl
      rw [e]
      exact (h_loc_8553 k hk hkp).2)
    (fun k hk hkp => by
      refine is_unit_of_valuation_eq_one _ _ ?_
      rw [← ValuationSubring.algebraMap_apply, ← Polynomial.eval_map_apply,
        ← Polynomial.derivative_map, map_parameter_pre_psi, map_zero,
        ValuationSubring.algebraMap_apply, hcc k hk hkp]
      exact has_deriv_at_radial_eval k hk hkp)
    ψ μ g hg
  have hd := valuation_j_parameter_eq_one w j₀ t₀ ht₀
  have has_matrix_derivative_at_ratio : j_parameter_expression j₀ t₀ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hd; exact zero_ne_one hd
  have h_loc_17584 : w.valuation L (weierstrass_curve_of_j_parameter j₀ t₀).Δ = 1 := by
    rw [parameter_discriminant_formula, map_mul, h_arg_14083, hd, one_mul]
  have h_ne_zero_829 : (weierstrass_curve_of_j_parameter j₀ t₀).Δ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h_loc_17584; exact zero_ne_one h_loc_17584
  have h_lt_451 : w.valuation L (jInv_1 (weierstrass_curve_of_j_parameter j₀ t₀) - j₀) = w.valuation L t₀ ^ j_invariant_bound j₀ := by
    rw [j_sub_factorization j₀ t₀ hj has_matrix_derivative_at_ratio h_ne_zero_829, map_div₀, map_mul, h1728, hd, map_pow]
    simp
  have wed_100 := congrArg (w.valuation L) hc
  rw [map_mul, map_mul, map_pow, map_pow, h_loc_17584, one_pow, one_mul] at wed_100
  rw [← hψ]
  refine (le_of_eq wed_100).trans ?_
  change w.valuation L t₀ ^ (j_invariant_bound j₀ * μ) * w.valuation L (c : L) ≤ _
  rw [h_lt_451, ← pow_mul]
  calc w.valuation L t₀ ^ (j_invariant_bound j₀ * μ) * w.valuation L (c : L)
      ≤ w.valuation L t₀ ^ (j_invariant_bound j₀ * μ) * 1 := by gcongr; exact c.2
    _ = _ := mul_one _

end Corollaries_1
