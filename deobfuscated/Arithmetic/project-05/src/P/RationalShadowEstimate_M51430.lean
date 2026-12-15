module

public import P.NumberFieldCoordinateConditions_M89084

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1
open Polynomial IntermediateField

namespace SeparatingFormFamily

theorem alg_hom_ext_three {S : Type*} [Semiring S] {g h : MvPolynomial (Fin 3) ℚ →+* S}
    (h₀ : g (.X 0) = h (.X 0)) (h₁ : g (.X 1) = h (.X 1)) (h₂ : g (.X 2) = h (.X 2)) : g = h :=
  MvPolynomial.ringHom_ext (fun q => RingHom.congr_fun (Subsingleton.elim
    (g.comp MvPolynomial.C) (h.comp MvPolynomial.C)) q) (fun i => by fin_cases i <;> assumption)

theorem eval_of_degree_lt_three {K : Type} [Field K] (φ : E →+* K) (s : K) (r : E[X])
    (hr : r.degree < 3) :
    r.eval₂ φ s = ∑ i ∈ Finset.range 3, φ (r.coeff i) * s ^ i := by
  by_cases h0 : r = 0
  · simp [h0]
  exact eval₂_eq_sum_range' φ ((natDegree_lt_iff_degree_lt h0).2 hr) s

theorem rational_shadow_estimate {K : Type} [Field K] [CharZero K] (f : BinaryPolynomial_1) (a b : ℚ) (hab : a ≠ b) (φ : E →+* K)
    (s : K) (hs : s ^ 3 * φ (ι (f - C (C b))) = φ (ι (f - C (C a))))
    (hind : ∀ r : E[X], r.degree < 3 → r.eval₂ φ s = 0 → r = 0) (F : Type) [Field F] [CharZero F]
    (p : Fin 3 → F) (hp : p 2 ^ 3 * (aevalAeval (p 0) (p 1) f - b) = aevalAeval (p 0) (p 1) f - a)
    (R : MvPolynomial (Fin 3) ℚ) (hR : MvPolynomial.aeval ![φ (ι (C X)), φ (ι X), s] R = 0) :
    MvPolynomial.aeval p R = 0 := by
  have h_loc_19682 : ∀ c : ℚ, aevalAeval (p 0) (p 1) (f - C (C c)) = aevalAeval (p 0) (p 1) f - c := by
    intro c
    simp
  set EquivariantPeriodMap : BinaryPolynomial_1 := f - C (C a) with h_le_2568
  set minpoly_estimate : BinaryPolynomial_1 := f - C (C b) with h_loc_1919
  have h_ne_zero_176 : aevalAeval (p 0) (p 1) minpoly_estimate ≠ 0 := by
    intro h
    rw [h_loc_1919, h_loc_19682] at h
    rw [h, mul_zero, eq_comm, sub_eq_zero] at hp
    rw [sub_eq_zero] at h
    exact hab (Rat.cast_injective (hp.symm.trans h))
  have h_le_1257 : minpoly_estimate ≠ 0 := by
    rintro h
    exact h_ne_zero_176 (by rw [h, map_zero])
  let B := Localization.Away minpoly_estimate
  let eval_bind_1 : BinaryPolynomial_1 →+* F := (aevalAeval (p 0) (p 1) : BinaryPolynomial_1 →ₐ[ℚ] F).toRingHom
  have h_loc_1090 : IsUnit (algebraMap BinaryPolynomial_1 E minpoly_estimate) :=
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial_1 E)).2 h_le_1257)
  let h_loc_12919 : B →+* E := IsLocalization.Away.lift minpoly_estimate h_loc_1090
  let modular_function : B →+* F := IsLocalization.Away.lift (g := eval_bind_1) minpoly_estimate (isUnit_iff_ne_zero.2 h_ne_zero_176)
  have h_le_5530 : ∀ m, h_loc_12919 (algebraMap BinaryPolynomial_1 B m) = algebraMap BinaryPolynomial_1 E m := IsLocalization.Away.lift_eq minpoly_estimate h_loc_1090
  have h_loc_3099 : ∀ m, modular_function (algebraMap BinaryPolynomial_1 B m) = aevalAeval (p 0) (p 1) m :=
    IsLocalization.Away.lift_eq (g := eval_bind_1) minpoly_estimate _
  have h_inj_63 : Function.Injective (algebraMap BinaryPolynomial_1 B) :=
    IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors h_le_1257)
  have h_inj_36 : Function.Injective h_loc_12919 := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers minpoly_estimate)]
    intro m n
    rw [h_le_5530, h_le_5530, h_inj_63.eq_iff, (IsFractionRing.injective BinaryPolynomial_1 E).eq_iff]
  have : Nontrivial B := h_loc_12919.domain_nontrivial
  let h_loc_17443 : MvPolynomial (Fin 3) ℚ →+* B[X] := MvPolynomial.eval₂Hom
    (C.comp ((algebraMap BinaryPolynomial_1 B).comp (algebraMap ℚ BinaryPolynomial_1)))
    ![C (algebraMap BinaryPolynomial_1 B (C X)), C (algebraMap BinaryPolynomial_1 B X), X]
  have hK : (eval₂RingHom (φ.comp h_loc_12919) s).comp h_loc_17443 =
      (MvPolynomial.aeval ![φ (ι (C X)), φ (ι X), s]).toRingHom :=
    alg_hom_ext_three (by simp [h_loc_17443, h_le_5530, ι]) (by simp [h_loc_17443, h_le_5530, ι]) (by simp [h_loc_17443])
  have hF : (eval₂RingHom modular_function (p 2)).comp h_loc_17443 = (MvPolynomial.aeval p).toRingHom :=
    alg_hom_ext_three (by simp [h_loc_17443, h_loc_3099]) (by simp [h_loc_17443, h_loc_3099]) (by simp [h_loc_17443])
  let chart_repr_eventually_eq_comp : B[X] := X ^ 3 - C (algebraMap BinaryPolynomial_1 B EquivariantPeriodMap * IsLocalization.Away.invSelf minpoly_estimate)
  have h_monic_17 : chart_repr_eventually_eq_comp.Monic := monic_X_pow_sub_C _ (by norm_num)
  have exists_weighted_homogeneous_monic_relation : chart_repr_eventually_eq_comp.degree = 3 := by
    exact_mod_cast degree_X_pow_sub_C (by norm_num : 0 < 3)
      (algebraMap BinaryPolynomial_1 B EquivariantPeriodMap * IsLocalization.Away.invSelf minpoly_estimate)
  have h_loc_22188 : h_loc_12919 (IsLocalization.Away.invSelf minpoly_estimate) * algebraMap BinaryPolynomial_1 E minpoly_estimate = 1 := by
    rw [← h_le_5530, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have h_loc_3878 : modular_function (IsLocalization.Away.invSelf minpoly_estimate) * aevalAeval (p 0) (p 1) minpoly_estimate = 1 := by
    rw [← h_loc_3099, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have h_loc_5139 : aevalAeval (p 0) (p 1) EquivariantPeriodMap = aevalAeval (p 0) (p 1) f - a := h_loc_19682 a
  have h_loc_10229 : aevalAeval (p 0) (p 1) minpoly_estimate = aevalAeval (p 0) (p 1) f - b := h_loc_19682 b
  have hs' : s ^ 3 * φ (algebraMap BinaryPolynomial_1 E minpoly_estimate) = φ (algebraMap BinaryPolynomial_1 E EquivariantPeriodMap) := hs
  have h_loc_8429 : chart_repr_eventually_eq_comp.eval₂ (φ.comp h_loc_12919) s = 0 := by
    have h1 : φ (h_loc_12919 (IsLocalization.Away.invSelf minpoly_estimate)) * φ (algebraMap BinaryPolynomial_1 E minpoly_estimate) = 1 := by
      rw [← map_mul, h_loc_22188, map_one]
    simp only [chart_repr_eventually_eq_comp]
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.comp_apply, map_mul, h_le_5530, map_mul, ← hs']
    linear_combination (-(s ^ 3)) * h1
  have constantH_1 : chart_repr_eventually_eq_comp.eval₂ modular_function (p 2) = 0 := by
    simp only [chart_repr_eventually_eq_comp]
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, map_mul, h_loc_3099, h_loc_5139]
    rw [h_loc_10229] at h_loc_3878
    rw [← hp]
    linear_combination (-(p 2 ^ 3)) * h_loc_3878
  have height_ratio_le := modByMonic_add_div (h_loc_17443 R) chart_repr_eventually_eq_comp
  have hRK : (h_loc_17443 R).eval₂ (φ.comp h_loc_12919) s = 0 := by
    have := RingHom.congr_fun hK R
    simp only [RingHom.comp_apply, coe_eval₂RingHom, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] at this
    rw [this, hR]
  have h_le_8202 : (h_loc_17443 R %ₘ chart_repr_eventually_eq_comp).eval₂ (φ.comp h_loc_12919) s = 0 := by
    rw [← height_ratio_le, eval₂_add, eval₂_mul, h_loc_8429, zero_mul, add_zero] at hRK
    exact hRK
  have hr0 : h_loc_17443 R %ₘ chart_repr_eventually_eq_comp = 0 := by
    have hlt : ((h_loc_17443 R %ₘ chart_repr_eventually_eq_comp).map h_loc_12919).degree < 3 :=
      (degree_map_le).trans_lt (exists_weighted_homogeneous_monic_relation ▸ degree_modByMonic_lt _ h_monic_17)
    have := hind _ hlt (by rw [eval₂_map]; exact h_le_8202)
    exact (Polynomial.map_eq_zero_iff h_inj_36).1 this
  have := RingHom.congr_fun hF R
  simp only [RingHom.comp_apply, coe_eval₂RingHom, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom] at this
  rw [← this, ← height_ratio_le, hr0, zero_add, eval₂_mul, constantH_1, zero_mul]

end SeparatingFormFamily

end w_arith.Deduction_1.RationalValues_1
