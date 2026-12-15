module
public import P.IsEtalePolynomialPresentation_M20256

public section

namespace Corollaries_1

open PowerSeries

variable {A : Type} [CommRing A]

private noncomputable def weierstrass_series_eval (W : WeierstrassCurve A) (t w : A⟦X⟧) : A⟦X⟧ :=
  t ^ 3 + C W.a₁ * t * w + C W.a₂ * t ^ 2 * w + C W.a₃ * w ^ 2 + C W.a₄ * t * w ^ 2 +
    C W.a₆ * w ^ 3

private lemma constant_coeff_weierstrass_eval (W : WeierstrassCurve A) {t w : A⟦X⟧}
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0) :
    constantCoeff (weierstrass_series_eval W t w) = 0 := by
  simp [weierstrass_series_eval, ht, hw]

private lemma weierstrass_eval_contracts (W : WeierstrassCurve A) {t w w' : A⟦X⟧} {n : ℕ}
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0) (hw' : constantCoeff w' = 0)
    (h : X ^ n ∣ w - w') : X ^ (n + 1) ∣ weierstrass_series_eval W t w - weierstrass_series_eval W t w' := by
  have hg : X ∣ C W.a₁ * t + C W.a₂ * t ^ 2 + C W.a₃ * (w + w') + C W.a₄ * t * (w + w') +
      C W.a₆ * (w ^ 2 + w * w' + w' ^ 2) := by
    rw [X_dvd_iff]
    simp [ht, hw, hw']
  have he : weierstrass_series_eval W t w - weierstrass_series_eval W t w' = (w - w') * (C W.a₁ * t + C W.a₂ * t ^ 2 +
      C W.a₃ * (w + w') + C W.a₄ * t * (w + w') + C W.a₆ * (w ^ 2 + w * w' + w' ^ 2)) := by
    simp only [weierstrass_series_eval]
    ring
  rw [he, pow_succ]
  exact mul_dvd_mul h hg

private lemma eq_zero_of_all_powers_dvd {φ : A⟦X⟧} (h : ∀ n : ℕ, X ^ n ∣ φ) : φ = 0 := by
  ext m
  rw [map_zero]
  exact (X_pow_dvd_iff.mp (h (m + 1))) m (Nat.lt_succ_self m)

private lemma constant_coeff_iterate_eval_zero (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) (k : ℕ) : constantCoeff ((weierstrass_series_eval W t)^[k] 0) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact constant_coeff_weierstrass_eval W ht ih

private lemma pow_dvd_succ_iterate_sub (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) (k : ℕ) :
    X ^ k ∣ (weierstrass_series_eval W t)^[k + 1] 0 - (weierstrass_series_eval W t)^[k] 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := weierstrass_eval_contracts W ht (constant_coeff_iterate_eval_zero W ht (k + 1))
      (constant_coeff_iterate_eval_zero W ht k) ih
    simpa only [Function.iterate_succ_apply'] using h

private lemma pow_dvd_iterate_sub (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) {k m : ℕ} (global_bound_of_local_estimates_1 : k ≤ m) :
    X ^ k ∣ (weierstrass_series_eval W t)^[m] 0 - (weierstrass_series_eval W t)^[k] 0 := by
  induction m, global_bound_of_local_estimates_1 using Nat.le_induction with
  | base => simp
  | succ m global_bound_of_local_estimates_1 ih =>
    have hs : (weierstrass_series_eval W t)^[m + 1] 0 - (weierstrass_series_eval W t)^[k] 0 =
        ((weierstrass_series_eval W t)^[m + 1] 0 - (weierstrass_series_eval W t)^[m] 0) +
          ((weierstrass_series_eval W t)^[m] 0 - (weierstrass_series_eval W t)^[k] 0) := by ring
    rw [hs]
    exact dvd_add ((pow_dvd_pow X global_bound_of_local_estimates_1).trans (pow_dvd_succ_iterate_sub W ht m)) ih

private noncomputable def weierstrass_series_1 (W : WeierstrassCurve A) (t : A⟦X⟧) : A⟦X⟧ :=
  PowerSeries.mk fun n => coeff n ((weierstrass_series_eval W t)^[n + 1] 0)

private lemma series_sub_iterate_dvd_by_x_pow (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) (k : ℕ) :
    X ^ k ∣ weierstrass_series_1 W t - (weierstrass_series_eval W t)^[k] 0 := by
  rw [X_pow_dvd_iff]
  intro m hm
  have h := X_pow_dvd_iff.mp (pow_dvd_iterate_sub W ht (Nat.succ_le_of_lt hm)) m
    (Nat.lt_succ_self m)
  rw [map_sub, sub_eq_zero] at h
  rw [map_sub, weierstrass_series_1, coeff_mk, ← h, sub_self]

private lemma constant_coeff_formal_solution (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) : constantCoeff (weierstrass_series_1 W t) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, weierstrass_series_1, coeff_mk,
    coeff_zero_eq_constantCoeff_apply]
  exact constant_coeff_iterate_eval_zero W ht 1

private lemma weierstrass_series_fixed_point (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) : weierstrass_series_eval W t (weierstrass_series_1 W t) = weierstrass_series_1 W t := by
  rw [← sub_eq_zero]
  refine eq_zero_of_all_powers_dvd fun n => ?_
  have h₁ := weierstrass_eval_contracts W ht (constant_coeff_formal_solution W ht)
    (constant_coeff_iterate_eval_zero W ht n) (series_sub_iterate_dvd_by_x_pow W ht n)
  have h₂ := series_sub_iterate_dvd_by_x_pow W ht (n + 1)
  rw [Function.iterate_succ_apply'] at h₂
  have hs : weierstrass_series_eval W t (weierstrass_series_1 W t) - weierstrass_series_1 W t =
      (weierstrass_series_eval W t (weierstrass_series_1 W t) - weierstrass_series_eval W t ((weierstrass_series_eval W t)^[n] 0)) -
        (weierstrass_series_1 W t - weierstrass_series_eval W t ((weierstrass_series_eval W t)^[n] 0)) := by ring
  rw [hs]
  exact (pow_dvd_pow X (Nat.le_succ n)).trans (dvd_sub h₁ h₂)

private lemma weierstrass_series_fixed_point_unique (W : WeierstrassCurve A) {t w w' : A⟦X⟧}
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0) (hw' : constantCoeff w' = 0)
    (hf : w = weierstrass_series_eval W t w) (hf' : w' = weierstrass_series_eval W t w') : w = w' := by
  rw [← sub_eq_zero]
  refine eq_zero_of_all_powers_dvd fun n => ?_
  induction n with
  | zero => simp
  | succ n ih =>
    have h := weierstrass_eval_contracts W ht hw hw' ih
    rwa [← hf, ← hf'] at h

theorem curve_ring_condition_holds : weierstrass_series_unique_solution := by
  intro A _ W t ht
  refine ⟨weierstrass_series_1 W t, ⟨ht, constant_coeff_formal_solution W ht,
    (weierstrass_series_fixed_point W ht).symm⟩, ?_⟩
  rintro w ⟨-, hw, hf⟩
  exact weierstrass_series_fixed_point_unique W ht hw (constant_coeff_formal_solution W ht) hf
    (weierstrass_series_fixed_point W ht).symm

end Corollaries_1
