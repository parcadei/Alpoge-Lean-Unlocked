import P.ConstantCoeffMul_M95089

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.MvPolynomialToPolynomial_1
open PowerSeriesSubalgebra

variable {R : Type} [CommRing R]

private lemma aeval_mem_of_integral_coeffs {A σ : Type} [CommRing A] [Algebra R A] (B : Subalgebra R A) (P : MvPolynomial σ R)
    (v : σ → A) (wed_100 : ∀ i, v i ∈ B) : aeval v P ∈ B := by
  have h : aeval v P = B.val (aeval (fun i => (⟨v i, wed_100 i⟩ : B)) P) := by
    rw [MvPolynomial.comp_aeval_apply]; rfl
  rw [h]; exact (aeval (fun i => (⟨v i, wed_100 i⟩ : B)) P).2

theorem exists_aeval_update_remainder {A σ : Type} [CommRing A] [Algebra R A] [DecidableEq σ]
    (B : Subalgebra R A) (P : MvPolynomial σ R) (v : σ → A) (k : σ) (d : A) (wed_100 : ∀ i, v i ∈ B)
    (hd : d ∈ B) : ∃ r ∈ B, aeval (Function.update v k (v k + d)) P =
      aeval v P + d * aeval v (pderiv k P) + d ^ 2 * r := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, B.zero_mem, by simp⟩
  | add p q hp hq =>
    obtain ⟨r, hr, h⟩ := hp
    obtain ⟨r', hr', h'⟩ := hq
    exact ⟨r + r', B.add_mem hr hr', by rw [map_add, map_add, map_add, map_add, h, h']; ring⟩
  | mul_X p j hp =>
    obtain ⟨r, hr, h⟩ := hp
    by_cases hj : j = k
    · subst hj
      refine ⟨r * (v j + d) + aeval v (pderiv j p),
        B.add_mem (B.mul_mem hr (B.add_mem (wed_100 j) hd)) (aeval_mem_of_integral_coeffs B _ v wed_100), ?_⟩
      simp only [map_mul, aeval_X, Function.update_self, Derivation.leibniz, pderiv_X_self,
        smul_eq_mul, map_add, mul_one, h]
      ring
    · refine ⟨r * v j, B.mul_mem hr (wed_100 j), ?_⟩
      simp only [map_mul, aeval_X, Function.update_of_ne hj, Derivation.leibniz,
        pderiv_X_of_ne hj, smul_eq_mul, mul_zero, zero_add, h]
      ring

private lemma constant_coeff_aeval_rat_mv_polynomial {σ : Type} (P : MvPolynomial σ R) (p : σ → PowerSeries R) :
    PowerSeries.constantCoeff (aeval p P) = eval (fun i => PowerSeries.constantCoeff (p i)) P := by
  rw [MvPolynomial.map_aeval]
  have h : (PowerSeries.constantCoeff (R := R)).comp (algebraMap R (PowerSeries R)) = RingHom.id R := by
    ext r; simp
  rw [h]; rfl

private lemma of_power_series_aeval {σ : Type} (P : MvPolynomial σ R) (p : σ → PowerSeries R) :
    HahnSeries.ofPowerSeries ℤ R (aeval p P) = aeval (fun i => HahnSeries.ofPowerSeries ℤ R (p i)) P := by
  rw [MvPolynomial.map_aeval, aeval_def]
  congr 1

private lemma hahn_coeff_zero_of_power_series (q : PowerSeries R) :
    (HahnSeries.ofPowerSeries ℤ R q).coeff 0 = PowerSeries.constantCoeff q := by
  simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) q 0

private lemma exists_power_series_root_of_simple_root {σ : Type} [DecidableEq σ] (P : MvPolynomial σ R)
    (p : σ → PowerSeries R) (k : σ) (h0 : PowerSeries.constantCoeff (aeval p P) = 0)
    (hu : IsUnit (PowerSeries.constantCoeff (aeval p (pderiv k P)))) :
    ∃ e : PowerSeries R, PowerSeries.constantCoeff e = 0 ∧
      aeval (Function.update p k (p k + e)) P = 0 := by
  obtain ⟨u, hu⟩ := hu
  let F : PowerSeries R → PowerSeries R := fun e => aeval (Function.update p k (p k + e)) P
  let D : PowerSeries R → PowerSeries R := fun e => aeval (Function.update p k (p k + e)) (pderiv k P)
  have taylor : ∀ e t, ∃ r, F (e + t) = F e + t * D e + t ^ 2 * r := by
    intro e t
    obtain ⟨r, -, h⟩ := exists_aeval_update_remainder ⊤ P (Function.update p k (p k + e)) k t
      (fun _ => Algebra.mem_top) Algebra.mem_top
    refine ⟨r, ?_⟩
    simp only [F, D]
    rw [← h, Function.update_idem, Function.update_self, add_assoc]
  have hD : ∀ e, PowerSeries.constantCoeff e = 0 → PowerSeries.constantCoeff (D e) = u := by
    intro e he
    simp only [D]
    rw [constant_coeff_aeval_rat_mv_polynomial, hu, constant_coeff_aeval_rat_mv_polynomial]
    congr 1
    congr 1
    funext i
    by_cases hi : i = k
    · subst hi; simp [he]
    · simp [Function.update_of_ne hi]
  let e : ℕ → PowerSeries R := fun n => Nat.rec 0 (fun _ a => a - PowerSeries.C (↑u⁻¹ : R) * F a) n
  have e_succ : ∀ n, e (n + 1) = e n + -(PowerSeries.C (↑u⁻¹ : R) * F (e n)) := fun n => by
    simp only [e]; ring
  have key : ∀ n, PowerSeries.constantCoeff (e n) = 0 ∧ PowerSeries.X ^ (n + 1) ∣ F (e n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [e], ?_⟩
      rw [zero_add, pow_one, PowerSeries.X_dvd_iff]
      simpa [F, e] using h0
    | succ n ih =>
      obtain ⟨he, hd⟩ := ih
      have ht : PowerSeries.X ^ (n + 1) ∣ -(PowerSeries.C (↑u⁻¹ : R) * F (e n)) :=
        (dvd_mul_of_dvd_right hd _).neg_right
      refine ⟨?_, ?_⟩
      · rw [e_succ, map_add, he, zero_add, ← PowerSeries.X_dvd_iff]
        exact dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) ht
      · obtain ⟨r, hr⟩ := taylor (e n) (-(PowerSeries.C (↑u⁻¹ : R) * F (e n)))
        rw [e_succ, hr]
        have hc : PowerSeries.X ∣ 1 - PowerSeries.C (↑u⁻¹ : R) * D (e n) := by
          rw [PowerSeries.X_dvd_iff, map_sub, map_mul, hD _ he, PowerSeries.constantCoeff_C, map_one,
            Units.inv_mul, sub_self]
        have h2 : PowerSeries.X ^ (n + 1 + 1) ∣ (-(PowerSeries.C (↑u⁻¹ : R) * F (e n))) ^ 2 := by
          refine dvd_trans (pow_dvd_pow _ (by omega : n + 1 + 1 ≤ (n + 1) * 2)) ?_
          rw [pow_mul]
          exact pow_dvd_pow_of_dvd ht 2
        have : F (e n) + -(PowerSeries.C (↑u⁻¹ : R) * F (e n)) * D (e n) +
            (-(PowerSeries.C (↑u⁻¹ : R) * F (e n))) ^ 2 * r =
            F (e n) * (1 - PowerSeries.C (↑u⁻¹ : R) * D (e n)) +
            (-(PowerSeries.C (↑u⁻¹ : R) * F (e n))) ^ 2 * r := by ring
        rw [this, pow_succ]
        exact dvd_add (mul_dvd_mul hd hc) (dvd_mul_of_dvd_left (by rw [← pow_succ]; exact h2) r)
  have step : ∀ n, PowerSeries.X ^ (n + 1) ∣ e (n + 1) - e n := fun n => by
    rw [e_succ, add_sub_cancel_left]
    exact (dvd_mul_of_dvd_right (key n).2 _).neg_right
  have der_100 : ∀ m j, PowerSeries.coeff m (e (m + 1 + j)) = PowerSeries.coeff m (e (m + 1)) := by
    intro m j
    induction j with
    | zero => rfl
    | succ j ih =>
      have h := PowerSeries.X_pow_dvd_iff.1 (step (m + 1 + j)) m (by omega)
      rw [map_sub, sub_eq_zero] at h
      rw [← ih, ← h]
      rfl
  let E : PowerSeries R := PowerSeries.mk fun m => PowerSeries.coeff m (e (m + 1))
  have lim : ∀ n, PowerSeries.X ^ n ∣ E - e n := by
    intro n
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    obtain ⟨j, rfl⟩ : ∃ j, n = m + 1 + j := ⟨n - (m + 1), by omega⟩
    rw [map_sub, PowerSeries.coeff_mk, der_100, sub_self]
  refine ⟨E, ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (key 1).1
  · have szp_100 : ∀ n, PowerSeries.X ^ n ∣ F E := by
      intro n
      obtain ⟨r, hr⟩ := taylor (e n) (E - e n)
      rw [add_sub_cancel] at hr
      rw [hr]
      refine dvd_add (dvd_add (dvd_trans (pow_dvd_pow _ (Nat.le_succ n)) (key n).2)
        (dvd_mul_of_dvd_left (lim n) _)) (dvd_mul_of_dvd_left ?_ r)
      exact dvd_trans (lim n) (dvd_pow_self _ two_ne_zero)
    ext m
    have := PowerSeries.X_pow_dvd_iff.1 (szp_100 (m + 1)) m (by omega)
    simpa using this

theorem simple_root_coordinate_unique {σ : Type} [DecidableEq σ] (P : MvPolynomial σ R) (v w : σ → R⸨X⸩) (k : σ)
    (wed_100 : ∀ i, v i ∈ laurent_series_subalgebra R) (hw : ∀ i, w i ∈ laurent_series_subalgebra R) (hvw : ∀ i ≠ k, v i = w i)
    (h0 : (v k).coeff 0 = (w k).coeff 0) (h_mem_1051 : aeval v P = 0) (h_loc_2631 : aeval w P = 0)
    (hu : IsUnit ((aeval v (pderiv k P)).coeff 0)) : v = w := by
  set d := w k - v k with h_arg_11332
  have hd : d ∈ laurent_series_subalgebra R := Subalgebra.sub_mem _ (hw k) (wed_100 k)
  have has_matrix_derivative_at_ratio : d.coeff 0 = 0 := by simp [d, h0]
  have hwv : w = Function.update v k (v k + d) := by
    funext i
    by_cases hi : i = k
    · subst hi; simp [d]
    · simp [Function.update_of_ne hi, hvw i hi]
  obtain ⟨r, hr, h⟩ := exists_aeval_update_remainder (laurent_series_subalgebra R) P v k d wed_100 hd
  rw [← hwv, h_loc_2631, h_mem_1051, zero_add] at h
  have commute_adjoin_of_commute_pow : aeval v (pderiv k P) + d * r ∈ laurent_series_subalgebra R :=
    Subalgebra.add_mem _ (aeval_mem_laurent_subalgebra _ v wed_100) (Subalgebra.mul_mem _ hd hr)
  have hcu : IsUnit ((aeval v (pderiv k P) + d * r).coeff 0) := by
    rw [HahnSeries.coeff_add, constant_coeff_mul hd hr, has_matrix_derivative_at_ratio, zero_mul, add_zero]
    exact hu
  obtain ⟨z, -, hz⟩ := exists_laurent_inverse_of_unit_coeff commute_adjoin_of_commute_pow hcu
  have hd' : d = 0 := by
    calc d = d * ((aeval v (pderiv k P) + d * r) * z) := by rw [hz, mul_one]
      _ = (d * aeval v (pderiv k P) + d ^ 2 * r) * z := by ring
      _ = 0 := by rw [← h, zero_mul]
  rw [hwv, hd', add_zero, Function.update_eq_self]

theorem exists_laurent_correction_of_unit_derivative {σ : Type} [DecidableEq σ] (P : MvPolynomial σ R) (v : σ → R⸨X⸩)
    (k : σ) (wed_100 : ∀ i, v i ∈ laurent_series_subalgebra R) (h0 : (aeval v P).coeff 0 = 0)
    (hu : IsUnit ((aeval v (pderiv k P)).coeff 0)) :
    ∃ d ∈ laurent_series_subalgebra R, d.coeff 0 = 0 ∧ aeval (Function.update v k (v k + d)) P = 0 := by
  choose p hp using wed_100
  obtain rfl : v = fun i => HahnSeries.ofPowerSeries ℤ R (p i) := funext fun i => (hp i).symm
  rw [← of_power_series_aeval, hahn_coeff_zero_of_power_series] at h0 hu
  obtain ⟨e, he0, he⟩ := exists_power_series_root_of_simple_root P p k h0 hu
  refine ⟨HahnSeries.ofPowerSeries ℤ R e, ⟨e, rfl⟩, by rw [hahn_coeff_zero_of_power_series, he0], ?_⟩
  have h_loc_12675 : Function.update (fun i => HahnSeries.ofPowerSeries ℤ R (p i)) k
      (HahnSeries.ofPowerSeries ℤ R (p k) + HahnSeries.ofPowerSeries ℤ R e) =
      fun i => HahnSeries.ofPowerSeries ℤ R (Function.update p k (p k + e) i) := by
    funext i
    by_cases hi : i = k
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  rw [h_loc_12675, ← of_power_series_aeval, he, map_zero]

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.MvPolynomialToPolynomial_1
