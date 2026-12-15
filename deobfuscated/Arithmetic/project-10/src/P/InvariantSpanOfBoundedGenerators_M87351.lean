module
public import P.IsEtalePolynomialPresentation_M20256

namespace Corollaries_1

open AbcStatement_1 PowerSeries WeierstrassCurve

private lemma weierstrass_equation_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {W : WeierstrassCurve A} {P : A⟦X⟧ × A⟦X⟧} (hP : satisfies_weierstrass_equation W P) :
    satisfies_weierstrass_equation (W.map f) (P.1.map f, P.2.map f) := by
  obtain ⟨h1, h2, h3⟩ := hP
  refine ⟨?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h1,
      map_zero]
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h2,
      map_zero]
  · have h := congrArg (PowerSeries.map f) h3
    simp only [map_add, map_mul, map_pow, PowerSeries.map_C] at h
    simpa using h

private lemma exists_formal_point (hU : weierstrass_series_unique_solution) (hT : division_polynomial_condition)
    (W : WeierstrassCurve ℤ) {t : ℤ⟦X⟧} (ht : constantCoeff t = 0) :
    ∃ P ψ, P.1 = t ∧ curve_series_relation W P ψ := by
  obtain ⟨w, hw, -⟩ := hU ℤ W t ht
  obtain ⟨ψ, hψ, -⟩ := (hT ℚ (W.map (Int.castRingHom ℚ))).1 _ (weierstrass_equation_map _ hw)
  exact ⟨(t, w), ψ, rfl, hw, hψ⟩

private lemma series_coeff_agreement_of_point_congruence (hT : division_polynomial_condition) {W : WeierstrassCurve ℤ}
    {P Q : ℤ⟦X⟧ × ℤ⟦X⟧} {φ ψ : ℚ⟦X⟧} (hP : curve_series_relation W P φ) (hQ : curve_series_relation W Q ψ)
    {n : ℕ} (h : ∀ j < n, coeff j P.1 = coeff j Q.1) :
    (∀ j < n, coeff j φ = coeff j ψ) ∧
      ((coeff n P.1 - coeff n Q.1 : ℤ) : ℚ) = coeff n φ - coeff n ψ := by
  have h' : ∀ j < n, coeff j (P.1.map (Int.castRingHom ℚ)) =
      coeff j (Q.1.map (Int.castRingHom ℚ)) := by
    intro j hj
    rw [coeff_map, coeff_map, h j hj]
  obtain ⟨h1, h2⟩ := (hT ℚ (W.map (Int.castRingHom ℚ))).2 _ _ φ ψ
    (weierstrass_equation_map _ hP.1) (weierstrass_equation_map _ hQ.1) hP.2 hQ.2 n
  refine ⟨h1.1 h', ?_⟩
  rw [← h2 h', coeff_map, coeff_map]
  push_cast
  rfl

private noncomputable def curve_series_coefficient (W : WeierstrassCurve ℤ) (χ : ℚ⟦X⟧) (p n : ℕ) : ℚ :=
  (p * coeff n χ - (if p ∣ n then frobenius_trace W p * coeff (n / p) χ else 0) +
    (if p ^ 2 ∣ n then frobenius_trace_1 W p * coeff (n / p ^ 2) χ else 0)) / p

private lemma exists_int_coeff_difference {W : WeierstrassCurve ℤ} {φ ψ : ℚ⟦X⟧} (hφ : curve_series_condition_1 W φ)
    (hψ : curve_series_condition_1 W ψ) (h_le_170 : constantCoeff φ = 0) (h_ne_zero_999 : constantCoeff ψ = 0) {n : ℕ}
    (h : ∀ j < n, coeff j φ = coeff j ψ) : ∃ c : ℤ, coeff n φ - coeff n ψ = c := by
  have h_loc_18716 : ∀ k : ℕ, 1 < k → coeff (n / k) φ = coeff (n / k) ψ := by
    intro k hk
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.zero_div, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        h_le_170, h_ne_zero_999]
    · exact h _ (Nat.div_lt_self hn hk)
  have hden : ∀ p : ℕ, p.Prime → ¬ p ∣ (coeff n φ - coeff n ψ).den := by
    intro p hp hpd
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have e : curve_series_coefficient W φ p n - curve_series_coefficient W ψ p n = coeff n φ - coeff n ψ := by
      unfold curve_series_coefficient
      rw [h_loc_18716 p hp.one_lt, h_loc_18716 (p ^ 2) (Nat.one_lt_pow two_ne_zero hp.one_lt)]
      field_simp
      ring
    have hdvd := Rat.sub_den_dvd (curve_series_coefficient W φ p n) (curve_series_coefficient W ψ p n)
    rw [e] at hdvd
    rcases (Nat.Prime.dvd_mul hp).1 (hpd.trans hdvd) with h1 | h1
    · exact hφ p n hp h1
    · exact hψ p n hp h1
  have exists_normalized_moment_derivative : (coeff n φ - coeff n ψ).den = 1 := by
    by_contra eva_108
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd eva_108
    exact hden p hp hpd
  exact ⟨_, (Rat.coe_int_num_of_den_eq_one exists_normalized_moment_derivative).symm⟩

private def weierstrass_series_condition (W : WeierstrassCurve ℤ) (φ : ℚ⟦X⟧) (n : ℕ) (t : ℤ⟦X⟧) : Prop :=
  constantCoeff t = 0 ∧ ∃ P ψ, P.1 = t ∧ curve_series_relation W P ψ ∧ ∀ j < n, coeff j ψ = coeff j φ

private lemma invariant_span_of_bounded_generators (hU : weierstrass_series_unique_solution) (hT : division_polynomial_condition)
    (hL : elliptic_polynomial_growth) {W : WeierstrassCurve ℤ} {φ : ℚ⟦X⟧} (h_le_170 : constantCoeff φ = 0)
    (hφ : curve_series_condition_1 W φ) {n : ℕ} {t : ℤ⟦X⟧} (ht : weierstrass_series_condition W φ n t) :
    ∃ t', weierstrass_series_condition W φ (n + 1) t' ∧ ∀ j < n, coeff j t' = coeff j t := by
  obtain ⟨exc_101, P, ψ, rfl, hP, h_loc_19329⟩ := ht
  obtain ⟨c, hc⟩ :=
    exists_int_coeff_difference hφ (hL W P ψ hP) h_le_170 hP.2.1 (fun j hj => (h_loc_19329 j hj).symm)
  have hcoeff : ∀ j, coeff j (P.1 + C c * X ^ n) = coeff j P.1 + if j = n then c else 0 := by
    intro j
    rw [map_add, coeff_C_mul_X_pow]
  have h_ne_zero_978 : constantCoeff (P.1 + C c * X ^ n) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hcoeff, coeff_zero_eq_constantCoeff_apply, exc_101]
    split_ifs with h0
    · subst h0
      have hc0 : (c : ℚ) = 0 := by
        rw [← hc, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h_le_170,
          hP.2.1, sub_zero]
      rw [zero_add]
      exact_mod_cast hc0
    · rfl
  obtain ⟨Q, χ, h_loc_3705, hQ⟩ := exists_formal_point hU hT W h_ne_zero_978
  have hei_109 : ∀ j < n, coeff j Q.1 = coeff j P.1 := by
    intro j hj
    rw [h_loc_3705, hcoeff, ite_eq_right hj.ne, add_zero]
  obtain ⟨h1, h2⟩ := series_coeff_agreement_of_point_congruence hT hQ hP hei_109
  refine ⟨_, ⟨h_ne_zero_978, Q, χ, h_loc_3705, hQ, ?_⟩, fun j hj => by rw [hcoeff, ite_eq_right hj.ne, add_zero]⟩
  intro j hj
  rcases Nat.lt_add_one_iff_lt_or_eq.1 hj with hj | rfl
  · rw [h1 j hj, h_loc_19329 j hj]
  · rw [h_loc_3705, hcoeff, ite_eq_left rfl] at h2
    push_cast at h2
    linarith

private lemma exists_germ_eval_representation (hU : weierstrass_series_unique_solution) (hT : division_polynomial_condition)
    (hL : elliptic_polynomial_growth) {W : WeierstrassCurve ℤ} {φ : ℚ⟦X⟧} (h_le_170 : constantCoeff φ = 0)
    (hφ : curve_series_condition_1 W φ) : ∃ s : ℕ → ℤ⟦X⟧, (∀ n, weierstrass_series_condition W φ n (s n)) ∧
      ∀ n, ∀ j < n, coeff j (s (n + 1)) = coeff j (s n) := by
  have base : weierstrass_series_condition W φ 0 0 := by
    obtain ⟨P, ψ, hP1, hP⟩ := exists_formal_point hU hT W (t := 0) (map_zero _)
    exact ⟨map_zero _, P, ψ, hP1, hP, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  choose! g hg hg' using fun n (t : ℤ⟦X⟧) (ht : weierstrass_series_condition W φ n t) =>
    invariant_span_of_bounded_generators hU hT hL h_le_170 hφ ht
  have hs : ∀ n, weierstrass_series_condition W φ n (Nat.rec (motive := fun _ => ℤ⟦X⟧) 0 g n) := by
    intro n
    induction n with
    | zero => exact base
    | succ n ih => exact hg n _ ih
  exact ⟨fun n => Nat.rec (motive := fun _ => ℤ⟦X⟧) 0 g n, hs, fun n => hg' n _ (hs n)⟩

public theorem weierstrass_prime_polynomial_relation : weierstrass_polynomial_bound_4 := by
  intro hU hT hL W φ h_le_170 hφ
  obtain ⟨s, hs, hss⟩ := exists_germ_eval_representation hU hT hL h_le_170 hφ
  have hstab : ∀ j m, j < m → coeff j (s m) = coeff j (s (j + 1)) := by
    intro j m hm
    induction m with
    | zero => exact absurd hm (Nat.not_lt_zero j)
    | succ m ih =>
      rcases Nat.lt_add_one_iff_lt_or_eq.1 hm with h | h
      · rw [hss m j h, ih h]
      · rw [h]
  have adj_101 : constantCoeff (PowerSeries.mk fun j => coeff j (s (j + 1))) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, coeff_zero_eq_constantCoeff_apply]
    exact (hs 1).1
  obtain ⟨P, ψ, hP1, hP⟩ := exists_formal_point hU hT W adj_101
  have hψ : ψ = φ := by
    ext n
    obtain ⟨-, Q, χ, h_loc_3705, hQ, h_loc_19329⟩ := hs (n + 1)
    have hei_109 : ∀ j < n + 1, coeff j P.1 = coeff j Q.1 := by
      intro j hj
      rw [hP1, h_loc_3705, coeff_mk, hstab j (n + 1) hj]
    rw [(series_coeff_agreement_of_point_congruence hT hP hQ hei_109).1 n (Nat.lt_add_one n), h_loc_19329 n (Nat.lt_add_one n)]
  exact ⟨P, hψ ▸ hP⟩

end Corollaries_1
