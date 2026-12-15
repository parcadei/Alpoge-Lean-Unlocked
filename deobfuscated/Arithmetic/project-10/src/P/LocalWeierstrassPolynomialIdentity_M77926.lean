module
public import P.IsEtalePolynomialPresentation_M20256

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 PowerSeries WeierstrassCurve

private lemma weierstrass_equation_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {W : WeierstrassCurve A} {P : A⟦X⟧ × A⟦X⟧} (hP : satisfies_weierstrass_equation W P) :
    satisfies_weierstrass_equation (W.map f) (P.1.map f, P.2.map f) := by
  obtain ⟨h1, h2, h3⟩ := hP
  refine ⟨by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
    h1, map_zero], by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, h2, map_zero], ?_⟩
  have := congrArg (PowerSeries.map f) h3
  simpa [map_add, map_mul, map_pow] using this

private lemma weierstrass_series_eval_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) :
    weierstrass_series_eval_1 (W.map f) (P.1.map f, P.2.map f) = (weierstrass_series_eval_1 W P).map f := by
  simp [weierstrass_series_eval_1, map_sub, map_mul, map_pow, map_ofNat]

private lemma power_series_alg_hom_constant {A : Type} [CommRing A] (g : A⟦X⟧ →ₐ[A] A⟦X⟧) (a : A) : g (C a) = C a := by
  have := g.commutes a
  simpa using this

private lemma weierstrass_equation_subst {A : Type} [CommRing A] {W : WeierstrassCurve A}
    {w₀ t : A⟦X⟧} (hw₀ : satisfies_weierstrass_equation W (X, w₀)) (ht : constantCoeff t = 0) :
    satisfies_weierstrass_equation W (t, w₀.subst t) := by
  have hs : HasSubst t := HasSubst.of_constantCoeff_zero' ht
  obtain ⟨-, h2, h3⟩ := hw₀
  refine ⟨ht, ?_, ?_⟩
  · exact constantCoeff_subst_eq_zero ht _ h2
  · have := congrArg (substAlgHom (R := A) hs) h3
    simp only [map_add, map_mul, map_pow, power_series_alg_hom_constant, substAlgHom_X] at this
    rw [coe_substAlgHom] at this
    exact this

private lemma weierstrass_series_eval_subst {A : Type} [CommRing A] (W : WeierstrassCurve A)
    {w₀ t : A⟦X⟧} (ht : constantCoeff t = 0) :
    weierstrass_series_eval_1 W (t, w₀.subst t) = (weierstrass_series_eval_1 W (X, w₀)).subst t := by
  have hs : HasSubst t := HasSubst.of_constantCoeff_zero' ht
  have hg : ∀ f : A⟦X⟧, f.subst t = substAlgHom (R := A) hs f := fun f => by
    rw [coe_substAlgHom]
  rw [hg, hg]
  simp only [weierstrass_series_eval_1, map_sub, map_mul, map_pow, map_one, map_ofNat, power_series_alg_hom_constant, substAlgHom_X]

private lemma not_dvd_den_add_div_prime {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : ¬ p ∣ (x / p).den)
    (hy : ¬ p ∣ (y / p).den) : ¬ p ∣ ((x + y) / p).den := by
  rw [add_div]
  intro h
  rcases hp.dvd_mul.mp (h.trans (Rat.add_den_dvd _ _)) with h | h
  exacts [hx h, hy h]

private lemma not_dvd_den_int_mul_div {p : ℕ} (z : ℤ) {x : ℚ} (hx : ¬ p ∣ (x / p).den) :
    ¬ p ∣ ((z * x) / p).den := by
  rw [mul_div_assoc]
  intro h
  have := h.trans (Rat.mul_den_dvd _ _)
  simp only [Rat.den_intCast, one_mul] at this
  exact hx this

private lemma not_dvd_den_prime_pow_div {p : ℕ} (hp : p.Prime) (d : ℕ) :
    ¬ p ∣ (((p : ℚ) ^ d / d) / p).den := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [hp.one_lt.ne']
  obtain ⟨v, m, hm, hdm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' p hp.one_lt.ne'
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have wed_100 : v < d := by
    calc v < p ^ v := Nat.lt_pow_self hp.one_lt
      _ ≤ d := by rw [hdm]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm0)
  obtain ⟨e, he⟩ : ∃ e, d = e + v + 1 := ⟨d - 1 - v, by omega⟩
  have key : ((p : ℚ) ^ d / d) / p = (((p ^ e : ℕ) : ℤ) : ℚ) / ((m : ℤ) : ℚ) := by
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have h_loc_24250 : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
    have hdi_100 : (d : ℚ) = (p : ℚ) ^ v * m := by exact_mod_cast hdm
    rw [hdi_100]
    conv_lhs => rw [he]
    push_cast
    field_simp
    ring
  rw [key, ← Rat.divInt_eq_div]
  intro h
  have := (Int.natCast_dvd_natCast.mpr h).trans (Rat.den_dvd _ _)
  exact hm (Int.natCast_dvd_natCast.mp this)

private noncomputable def rationalize_power_series (β : ℤ⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => ((coeff (n - 1) β : ℤ) : ℚ) / n

private lemma derivative_integral_series (β : ℤ⟦X⟧) :
    derivative (rationalize_power_series β) = β.map (Int.castRingHom ℚ) := by
  ext n
  rw [coeff_derivative, coeff_map]
  simp only [rationalize_power_series, coeff_mk, Nat.add_sub_cancel, eq_intCast]
  have : (n : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

private lemma constant_coeff_integral_series (β : ℤ⟦X⟧) :
    constantCoeff (rationalize_power_series β) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [rationalize_power_series]

theorem local_weierstrass_polynomial_identity : elliptic_integrality_of_weierstrass_polynomial := by
  intro hU W P φ p hp exh_100 hdvd
  obtain ⟨t, w⟩ := P
  obtain ⟨hP, h_le_170, hφ⟩ := exh_100
  dsimp only at hφ hdvd
  obtain ⟨w₀, hw₀, -⟩ := hU ℤ W X (by simp)
  set f := Int.castRingHom ℚ with hf
  have ht : constantCoeff t = 0 := hP.1
  have even_theta_relations_of_arithmetic_data : constantCoeff (t.map f) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, ht,
      map_zero]
  have hs : HasSubst (t.map f) := HasSubst.of_constantCoeff_zero' even_theta_relations_of_arithmetic_data
  have h_loc_24861 : satisfies_weierstrass_equation (W.map f) (X, w₀.map f) := by
    simpa using weierstrass_equation_map f hw₀
  have hw : w.map f = (w₀.map f).subst (t.map f) :=
    (hU ℚ (W.map f) (t.map f) even_theta_relations_of_arithmetic_data).unique (weierstrass_equation_map f hP) (weierstrass_equation_subst h_loc_24861 even_theta_relations_of_arithmetic_data)
  set u₀ := weierstrass_series_eval_1 W (X, w₀)
  have h_mem_1062 : constantCoeff u₀ = ((1 : ℤˣ) : ℤ) := by
    simp [u₀, weierstrass_series_eval_1, hw₀.2.1]
  set β := invOfUnit u₀ 1
  have h_loc_23175 : u₀ * β = 1 := mul_invOfUnit u₀ 1 h_mem_1062
  have hunit : weierstrass_series_eval_1 (W.map f) (t.map f, w.map f) = (u₀.map f).subst (t.map f) := by
    rw [hw, weierstrass_series_eval_subst _ even_theta_relations_of_arithmetic_data]
    congr 1
    simpa using weierstrass_series_eval_map f W (X, w₀)
  have h_loc_2730 : (u₀.map f).subst (t.map f) * (β.map f).subst (t.map f) = 1 := by
    rw [← subst_mul hs, ← map_mul, h_loc_23175, map_one]
    have := map_one (substAlgHom (R := ℚ) hs)
    rwa [coe_substAlgHom] at this
  have h_loc_8339 : φ = (rationalize_power_series β).subst (t.map f) := by
    apply derivative.ext
    · rw [derivative_subst hs, derivative_integral_series, ← hf]
      rw [hunit] at hφ
      linear_combination (-derivative φ) * h_loc_2730 + (β.map f).subst (t.map f) * hφ
    · rw [h_le_170]
      exact (constantCoeff_subst_eq_zero even_theta_relations_of_arithmetic_data _ (constant_coeff_integral_series β)).symm
  obtain ⟨s, polynomial_criterion_of_level_bounds⟩ : ∃ s : ℤ⟦X⟧, t = C (p : ℤ) * s :=
    ⟨PowerSeries.mk fun n => coeff n t / p, by
      ext n
      rw [coeff_C_mul, coeff_mk, Int.mul_ediv_cancel' (hdvd n)]⟩
  intro n
  rw [h_loc_8339, coeff_subst' hs]
  apply finsum_induction (fun q : ℚ => ¬ p ∣ (q / p).den)
  · simp [hp.one_lt.ne']
  · intro x y hx hy
    exact not_dvd_den_add_div_prime hp hx hy
  · intro d
    have key : coeff d (rationalize_power_series β) • coeff n (t.map f ^ d) =
        ((coeff (d - 1) β * coeff n (s ^ d) : ℤ) : ℚ) * ((p : ℚ) ^ d / d) := by
      rw [← map_pow, coeff_map, polynomial_criterion_of_level_bounds, mul_pow, ← map_pow, coeff_C_mul]
      simp only [rationalize_power_series, coeff_mk, smul_eq_mul, hf, map_mul, map_pow, eq_intCast]
      push_cast
      ring
    rw [key]
    exact not_dvd_den_int_mul_div _ (not_dvd_den_prime_pow_div hp d)

end Corollaries_1
