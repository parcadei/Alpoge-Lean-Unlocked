module
public import P.SquareCornerBounds_M12944

@[expose] public section

noncomputable section

namespace w_arith.V.number_field_polynomial_2

open Polynomial

namespace small_valuation_derivation_condition

variable {Ω : Type} [Field Ω] [CharZero Ω] (O : ValuationSubring Ω) (D : Derivation ℚ Ω Ω)

private def valuation_domain_closure_subring : Subring Ω where
  carrier := {y | y ∈ O ∧ D y ∈ O}
  mul_mem' := by
    rintro y z ⟨hy, hlo_117⟩ ⟨hz, hDz⟩
    refine ⟨mul_mem hy hz, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hy hDz) (mul_mem hz hlo_117)
  one_mem' := ⟨one_mem O, by rw [Derivation.map_one_eq_zero]; exact zero_mem O⟩
  add_mem' := by
    rintro y z ⟨hy, hlo_117⟩ ⟨hz, hDz⟩
    exact ⟨add_mem hy hz, by rw [map_add]; exact add_mem hlo_117 hDz⟩
  zero_mem' := ⟨zero_mem O, by rw [map_zero]; exact zero_mem O⟩
  neg_mem' := by
    rintro y ⟨hy, hlo_117⟩
    exact ⟨neg_mem hy, by rw [map_neg]; exact neg_mem hlo_117⟩

omit [CharZero Ω] in
private lemma valuation_mul_lt_one_of_le_one_of_lt_one {y z : Ω} (hy : y ∈ O) (hz : O.valuation z < 1) :
    O.valuation (y * z) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff y).mpr hy)) hz

private def valuation_kernel_ideal : Ideal (valuation_domain_closure_subring O D) where
  carrier := {y | O.valuation (y : Ω) < 1 ∧ O.valuation (D y) < 1}
  add_mem' := by
    rintro y z ⟨hy, hlo_117⟩ ⟨hz, hDz⟩
    refine ⟨?_, ?_⟩
    · simpa using O.valuation.map_add_lt hy hz
    · simpa using O.valuation.map_add_lt hlo_117 hDz
  zero_mem' := by simp
  smul_mem' := by
    rintro ⟨c, hc, h_loc_1476⟩ ⟨y, hy, h_loc_16226⟩ ⟨hy', hlo_117⟩
    refine ⟨valuation_mul_lt_one_of_le_one_of_lt_one O hc hy', ?_⟩
    change O.valuation (D (c * y)) < 1
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact O.valuation.map_add_lt (valuation_mul_lt_one_of_le_one_of_lt_one O hc hlo_117)
      (by rw [mul_comm]; exact valuation_mul_lt_one_of_le_one_of_lt_one O h_loc_1476 hy')

private lemma derivation_div_log_formula (y z : Ω) (hz : z ≠ 0) : D (y / z) = y / z * (D y / y - D z / z) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

private lemma div_mem_differential_ideal {ρ d : Ω} (hρ : ρ ≠ 0) (hd : O.valuation d ≤ O.valuation ρ)
    (h_loc_6198 : D ρ / ρ ∈ O) (h_le_2598 : D d / d ∈ O) : d / ρ ∈ valuation_domain_closure_subring O D := by
  have h : d / ρ ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ hd zero_le
  refine ⟨h, ?_⟩
  rw [derivation_div_log_formula D d ρ hρ]
  exact mul_mem h (sub_mem h_le_2598 h_loc_6198)

private lemma valuation_div_deriv_lt_one {ρ d : Ω} (hd : O.valuation ρ < O.valuation d)
    (h_loc_6198 : D ρ / ρ ∈ O) (h_le_2598 : D d / d ∈ O) :
    O.valuation (ρ / d) < 1 ∧ O.valuation (D (ρ / d)) < 1 := by
  have has_matrix_derivative_at_ratio : d ≠ 0 := by
    rintro rfl
    rw [map_zero] at hd
    exact not_lt_of_ge zero_le hd
  have h : O.valuation (ρ / d) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le hd)).mpr hd
  refine ⟨h, ?_⟩
  rw [derivation_div_log_formula D ρ d has_matrix_derivative_at_ratio, mul_comm]
  exact valuation_mul_lt_one_of_le_one_of_lt_one O (sub_mem h_loc_6198 h_le_2598) h

private lemma log_derivative_valuation_bound {n m : ℕ} {a ρ : Ω} {x : Fin n → Ω} {U : Finset (Fin n)} {l : Fin n}
    (ha : a ≠ 0) (hρ : ρ ≠ 0) (hU : ∀ k, k ∈ U ↔ O.valuation (x l - x k) ≤ O.valuation ρ)
    (hcard : U.card = m + 1) (h_loc_6198 : D ρ / ρ ∈ O)
    (hne_103 : ∀ k, D (x l - x k) / (x l - x k) ∈ O) :
    ∃ e ∈ valuation_kernel_ideal O D, (e : Ω) = scaled_coordinate a x m l / (a * ρ * ∏ k ∈ Uᶜ, (x l - x k)) -
      ∑ k ∈ U, (x l - x k) / ρ := by
  have hlt : ∀ k ∈ Uᶜ, O.valuation ρ < O.valuation (x l - x k) := fun k hk =>
    lt_of_not_ge fun h => Finset.mem_compl.mp hk ((hU k).mpr h)
  have eva_108 : ∀ k ∈ Uᶜ, x l - x k ≠ 0 := by
    intro k hk h
    have h' := hlt k hk
    rw [h, map_zero] at h'
    exact not_lt_of_ge zero_le h'
  have hu : ∀ k ∈ U, (x l - x k) / ρ ∈ valuation_domain_closure_subring O D := fun k hk =>
    div_mem_differential_ideal O D hρ ((hU k).mp hk) h_loc_6198 (hne_103 k)
  have hw : ∀ k ∈ Uᶜ, O.valuation (ρ / (x l - x k)) < 1 ∧
      O.valuation (D (ρ / (x l - x k))) < 1 := fun k hk =>
    valuation_div_deriv_lt_one O D (hlt k hk) h_loc_6198 (hne_103 k)
  have h_loc_11357 : ∀ k ∈ Uᶜ, ρ / (x l - x k) ∈ valuation_domain_closure_subring O D := fun k hk =>
    ⟨(O.valuation_le_one_iff _).mp (hw k hk).1.le, (O.valuation_le_one_iff _).mp (hw k hk).2.le⟩
  let A : (valuation_domain_closure_subring O D)[X] := ∏ k ∈ U.attach, (X + C ⟨_, hu k k.2⟩)
  let B : (valuation_domain_closure_subring O D)[X] := ∏ k ∈ Uᶜ.attach, (1 + C ⟨_, h_loc_11357 k k.2⟩ * X)
  have hB : B - 1 ∈ Ideal.map (C : valuation_domain_closure_subring O D →+* (valuation_domain_closure_subring O D)[X])
      (valuation_kernel_ideal O D) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
    simp only [B, map_prod, map_add, map_one]
    refine Finset.prod_eq_one fun k _ => ?_
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ?_, add_zero]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _
      (show (⟨_, h_loc_11357 k k.2⟩ : valuation_domain_closure_subring O D) ∈ valuation_kernel_ideal O D from hw k k.2))
  have hcoeff : (A * (B - 1)).coeff m ∈ valuation_kernel_ideal O D :=
    Ideal.mem_map_C_iff.mp (Ideal.mul_mem_left _ A hB) m
  refine ⟨_, hcoeff, ?_⟩
  set modular_divisibility : Polynomial Ω := ∏ k ∈ U, (X + C ((x l - x k) / ρ)) with h_loc_6093
  set PB : Polynomial Ω := ∏ k ∈ Uᶜ, (1 + C (ρ / (x l - x k)) * X) with h_loc_24806
  have h_loc_11406 : A.map (valuation_domain_closure_subring O D).subtype = modular_divisibility := by
    simp only [A, Polynomial.map_prod, Polynomial.map_add, map_X, map_C]
    exact Finset.prod_attach U (fun k => X + C ((x l - x k) / ρ))
  have h_loc_24374 : B.map (valuation_domain_closure_subring O D).subtype = PB := by
    simp only [B, Polynomial.map_prod, Polynomial.map_add, Polynomial.map_mul, map_X, map_C,
      Polynomial.map_one]
    exact Finset.prod_attach Uᶜ (fun k => 1 + C (ρ / (x l - x k)) * X)
  have is_unit_of_matrix_base_change : ((A * (B - 1)).coeff m : Ω) = (modular_divisibility * PB).coeff m - modular_divisibility.coeff m := by
    have h := Polynomial.coeff_map (valuation_domain_closure_subring O D).subtype (p := A * (B - 1)) m
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, h_loc_11406, h_loc_24374, mul_sub,
      mul_one, coeff_sub] at h
    exact h.symm
  have hA : modular_divisibility.coeff m = ∑ k ∈ U, (x l - x k) / ρ := by
    rw [h_loc_6093, Finset.prod_X_add_C_coeff _ _ (by rw [hcard]; omega), hcard,
      Nat.add_sub_cancel_left, Finset.powersetCard_one, Finset.sum_map]
    simp
  have height_bound_prod : ∏ k ∈ Uᶜ, (x l - x k) ≠ 0 := Finset.prod_ne_zero_iff.mpr eva_108
  have hQ : ((root_polynomial a x).comp (X + C (x l))).comp (C ρ * X) =
      C (a * ρ ^ (m + 1) * ∏ k ∈ Uᶜ, (x l - x k)) * (modular_divisibility * PB) := by
    have h1 : ((root_polynomial a x).comp (X + C (x l))).comp (C ρ * X) =
        C a * ∏ k, (C ρ * X + C (x l - x k)) := by
      simp only [root_polynomial, mul_comp, prod_comp, sub_comp, add_comp, X_comp, C_comp]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [C_sub]
      ring
    have h2 : ∏ k ∈ U, (C ρ * X + C (x l - x k)) = C (ρ ^ (m + 1)) * modular_divisibility := by
      rw [h_loc_6093, C_pow, ← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [mul_add, ← C_mul, mul_div_cancel₀ _ hρ]
    have h3 : ∏ k ∈ Uᶜ, (C ρ * X + C (x l - x k)) = C (∏ k ∈ Uᶜ, (x l - x k)) * PB := by
      rw [h_loc_24806, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [mul_add, mul_one, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ (eva_108 k hk)]
      ring
    rw [h1, ← Finset.prod_mul_prod_compl U, h2, h3, C_mul, C_mul]
    ring
  have hP : (modular_divisibility * PB).coeff m = scaled_coordinate a x m l / (a * ρ * ∏ k ∈ Uᶜ, (x l - x k)) := by
    have h := congrArg (fun p => p.coeff m) hQ
    simp only [comp_C_mul_X_coeff, coeff_C_mul] at h
    rw [← taylor_apply, taylor_coeff] at h
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero ha hρ) height_bound_prod)]
    apply mul_right_cancel₀ (pow_ne_zero m hρ)
    rw [scaled_coordinate, h]
    ring
  rw [is_unit_of_matrix_base_change, hP, hA]

end small_valuation_derivation_condition

open small_valuation_derivation_condition in
theorem exists_small_valuation_derivative : small_valuation_derivation_condition := by
  intro Ω _ _ O n m a ρ x U l ha hρ hU hcard η
  refine ⟨?_, fun D h_loc_6198 hne_103 => ?_⟩
  · obtain ⟨e, he, hη⟩ := log_derivative_valuation_bound O 0 ha hρ hU hcard (by simp) (by simp)
    have h : η = (e : Ω) := hη.symm
    rw [h]
    exact he.1
  · obtain ⟨e, he, hη⟩ := log_derivative_valuation_bound O D ha hρ hU hcard h_loc_6198 hne_103
    have h : η = (e : Ω) := hη.symm
    rw [h]
    exact he.2

end w_arith.V.number_field_polynomial_2
