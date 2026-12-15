import P.PairedIntegralsEqDiagonal_M73269

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

namespace number_field_valuation_holds_1

def o153732 (t : ℤ) : ℤ := 6 * t * (t + 1) * (3 * t - 1) * (t - 3)

theorem map_101 {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') (t : Λ) :
    (theta_coordinate_products t).map f = theta_coordinate_products (f t) := by
  simp [theta_coordinate_products, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow]

theorem theta_products_nat_degree_le {Λ : Type} [CommRing Λ] (t : Λ) : (theta_coordinate_products t).natDegree ≤ 6 := by
  unfold theta_coordinate_products
  compute_degree

theorem smooth_presentation_embedding {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') {R : Λ} {G : Λ[X]}
    (h : indexed_coordinate_family_condition R G) : indexed_coordinate_family_condition (f R) (G.map f) := by
  unfold indexed_coordinate_family_condition at *
  have := Ideal.mem_map_of_mem (Polynomial.mapRingHom f) h
  rw [Ideal.map_span, Set.image_pair] at this
  simpa [Polynomial.derivative_map] using this

theorem projective_condition_pow_add {Λ : Type} [CommRing Λ] {N : Λ} {G : Λ[X]} {a : ℕ} (h : indexed_coordinate_family_condition (N ^ a) G)
    (b : ℕ) : indexed_coordinate_family_condition (N ^ (a + b)) G := by
  unfold indexed_coordinate_family_condition at *
  rw [pow_add, C_mul]
  exact Ideal.mul_mem_right _ _ h

theorem reflected_theta_coordinate_condition (rev : number_field_valuation_condition) (inv_product_pos_and_le_inv_mul_pow : analytic_polynomial_condition) (h_arg_470 : theta_product_derivative_nonvanishing) :
    ∃ e : ℕ, ∀ t : ℤ, indexed_coordinate_family_condition (o153732 t ^ e) (theta_coordinate_products t) ∧ indexed_coordinate_family_condition (o153732 t ^ e) (reflect 6 (theta_coordinate_products t)) := by
  set N : ℤ[X] := 6 * X * (X + 1) * (3 * X - 1) * (X - 3) with hN
  have hlo_168 : ∀ (κ : Type) [Field κ] (ρ : ℤ[X] →+* κ), ρ N ≠ 0 →
      PointTransferHypotheses 2 ((theta_coordinate_products (X : ℤ[X])).map ρ) := by
    intro κ _ ρ hρ
    rw [map_101]
    have h_le_7320 : ρ N = 6 * (ρ X * (ρ X + 1) * (3 * ρ X - 1) * (ρ X - 3)) := by
      simp only [hN, map_mul, map_add, map_sub, map_ofNat, map_one]
      ring
    rw [h_le_7320] at hρ
    exact (h_arg_470 κ (ρ X) (left_ne_zero_of_mul hρ)).1 (right_ne_zero_of_mul hρ)
  obtain ⟨e₁, h₁⟩ := inv_product_pos_and_le_inv_mul_pow ℤ[X] (theta_coordinate_products X) N fun κ _ ρ h => (hlo_168 κ ρ h).2.1
  obtain ⟨e₂, h₂⟩ := inv_product_pos_and_le_inv_mul_pow ℤ[X] (reflect 6 (theta_coordinate_products X)) N fun κ _ ρ h => by
    rw [← reflect_map]
    exact (rev κ κ 2 _ (hlo_168 κ ρ h)).1
  refine ⟨e₁ + e₂, fun t => ?_⟩
  have hφ : Polynomial.evalRingHom t N = o153732 t := by simp [hN, o153732]
  have hf : (theta_coordinate_products (X : ℤ[X])).map (Polynomial.evalRingHom t) = theta_coordinate_products t := by
    rw [map_101]; simp
  constructor
  · have := smooth_presentation_embedding (Polynomial.evalRingHom t) (projective_condition_pow_add h₁ e₂)
    rwa [map_pow, hφ, hf] at this
  · have := smooth_presentation_embedding (Polynomial.evalRingHom t) (add_comm e₂ e₁ ▸ projective_condition_pow_add h₂ e₁)
    rwa [map_pow, hφ, ← reflect_map, hf] at this

section valuation
variable {L : Type} [Field L] (O : ValuationSubring L)

theorem valuation_int_cast_le_one_1 (m : ℤ) : O.valuation (m : L) ≤ 1 :=
  (O.valuation_le_one_iff _).2 (intCast_mem O m)

theorem valuation_derivation_antitone {D : Derivation ℤ L L} {x y η η' : L} (h : valuation_subring_derivation_condition O D x y η')
    (hle : O.valuation η ≤ O.valuation η') : valuation_subring_derivation_condition O D x y η := by
  obtain ⟨u, hu, h⟩ := h
  exact ⟨u, hu, hle.trans h⟩

theorem valuation_derivation_mul {D : Derivation ℤ L L} {x y η c : L} (hc : c ∈ O) (h : valuation_subring_derivation_condition O D x y η) :
    valuation_subring_derivation_condition O D x y (c * η) := by
  refine valuation_derivation_antitone O h ?_
  rw [map_mul]
  exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hc)

theorem valuation_mul_deriv_le_log_deriv (D : Derivation ℤ L L) {a u : L} (ha : a ∈ O) (hu : u ∈ O) :
    O.valuation (a * D u) ≤ O.valuation (D u / u) := by
  by_cases h0 : u = 0
  · simp [h0]
  · have : a * D u = (a * u) * (D u / u) := by field_simp
    rw [this, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (mul_mem ha hu))

theorem valuation_derivation_of_linear_combination (D : Derivation ℤ L L) {x y η a b u v : L} (ha : a ∈ O) (hb : b ∈ O)
    (hu : u ∈ O) (wed_100 : v ∈ O) (huc : u ∈ Subfield.closure {x, y})
    (hvc : v ∈ Subfield.closure {x, y}) (h : η = a * D u + b * D v) : valuation_subring_derivation_condition O D x y η := by
  rcases le_total (O.valuation (D u / u)) (O.valuation (D v / v)) with h1 | h1
  · refine ⟨v, hvc, ?_⟩
    rw [h]
    exact (Valuation.map_add _ _ _).trans
      (max_le ((valuation_mul_deriv_le_log_deriv O D ha hu).trans h1) (valuation_mul_deriv_le_log_deriv O D hb wed_100))
  · refine ⟨u, huc, ?_⟩
    rw [h]
    exact (Valuation.map_add _ _ _).trans
      (max_le (valuation_mul_deriv_le_log_deriv O D ha hu) ((valuation_mul_deriv_le_log_deriv O D hb wed_100).trans h1))

theorem valuation_six_mul_int_add_unit (abv_100 : O.valuation (6 : L) < 1) (m : ℤ) {s : L} (hs : O.valuation s = 1) :
    O.valuation (6 * (m : L) + s) = 1 := by
  rw [Valuation.map_add_eq_of_lt_right _ ?_, hs]
  rw [hs, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuation_int_cast_le_one_1 O m)) abv_100

theorem valuation_nat_pow_eq_int_pow (abv_100 : O.valuation (6 : L) < 1) (t : ℤ) (ht : t % 12 = 1) (e : ℕ) (w : L) :
    O.valuation (((48 ^ e : ℕ) : L) * w) = O.valuation (algebraMap ℤ L (o153732 t ^ e) * w) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = 12 * k + 1 := ⟨t / 12, by omega⟩
  have hfac : o153732 (12 * k + 1) =
      48 * ((6 * (2 * k) + 1) * (6 * k + 1) * (6 * (3 * k) + 1) * (6 * k + -1)) := by
    unfold o153732; ring
  have bounded_field_representation_one : O.valuation (1 : L) = 1 := map_one _
  have h_loc_10371 : O.valuation (-1 : L) = 1 := by rw [Valuation.map_neg, map_one]
  rw [algebraMap_int_eq, eq_intCast, hfac]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
    Nat.cast_pow, Nat.cast_ofNat, map_mul, map_pow]
  rw [show (6 : L) * (2 * (k : L)) = 6 * ((2 * k : ℤ) : L) by push_cast; ring,
    show (6 : L) * (3 * (k : L)) = 6 * ((3 * k : ℤ) : L) by push_cast; ring,
    valuation_six_mul_int_add_unit O abv_100 _ bounded_field_representation_one, valuation_six_mul_int_add_unit O abv_100 _ bounded_field_representation_one, valuation_six_mul_int_add_unit O abv_100 _ bounded_field_representation_one,
    valuation_six_mul_int_add_unit O abv_100 _ h_loc_10371]
  simp

end valuation

section residue
variable {L : Type} [Field L] (O : ValuationSubring L)

theorem valuation_eq_one_iff_unit (w : O) : O.valuation (w : L) = 1 ↔ IsLocalRing.residue O w ≠ 0 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit, O.valuation_eq_one_iff]

theorem valuation_lt_one_iff_mem_1 (w : O) : O.valuation (w : L) < 1 ↔ IsLocalRing.residue O w = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff]

theorem valuation_int_eq_one_iff_1 (m : ℤ) :
    O.valuation (m : L) = 1 ↔ (m : IsLocalRing.ResidueField O) ≠ 0 := by
  have := valuation_eq_one_iff_unit O (m : O)
  simpa using this

theorem valuation_int_lt_one_iff (m : ℤ) :
    O.valuation (m : L) < 1 ↔ (m : IsLocalRing.ResidueField O) = 0 := by
  have := valuation_lt_one_iff_mem_1 O (m : O)
  simpa using this

theorem residue_eval_ne_zero_1 (P : ℤ[X]) (w : O) :
    O.valuation (aeval (w : L) P) = 1 ↔
      (P.map (Int.castRingHom (IsLocalRing.ResidueField O))).eval
        (IsLocalRing.residue O w) ≠ 0 := by
  have h1 : aeval (w : L) P = ((aeval w P : O) : L) := by
    have := Polynomial.aeval_algebraMap_apply L w P
    exact this
  have h2 : IsLocalRing.residue O (aeval w P) =
      (P.map (Int.castRingHom _)).eval (IsLocalRing.residue O w) := by
    rw [aeval_def, Polynomial.hom_eval₂, eval_map]
    congr 1
  rw [h1, valuation_eq_one_iff_unit, h2]

end residue

theorem theta_valuation_derivation_bound (res : local_two_term_differential_expansion) {L : Type} [Field L] (D : Derivation ℤ L L)
    (O : ValuationSubring L) (e : ℕ) (t : ℤ) (x y : L) (ht : t % 12 = 1) (hy : y ≠ 0)
    (hxy : y ^ 2 = aeval x (theta_coordinate_products t))
    (hk : indexed_coordinate_family_condition (o153732 t ^ e) (theta_coordinate_products t) ∧ indexed_coordinate_family_condition (o153732 t ^ e) (reflect 6 (theta_coordinate_products t)))
    (abv_100 : O.valuation (6 : L) < 1) (p : ℤ[X]) (hp : p.natDegree + 1 ≤ 2) :
    valuation_subring_derivation_condition O D x y (((48 ^ e : ℕ) : L) * (aeval x p / y * D x)) := by
  obtain ⟨a, ha, b, hb, u, hu, v, wed_100, huc, hvc, heq⟩ :=
    res ℤ L L D O 2 (theta_coordinate_products t) p (o153732 t ^ e) x y (fun c => by simp [intCast_mem])
      (theta_products_nat_degree_le t) hp hk.1 hk.2 hy hxy
  have exh_100 : valuation_subring_derivation_condition O D x y (algebraMap ℤ L (o153732 t ^ e) * (aeval x p / y * D x)) := by
    refine valuation_derivation_of_linear_combination O D ha hb hu wed_100 huc hvc ?_
    rw [← smul_eq_mul a, ← smul_eq_mul b, ← heq, smul_eq_mul]
    ring
  exact valuation_derivation_antitone O exh_100 (valuation_nat_pow_eq_int_pow O abv_100 t ht e _).le

theorem theta_relation_valuation (indexed_polynomial_row_prime_matrix_condition : marked_geometric_fiber) (h_arg_470 : theta_product_derivative_nonvanishing) (exists_nilpotent_stabilizer : CompactDomainData) {L : Type} [Field L]
    (D : Derivation ℤ L L) (O : ValuationSubring L) (t : ℤ) (x y : L) (hy : y ≠ 0)
    (hxy : y ^ 2 = aeval x (theta_coordinate_products t)) (abv_100 : O.valuation (6 : L) = 1) {c : L} (hc : c ∈ O) :
    valuation_subring_derivation_condition O D x y (c * x / y * D x) ∧
      (O.valuation (t : L) = 1 → valuation_subring_derivation_condition O D x y (c / y * D x)) := by
  have h2 : O.valuation (2 : L) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)) ?_
    calc (1 : _) = O.valuation (6 : L) := abv_100.symm
      _ = O.valuation (2 : L) * O.valuation (3 : L) := by rw [← map_mul]; norm_num
      _ ≤ O.valuation (2 : L) :=
        mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (ofNat_mem O 3))
  have h_loc_9323 : (6 : IsLocalRing.ResidueField O) ≠ 0 := by
    have := (valuation_int_eq_one_iff_1 O 6).1 (by exact_mod_cast abv_100)
    exact_mod_cast this
  have extended_function_family : theta_coordinate_products (t : IsLocalRing.ResidueField O) =
      (theta_coordinate_products t).map (Int.castRingHom (IsLocalRing.ResidueField O)) := by
    rw [map_101]; simp
  obtain ⟨-, hroots, hinf⟩ := h_arg_470 _ (t : IsLocalRing.ResidueField O) h_loc_9323
  by_cases hx : x ∈ O
  · by_cases szp_100 : ∀ i ≤ 2, (derivative^[i] (theta_coordinate_products (t : IsLocalRing.ResidueField O))).eval
        (IsLocalRing.residue O ⟨x, hx⟩) = 0
    · obtain ⟨exc_101, hx0⟩ := hroots _ szp_100
      have htv : O.valuation (t : L) < 1 := (valuation_int_lt_one_iff O t).2 exc_101
      have hxv : O.valuation x < 1 := (valuation_lt_one_iff_mem_1 O ⟨x, hx⟩).2 hx0
      have hcusp := exists_nilpotent_stabilizer L D O t x y hy hxy abv_100 htv hxv
      refine ⟨?_, fun h => absurd h htv.ne⟩
      rw [show c * x / y * D x = c * (x / y * D x) by ring]
      exact valuation_derivation_mul O hc hcusp
    · push Not at szp_100
      obtain ⟨i, hi, eva_108⟩ := szp_100
      have hunit : O.valuation (aeval x (derivative^[i] (theta_coordinate_products t))) = 1 := by
        rw [show x = ((⟨x, hx⟩ : O) : L) from rfl, residue_eval_ne_zero_1,
          ← iterate_derivative_map, ← extended_function_family]
        exact eva_108
      have ind_103 := indexed_polynomial_row_prime_matrix_condition L D O (theta_coordinate_products t) x y hx hy hxy h2 ⟨i, hi, hunit⟩
      refine ⟨?_, fun _ => ?_⟩
      · rw [show c * x / y * D x = (c * x) * (1 / y * D x) by ring]
        exact valuation_derivation_mul O (mul_mem hc hx) ind_103
      · rw [show c / y * D x = c * (1 / y * D x) by ring]
        exact valuation_derivation_mul O hc ind_103
  · have hx0 : x ≠ 0 := fun h => hx (h ▸ zero_mem O)
    have int_109 : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
    have h_loc_344 : O.valuation x⁻¹ < 1 := by
      refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 int_109) fun h => hx ?_
      rw [← O.valuation_le_one_iff, ← inv_inv x, map_inv₀, h, inv_one]
    have h_diff : IsLocalRing.residue O ⟨x⁻¹, int_109⟩ = 0 := (valuation_lt_one_iff_mem_1 O ⟨x⁻¹, int_109⟩).1 h_loc_344
    have hY : (y / x ^ 3) ^ 2 = aeval x⁻¹ (reflect 6 (theta_coordinate_products t)) := by
      let := invertibleOfNonzero hx0
      have := eval₂_reflect_mul_pow (algebraMap ℤ L) x 6 (theta_coordinate_products t) (theta_products_nat_degree_le t)
      rw [invOf_eq_inv, ← aeval_def, ← aeval_def, ← hxy] at this
      rw [div_pow, ← this, ← pow_mul]
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ hx0)
    obtain ⟨i, hi, eva_108⟩ := hinf
    have hunit : O.valuation (aeval x⁻¹ (derivative^[i] (reflect 6 (theta_coordinate_products t)))) = 1 := by
      rw [show x⁻¹ = ((⟨x⁻¹, int_109⟩ : O) : L) from rfl, residue_eval_ne_zero_1, h_diff,
        ← iterate_derivative_map, ← reflect_map, ← extended_function_family]
      exact eva_108
    have h_ne_zero_726 : y / x ^ 3 ≠ 0 := div_ne_zero hy (pow_ne_zero _ hx0)
    obtain ⟨u, hu, hle⟩ :=
      indexed_polynomial_row_prime_matrix_condition L D O (reflect 6 (theta_coordinate_products t)) x⁻¹ (y / x ^ 3) int_109 h_ne_zero_726 hY h2 ⟨i, hi, hunit⟩
    have nonvanishing_on_closed_ball_of_frequently : Subfield.closure {x⁻¹, y / x ^ 3} ≤ Subfield.closure {x, y} := by
      rw [Subfield.closure_le]
      rintro z (rfl | rfl)
      · exact inv_mem (Subfield.subset_closure (by simp))
      · exact div_mem (Subfield.subset_closure (by simp))
          (pow_mem (Subfield.subset_closure (by simp)) _)
    have complex_function_pairing : 1 / (y / x ^ 3) * D x⁻¹ = -(x / y * D x) := by
      rw [Derivation.leibniz_inv, smul_eq_mul]
      field_simp
    have exh_100 : valuation_subring_derivation_condition O D x y (x / y * D x) :=
      ⟨u, nonvanishing_on_closed_ball_of_frequently hu, by rw [← Valuation.map_neg, ← complex_function_pairing]; exact hle⟩
    refine ⟨?_, fun _ => ?_⟩
    · rw [show c * x / y * D x = c * (x / y * D x) by ring]
      exact valuation_derivation_mul O hc exh_100
    · rw [show c / y * D x = (c * x⁻¹) * (x / y * D x) by field_simp]
      exact valuation_derivation_mul O (mul_mem hc int_109) exh_100

end number_field_valuation_holds_1

theorem number_field_valuation_holds_1 : number_field_valuation_condition_137 := by
  intro rev inv_product_pos_and_le_inv_mul_pow res indexed_polynomial_row_prime_matrix_condition h_arg_470 exists_nilpotent_stabilizer
  obtain ⟨e, hk⟩ := number_field_valuation_holds_1.reflected_theta_coordinate_condition rev inv_product_pos_and_le_inv_mul_pow h_arg_470
  refine ⟨48 ^ e, by positivity, fun t L _ D O x y ht hy hxy => ?_⟩
  have hR : ((48 ^ e : ℕ) : L) ∈ O := natCast_mem O _
  by_cases abv_100 : O.valuation (6 : L) < 1
  · refine ⟨?_, fun _ => ?_⟩
    · have := number_field_valuation_holds_1.theta_valuation_derivation_bound res D O e t x y ht hy hxy (hk t) abv_100 X (by simp)
      rw [aeval_X] at this
      rw [show ((48 ^ e : ℕ) : L) * x / y * D x = ((48 ^ e : ℕ) : L) * (x / y * D x) by ring]
      exact this
    · have := number_field_valuation_holds_1.theta_valuation_derivation_bound res D O e t x y ht hy hxy (hk t) abv_100 1 (by simp)
      rw [map_one] at this
      rw [show ((48 ^ e : ℕ) : L) / y * D x = ((48 ^ e : ℕ) : L) * (1 / y * D x) by ring]
      exact this
  · have h_ne_zero_575 : O.valuation (6 : L) = 1 :=
      le_antisymm ((O.valuation_le_one_iff _).2 (ofNat_mem O 6)) (not_lt.1 abv_100)
    exact number_field_valuation_holds_1.theta_relation_valuation indexed_polynomial_row_prime_matrix_condition h_arg_470 exists_nilpotent_stabilizer D O t x y hy hxy h_ne_zero_575 hR

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
