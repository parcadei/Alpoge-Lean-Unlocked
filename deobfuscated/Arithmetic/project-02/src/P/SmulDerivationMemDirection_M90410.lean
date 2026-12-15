import P.ExistsRingModelOfGaloisRatFunc_M69287

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

theorem smul_derivation_mem_direction {L M : Type} [Field L] [AddCommGroup M] [Module L M]
    (D : Derivation ℤ L M) (O : ValuationSubring L) (s : Set L) {a u : L}
    (ha : a ∈ O) (hu : u ∈ O) (hus : u ∈ Subfield.closure s) : polynomial_direction_condition_1 O D s (a • D u) :=
  AddSubgroup.subset_closure ⟨a, ha, u, hu, hus, rfl⟩

theorem polynomial_direction_int_smul {L M : Type} [Field L] [AddCommGroup M] [Module L M]
    (D : Derivation ℤ L M) (O : ValuationSubring L) (s : Set L) {η : M}
    (h : polynomial_direction_condition_1 O D s η) (m : ℤ) : polynomial_direction_condition_1 O D s ((m : L) • η) := by
  rw [Int.cast_smul_eq_zsmul]
  exact AddSubgroup.zsmul_mem _ h m

theorem aeval_int_mem_valuation_subring_1 {L : Type} [Field L] (O : ValuationSubring L) {x : L}
    (hx : x ∈ O) (p : ℤ[X]) : aeval x p ∈ O := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c =>
    rw [aeval_monomial, algebraMap_int_eq, eq_intCast]
    exact mul_mem (intCast_mem O c) (pow_mem hx n)

theorem mem_of_sq_mem {L : Type} [Field L] (O : ValuationSubring L) {y : L}
    (h : y ^ 2 ∈ O) : y ∈ O := by
  rw [← O.valuation_le_one_iff, map_pow] at h
  rw [← O.valuation_le_one_iff]
  exact (pow_le_one_iff (by norm_num)).1 h

theorem derivation_sq_eq_aeval {L M : Type} [Field L] [AddCommGroup M] [Module L M]
    (D : Derivation ℤ L M) {x y : L} (G : ℤ[X]) (h : y ^ 2 = aeval x G) :
    (2 * y) • D y = aeval x (derivative G) • D x := by
  have h' := congrArg D h
  rw [D.leibniz_pow, D.map_aeval, ← Nat.cast_smul_eq_nsmul L, smul_smul] at h'
  simpa using h'

theorem polynomial_direction_of_square_relation {L M : Type} [Field L] [AddCommGroup M] [Module L M]
    (D : Derivation ℤ L M) (O : ValuationSubring L) (s : Set L) {x y A B r : L} (G : ℤ[X])
    (hy : y ≠ 0) (hG : y ^ 2 = aeval x G) (hA : A ∈ O) (hB : B ∈ O) (hx : x ∈ O)
    (h_mem_1530 : y ∈ O) (hxs : x ∈ Subfield.closure s) (uniform_points_of_torsion_orbit_sum : y ∈ Subfield.closure s)
    (local_valuation_transfer_of_variable_family : A * aeval x G + B * aeval x (derivative G) = r) : polynomial_direction_condition_1 O D s ((r / y) • D x) := by
  have hd := derivation_sq_eq_aeval D G hG
  have e1 : (2 * B) • D y = (B / y * aeval x (derivative G)) • D x := by
    rw [show (B / y * aeval x (derivative G)) • D x = (B / y) • ((2 * y) • D y) by
      rw [hd, smul_smul], smul_smul]
    congr 1
    field_simp
  have e : (r / y) • D x = (A * y) • D x + (2 * B) • D y := by
    rw [e1, ← add_smul]
    congr 1
    rw [← local_valuation_transfer_of_variable_family, ← hG]
    field_simp
  rw [e]
  have h2 : (2 : L) ∈ O := by simp
  exact add_mem (smul_derivation_mem_direction D O s (mul_mem hA h_mem_1530) hx hxs)
    (smul_derivation_mem_direction D O s (mul_mem h2 hB) h_mem_1530 uniform_points_of_torsion_orbit_sum)

theorem curve_pullback_derivation_relation {L M : Type} [Field L] [AddCommGroup M] [Module L M]
    (D : Derivation ℤ L M) (O : ValuationSubring L) {x y w r : L} (n : ℕ) (hn : 0 < n)
    (hy : y ≠ 0) (hw : w ≠ 0) (h1 : y ^ 2 = x ^ 3 - 2) (h2 : w ^ 2 = aeval x (homogeneous_pullback_comparison n))
    (hx : x ∉ O) (hr : r ∈ O) :
    polynomial_direction_condition_1 O D {x, y, w} ((r / y) • D x) ∧ polynomial_direction_condition_1 O D {x, y, w} ((r / (y * w)) • D x) := by
  set v := O.valuation with wed_100
  have hle : ∀ z : L, z ∈ O → v z ≤ 1 := fun z hz => (O.valuation_le_one_iff z).2 hz
  have hvx : 1 < v x := lt_of_not_ge (fun h => hx ((O.valuation_le_one_iff x).1 h))
  have h_loc_15564 : (2 : L) ∈ O := by simp
  have h_loc_12008 : (3 : L) ∈ O := by simp
  have h_loc_918 : (6 : L) ∈ O := by simp
  have hx3 : 1 < v x ^ 3 := (one_lt_pow_iff (by norm_num)).2 hvx
  have hy2 : v (y ^ 2) = v x ^ 3 := by
    rw [h1, v.map_sub_eq_of_lt_left (lt_of_le_of_lt (hle 2 h_loc_15564) (by rwa [map_pow])), map_pow]
  have abv_100 : v (y ^ 2 + 6) = v (y ^ 2) :=
    v.map_add_eq_of_lt_left (lt_of_le_of_lt (hle 6 h_loc_918) (hy2 ▸ hx3))
  have h_ne_zero_1100 : y ^ 2 + 6 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at abv_100
    rw [← abv_100] at hy2
    exact absurd hx3 (by rw [← hy2]; exact not_lt.2 zero_le)
  have hu : y ^ 2 / (y ^ 2 + 6) ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀, abv_100, div_self (by simpa using pow_ne_zero 2 hy)]
  have hq : x / y ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀]
    have hvy : 0 < v y := zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hy)
    rw [div_le_one₀ hvy]
    have : v x ^ 2 ≤ v y ^ 2 := by
      rw [← map_pow v y, hy2]
      exact pow_le_pow_right₀ hvx.le (by norm_num)
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 this
  have hwi : w⁻¹ ∈ O := by
    have h_loc_11703 : v (x - 3) = v x := v.map_sub_eq_of_lt_left (lt_of_le_of_lt (hle 3 h_loc_12008) hvx)
    have ten_101 : 1 < v ((x - 3) ^ n) := by
      rw [map_pow, h_loc_11703]
      exact (one_lt_pow_iff (Nat.pos_iff_ne_zero.1 hn)).2 hvx
    have exists_norm_reduction : 1 < v w ^ 2 := by
      rw [← map_pow, h2]
      simp only [homogeneous_pullback_comparison, map_add, map_pow, map_sub, aeval_X, map_one, map_ofNat]
      rwa [v.map_add_eq_of_lt_left (by rwa [map_one])]
    have hw1 : 1 < v w := (one_lt_pow_iff (by norm_num)).1 exists_norm_reduction
    rw [← O.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ hw1.le
  have hd : (2 * y) • D y = (3 * x ^ 2) • D x := by
    have polynomial_differentiation : aeval x (2 : ℤ[X]) = 2 := by simpa using aeval_natCast x 2
    have analytic_germ_condition_holds : aeval x (3 : ℤ[X]) = 3 := by simpa using aeval_natCast x 3
    have := derivation_sq_eq_aeval D (X ^ 3 - 2 : ℤ[X]) (x := x) (y := y) (by simp [h1, polynomial_differentiation])
    simpa [analytic_germ_condition_holds] using this
  have hl := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy] at hl
  have key : (2 * y ^ 2) • D (x / y) = (-(y ^ 2 + 6) / y) • D x := by
    calc (2 * y ^ 2) • D (x / y) = (2 * y) • (y • D (x / y)) := by rw [smul_smul]; ring_nf
      _ = (2 * y) • (D x - (x / y) • D y) := by rw [hl, add_sub_cancel_left]
      _ = (2 * y) • D x - (x / y) • ((2 * y) • D y) := by
        rw [smul_sub, smul_smul, smul_smul, mul_comm (2 * y) (x / y)]
      _ = (-(y ^ 2 + 6) / y) • D x := by
        rw [hd, smul_smul, ← sub_smul]
        congr 1
        have hx3 : x ^ 3 = y ^ 2 + 2 := by rw [h1]; ring
        field_simp
        linear_combination (-3) * hx3
  have hc : -(2 * r) * (y ^ 2 / (y ^ 2 + 6)) ∈ O := mul_mem (neg_mem (mul_mem h_loc_15564 hr)) hu
  have e : (r / y) • D x = (-(2 * r) * (y ^ 2 / (y ^ 2 + 6))) • D (x / y) := by
    rw [show -(2 * r) * (y ^ 2 / (y ^ 2 + 6)) = r / y * (-y / (y ^ 2 + 6)) * (2 * y ^ 2) by
      field_simp, mul_smul, key, smul_smul]
    congr 1
    field_simp
  have hqs : x / y ∈ Subfield.closure ({x, y, w} : Set L) :=
    div_mem (Subfield.subset_closure (by simp)) (Subfield.subset_closure (by simp))
  refine ⟨?_, ?_⟩
  · rw [e]
    exact smul_derivation_mem_direction D O _ hc hq hqs
  · rw [show r / (y * w) = w⁻¹ * (r / y) by field_simp, mul_smul, e, smul_smul]
    exact smul_derivation_mem_direction D O _ (mul_mem hwi hc) hq hqs

theorem absolute_value_base_case : number_field_height_condition_2 := by
  intro b exists_integral_commutator_expansion n hn
  obtain ⟨N, hN, hsep⟩ := exists_integral_commutator_expansion n hn
  obtain ⟨e, he⟩ := b.radical ℤ ((X ^ 3 - 2) * homogeneous_pullback_comparison n) N (fun κ _ ρ hρ => by
    have h_loc_17569 : ρ = Int.castRingHom κ := Subsingleton.elim _ _
    subst h_loc_17569
    exact (hsep κ (by simpa using hρ)).2)
  obtain ⟨a, c, hac⟩ := Ideal.mem_span_pair.1 he
  have hNe : N ^ e ≠ 0 := pow_ne_zero e hN
  refine ⟨6 * (N ^ e).natAbs ^ 2,
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (Int.natAbs_ne_zero.2 hNe)), ?_⟩
  intro L M _ _ _ D O x y w hyw h1 h2
  have hy : y ≠ 0 := left_ne_zero_of_mul hyw
  have hw : w ≠ 0 := right_ne_zero_of_mul hyw
  have hR : ((6 * (N ^ e).natAbs ^ 2 : ℕ) : L) = ((6 * (N ^ e) ^ 2 : ℤ) : L) := by
    rw [← Int.cast_natCast]
    congr 1
    push_cast
    rw [sq_abs]
  by_cases hx : x ∈ O
  · have h_loc_15564 : (2 : L) ∈ O := by simp
    have h_mem_1530 : y ∈ O := mem_of_sq_mem   O (by rw [h1]; exact sub_mem (pow_mem hx 3) h_loc_15564)
    have h_loc_8144 : w ∈ O :=
      mem_of_sq_mem O (by                   rw [h2]; exact aeval_int_mem_valuation_subring_1 O hx _)
    have hxs : x ∈ Subfield.closure   ({x, y, w} : Set L) := Subfield.subset_closure (by simp)
    have uniform_points_of_torsion_orbit_sum : y ∈ Subfield.closure ({x, y, w} : Set L) := Subfield.subset_closure (by simp)
    have hws : w ∈ Subfield.closure   ({x, y, w} : Set L) := Subfield.subset_closure (by simp)
    have polynomial_differentiation : aeval x (2 : ℤ[X]) = 2 := by simpa using aeval_natCast x 2
    have analytic_germ_condition_holds : aeval x (3 : ℤ[X]) = 3 := by simpa using aeval_natCast x 3
    refine ⟨?_, ?_⟩
    · have k := polynomial_direction_of_square_relation               D O ({x, y, w} : Set L) (X ^ 3 - 2 : ℤ[X])
        (A := -3) (B := x)
        (r := 6) hy (by simp [h1,     polynomial_differentiation]) (by simp) hx hx h_mem_1530 hxs
        uniform_points_of_torsion_orbit_sum (by simp [polynomial_differentiation, analytic_germ_condition_holds]; ring)
      have mul_106 := polynomial_direction_int_smul         D O _ k ((N ^ e) ^ 2)
      convert mul_106 using 1
      rw [smul_smul, hR]
      congr 1
      push_cast
      ring
    · have local_valuation_transfer_of_variable_family := congrArg (aeval x) hac
      rw [map_add, map_mul (aeval     x) a, map_mul (aeval x) c, aeval_C, algebraMap_int_eq,
        eq_intCast] at local_valuation_transfer_of_variable_family
      have k := polynomial_direction_of_square_relation               D O ({x, y, w} : Set L) ((X ^ 3 - 2) * homogeneous_pullback_comparison n)
        (A := aeval x a) (B := aeval  x c) (r := ((N ^ e : ℤ) : L)) hyw
        (by rw [mul_pow, h1, h2];     simp [polynomial_differentiation]) (aeval_int_mem_valuation_subring_1 O hx a)
        (aeval_int_mem_valuation_subring_1 O                    hx c) hx (mul_mem h_mem_1530 h_loc_8144) hxs (mul_mem uniform_points_of_torsion_orbit_sum hws) local_valuation_transfer_of_variable_family
      have mul_106 := polynomial_direction_int_smul         D O _ k (6 * N ^ e)
      convert mul_106 using 1
      rw [smul_smul, hR]
      congr 1
      push_cast
      ring
  · exact curve_pullback_derivation_relation D O n hn hy hw h1 h2 hx (natCast_mem O _)

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
