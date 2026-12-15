import P.PairedIntegralsEqDiagonal_M73269

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

namespace number_field_valuation_result

lemma non_102 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℤ) :
    w (n : F) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := fun x : F => w x) (by simp) (by simp) (by simp)
    (fun x y => w.add_le x y)

lemma valuation_int_factors_eq_one_of_mul {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (N s : ℤ)
    (h : w ((N * s : ℤ) : F) = 1) : w (N : F) = 1 ∧ w (s : F) = 1 := by
  have h1 := non_102 w N
  have h2 := non_102 w s
  have h0 : 0 ≤ w (N : F) := apply_nonneg w _
  have h_loc_23187 : 0 ≤ w (s : F) := apply_nonneg w _
  rw [Int.cast_mul, map_mul] at h
  constructor <;> nlinarith

lemma coefficient_property_of_finite_expansion {g : ℕ} {G : ℤ[X]} {N : ℤ} (hG : ThetaValueCompatibility g G N) (κ : Type) [Field κ] (ρ : ℤ →+* κ)
    (h : ρ N ≠ 0) : (G.map ρ).Separable := by
  obtain rfl : ρ = Int.castRingHom κ := RingHom.ext_int _ _
  exact (hG κ (by simpa using h)).2.1

lemma separable_reflect_map (rev : number_field_valuation_condition) {g : ℕ} {G : ℤ[X]} {N : ℤ} (hG : ThetaValueCompatibility g G N) (κ : Type)
    [Field κ] (ρ : ℤ →+* κ) (h : ρ N ≠ 0) : ((reflect (2 * g + 2) G).map ρ).Separable := by
  obtain rfl : ρ = Int.castRingHom κ := RingHom.ext_int _ _
  rw [← reflect_map]
  exact (rev κ κ g _ (hG κ (by simpa using h))).1

lemma projective_coordinate_mul_int {G : ℤ[X]} {R : ℤ} (h : indexed_coordinate_family_condition R G) (S : ℤ) : indexed_coordinate_family_condition (R * S) G := by
  unfold indexed_coordinate_family_condition
  rw [C_mul]
  exact Ideal.mul_mem_right _ _ h

lemma valuation_subring_two_generator_criterion {L : Type} [Field L] (D : Derivation ℤ L L) (O : ValuationSubring L)
    (x y η a b u v : L) (ha : a ∈ O) (hb : b ∈ O) (hu : u ∈ O) (wed_100 : v ∈ O)
    (hu' : u ∈ Subfield.closure {x, y}) (hv' : v ∈ Subfield.closure {x, y})
    (h : η = a * D u + b * D v) : valuation_subring_derivation_condition O D x y η := by
  have key : ∀ w ∈ O, O.valuation (D w) ≤ O.valuation (D w / w) := by
    intro w hw
    by_cases h0 : w = 0
    · subst h0; simp
    · have e : D w = D w / w * w := by field_simp
      calc O.valuation (D w) = O.valuation (D w / w) * O.valuation w := by
            conv_lhs => rw [e]
            exact map_mul _ _ _
        _ ≤ O.valuation (D w / w) :=
            mul_le_of_le_one_right' ((O.valuation_le_one_iff w).mpr hw)
  have hA : O.valuation (a * D u) ≤ O.valuation (D u) := by
    rw [map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff a).mpr ha)
  have hB : O.valuation (b * D v) ≤ O.valuation (D v) := by
    rw [map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff b).mpr hb)
  have hη : O.valuation η ≤ max (O.valuation (D u)) (O.valuation (D v)) := by
    rw [h]
    exact (Valuation.map_add _ _ _).trans (max_le_max hA hB)
  rcases le_total (O.valuation (D u)) (O.valuation (D v)) with huv | huv
  · exact ⟨v, hv', hη.trans ((max_eq_right huv).le.trans (key v wed_100))⟩
  · exact ⟨u, hu', hη.trans ((max_eq_left huv).le.trans (key u hu))⟩

lemma reflected_polynomial_derivation_bound (res : local_two_term_differential_expansion) {g : ℕ} {G : ℤ[X]} {R : ℕ} (exists_weighted_homogeneous_monic_relation : G.natDegree ≤ 2 * g + 2)
    (hK : indexed_coordinate_family_condition (R : ℤ) G) (hK' : indexed_coordinate_family_condition (R : ℤ) (reflect (2 * g + 2) G)) (p : ℤ[X])
    (hp : p.natDegree + 1 ≤ g) (L : Type) [Field L] (D : Derivation ℤ L L)
    (O : ValuationSubring L) (x y : L) (hy : y ≠ 0) (hxy : y ^ 2 = aeval x G) :
    valuation_subring_derivation_condition O D x y ((R : L) * aeval x p / y * D x) := by
  obtain ⟨a, ha, b, hb, u, hu, v, wed_100, hu', hv', h⟩ := res ℤ L L D O g G p R x y
    (fun c => by simp) exists_weighted_homogeneous_monic_relation hp hK hK' hy hxy
  refine valuation_subring_two_generator_criterion D O x y _ a b u v ha hb hu wed_100 hu' hv' ?_
  simpa [smul_eq_mul] using h

end number_field_valuation_result

theorem number_field_valuation_result : number_field_valuation_condition_135 := by
  intro rev inv_product_pos_and_le_inv_mul_pow res fin exists_algebraic_theta_stabilizer low e r G N α β B hN hG hF
  have h_loc_1709 : (N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hN
  have exists_weighted_homogeneous_monic_relation : G.natDegree ≤ 2 * (e + 1) + 2 := by
    have := (hG ℚ h_loc_1709).2.2.1
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _)] at this
    omega
  obtain ⟨e1, h1⟩ := inv_product_pos_and_le_inv_mul_pow ℤ G N (fun κ _ ρ h => number_field_valuation_result.coefficient_property_of_finite_expansion hG κ ρ h)
  obtain ⟨e2, h2⟩ := inv_product_pos_and_le_inv_mul_pow ℤ (reflect (2 * (e + 1) + 2) G) N
    (fun κ _ ρ h => number_field_valuation_result.separable_reflect_map rev hG κ ρ h)
  set E := 2 * (e1 + e2) with hE
  set R : ℕ := (N ^ E).natAbs with h_loc_18331
  have h_loc_19010 : ((R : ℕ) : ℤ) = N ^ E :=
    Int.natAbs_of_nonneg (Even.pow_nonneg ⟨e1 + e2, by omega⟩ N)
  have hlo_118 : R ≠ 0 := by rw [h_loc_18331]; exact Int.natAbs_ne_zero.mpr (pow_ne_zero _ hN)
  have hK : indexed_coordinate_family_condition (R : ℤ) G := by
    rw [h_loc_19010, ← pow_mul_pow_sub N (show e1 ≤ E by omega)]
    exact number_field_valuation_result.projective_coordinate_mul_int h1 _
  have hK' : indexed_coordinate_family_condition (R : ℤ) (reflect (2 * (e + 1) + 2) G) := by
    rw [h_loc_19010, ← pow_mul_pow_sub N (show e2 ≤ E by omega)]
    exact number_field_valuation_result.projective_coordinate_mul_int h2 _
  have analytic_polynomial_condition_13 := hG ℂ (Int.cast_ne_zero.mpr hN)
  obtain ⟨c, ⟨hc1, nor_101⟩, hc0⟩ := (((fin (e + 1) _ 1 analytic_polynomial_condition_13 (by simp)).and
    (fin (e + 1) _ (X ^ e) analytic_polynomial_condition_13 (by simp))).and (Filter.eventually_ge_atTop 1)).exists
  set n : ℤ := N * (small (e + 1) : ℤ) with h_arg_13580
  have hn : n ≠ 0 := mul_ne_zero hN (by simp [small, Nat.factorial_ne_zero])
  refine ⟨r * Real.log R + r * Real.log c + |α| * (r * Real.log |(n : ℝ)|) + B, ?_⟩
  intro F _ _ a b hr hb hab
  classical
  let complex_coordinate_components : InfinitePlace F → F[X] := fun v =>
    if 1 ≤ v a then C (c : F)⁻¹ * X ^ e else C (c : F)⁻¹
  have hcF : (c : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcR : ((c : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hp : ∀ v, (complex_coordinate_components v).natDegree ≤ e ∧ (complex_coordinate_components v).eval a ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v →
      4 * paired_integrals_eq_diagonal ((complex_coordinate_components v).map σ) (G.map (Int.castRingHom ℂ)) ≤ 1 := by
    intro v
    by_cases wed_100 : 1 ≤ v a
    · have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero] at wed_100; linarith
      simp only [complex_coordinate_components, wed_100, ↓reduceIte]
      refine ⟨natDegree_C_mul_X_pow_le _ _, by simp [hcF, ha0], fun σ _ => ?_⟩
      simpa [Polynomial.map_mul, map_inv₀] using nor_101
    · simp only [complex_coordinate_components, wed_100, ↓reduceIte]
      refine ⟨by simp, by simp [hcF], fun σ _ => ?_⟩
      simpa [map_inv₀] using hc1
  obtain ⟨A, hA, hlo_168, hle⟩ := low F e R G N a b complex_coordinate_components hN hlo_118 hG hb hab hp
    (fun L _ _ D O x y hy hxy =>
      ⟨by simpa using number_field_valuation_result.reflected_polynomial_derivation_bound res exists_weighted_homogeneous_monic_relation hK hK' (X ^ e) (by simp) L D O x y hy hxy,
        fun _ => by
          simpa using number_field_valuation_result.reflected_polynomial_derivation_bound res exists_weighted_homogeneous_monic_relation hK hK' 1 (by simp) L D O x y hy hxy⟩)
  obtain ⟨S, hS, hS0, hS1⟩ := exists_algebraic_theta_stabilizer F n hn
  have h_loc_15525 : ∀ w ∉ S, GoodReduction_1 (e + 1) A w.1 := by
    intro w hw
    have := number_field_valuation_result.valuation_int_factors_eq_one_of_mul w N (small (e + 1)) (hS w hw)
    exact hlo_168 w this.1 (by exact_mod_cast this.2)
  have h_loc_3471 := hle _ (hF F F hr A S hA h_loc_15525 1 one_pos)
  have h_loc_5629 : ∀ v : InfinitePlace F,
      Real.log (v ((complex_coordinate_components v).eval a)) - e * log⁺ (v a) = -Real.log c := by
    intro v
    by_cases wed_100 : 1 ≤ v a
    · have hva : v a ≠ 0 := by positivity
      simp only [complex_coordinate_components, wed_100, ↓reduceIte, eval_mul, eval_C, eval_pow, eval_X, map_mul, map_inv₀, map_pow,
        InfinitePlace.map_natCast]
      rw [Real.log_mul hcR (pow_ne_zero _ hva), Real.log_inv, Real.log_pow,
        Real.posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact wed_100)]
      ring
    · simp only [complex_coordinate_components, wed_100, ↓reduceIte, eval_C, map_inv₀, InfinitePlace.map_natCast, Real.log_inv]
      rw [(Real.posLog_eq_zero_iff _).mpr
        (by rw [abs_of_nonneg (apply_nonneg v a)]; linarith [not_le.mp wed_100])]
      ring
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v ((complex_coordinate_components v).eval a)) -
      e * log⁺ (v a)) = -(finrank ℚ F * Real.log c) := by
    calc _ = ∑ v : InfinitePlace F, (v.mult : ℝ) * (-Real.log c) :=
          Finset.sum_congr rfl fun v _ => by rw [h_loc_5629 v]
      _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]; ring
  rw [hsum, Module.finrank_self] at h_loc_3471
  have hd : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have h_loc_16046 : 0 ≤ Real.log R := Real.log_natCast_nonneg _
  have hlc : 0 ≤ Real.log c := Real.log_natCast_nonneg _
  have hln : 0 ≤ Real.log |(n : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs hn)
  have h_loc_1049 : α * finite_place_set_weight (S : Set (FinitePlace F)) ≤ |α| * (r * Real.log |(n : ℝ)|) :=
    calc α * finite_place_set_weight (S : Set (FinitePlace F))
        ≤ |α| * finite_place_set_weight (S : Set (FinitePlace F)) :=
          mul_le_mul_of_nonneg_right (le_abs_self α) hS0
      _ ≤ |α| * (finrank ℚ F * Real.log |(n : ℝ)|) :=
          mul_le_mul_of_nonneg_left hS1 (abs_nonneg α)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hln) (abs_nonneg α)
  have h1 : (finrank ℚ F : ℝ) * Real.log R ≤ r * Real.log R := mul_le_mul_of_nonneg_right hd h_loc_16046
  have h2 : (finrank ℚ F : ℝ) * Real.log c ≤ r * Real.log c := mul_le_mul_of_nonneg_right hd hlc
  push_cast at h_loc_3471
  linarith

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
