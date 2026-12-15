module
public import P.LevelLeOfParameterSubset_M89751
public import P.SublatticeShiftAndTailConditions_M90049
public import P.MemOfIntegralFraction_M82876

@[expose] public section

noncomputable section
namespace w_arith.LogarithmicHeights_1
open AbcStatement_1 MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness w_arith.polynomial_submodule_integrality_condition w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition

namespace integral_derivation_condition

variable {a : ℕ} {G : ℕ → ℕ} {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem add_two_le_majorant_1 (hG : SublatticeShiftAndTailConditions a G) (i b : ℕ) : a + G^[i] b + 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.lev_100 _

theorem alg_of_size_aeval (hG : SublatticeShiftAndTailConditions a G) {z : Fin n → K} (hz : IsTranscendenceBasis ℚ z) (hn : n ≤ a) {b : ℕ}
    (hb : 2 ≤ b) {c : MvPolynomial (Fin n) ℤ} (hc : Bounded_1 b c) : Alg_102 (G b) z (aeval z c) := by
  obtain ⟨-, -, -, hC, -⟩ := bombieri_lang_height_conjecture_holds_1 (Fin n) (Fin n) b b 0 0
  have h1 : Bounded_1 b (1 : MvPolynomial (Fin n) ℤ) := by
    simpa using hC 1 (by simpa using Nat.one_le_two_pow)
  refine (hG.field K n z hz hn).quot b (Fin n) z (aeval z c) ?_
    (fun l => alg_111 hb (polynomial_submodule_integrality_condition.integral_derivation_condition.alg_of_size_coordinate z l))
    ⟨c, 1, hc, h1, by simp, by rw [map_one]; exact one_mul _⟩
  rw [Fintype.card_fin]
  exact hn.trans ((Nat.le_add_right a 2).trans (Nat.le_self_pow (by norm_num) _))

theorem alg_of_size_of_quotient_extension (hG : SublatticeShiftAndTailConditions a G) {z : Fin n → K} (hz : IsTranscendenceBasis ℚ z) (hn : n ≤ a) {B : ℕ}
    (hB : 2 ≤ B) {y x : K} (hy : Alg_102 B z y) (hx : Quo_100 B (fun o : Option (Fin n) => o.elim y z) x) :
    Alg_102 (G B) z x := by
  refine (hG.field K n z hz hn).quot B (Option (Fin n)) _ x ?_ (fun l => ?_) hx
  · rw [Fintype.card_option, Fintype.card_fin]
    exact (Nat.add_le_add_right hn 1).trans ((by omega : a + 1 ≤ a + 2).trans (Nat.le_self_pow (by norm_num) _))
  · cases l with
    | none => exact hy
    | some j => exact alg_111 hB (polynomial_submodule_integrality_condition.integral_derivation_condition.alg_of_size_coordinate z j)

theorem alg_of_size_div_generator (hG : SublatticeShiftAndTailConditions a G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) (i : Fin n) {b : ℕ} {x : K}
    (hx : Alg_102 b z x) : Alg_102 (G^[3] b) z (x / z i) := by
  obtain ⟨-, -, -, -, uniform_points_of_torsion_orbit_sum, -⟩ := hG.alg_size_arithmetic (polynomial_submodule_integrality_condition.integral_derivation_condition.reconstruction_field z hz) b x x hx hx
  obtain ⟨-, -, -, hinv, -⟩ := hG.alg_size_arithmetic (polynomial_submodule_integrality_condition.integral_derivation_condition.reconstruction_field z hz) (G b) (z i) (z i) (uniform_points_of_torsion_orbit_sum i) (uniform_points_of_torsion_orbit_sum i)
  have hb : b ≤ G (G b) := hG.le_iterate_of_growth 2 b
  obtain ⟨-, hmul, -⟩ := hG.alg_size_arithmetic (polynomial_submodule_integrality_condition.integral_derivation_condition.reconstruction_field z hz) (G (G b)) x (z i)⁻¹
    (alg_111 hb hx) hinv
  rw [div_eq_mul_inv]
  exact hmul

theorem alg_of_size_coord_div (hG : SublatticeShiftAndTailConditions a G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) (i : Fin n) {b : ℕ} {x : K}
    (hx : Alg_102 b z x) : Alg_102 (G^[3] b) z (z i / x) := by
  obtain ⟨-, -, -, hinv, uniform_points_of_torsion_orbit_sum, -⟩ := hG.alg_size_arithmetic (polynomial_submodule_integrality_condition.integral_derivation_condition.reconstruction_field z hz) b x x hx hx
  obtain ⟨-, hmul, -⟩ := hG.alg_size_arithmetic (polynomial_submodule_integrality_condition.integral_derivation_condition.reconstruction_field z hz) (G b) (z i) x⁻¹ (uniform_points_of_torsion_orbit_sum i) hinv
  rw [div_eq_mul_inv]
  exact alg_111 (hG.mono (hG.le_iterate_of_growth 1 (G b))) hmul

variable {O : ValuationSubring K} {z : Fin n → K} {D : Fin n → Derivation ℚ K K} {i : Fin n}

theorem small_valuation_of_integral_derivatives (hG : SublatticeShiftAndTailConditions a G) (hz : AlgebraicIndependent ℚ z) (hD : rational_derivation_coordinate_condition D z) {b : ℕ}
    (h_loc_6437 : ∀ x ∈ O, Alg_102 (G^[3] b) z x → ∀ j, D j x ∈ O) {x : K} (hxv : O.valuation x < 1)
    (hx : Alg_102 b z x) : x / z i ∈ O := by
  by_contra hq
  have hx0 : x ≠ 0 := by rintro rfl; simp at hq
  have hu : z i / x ∈ O := by
    rcases O.mem_or_inv_mem (x / z i) with h | h
    · exact absurd h hq
    · rwa [inv_div] at h
  have hu1 : O.valuation (z i / x) < 1 := by
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hu) fun h1 => hq ?_
    rw [← O.valuation_le_one_iff, ← inv_div, map_inv₀, h1, inv_one]
  have h_loc_13692 : x ∈ O := (O.valuation_le_one_iff x).1 hxv.le
  have h1 : D i (x * (z i / x)) = x * D i (z i / x) + z i / x * D i x := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hxz : x * (z i / x) = z i := by field_simp
  rw [hxz, hD i i, if_pos rfl] at h1
  have hlt : O.valuation (x * D i (z i / x) + z i / x * D i x) < 1 :=
    Valuation.map_add_lt _
      (polynomial_submodule_integrality_condition.integral_derivation_condition.valuation_mul_lt_one_of_lt_one_of_mem hxv (h_loc_6437 _ hu (alg_of_size_coord_div hG hz i hx) i))
      (polynomial_submodule_integrality_condition.integral_derivation_condition.valuation_mul_lt_one_of_lt_one_of_mem hu1 (h_loc_6437 x h_loc_13692 (alg_111 (hG.le_iterate_of_growth 3 b) hx) i))
  rw [← h1, map_one] at hlt
  exact lt_irrefl _ hlt

theorem valuation_derivation_size_bound (hG : SublatticeShiftAndTailConditions a G) (h_mem_130 : exists_simple_residue_equation) (hT : IsTranscendenceBasis ℚ z) (hn : n ≤ a)
    (hD : rational_derivation_coordinate_condition D z) (hc : rationals_and_tuple_mem_valuation_subring O z) (hi : O.valuation (z i) < 1) {h : ℕ}
    (h_loc_6437 : ∀ x ∈ O, Alg_102 (G^[3] (G (h * h + h + 2))) z x → ∀ j, D j x ∈ O) : coordinate_valuation_condition h O z i := by
  have hz : AlgebraicIndependent ℚ z := hT.1
  refine ⟨hc, hi, fun c hbc hdvd => ?_⟩
  have hsplit : aeval z c = z i * aeval z (divMonomial c (Finsupp.single i 1)) +
      aeval z (modMonomial c (Finsupp.single i 1)) := by
    conv_lhs => rw [← divMonomial_add_modMonomial_single c i]
    rw [map_add, map_mul, aeval_X]
  have hr1 : O.valuation (aeval z (modMonomial c (Finsupp.single i 1))) = 1 := by
    by_contra eva_108
    have hlt := lt_of_le_of_ne ((O.valuation_le_one_iff _).2
      (polynomial_submodule_integrality_condition.integral_derivation_condition.aeval_mem_of_integral_coeffs hc (modMonomial c (Finsupp.single i 1)))) eva_108
    have hr0 : modMonomial c (Finsupp.single i 1) ≠ 0 := fun h0 => hdvd (X_dvd_iff_modMonomial_eq_zero.2 h0)
    obtain ⟨p, j, hp, hj, h_loc_17970, hpd⟩ :=
      h_mem_130 K O n h z _ hc hr0 (polynomial_submodule_integrality_condition.integral_derivation_condition.bounded_mod_monomial i hbc) hlt
    have hji : j ≠ i := by rintro rfl; exact polynomial_submodule_integrality_condition.integral_derivation_condition.not_mem_vars_mod_variable c j hj
    have hx : Alg_102 (G (h * h + h + 2)) z (aeval z p) :=
      alg_of_size_aeval hG hT hn (by omega) (effective_form_bound_mono (by omega) hp)
    have hq := small_valuation_of_integral_derivatives (i := i) hG hz hD h_loc_6437 h_loc_17970 hx
    have hd := h_loc_6437 _ hq (alg_of_size_div_generator hG hz i hx) j
    have heq : D j (aeval z p) = z i * D j (aeval z p / z i) := by
      have hp' : aeval z p = z i * (aeval z p / z i) := by field_simp [hz.ne_zero i]
      conv_lhs => rw [hp']
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hD j i, if_neg hji, mul_zero, add_zero]
    rw [← polynomial_submodule_integrality_condition.integral_derivation_condition.derivation_aeval_option hD j p, heq] at hpd
    exact (polynomial_submodule_integrality_condition.integral_derivation_condition.valuation_mul_lt_one_of_lt_one_of_mem hi hd).ne hpd
  rw [hsplit, (O.valuation).map_add_eq_of_lt_right (by
    rw [hr1]; exact polynomial_submodule_integrality_condition.integral_derivation_condition.valuation_mul_lt_one_of_lt_one_of_mem hi (polynomial_submodule_integrality_condition.integral_derivation_condition.aeval_mem_of_integral_coeffs hc _)), hr1]

end integral_derivation_condition

open w_arith.LogarithmicHeights_1.integral_derivation_condition in
theorem integral_derivation_condition_holds : integral_derivation_condition := by
  intro h_mem_130 h_le_5518 h_loc_5865 h_loc_3740 hAD h_arg_9594 h_loc_9541 a G G' h_loc_22189 h_loc_8050 g K _ _ O n z D i hlo_136 hD hc hi h_loc_6437
  have hG : SublatticeShiftAndTailConditions a G := h_loc_22189.1
  have hT : IsTranscendenceBasis ℚ z := hlo_136.1
  have hn : n ≤ a := hlo_136.2.1
  have hz : AlgebraicIndependent ℚ z := hT.1
  have hzi : z i ≠ 0 := hz.ne_zero i
  have exists_bounded_nonvanishing_multiplier : ∀ {m m' : ℕ}, m ≤ m' → G^[m] g ≤ G^[m'] g := fun hm => hG.maj_100 hm le_rfl
  have star : ∀ m ≤ 99, ∀ x ∈ O, Alg_102 (G^[m] g) z x → ∀ j, D j x ∈ O :=
    fun m hm x hx hs => h_loc_6437 x hx (alg_111 ((exists_bounded_nonvanishing_multiplier hm).trans (h_loc_22189.2 g)) hs)
  obtain ⟨y, W, hgen, hW, hy⟩ := h_loc_8050 g K n z hlo_136
  have h_loc_9519 := fun k => h_loc_9541 K n (G g) k z D i y W hD hgen hW
  have differential_eq : 2 ≤ G g := (hG.lev_100 g).trans' (by omega)
  have hg1 : G g ≤ a + G^[1] g := Nat.le_add_left _ _
  have h4 : 4 * G g ≤ G^[2] g := by
    have h : 4 * (G g * 0 + G g + 0 + 1) ≤ G^[2] g := hG.add_mul_le_iterate hg1 (Nat.zero_le _)
    omega
  have hN : G (4 * G g) ≤ G^[3] g := hG.apply_le_iterate_succ h4
  have hde : Alg_102 (G (4 * G g)) z (eval_section_at_point z y W.derivative) :=
    alg_of_size_of_quotient_extension hG hT hn (by omega) (alg_111 (by omega) hy) (h_loc_9519 0).2
  have has_deriv_at_radial_eval : ∀ k ≤ G (4 * G g) + 1, Alg_102 (G^[7] g) z ((D i)^[k] y) := by
    intro k hk
    have neg_three_quarters_lt_im : a + G^[3] g + 2 ≤ G^[4] g := add_two_le_majorant_1 hG 3 g
    have h_le_8111 : G g ≤ G^[4] g := exists_bounded_nonvanishing_multiplier (m := 1) (m' := 4) (by norm_num)
    have h_le_4488 : G g ≤ a + G^[4] g := h_le_8111.trans (Nat.le_add_left _ _)
    have h_le_8537 : k + 1 ≤ a + G^[4] g := by omega
    have h5 : 4 * (G g * (k + 1) + G g + (k + 1) + 1) ≤ G^[5] g := hG.add_mul_le_iterate h_le_4488 h_le_8537
    have abv_100 : (2 * (G g + k + 1)) ^ 4 ≤ G^[6] g := hG.pow_le_span_bounded_monomials (by omega)
    have h_le_6153 : 30 * (G g + k + 1) ^ 3 ≤ (2 * (G g + k + 1)) ^ 4 := by
      have ht : 2 ≤ G g + k + 1 := by omega
      generalize G g + k + 1 = t at ht ⊢
      calc 30 * t ^ 3 ≤ 16 * t * t ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = (2 * t) ^ 4 := by ring
    have h7 : G (30 * (G g + k + 1) ^ 3) ≤ G^[7] g := hG.apply_le_iterate_succ (h_le_6153.trans abv_100)
    have hX : G g + k + 1 ≤ 30 * (G g + k + 1) ^ 3 :=
      (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
    exact alg_111 h7 (alg_of_size_of_quotient_extension hG hT hn (by omega) (alg_111 (by omega) hy) (h_loc_9519 k).1)
  have h_loc_9611 : G^[3] (G (G^[7] g * G^[7] g + G^[7] g + 2)) ≤ G^[12] g := by
    have h1 : 4 * (G^[7] g * G^[7] g + G^[7] g + G^[7] g + 1) ≤ G^[8] g :=
      hG.add_mul_le_iterate (Nat.le_add_left _ _) (Nat.le_add_left _ _)
    have h2 : G (G^[7] g * G^[7] g + G^[7] g + 2) ≤ G^[9] g := hG.apply_le_iterate_succ (by omega)
    have e : G^[3] (G^[9] g) = G^[12] g := (Function.iterate_add_apply G 3 9 g).symm
    exact (hG.mono.iterate 3 h2).trans e.le
  have h_loc_18936 : coordinate_valuation_condition (G^[7] g) O z i :=
    valuation_derivation_size_bound hG h_mem_130 hT hn hD hc hi fun x hx hs => star 12 (by norm_num) x hx (alg_111 h_loc_9611 hs)
  obtain ⟨O', h_arg_9938, hunit⟩ := h_loc_3740 K O n z i hz hc hi
  have hc' : rationals_and_tuple_mem_valuation_subring O' z := (h_arg_9938 0).1
  have step : ∀ a ∈ O, Alg_102 (G^[7] g) z a → a ∈ O' := fun a ha hs =>
    polynomial_submodule_integrality_condition.integral_derivation_condition.integral_unit_transfer h_le_5518 hz h_loc_18936 hc' hunit ha hs
  have h_mem_1530 : y ∈ O := polynomial_submodule_integrality_condition.integral_derivation_condition.monic_root_mem_valuation_ring (aeval z).toRingHom
    (fun r => polynomial_submodule_integrality_condition.integral_derivation_condition.aeval_mem_of_integral_coeffs hc r) hgen.1 (show W.eval₂ (aeval z).toRingHom y = 0 from hgen.2.1)
  have h_le_806 : ∀ k ≤ G (4 * G g) + 1, (D i)^[k] y ∈ O := by
    intro k hk
    induction k with
    | zero => exact h_mem_1530
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact star 7 (by norm_num) _ (ih (by omega)) (has_deriv_at_radial_eval k (by omega)) i
  have h_le_2548 : G g ≤ G^[7] g := exists_bounded_nonvanishing_multiplier (m := 1) (by norm_num)
  have h_mem_2010 : y ∈ O' := step y h_mem_1530 (alg_111 h_le_2548 hy)
  have h_mem_2428 : W.derivative.eval₂ (aeval z).toRingHom y ∈ O' :=
    polynomial_submodule_integrality_condition.integral_derivation_condition.eval₂_mem (aeval z).toRingHom
      (fun r => polynomial_submodule_integrality_condition.integral_derivation_condition.aeval_mem_of_integral_coeffs hc' r) W.derivative h_mem_2010
  have hquot := (h_loc_5865 K O' n (G (4 * G g)) z i _ hz (h_arg_9938 _) hde hgen.2.2.1).1 h_mem_2428
  refine ⟨O', hAD K O' n z i hzi h_arg_9938,
    h_arg_9594 K O' n (G (4 * G g)) z D i y W hT hD h_arg_9938 hgen hquot (fun k hk => step _ (h_le_806 k hk) (has_deriv_at_radial_eval k hk)),
    fun x hx => ⟨fun h_loc_13692 => step x h_loc_13692 (alg_111 (hG.le_iterate_of_growth 7 g) hx), fun hxv => ?_⟩⟩
  have hq : x / z i ∈ O := small_valuation_of_integral_derivatives hG hz hD (fun x hx hs => star 3 (by norm_num) x hx hs) hxv hx
  have hq' : x / z i ∈ O' := step _ hq (alg_111 (exists_bounded_nonvanishing_multiplier (by norm_num)) (alg_of_size_div_generator hG hz i hx))
  have hxz : x = z i * (x / z i) := by field_simp
  rw [hxz]
  exact polynomial_submodule_integrality_condition.integral_derivation_condition.valuation_mul_lt_one_of_lt_one_of_mem (h_arg_9938 0).2.1 hq'

end w_arith.LogarithmicHeights_1
