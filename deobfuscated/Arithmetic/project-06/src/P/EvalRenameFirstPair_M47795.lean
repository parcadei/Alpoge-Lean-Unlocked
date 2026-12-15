import P.ShiftedPolynomialRelations_M75211
import P.PadicInvNormLeOfDvd_M01568
import P.ExistsSmallPrincipalMultiple_M79669

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
open NumberField Module MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1
open Ari_102.Pri_101.PrimeSupport_2 (ex)

private theorem eval_rename_first_pair {R : Type} [CommRing R] {r : ℕ} (z : polynomial_parameter_space_1 r → R)
    (P : MvPolynomial (Fin 2) R) :
    eval z (rename ![(.inl 0 : polynomial_parameter_space_1 r), .inl 1] P) = eval ![z (.inl 0), z (.inl 1)] P := by
  have hz : z ∘ ![(.inl 0 : polynomial_parameter_space_1 r), .inl 1] = ![z (.inl 0), z (.inl 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [eval_rename, hz]

private theorem one_le_place_product {F : Type} [Field F] [NumberField F] {n : ℕ} (x : 𝓞 F) (u : Fin n → 𝓞 F)
    (K : ℕ) (e : Fin n → ℕ) (w : InfinitePlace F) (hx : 1 ≤ w (x : F)) (hu : ∀ i, 1 ≤ w (u i : F)) :
    1 ≤ w ((x ^ K * ∏ i, u i ^ e i : 𝓞 F) : F) := by
  push_cast
  rw [map_mul, map_pow, map_prod]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx)
    (Finset.one_le_prod₀ fun i _ => by rw [map_pow]; exact one_le_pow₀ (hu i))

private theorem lower_bound_log_residue_norm (hL : shifted_number_field_polynomial_relation) {F : Type} [Field F] [NumberField F] (x : 𝓞 F)
    (hx : x ≠ 0) (c : ℝ) (hc : ∀ w : InfinitePlace F, c ≤ Real.log (w (x : F))) : c ≤ log_residue_norm x := by
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx
  have hpos : ∀ w : InfinitePlace F, 0 < w (x : F) := fun w => w.pos_iff.mpr hxF
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have exh_100 : Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) := by
    rw [hnorm, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
    simp [Real.log_pow]
  have hsum : finrank ℚ F * c ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hc w) (Nat.cast_nonneg _)
  have key := (hL F x x hx hx).2.2.2.2
  rw [exh_100] at key
  nlinarith

theorem polynomial_estimate_of_bezout : ∀ (_ : shifted_polynomial_field_degree_condition) (_ : shifted_number_field_polynomial_relation) (_ : arithmetic_degree_condition_1) (_ : shifted_relation_arithmetic_condition)
    (_ : arithmetic_polynomial_bound_7) (_ : small_bezout_coefficients) (_ : bounded_bezout_relation), arithmetic_height_condition_7 := by
  intro _ hL hP hN hU hS hB F _ _ q r K G H a b hr hG hH h_loc_16179 hb hab hh
  obtain ⟨j, x, y, hj, -, -, hlead, hY, hw, h_le_2154, h_loc_8379, hnorm, h_loc_2689, h_loc_1568, h_loc_24145⟩ :=
    hP F q G H a b hG hH h_loc_16179 hb hab hh
  set Y := eval ![x, y] (binary_polynomial_component j G) with h_loc_21456
  obtain ⟨β, ζ, s₀, h_loc_2070, hs₀, h_arg_11668, h_le_2146, h_arg_13311⟩ := hN F r (by omega) Y hY
  obtain ⟨u, n₀, y', hn₀, hu0, hfac, h_arg_14066, h_loc_19888, hlu, h_arg_2491, h_loc_4271, hwu⟩ := hU F r hr Y hY
  set ψ := ∏ i, u i ^ (ex r i - 1)
  have hx0 : x ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have hxF : (x : F) ≠ 0 := w.pos_iff.mp (lt_of_lt_of_le one_pos (hw w).1)
    exact fun h => hxF (by rw [h]; exact_mod_cast rfl)
  have h_ne_zero_999 : ψ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu0 i)
  have h_le_170 : x ^ K * ψ ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) h_ne_zero_999
  have h_loc_16884 : ∀ w : InfinitePlace F, 1 ≤ w ((x ^ K * ψ : 𝓞 F) : F) := fun w =>
    one_le_place_product x u K _ w (hw w).1 fun i => hwu w i
  obtain ⟨ζ', ρ', hsplit, h_arg_6330, h_arg_7982⟩ := hS F β ζ s₀ (x ^ K * ψ) h_loc_2070 h_le_170 h_loc_16884
  obtain ⟨s', t', M, h_loc_9115, first_period_eq, h_le_912, hlt', h_loc_2276⟩ := hB F x y hx0 (fun w => (hw w).1) hnorm
  have h_loc_23286 : AbcStatement_1.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ log_residue_norm x :=
    lower_bound_log_residue_norm hL x hx0 _ fun w => (hw w).2
  have hlφ : log_residue_norm (x ^ K * ψ) = K * log_residue_norm x + log_residue_norm ψ := by
    rw [(hL F (x ^ K) ψ (pow_ne_zero _ hx0) h_ne_zero_999).2.2.1, (hL F x x hx0 hx0).2.2.2.1 K]
  have h_le_2411 : lie_hom_of_commutator (x ^ K * ψ) ≤ K * lie_hom_of_commutator x + lie_hom_of_commutator ψ := by
    linarith [(w_arith.F.integral_extension_condition_holds_2 F (x ^ K) ψ).1, w_arith.F.height_pow_le_3 w_arith.F.integral_extension_condition_holds_2 x K]
  refine ⟨j, Sum.elim ![x, y, β, Y * ζ ^ r, ζ', ρ', y', x ^ K * ψ, s', t'] u, s₀, n₀, M, ?_⟩
  refine
    { rel := ?_
      shift := hj
      lead := hlead
      value_ne_zero_iff_is_unit_at := hY
      ne := ⟨hs₀, hn₀, first_period_eq, hx0, h_le_170⟩
      coeff := h_loc_24145
      const := ⟨h_arg_11668, h_arg_14066, h_le_912⟩
      value := h_loc_2689
      point := ⟨h_le_2154, h_loc_8379, h_loc_23286⟩
      unit := ⟨h_le_2146, h_arg_13311⟩
      local_exponent_sum_sub_correction := ?_
      arithmetic_polynomial_spec := ?_
      sizes := ⟨h_arg_6330, (by linarith : lie_hom_of_commutator ρ' ≤ lie_hom_of_commutator β + 3 * number_field_height_constant_1 F), h_loc_19888, h_loc_2276, hlt', hlu⟩ }
  · intro i
    fin_cases i <;>
      simp only [witt_lift_of_bivariate_polynomial, eval_rename_first_pair, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, map_add,
        map_pow, map_prod, eval_C, eval_X, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue] <;>
      try simp only [← h_loc_21456]
    · rw [← h_loc_2070]; ring
    · exact sub_eq_zero.mpr hfac
    · exact sub_eq_zero.mpr hsplit
    · exact sub_self _
    · exact sub_eq_zero.mpr h_loc_9115
  · show K * log_residue_norm x + ((1 - 2 / (r : ℝ)) * log_residue_norm Y - local_polynomial_height_1 q G a b - number_field_height_constant_1 F) ≤
      log_residue_norm (x ^ K * ψ)
    rw [hlφ]
    linarith
  · show lie_hom_of_commutator (x ^ K * ψ) ≤ K * lie_hom_of_commutator x + log_residue_norm Y + r ^ 4 * number_field_height_constant_1 F
    linarith

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
