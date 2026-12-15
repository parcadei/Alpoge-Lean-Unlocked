import P.ExistsValuationAdaptedCoordinates_M44884
import P.PolynomialBoundHypothesisHolds_M81073
import P.DifferentialBasisOfUnitDet_M97488

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1 w_arith.dyadic_derivation_condition

namespace w_arith.is_rational_affine_slice.BivariateSpecialization

theorem valuation_coordinates_single_variable (f w g : RatFunc ℚ) (hw : w ≠ 0) (hg : g ≠ 0)
    (hD : KaehlerDifferential.D ℚ (RatFunc ℚ) w = g • KaehlerDifferential.D ℚ (RatFunc ℚ) RatFunc.X) :
    exists_joint_modular_model ℚ 2 exists_valuation_adapted_coordinates f = (f * w ^ 2 / g ^ 2 / ∏ _e : Fin 2, ∏ _i : Fin 1, w) •
      (PiTensorProduct.tprod (RatFunc ℚ) fun _ : Fin 2 => wedgeD_1 ℚ 1 fun _ : Fin 1 => w :
        PluriForm_1 ℚ (RatFunc ℚ) 1 2) := by
  have h1 : wedgeD_1 ℚ 1 (fun _ : Fin 1 => w) = g • wedgeD_1 ℚ 1 exists_valuation_adapted_coordinates := by
    have := (exteriorPower.ιMulti (RatFunc ℚ) 1 (M := Ω[RatFunc ℚ⁄ℚ])).map_smul_univ (fun _ => g)
      (fun _ => KaehlerDifferential.D ℚ (RatFunc ℚ) RatFunc.X)
    simpa [wedgeD_1, exists_valuation_adapted_coordinates, hD] using this
  have h2 := (PiTensorProduct.tprod (RatFunc ℚ) (s := fun _ : Fin 2 => ⋀[RatFunc ℚ]^1 (Ω[RatFunc ℚ⁄ℚ]))).map_smul_univ
    (fun _ => g) (fun _ => wedgeD_1 ℚ 1 exists_valuation_adapted_coordinates)
  rw [h1, exists_joint_modular_model, h2, smul_smul]
  congr 1
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp

theorem valuation_eq_one_of_off_boundary {L : Type} [Field L] (O : ValuationSubring L) {a b : L} (ha : a ∈ O) (hb : b ∈ O)
    (hab : a * b = 1) : O.valuation a = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff _).2 ha) ?_
  calc 1 = O.valuation a * O.valuation b := by rw [← map_mul, hab, map_one]
    _ ≤ O.valuation a * 1 := by gcongr; exact (O.valuation_le_one_iff _).2 hb
    _ = O.valuation a := mul_one _

theorem integral_monic_relation_of_mem (O : ValuationSubring (RatFunc ℚ)) (hX : RatFunc.X ∈ O) :
    branched_equations.IntegralMonicRelation O (0 : Fin 1) rational_parameter_function := by
  refine ⟨0, (0 : Fin 1), fun i => ?_, ?_, fun _ => le_rfl⟩
  · fin_cases i
    · simp [exists_branched_fibers_and_pullback]
    · simpa [exists_branched_fibers_and_pullback] using hX
  · show O.valuation rational_parameter_function = O.valuation (aeval exists_branched_fibers_and_pullback.x rational_bivariate_polynomial / exists_branched_fibers_and_pullback.x 0 ^ 6)
    rw [aeval_branched_fiber_polynomial, exists_branched_fibers_and_pullback.x_zero, one_pow, div_one]

theorem valuation_differential_bound (O : ValuationSubring (RatFunc ℚ)) (f w g : RatFunc ℚ) (l : Option (Fin 1)) (hw : w ≠ 0)
    (hg : g ≠ 0)
    (hD : KaehlerDifferential.D ℚ (RatFunc ℚ) w = g • KaehlerDifferential.D ℚ (RatFunc ℚ) RatFunc.X)
    (hl : l.elim (O.valuation w = 1) fun j => branched_equations.IntegralMonicRelation O j w)
    (wed_100 : O.valuation (f * w ^ 2 / g ^ 2) ^ 2 ≤ ∏ _e : Fin 2, ∏ _i : Fin 1, O.valuation w ^ l.elim 0 branched_equations.weight) :
    branched_equations.plane_parametrization_condition O (exists_joint_modular_model ℚ 2 exists_valuation_adapted_coordinates f) := by
  refine ⟨1, fun _ => f * w ^ 2 / g ^ 2, fun _ _ _ => w, fun _ _ _ => l, fun _ _ _ => ?_, fun _ => wed_100, ?_⟩
  · cases l with
    | none => exact hl
    | some j => exact Or.inl hl
  · rw [Fin.sum_univ_one]
    exact valuation_coordinates_single_variable f w g hw hg hD

theorem plane_parametrization_of_vanishing (i : Fin 2) (O : ValuationSubring (RatFunc ℚ))
    (hO : ∀ a : ℚ, algebraMap ℚ (RatFunc ℚ) a ∈ O) :
    branched_equations.plane_parametrization_condition O (exists_joint_modular_model ℚ 2 exists_valuation_adapted_coordinates (coeff i)) := by
  have hi : (i : ℕ) ≤ 1 := Nat.lt_succ_iff.1 i.2
  have hs : O.valuation rational_parameter_function ≠ 0 := (Valuation.ne_zero_iff _).2 rational_constant_ne_zero
  by_cases hX : RatFunc.X ∈ O
  · by_cases hX1 : O.valuation RatFunc.X = 1
    · have abv_100 : O.valuation (6 : RatFunc ℚ) = 1 := by
        refine valuation_eq_one_of_off_boundary O (b := algebraMap ℚ (RatFunc ℚ) 6⁻¹) ?_ (hO _) ?_
        · simp
        · simp
      refine valuation_differential_bound O _ rational_parameter_function (6 * RatFunc.X ^ 5) (some 0) rational_constant_ne_zero
        (mul_ne_zero (by norm_num) (pow_ne_zero _ RatFunc.X_ne_zero)) ?_ (integral_monic_relation_of_mem O hX) ?_
      · rw [rational_parameter_function, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero, ← smul_assoc,
          nsmul_eq_mul]
        norm_num
      · simp [coeff, branched_equations, map_mul, map_div₀, map_pow, hX1, abv_100]
        rw [sq (O.valuation rational_parameter_function), ← mul_assoc, inv_mul_cancel₀ hs, one_mul, sq]
    · have hlt : O.valuation RatFunc.X < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hX) hX1
      have hw := Valuation.map_one_add_of_lt _ hlt
      refine valuation_differential_bound O _ (1 + RatFunc.X) 1 none ((Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero))
        one_ne_zero (by simp) hw ?_
      have abv_100 : O.valuation (RatFunc.X ^ 6) < O.valuation 1 := by
        rw [map_pow, map_one]
        exact pow_lt_one₀ zero_le hlt (by norm_num)
      have hs1 : O.valuation rational_parameter_function = 1 := by
        rw [rational_parameter_function, Valuation.map_sub_eq_of_lt_right _ abv_100, map_one]
      simp [coeff, map_mul, map_div₀, map_pow, hw, hs1]
      exact pow_le_one₀ zero_le (pow_le_one₀ zero_le hlt.le)
  · have hgt : 1 < O.valuation RatFunc.X := lt_of_not_ge fun h => hX ((O.valuation_le_one_iff _).1 h)
    have hinv : O.valuation RatFunc.X⁻¹ < 1 := by
      rw [map_inv₀]
      exact (inv_lt_one₀ (zero_lt_one.trans hgt)).2 hgt
    have hw := Valuation.map_one_add_of_lt _ hinv
    refine valuation_differential_bound O _ (1 + RatFunc.X⁻¹) (-RatFunc.X⁻¹ ^ 2) none
      ((Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero)) (by simp [RatFunc.X_ne_zero])
      (by simp [Derivation.leibniz_inv]) hw ?_
    have abv_100 : O.valuation 1 < O.valuation (RatFunc.X ^ 6) := by
      rw [map_pow, map_one]
      exact one_lt_pow₀ hgt (by norm_num)
    have h_lt_1280 : O.valuation rational_parameter_function = O.valuation RatFunc.X ^ 6 := by
      rw [rational_parameter_function, Valuation.map_sub_eq_of_lt_left _ abv_100, map_pow]
    simp [coeff, map_mul, map_div₀, map_pow, hw, h_lt_1280]
    refine pow_le_one₀ zero_le ?_
    rw [div_mul_eq_mul_div, ← pow_mul, ← pow_add, div_le_one₀ (pow_pos (zero_lt_one.trans hgt) _)]
    exact pow_le_pow_right₀ hgt.le (by omega)

theorem projective_pair_condition : branched_equations.projective_tuple_condition_1 2 exists_valuation_adapted_coordinates coeff := by
  have hind : AlgebraicIndependent ℚ exists_valuation_adapted_coordinates :=
    algebraicIndependent_unique_type_iff.2 (RatFunc.transcendental_X (K := ℚ))
  obtain ⟨D, hD⟩ := ValuationIdeals.differential_basis_of_unit_det exists_valuation_adapted_coordinates hind
  refine ⟨one_pos, ⟨fun h => ?_, exists_valuation_adapted_coordinates, hind, fun i => ?_⟩, fun i O hO => plane_parametrization_of_vanishing i O hO⟩
  · have := congrArg (PolynomialIndependence.evaluate_pluriform 2 D) h
    simp [exists_joint_modular_model, PolynomialIndependence.tensor_wedge_eval_eq_prod, PolynomialIndependence.wedge_eval_eq_det, hD, coeff, rational_constant_ne_zero] at this
  · fin_cases i
    simp [exists_joint_modular_model, coeff, exists_valuation_adapted_coordinates, smul_smul, div_eq_mul_inv]

end w_arith.is_rational_affine_slice.BivariateSpecialization
