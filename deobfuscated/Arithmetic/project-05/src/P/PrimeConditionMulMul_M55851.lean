module

public import P.DiagonalBound_M89310
public import P.IntegralCoefficientBounds_M81963
public import P.PrimeDvdOfSquarefreeMulSquare_M72708
public import P.NumberFieldIntegralityEstimate_M60472
public import P.IntegerPolynomialCondition_M43464

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

open Polynomial w_arith.V.EffectiveForm_1

private theorem prime_condition_mul_mul {c a b m : ℤ} (h : arithmetic_parameter_condition_3 c m) :
    arithmetic_parameter_condition_3 (c * a * b) m := fun p hp projection_intertwines_matrix h_loc_2611 =>
  h p hp projection_intertwines_matrix fun hpc => h_loc_2611 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpc _) _)

private theorem separable_comp_affine {K : Type*} [Field K] {g : K[X]} (hg : g.Separable)
    (a : K) {b : K} (hb : b ≠ 0) : (g.comp (C a + C b * X)).Separable := by
  rw [Polynomial.Separable, derivative_comp]
  have h : IsCoprime (g.comp (C a + C b * X)) ((derivative g).comp (C a + C b * X)) :=
    IsCoprime.map hg (compRingHom (C a + C b * X))
  have hu : IsUnit (derivative (C a + C b * X)) := by simpa using hb
  exact ((isCoprime_mul_unit_left_left hu _ _).2 h.symm).symm

private theorem polynomial_bound_of_discriminant_lift {G G' : ℕ → ℕ} (hG : Lift G G') (h_loc_22908 : uniform_solution_bound G) :
    auxiliary_polynomial_bound_condition G' := by
  intro r hr f pairing_sub_left hfd hsq
  have h_le_5658 : G r ≤ G' r := hG.le (i := 1) (by simp) (by norm_num)
  have h_mem_1104 : r < G' r := (hG.1.weight_lt_of_boundary_bound r).trans_le h_le_5658
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hfd
    omega
  obtain ⟨c, s, g, hc, hs, hg, rfl⟩ := intermediate_field_valuation_extension_condition.integral_coefficient_bounds f eq_zero_of_rat_mul_integral
  have hc0 : c ≠ 0 := hc.ne_zero
  have hu : (c : ℚ) * s ^ 2 ≠ 0 := mul_ne_zero (by exact_mod_cast hc0) (pow_ne_zero _ hs)
  have hgd : g.natDegree = r := by
    rwa [natDegree_C_mul hu, natDegree_map_eq_of_injective (RingHom.injective_int _)] at hfd
  have hgs : (g.map (Int.castRingHom ℚ)).Separable := pairing_sub_left.of_mul_right
  have h_mem_673 (n : ℕ) (hn : n < G' r) : IsSquare (c * g.eval (n : ℤ)) := by
    obtain ⟨y, hy⟩ := hsq n hn
    rw [← Rat.isSquare_intCast_iff]
    refine ⟨y / s, ?_⟩
    rw [eval_mul, eval_C, ← Int.cast_natCast, eval_intCast_map, eq_intCast] at hy
    push_cast
    field_simp
    linear_combination hy
  have h_loc_16502 : c ∣ (r.factorial : ℤ) :=
    intermediate_field_valuation_extension_condition.dedekind_number_field_bound_9 r (G' r) c g hc hg hgd.le h_mem_1104 h_mem_673
  refine h_loc_22908 r g c hg (by omega) hgd.le
    (intermediate_field_valuation_extension_condition.integer_polynomial_condition g (by omega) hgs) hc0 h_loc_16502 fun i hi => ?_
  by_cases hgi : g.eval (i : ℤ) = 0
  · exact Or.inl hgi
  · exact Or.inr (prime_condition_mul_mul
      (intermediate_field_valuation_extension_condition.number_field_integrality_estimate_1 c _ hgi (h_mem_673 i (by omega))))

theorem number_field_polynomial_criterion_7 : number_field_polynomial_criterion_21 := by
  intro G G' hG h_loc_22908
  have hsq := polynomial_bound_of_discriminant_lift hG h_loc_22908
  refine ⟨hsq, fun g hg exists_weighted_homogeneous_monic_relation a b hb com_102 => hsq 3 (by norm_num) _ (separable_comp_affine hg a hb)
    ?_ fun i hi => by simpa [eval_comp] using com_102 i hi⟩
  rw [natDegree_comp, exists_weighted_homogeneous_monic_relation, mul_eq_left₀ (by norm_num)]
  compute_degree!

end Corollaries_1.NumberFieldPolynomials_4
