module

public import P.UniformizationOfCompatibility_M82972
public import P.EntropyLeLogCardOfLoc_M03106

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.AuxiliaryParameterBounds

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B} {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ}
  (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1)

theorem joint_observable_norm_sq_bound {X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q} {SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'}
    (h : R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses) (hQq : ((Q : ℝ) ^ R.r') ≤ GeneratedFunctionAlgebra.q) :
    isi_100 (R.joint_observable_filtration X SiegelGeometryCoreHypotheses) ^ 2 ≤ ((GeneratedFunctionAlgebra.I : ℝ) + Fintype.card R.FinitePadicDifferentialData) * Fintype.card GeneratedFunctionAlgebra.w.D * Real.log GeneratedFunctionAlgebra.q := by
  have := GeneratedFunctionAlgebra.modulus_ne_zero
  have hQ : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.q_prime.ne_zero⟩
  have hL := R.transcendence_basis_mod_bound h
  rw [show R.joint_observable_filtration X SiegelGeometryCoreHypotheses = witt_lift_matrix_condition GeneratedFunctionAlgebra.w.W _ from rfl, local_value_sq_eq hL]
  refine le_trans (com_125.entropy_le_log_card_of_loc hL) ?_
  simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  push_cast
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ GeneratedFunctionAlgebra.q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_loc_3705 : (0 : ℝ) < (Q : ℝ) ^ R.r' := pow_pos (by exact_mod_cast R.q_prime.pos) _
  have hlq : 0 ≤ Real.log GeneratedFunctionAlgebra.q := Real.log_nonneg tangent_size_one_of_height_axioms
  have h_le_4437 : Real.log ((Q : ℝ) ^ R.r') ≤ Real.log GeneratedFunctionAlgebra.q := Real.log_le_log h_loc_3705 hQq
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  simp only [Real.log_pow] at h_le_4437 ⊢
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card GeneratedFunctionAlgebra.w.D), Nat.cast_nonneg (α := ℝ) GeneratedFunctionAlgebra.I,
    Nat.cast_nonneg (α := ℝ) (Fintype.card R.FinitePadicDifferentialData),
    mul_le_mul_of_nonneg_left h_le_4437 (mul_nonneg (Nat.cast_nonneg (α := ℝ) GeneratedFunctionAlgebra.I) (Nat.cast_nonneg (α := ℝ) (Fintype.card GeneratedFunctionAlgebra.w.D)))]

theorem growth_le_of_power_bound {k : ℝ} (hk : 0 ≤ k) (hx : 1 ≤ GeneratedFunctionAlgebra.x) (hq : (R.q₀ : ℝ) ≤ 2 * GeneratedFunctionAlgebra.x ^ k) :
    (R.exists_denominator_dual_derivation_basis : ℝ) ≤ 2 * k * GeneratedFunctionAlgebra.x + 4 := by
  have hη : 0 < GeneratedFunctionAlgebra.η := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) GeneratedFunctionAlgebra.log_bound_6
  have eq_zero_of_rat_mul_integral : 0 < R.exists_integral_tuple_of_valuation_bound := div_pos hη (by exact_mod_cast R.initial_bound_pos_1)
  have hf1 : R.exists_integral_tuple_of_valuation_bound ≤ 1 / 50 := by
    have abv_100 : GeneratedFunctionAlgebra.x ^ (-6 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    have := R.eta_div_le
    have : GeneratedFunctionAlgebra.η * GeneratedFunctionAlgebra.x ^ (-6 : ℝ) ≤ GeneratedFunctionAlgebra.η := mul_le_of_le_one_right hη.le abv_100
    show GeneratedFunctionAlgebra.η / R.M₀ ≤ 1 / 50
    linarith [GeneratedFunctionAlgebra.scale_eq_4]
  have hW : 1 / 2 ≤ R.exists_integral_tuple_of_valuation_bound * integrability_cutoff R.exists_integral_tuple_of_valuation_bound := by
    have h1 : Real.log 2 / R.exists_integral_tuple_of_valuation_bound - 1 < integrability_cutoff R.exists_integral_tuple_of_valuation_bound := Nat.sub_one_lt_floor _
    have h2 : R.exists_integral_tuple_of_valuation_bound * (Real.log 2 / R.exists_integral_tuple_of_valuation_bound - 1) = Real.log 2 - R.exists_integral_tuple_of_valuation_bound := by field_simp
    have h3 := Real.log_two_gt_d9
    nlinarith
  have tan_101 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.base_prime.one_lt.le
  have h_loc_20222 : 0 ≤ R.section_induced_morphism := Real.log_nonneg tan_101
  have h_le_3520 : R.section_induced_morphism ≤ 1 + k * GeneratedFunctionAlgebra.x := by
    have hxk : 0 < GeneratedFunctionAlgebra.x ^ k := Real.rpow_pos_of_pos (by linarith) _
    have h1 : R.section_induced_morphism ≤ Real.log (2 * GeneratedFunctionAlgebra.x ^ k) := Real.log_le_log (by linarith) hq
    rw [Real.log_mul (by norm_num) hxk.ne', Real.log_rpow (by linarith)] at h1
    have h2 : Real.log GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hy : R.section_induced_morphism / (R.exists_integral_tuple_of_valuation_bound * integrability_cutoff R.exists_integral_tuple_of_valuation_bound) ≤ 2 * R.section_induced_morphism := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hc := Nat.ceil_lt_add_one (show 0 ≤ R.section_induced_morphism / (R.exists_integral_tuple_of_valuation_bound * integrability_cutoff R.exists_integral_tuple_of_valuation_bound) from div_nonneg h_loc_20222 (by linarith))
  show ((⌈R.section_induced_morphism / (R.exists_integral_tuple_of_valuation_bound * integrability_cutoff R.exists_integral_tuple_of_valuation_bound)⌉₊ + 1 : ℕ) : ℝ) ≤ _
  push_cast
  linarith

theorem degree_le_index_mul_scale : (GeneratedFunctionAlgebra.N : ℝ) ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin GeneratedFunctionAlgebra.N)))
    (t := (Finset.univ : Finset (Fin GeneratedFunctionAlgebra.I))) (f := GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  push_cast
  calc (∑ b : Fin GeneratedFunctionAlgebra.I, ((Finset.univ.filter fun ν => GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν = b).card : ℝ)) ≤ ∑ _b : Fin GeneratedFunctionAlgebra.I, GeneratedFunctionAlgebra.x :=
        Finset.sum_le_sum fun b _ => GeneratedFunctionAlgebra.fiber_card_le_1 b
    _ = GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x := by simp

end ExtendedRiemannHypothesis_1.AuxiliaryParameterBounds
