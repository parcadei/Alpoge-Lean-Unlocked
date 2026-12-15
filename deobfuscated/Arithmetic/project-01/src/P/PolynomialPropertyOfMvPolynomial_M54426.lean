import P.MvPolynomialCoordinateCondition_M29530
import P.MulMemMulWeightFiltration_M85380

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.AllDegreesForm_1
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (witt_homogeneous_scaling)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem block_constant_mem_filtration (r m q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) : (witt_block_coordinate p K r m g₀ θ v).coeff 0 ∈ weight_filtration_1 p (block_index r m) K 1 (q / p ^ m) := by
  have hu : ∀ l, (exists_universal_support_polynomial p (block_index r m) K l).coeff 0 ∈ weight_filtration_1 p (block_index r m) K 1 (1 / p ^ m) := fun l => by
    simpa using w_arith.ridout_form_condition.NaturalScalarFamilyCondition.polynomial_relation_hypothesis_3.universal_support_coeff_mem (ω := 1) m l rfl 0 (Nat.zero_le m)
  have hf : ∀ u ∈ Finset.univ.erase v, (exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.exists_common_polynomial_denominator).coeff 0 -
      C ((θ u).coeff 0) * (exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform).coeff 0 ∈ weight_filtration_1 p (block_index r m) K 1 (1 / p ^ m) :=
    fun u _ => sub_mem (hu _)
      (by simpa using mul_mem_weight_filtration_add_2 (w_arith.ridout_form_condition.NaturalScalarFamilyCondition.polynomial_relation_hypothesis_3.constant_mem_unit_weight_filtration ((θ u).coeff 0)) (hu _))
  have height_bound_prod := w_arith.ridout_form_condition.NaturalScalarFamilyCondition.polynomial_substitution_condition.prod_pow_mem_weight_filtration_1 (Finset.univ.erase v) _ (fun _ => 1) _ hf
  simp only [pow_one, Nat.cast_one, one_mul, Finset.sum_const, nsmul_eq_mul] at height_bound_prod
  rw [← WittVector.constantCoeff_apply]
  simp only [witt_block_coordinate, map_mul, map_prod, map_sub, WittVector.constantCoeff_apply, WittVector.map_coeff]
  refine w_arith.ridout_form_condition.NaturalScalarFamilyCondition.polynomial_relation_hypothesis_3.mem_weight_filtration_mono_2 ?_
    (mul_mem_weight_filtration_add_2 (w_arith.ridout_form_condition.NaturalScalarFamilyCondition.polynomial_relation_hypothesis_3.constant_mem_unit_weight_filtration (g₀.coeff 0)) height_bound_prod)
  have hcard : ((Finset.univ.erase v).card : ℝ) ≤ q := by
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  have projection_intertwines_matrix : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [zero_add, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right hcard projection_intertwines_matrix.le

theorem polynomial_property_of_mv_polynomial (hP : polynomial_degree_bound_10) (hH : weighted_filtration_membership) : multivariate_elimination_condition := by
  intro p _ K _ r m k q g₀ θ v ρ j₀ c' Y w P N₀ D Λ Γ hw hG h_loc_2631 hN h_loc_18474 hΛ hΓ hx0 hx1 h_loc_16253
  set y := witt_block_coordinate p K r m g₀ θ v with hy
  set c := y.coeff 0 ^ (m + 1) with hc
  set x : WittCoordinateLift p (Fin 2) (Pol_101 K (block_index r m)) :=
    ![WittVector.teichmuller p c * exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform,
      WittVector.map C (θ v) * (WittVector.teichmuller p c * exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform) + Y * w] with hx
  set e : WittCoordinateLift p (Fin 2) (Pol_101 K (block_index r m)) := ![0, WittVector.map C c' * witt_lift_of_constraints p K r m ρ j₀ * w] with he
  have eval_weighted_homogeneous_smul_1 : c ^ N₀ * ev K _ (binary_witt_lift_1 p K r m) P = ev K _ (x + e) P := by
    rw [← witt_homogeneous_scaling p K (exponent_vector 2 (m + 1)) _ (binary_witt_lift_1 p K r m) c N₀ P h_loc_2631]
    refine congrArg (fun f => f P) (ev_eq_of_truncate_eq (K := K) (dep := exponent_vector 2 (m + 1))
      (z := fun l => WittVector.teichmuller p c * binary_witt_lift_1 p K r m l) (z' := x + e) ?_)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, binary_witt_lift_1, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := hP p K r m q g₀ θ v w hw
      rw [hG, ← hy, ← hc] at hs
      simp only [x, e, binary_witt_lift_1, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show exponent_vector 2 (m + 1) 1 = m + 1 from rfl, hs]
      exact congrArg (WittVector.truncate (m + 1)) (by ring)
  have ten_101 : y.coeff 0 ^ (p ^ m * ((m + 1) * D)) = c ^ (p ^ m * D - N₀) * c ^ N₀ := by
    rw [← pow_add, Nat.sub_add_cancel hN, hc, ← pow_mul]
    ring_nf
  have h_loc_13721 := hH p K r m k ρ j₀ c' P x w D Λ Γ
    (w_arith.ridout_form_condition.NaturalScalarFamilyCondition.multivariate_elimination_condition.mem_weight_filtration_of_bound h_loc_2631 hN) h_loc_18474 hΛ hΓ
    (by intro i; fin_cases i; exacts [hx0, hx1]) h_loc_16253
  have h_mem_1902 : c ^ (p ^ m * D - N₀) ∈ weight_filtration_1 p (block_index r m) K 1 ((m + 1) * q * D) := by
    have h1 := pow_mem_weight_filtration_4 (pow_mem_weight_filtration_4 (block_constant_mem_filtration r m q g₀ θ v) (m + 1)) (p ^ m * D - N₀)
    refine w_arith.ridout_form_condition.NaturalScalarFamilyCondition.polynomial_relation_hypothesis_3.mem_weight_filtration_mono_2 ?_ h1
    have projection_intertwines_matrix : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have hE : ((p ^ m * D - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast Nat.sub_le _ _
    have hle_121 : ((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m ≤ D := by
      rw [div_le_iff₀ projection_intertwines_matrix]; linarith
    calc ((p ^ m * D - N₀ : ℕ) : ℝ) * ((m + 1 : ℕ) * (q / (p : ℝ) ^ m))
        = (m + 1) * q * (((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m) := by push_cast; ring
      _ ≤ (m + 1) * q * D := mul_le_mul_of_nonneg_left hle_121 (by positivity)
  have hmul := w_arith.ridout_form_condition.NaturalScalarFamilyCondition.multivariate_elimination_condition.mul_mem_mul_weight_filtration h_mem_1902 h_loc_13721
  have heq : ((Λ + Γ + (m + 1) * q) * D : ℝ) = (Λ + Γ) * D + (m + 1) * q * D := by ring
  rw [heq, ten_101, mul_assoc (c ^ (p ^ m * D - N₀)), eval_weighted_homogeneous_smul_1, ← mul_sub]
  exact hmul

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
