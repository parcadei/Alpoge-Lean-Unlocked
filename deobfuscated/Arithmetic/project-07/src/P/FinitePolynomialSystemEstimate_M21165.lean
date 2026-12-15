module
public import P.ModelLiftingPrinciples_M50596

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.SectorPacking_1
open MvPolynomial w_arith.Deduction_1.BinaryValues_1

private theorem total_degree_aeval_linear_le_1 (L : Fin 2 → BinaryPolynomial_1) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (g : BinaryPolynomial_1) : (aeval L g).totalDegree ≤ g.totalDegree := by
  conv_lhs => rw [g.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hm)
  refine Finset.sum_le_sum fun i _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (m i) (hL i)

private def finite_polynomial_system_estimate (a b : ℚ) : BinaryPolynomial_1 →ₐ[ℚ] BinaryPolynomial_1 := aeval ![C a⁻¹ * (X 0 + C b * X 1), X 1]

private def binary_affine_substitution_1 (a b : ℚ) : BinaryPolynomial_1 →ₐ[ℚ] BinaryPolynomial_1 := aeval ![C a * X 0 - C b * X 1, X 1]

private theorem inverse_substitution_comp {a b : ℚ} (ha : a ≠ 0) :
    (binary_affine_substitution_1 a b).comp (finite_polynomial_system_estimate a b) = AlgHom.id ℚ BinaryPolynomial_1 := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp [finite_polynomial_system_estimate, binary_affine_substitution_1, ← C_mul, ← mul_assoc, ha]
  · simp [finite_polynomial_system_estimate, binary_affine_substitution_1]

private theorem shear_inverse_comp {a b : ℚ} (ha : a ≠ 0) :
    (finite_polynomial_system_estimate a b).comp (binary_affine_substitution_1 a b) = AlgHom.id ℚ BinaryPolynomial_1 := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp [finite_polynomial_system_estimate, binary_affine_substitution_1]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]
    ring
  · simp [finite_polynomial_system_estimate, binary_affine_substitution_1]

private theorem shear_coordinates_degree_le_one (a b : ℚ) (i : Fin 2) :
    (![C a * X 0 - C b * X 1, X 1] i : BinaryPolynomial_1).totalDegree ≤ 1 := by
  fin_cases i
  · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp))
      ((totalDegree_mul _ _).trans (by simp)))
  · simp

theorem signed_polynomial_value_condition_holds : signed_polynomial_value_condition := by
  intro hT hM f q hq exists_weighted_homogeneous_monic_relation
  set a : ℚ := (q.num : ℚ) with h_arg_1638
  set b : ℚ := (q.den : ℚ) with h_arg_11181
  have ha : 0 < a := by rw [h_arg_1638]; exact_mod_cast Rat.num_pos.mpr hq
  have hb : 0 < b := by rw [h_arg_11181]; exact_mod_cast q.den_pos
  have h_loc_6355 : q = a / b := (Rat.num_div_den q).symm
  let σ : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1 := AlgEquiv.ofAlgHom (finite_polynomial_system_estimate a b) (binary_affine_substitution_1 a b)
    (shear_inverse_comp ha.ne') (inverse_substitution_comp ha.ne')
  have mat_106 : ∀ z, energy_gap_le_perturbed_norm_sq σ z = (a⁻¹ * (z.1 + b * z.2), z.2) := by
    intro z
    simp [σ, energy_gap_le_perturbed_norm_sq, ev, finite_polynomial_system_estimate]
  have h0 : energy_gap_le_perturbed_norm_sq σ 0 = 0 := by rw [mat_106]; simp
  have hpre : energy_gap_le_perturbed_norm_sq σ ⁻¹' rational_pair_locus q = admissible_support_index := by
    ext z
    simp only [Set.mem_preimage, mat_106, rational_pair_locus, admissible_support_index, Set.mem_ofPred_eq]
    have key : ((z.2 : ℝ) ≤ (q : ℝ) * ((a⁻¹ * (z.1 + b * z.2) : ℚ) : ℝ)) ↔ 0 ≤ z.1 := by
      rw [← Rat.cast_mul, Rat.cast_le, h_loc_6355]
      have e : a / b * (a⁻¹ * (z.1 + b * z.2)) = z.1 / b + z.2 := by
        field_simp
      rw [e, le_add_iff_nonneg_left]
      exact ⟨fun h => by simpa [hb.ne'] using mul_nonneg h hb.le, fun h => div_nonneg h hb.le⟩
    rw [key]
    tauto
  have hsurj : Function.Surjective (energy_gap_le_perturbed_norm_sq σ) := (hT σ f admissible_support_index h0).2.1.2
  have h_loc_2541 : energy_gap_le_perturbed_norm_sq σ '' admissible_support_index = rational_pair_locus q := by rw [← hpre, Set.image_preimage_eq _ hsurj]
  have hint : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ,
      energy_gap_le_perturbed_norm_sq σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
    intro z
    refine ⟨(q.num * z.1 - q.den * z.2, z.2), ?_⟩
    rw [mat_106]
    ext
    · simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, h_arg_1638, h_arg_11181]
      field_simp
      ring
    · rfl
  have h_le_2070 : 3 ≤ (σ f).totalDegree := by
    refine exists_weighted_homogeneous_monic_relation.trans ?_
    calc f.totalDegree = (binary_affine_substitution_1 a b (finite_polynomial_system_estimate a b f)).totalDegree := by
          rw [← AlgHom.comp_apply, inverse_substitution_comp ha.ne', AlgHom.id_apply]
      _ ≤ (finite_polynomial_system_estimate a b f).totalDegree :=
          total_degree_aeval_linear_le_1 _ (shear_coordinates_degree_le_one a b) _
  rcases hM (σ f) h_le_2070 with h | h
  · left
    rw [← h_loc_2541]
    exact (hT σ f admissible_support_index h0).2.2.2.2.2.2 hint h
  · right
    exact (hT σ f (rational_pair_locus q) h0).2.2.2.2.2.1 (by rwa [hpre])

end w_arith.Deduction_1.SectorPacking_1
