module
public import P.FiniteFieldConditionOfPolynomialData_M50270
public import P.AevalScaledAlgebraMapOfHomogeneous_M67321

@[expose] public section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open MvPolynomial w_arith.number_field_valuation_condition_1 TensorProduct valuation_level_condition

variable {B K ι T : Type} [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
  {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι)

private theorem tensor_eval_identity {m : ℕ} {G : MvPolynomial ι B} (hG : G.IsHomogeneous m) :
    aeval (fun a => (tensor_coordinate_unit_1 B T hy o a : T ⊗[B] witt_transform_of_linear_independent B y)) (map (algebraMap B T) G) =
      1 ⊗ₜ coordinate_estimate_map B y o m ⟨aeval y G, cutoff_iff_coeff_degree.2 ⟨G, hG, rfl⟩⟩ := by
  rw [aeval_map_algebraMap, ← Algebra.TensorProduct.includeRight_apply (R := B) (A := T)]
  refine ((comp_aeval_apply (f := fun a => (coordinate_ratio_unit B hy o a : witt_transform_of_linear_independent B y)) _ G).symm.trans ?_)
  congr 1
  refine Subtype.ext ?_
  rw [← Subalgebra.coe_val, comp_aeval_apply]
  change aeval (fun a => y a / y o) G = aeval y G / y o ^ m
  simp_rw [div_eq_inv_mul, aeval_scaled_algebra_map_of_homogeneous hG, inv_pow]

private theorem exists_polynomial_aeval_tensor (m : ℕ) (z : T ⊗[B] witt_transform_of_linear_independent B y) :
    z ∈ LinearMap.range ((coordinate_estimate_map B y o m).baseChange T) ↔ ∃ G : MvPolynomial ι T,
      G.IsHomogeneous m ∧ aeval (fun a => (tensor_coordinate_unit_1 B T hy o a : T ⊗[B] witt_transform_of_linear_independent B y)) G = z := by
  constructor
  · rintro ⟨w, rfl⟩
    induction w using TensorProduct.inductionOn with
    | tmul t s =>
      obtain ⟨_, hs⟩ := s
      obtain ⟨G, hG, rfl⟩ := cutoff_iff_coeff_degree.1 hs
      refine ⟨C t * map (algebraMap B T) G, (hG.map _).C_mul t, ?_⟩
      rw [map_mul, aeval_C, tensor_eval_identity hy o hG, LinearMap.baseChange_tmul,
        ← Algebra.smul_def, smul_tmul', smul_eq_mul, mul_one]
    | add w w' hw hw' =>
      obtain ⟨G, hG, h_loc_2234⟩ := hw
      obtain ⟨G', hG', h_loc_19697⟩ := hw'
      exact ⟨G + G', hG.add hG', by rw [map_add, h_loc_2234, h_loc_19697, map_add]⟩
  · rintro ⟨G, hG, rfl⟩
    rw [G.as_sum, map_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hm : (monomial d (1 : B)).IsHomogeneous m := isHomogeneous_monomial 1 <| by
      rw [Finsupp.degree_eq_weight_one]
      exact hG (mem_support_iff.1 hd)
    rw [← mul_one (G.coeff d), ← C_mul_monomial, map_mul, aeval_C, ← map_one (algebraMap B T),
      ← map_monomial, tensor_eval_identity hy o hm, ← Algebra.smul_def, smul_tmul', smul_eq_mul,
      mul_one, ← LinearMap.baseChange_tmul]
    exact LinearMap.mem_range_self _ _

theorem polynomial_system_bound_4 : polynomial_generation_condition_5 := by
  intro B K ι T _ _ _ _ _ y hy o m z
  refine ⟨exists_polynomial_aeval_tensor hy o m z, fun hz c => ?_⟩
  obtain ⟨G, hG, rfl⟩ := (exists_polynomial_aeval_tensor hy o m z).1 hz
  rw [← aeval_scaled_algebra_map_of_homogeneous hG, coordinate_subalgebra, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨G, by simp [mul_comm]⟩

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
