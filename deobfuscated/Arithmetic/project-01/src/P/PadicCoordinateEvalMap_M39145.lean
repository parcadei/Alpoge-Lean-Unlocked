module
public import P.FiniteFieldConditionOfPolynomialData_M50270
import P.AevalScaledAlgebraMapOfHomogeneous_M67321

public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open MvPolynomial w_arith.number_field_valuation_condition_1 w_arith.AbelianHeights_1 TensorProduct

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K]

private def local_jet_linear_map (y : ι → K) (m : ℕ) : MvPolynomial ι B →ₗ[B] local_sq_error_cutoff_estimate B y m :=
  LinearMap.codRestrict _ ((aeval y).toLinearMap ∘ₗ homogeneousComponent m) fun G =>
    cutoff_iff_coeff_degree.2 ⟨_, homogeneousComponent_isHomogeneous m G, rfl⟩

variable (B) (T : Type) [CommRing T] [Algebra B T]

private def padic_coordinate_eval (y : ι → K) (m : ℕ) : MvPolynomial ι T →ₗ[T] T ⊗[B] local_sq_error_cutoff_estimate B y m :=
  (local_jet_linear_map y m).baseChange T ∘ₗ (algebraTensorAlgEquiv B T).symm.toLinearMap

variable {B T}

private theorem padic_coordinate_eval_map (y : ι → K) (m : ℕ) (H : MvPolynomial ι B) :
    padic_coordinate_eval B T y m (map (algebraMap B T) H) = 1 ⊗ₜ local_jet_linear_map y m H := by
  simp [padic_coordinate_eval, algebraTensorAlgEquiv_symm_map]

private theorem padic_coordinate_eval_eq_zero {y : ι → K} (hg : coordinate_tuple_condition_2 B y) (m : ℕ)
    {G : MvPolynomial ι T} (hG : G ∈ evaluation_ideal B T y) : padic_coordinate_eval B T y m G = 0 := by
  suffices ∀ P, padic_coordinate_eval B T y m (P * G) = 0 by simpa using this 1
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨H, hH, rfl⟩ := hx
    intro P
    induction P using MvPolynomial.induction_on' with
    | monomial d t =>
      have h0 : local_jet_linear_map y m (monomial d 1 * H) = 0 :=
        Subtype.ext (hg _ (by rw [map_mul, RingHom.mem_ker.1 hH, mul_zero]) m)
      rw [show monomial d t * map (algebraMap B T) H =
          t • map (algebraMap B T) (monomial d 1 * H) by
        rw [map_mul, map_monomial, map_one, smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one],
        map_smul, padic_coordinate_eval_map, h0, tmul_zero, smul_zero]
    | add P Q hP hQ => rw [add_mul, map_add, hP, hQ, add_zero]
  | zero => simp
  | add x z _ _ hx hz => exact fun P => by rw [mul_add, map_add, hx, hz, add_zero]
  | smul a x _ hx => exact fun P => by rw [smul_eq_mul, ← mul_assoc]; exact hx _

private theorem exists_homogeneous_padic_preimage (y : ι → K) (m : ℕ) (z : T ⊗[B] local_sq_error_cutoff_estimate B y m) :
    ∃ G : MvPolynomial ι T, G.IsHomogeneous m ∧ padic_coordinate_eval B T y m G = z := by
  induction z using TensorProduct.inductionOn with
  | tmul t s =>
    obtain ⟨H, hH, hs⟩ := cutoff_iff_coeff_degree.1 s.2
    refine ⟨t • map (algebraMap B T) H, ?_, ?_⟩
    · rw [smul_eq_C_mul]
      exact (hH.map _).C_mul t
    · rw [map_smul, padic_coordinate_eval_map, smul_tmul', smul_eq_mul, mul_one]
      congr 1
      exact Subtype.ext (by simp [local_jet_linear_map, homogeneousComponent_eq_self hH, hs])
  | add z w hz hw =>
    obtain ⟨G, hG, rfl⟩ := hz
    obtain ⟨H, hH, rfl⟩ := hw
    exact ⟨G + H, hG.add hH, map_add _ _ _⟩

private theorem padic_eval_homogeneous_component {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) (m : ℕ)
    (G : MvPolynomial ι T) : (coordinate_estimate_map B y o m).baseChange T (padic_coordinate_eval B T y m G) =
      aeval (fun a => (tensor_coordinate_unit_1 B T hy o a : T ⊗[B] witt_transform_of_linear_independent B y))
        (homogeneousComponent m G) := by
  obtain ⟨x, rfl⟩ := (algebraTensorAlgEquiv (σ := ι) B T).surjective G
  induction x using TensorProduct.inductionOn with
  | tmul t H =>
    have hc : homogeneousComponent m (map (algebraMap B T) H) =
        map (algebraMap B T) (homogeneousComponent m H) := by
      ext d
      simp only [coeff_homogeneousComponent, coeff_map]
      split_ifs <;> simp
    have wed_100 : aeval (R := B) (fun a => (coordinate_ratio_unit B hy o a : witt_transform_of_linear_independent B y))
        (homogeneousComponent m H) = coordinate_estimate_map B y o m (local_jet_linear_map y m H) := by
      refine Subtype.ext ?_
      have h := comp_aeval_apply (R := B) (f := fun a => (coordinate_ratio_unit B hy o a : witt_transform_of_linear_independent B y))
        (witt_transform_of_linear_independent B y).val (homogeneousComponent m H)
      simp only [Subalgebra.coe_val] at h
      rw [h]
      simp only [coordinate_estimate_map, local_jet_linear_map, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.codRestrict_apply, LinearMap.coe_comp, Function.comp_apply,
        AlgHom.toLinearMap_apply, coordinate_ratio_unit, div_eq_inv_mul (y _)]
      rw [aeval_scaled_algebra_map_of_homogeneous (homogeneousComponent_isHomogeneous m H), inv_pow,
        inv_mul_eq_div]
    rw [algebraTensorAlgEquiv_tmul]
    simp only [map_smul]
    rw [hc, padic_coordinate_eval_map, aeval_map_algebraMap, LinearMap.baseChange_tmul, ← wed_100,
      ← Algebra.TensorProduct.includeRight_apply, comp_aeval_apply]
    rfl
  | add x w hx hw => simp only [map_add, hx, hw]

theorem homogeneous_coordinate_condition : polynomial_size_condition_14 := by
  intro B K ι T _ _ _ _ _ y hy o m hg hG
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨G, h_measurable_43, rfl⟩ := exists_homogeneous_padic_preimage y m z
  refine padic_coordinate_eval_eq_zero hg m (hG G h_measurable_43 ?_)
  rwa [padic_eval_homogeneous_component hy, homogeneousComponent_eq_self h_measurable_43] at hz

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
