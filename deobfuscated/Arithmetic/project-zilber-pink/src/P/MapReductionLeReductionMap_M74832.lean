module
public import P.NumberFieldScalarExtension_M03944
public import P.DomainMul_M02695

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field
open Ari_102


namespace NumberFieldPrime_1

theorem residue_matrix_base_change {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (ω : Module.Basis D ℤ (𝓞 L)) {P : Nat.Primes} (ι : 𝓞 L →+* prime_field_alg_closure P) {κ κ' : Type} [Fintype κ]
    [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) :
    basis_image_matrix ω ι κ' * cast_int_matrix (prime_field_alg_closure P) (derivation_frame_base_change ω t) = t.map ι * basis_image_matrix ω ι κ := by
  ext k' ⟨i, c⟩
  have hsum : ∀ x : 𝓞 L, ∑ y : D, ι (ω y) * ((ω.repr x y : ℤ) : prime_field_alg_closure P) = ι x := by
    intro x
    conv_rhs => rw [← ω.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  simp only [Matrix.mul_apply, basis_image_matrix, cast_int_matrix, Matrix.map_apply, derivation_frame_base_change, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k']
  · simp only [if_true, hsum, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, map_mul]
  · intro x _ hx
    simp [Ne.symm hx]
  · intro h
    exact absurd (Finset.mem_univ _) h

end NumberFieldPrime_1

namespace NumberFieldScalarExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : DenseRationalPlaceSystem} (chart_linear_comp_eq_transition : NumberFieldScalarExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* prime_field_alg_closure P)

theorem map_reduction_le_reduction_map (hb : ∀ j, b j = (ω j : L)) {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (t : Matrix κ' κ (𝓞 L)) (S : chart_linear_comp_eq_transition.W.M.Sub κ) :
    (chart_linear_comp_eq_transition.integral_basis_reduction ω ι S).map (t.map ι) ≤ chart_linear_comp_eq_transition.integral_basis_reduction ω ι (S.map (toF t)) := by
  have h_loc_10644 := (A.relation_bound_map_int_matrix P (derivation_frame_base_change ω t) (chart_linear_comp_eq_transition.e κ S)).1
  have hF : derivation_frame_base_change b (toF t) = cast_int_matrix ℚ (derivation_frame_base_change ω t) := derivation_frame_map_cast ω b hb t
  unfold NumberFieldScalarExtension.integral_basis_reduction
  rw [chart_linear_comp_eq_transition.e_map, hF, int_102.Sub.ring_map_comp_compatible, ← NumberFieldPrime_1.residue_matrix_base_change, ← int_102.Sub.ring_map_comp_compatible]
  exact int_102.Sub.map_monomial_1 _ h_loc_10644

end NumberFieldScalarExtension

end com_125.Field
