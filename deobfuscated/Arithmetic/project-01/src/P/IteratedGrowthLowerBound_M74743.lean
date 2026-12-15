module
public import P.PolynomialDegreeBound_M39842
public import P.ResidueCongrMul_M48751

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition coefficient_height)
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.PolynomialSpecialization_2 (coefficient_height_neg coefficient_height_mul_le coefficient_height_sum_le_2 coefficient_height_monomial_le)
open Fintype (card)

namespace is_polynomial_specialization

def affine_combination_derivation (s : ℕ) : MvPolynomial (Option (Fin s ⊕ Fin s)) ℤ :=
  -(∑ i, X (some (Sum.inl i)) * X (some (Sum.inr i))) * X none

theorem coefficient_height_var {σ : Type} (i : σ) : coefficient_height (X i : MvPolynomial σ ℤ) = 1 := by
  rw [show (X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 from rfl, coefficient_height_monomial_le]
  rfl

theorem projective_condition_affine_combination {N b s : ℕ} (hb : 3 ≤ b) (hs : s ≤ N ^ b) :
    projective_point_field_condition N b (affine_combination_derivation s) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_neg, totalDegree_X]
    have : (∑ i, (X (some (Sum.inl i)) * X (some (Sum.inr i)) :
        MvPolynomial (Option (Fin s ⊕ Fin s)) ℤ)).totalDegree ≤ 2 := by
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X]
    omega
  · refine (coefficient_height_mul_le _ _).trans ?_
    rw [coefficient_height_neg, coefficient_height_var, mul_one]
    refine (coefficient_height_sum_le_2 _ _).trans ?_
    refine le_trans ?_ hs
    calc ∑ i : Fin s, coefficient_height (X (some (Sum.inl i)) * X (some (Sum.inr i)) :
          MvPolynomial (Option (Fin s ⊕ Fin s)) ℤ)
        ≤ ∑ _i : Fin s, 1 := Finset.sum_le_sum fun i _ =>
          (coefficient_height_mul_le _ _).trans (by rw [coefficient_height_var, coefficient_height_var])
      _ = s := by simp

theorem aeval_affine_combination {K : Type} [Field K] {s : ℕ} (x w : Fin s → K) (z : K) :
    aeval (fun o : Option (Fin s ⊕ Fin s) => o.elim z (Sum.elim x w)) (affine_combination_derivation s) =
      -(∑ i, x i * w i) * z := by
  simp [affine_combination_derivation, map_sum]

theorem iterated_growth_lower_bound (a L : ℕ) : L + 2 + submodule_dimension_bound_of_span a 1 + submodule_dimension_bound_of_span (a + 2) 1 ≤ L + submodule_dimension_bound_of_span a 2 := by
  simp only [submodule_dimension_bound_of_span, pow_one]
  nlinarith

end is_polynomial_specialization

open is_polynomial_specialization in
theorem polynomial_specialization_8 : is_polynomial_specialization := by
  intro h_loc_13884 h_arg_7521 _ h_arg_1949 uniform_number_field_tuple_estimate hInv h_loc_22093 h_arg_2691 F _ 𝒢 a X L f v hR hf wed_100
  obtain ⟨hsa, h_ne_zero_72, hX, hno⟩ := hR
  have hX1 : 1 ≤ X := by omega
  have ten_101 : a < 2 ^ a := Nat.lt_two_pow_self
  obtain ⟨Q, -, h_loc_7783, h_ne_zero_368, h_loc_16678⟩ := h_loc_22093 X L 𝒢.s 𝒢.K 𝒢.T f 𝒢.basis.1 hX hf.2
  set y : Option (Fin 𝒢.s) → 𝒢.K := fun o => o.elim f 𝒢.T
  have h_loc_24716 : ∀ o, 𝒢.EquivariantDomainMap X (L + 1) (y o) := by
    rintro (_ | i)
    · exact h_loc_13884 F 𝒢 X L X (L + 1) f hX1 le_rfl (by omega) hf
    · exact (h_arg_7521 F 𝒢 X (L + 1) hX).2 i
  have hcard : card (Option (Fin 𝒢.s)) ≤ 2 ^ a := by
    rw [Fintype.card_option, Fintype.card_fin]; omega
  have hw : ∀ o, 𝒢.EquivariantDomainMap X (L + 1 + submodule_dimension_bound_of_span a 1) (aeval y (pderiv o Q)) := fun o =>
    h_arg_1949 F 𝒢 a X (L + 1) _ y _ hsa (by omega) hX hcard h_loc_24716 (h_loc_7783 o)
  have h_le_2285 : 𝒢.ArithmeticScaleConditions a X (L + 1 + submodule_dimension_bound_of_span a 1) 0 := by
    refine ⟨hsa, by omega, hX, fun H hH hs => hno H hH (projective_point_field_condition_mono_1 hX1 le_rfl (polynomial_size_bounds_mono_2 ?_) hs)⟩
    have := iterated_growth_lower_bound a L
    rw [genus_bound_zero]; omega
  have hu0 : 𝒢.z.val (aeval y (pderiv none Q)) ≠ 0 :=
    uniform_number_field_tuple_estimate F 𝒢 a X (L + 1 + submodule_dimension_bound_of_span a 1) _ h_le_2285 (hw none) h_loc_16678
  have hui : 𝒢.EquivariantDomainMap X (L + 1 + submodule_dimension_bound_of_span a 1 + 1) (aeval y (pderiv none Q))⁻¹ :=
    hInv F 𝒢 X (L + 1 + submodule_dimension_bound_of_span a 1) _ hX1 (hw none) fun _ => hu0
  have hvf : v f = -(∑ i, v (𝒢.T i) * aeval y (pderiv (some i) Q)) *
      (aeval y (pderiv none Q))⁻¹ := by
    rw [← h_arg_2691 𝒢.K (Fin 𝒢.s) 𝒢.T f Q v h_ne_zero_368, mul_assoc, mul_inv_cancel₀ h_loc_16678, mul_one]
  have h_loc_14988 : ∀ o : Option (Fin 𝒢.s ⊕ Fin 𝒢.s), 𝒢.EquivariantDomainMap X (L + 2 + submodule_dimension_bound_of_span a 1)
      (o.elim (aeval y (pderiv none Q))⁻¹
        (Sum.elim (fun i => v (𝒢.T i)) fun i => aeval y (pderiv (some i) Q))) := by
    rintro (_ | i | i)
    · exact h_loc_13884 F 𝒢 X _ X _ _ hX1 le_rfl (by omega) hui
    · exact h_loc_13884 F 𝒢 X L X _ _ hX1 le_rfl (by omega) (wed_100 i)
    · exact h_loc_13884 F 𝒢 X _ X _ _ hX1 le_rfl (by omega) (hw (some i))
  have h_loc_11165 : card (Option (Fin 𝒢.s ⊕ Fin 𝒢.s)) ≤ 2 ^ (a + 2) := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, pow_succ, pow_succ]; omega
  have hsize : 3 ≤ size (L + 2 + submodule_dimension_bound_of_span a 1) :=
    (show 3 ≤ size 1 by decide).trans (polynomial_size_bounds_mono_2 (by omega))
  have h_le_2865 : 𝒢.s ≤ X ^ size (L + 2 + submodule_dimension_bound_of_span a 1) :=
    ((one_add_sum_pos_and_ge _).trans (Nat.lt_pow_self (by omega : 1 < X)).le).trans' (by omega)
  have key := h_arg_1949 F 𝒢 (a + 2) X (L + 2 + submodule_dimension_bound_of_span a 1) _ _ (affine_combination_derivation 𝒢.s) (by omega)
    (by omega) hX h_loc_11165 h_loc_14988 (projective_condition_affine_combination hsize h_le_2865)
  rw [aeval_affine_combination, ← hvf] at key
  exact h_loc_13884 F 𝒢 X _ X _ _ hX1 le_rfl (iterated_growth_lower_bound a L) key

end w_arith.V.number_field_polynomial_2
