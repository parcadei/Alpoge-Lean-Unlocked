import P.MvPolynomialSystemCondition_M49028

noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace PolynomialPlaceBounds

theorem map_universal_witt_polynomial_1 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι') (l : ι) :
    WittVector.map (rename_polynomial_variables K n f).toRingHom (exists_universal_support_polynomial p (fun _ : ι => n) K l) = exists_universal_support_polynomial p (fun _ : ι' => n) K (f l) := by
  refine WittVector.ext fun j => ?_
  simp only [WittVector.map_coeff, exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs with h
  · simp only [rename_polynomial_variables, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_X _ _
  · simp

theorem witt_hom_map_const (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (a : WittVector p K) :
    WittVector.map (rename_polynomial_variables K n f).toRingHom (WittVector.map (C : K →+* Pol_101 K fun _ : ι => n) a) =
      WittVector.map (C : K →+* Pol_101 K fun _ : ι' => n) a := by
  refine WittVector.ext fun j => ?_
  simp [WittVector.map_coeff, rename_polynomial_variables]

end PolynomialPlaceBounds

theorem polynomial_coefficient_condition_holds_4 : polynomial_system_coefficient_condition := by
  intro p _ ι ι' n f P
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rename_C, eval₂_C, PolynomialPlaceBounds.witt_hom_map_const]
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P l hP => simp only [map_mul, rename_X, eval₂_mul, eval₂_X, hP, PolynomialPlaceBounds.map_universal_witt_polynomial_1]

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
