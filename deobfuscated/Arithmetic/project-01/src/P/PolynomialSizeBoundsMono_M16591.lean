module
public import P.HomCongruenceOfTraceNondegenerate_M87273

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2.exponential_integrability_inequality
open MvPolynomial w_arith.V.EffectiveForm_1
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition coefficient_height)
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst subfield_descent_condition)
open Fintype (card)

namespace cone_tangent_specialization_condition

theorem polynomial_size_bounds_mono_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem size_pos_1 (L : ℕ) : 0 < size L := Nat.pow_pos (by norm_num)

theorem projective_point_field_condition_mono_1 {σ : Type} {X Y L L' : ℕ} {P : MvPolynomial σ ℤ} (hP : projective_point_field_condition X (size L) P) (hXY : X ≤ Y)
    (hY : 1 ≤ Y) (hL : L ≤ L') : projective_point_field_condition Y (size L') P :=
  ⟨hP.1.trans (polynomial_size_bounds_mono_2 hL),
    hP.2.trans ((Nat.pow_le_pow_left hXY _).trans (Nat.pow_le_pow_right hY (polynomial_size_bounds_mono_2 hL)))⟩

theorem pow_self_le_prime_power_window {d n : ℕ} (h : d ≤ n) (hn : 1 ≤ n) : d ^ d ≤ n ^ n :=
  (Nat.pow_le_pow_left h d).trans (Nat.pow_le_pow_right hn h)

end cone_tangent_specialization_condition

open cone_tangent_specialization_condition in
theorem iterate_weight_profile_1 : cone_tangent_specialization_condition := by
  intro h_loc_3740 h_loc_2340 h_arg_6554 s τ _ _ a X L ℓ m J p ω U hsa h_loc_20891 h_arg_9038 hm hX h_loc_8005 hns
  simp only [rational_coordinate_bound, not_forall, not_not, exists_prop] at hns
  obtain ⟨H, h_ne_zero_173, h_arg_5562, h_arg_8237⟩ := hns
  by_cases hsub : subst p H = 0
  · obtain ⟨H', measure_consistency, exists_weighted_homogeneous_monic_relation, hcoeff, h_arg_12670⟩ := h_loc_3740 (Fin s) U p H h_ne_zero_173 hsub
    refine Or.inl fun hno => hno H' measure_consistency ⟨exists_weighted_homogeneous_monic_relation.trans h_arg_5562.1, fun b => ?_⟩ h_arg_12670
    obtain ⟨e, he⟩ := hcoeff b
    rw [he]
    exact h_arg_5562.2 e
  · obtain ⟨ρ, hρ, het⟩ := h_loc_8005
    obtain ⟨j, hj, H'', exists_weighted_homogeneous_monic_relation, hnorm, h_loc_21322⟩ := h_loc_2340 (Fin s) τ p U ρ ω H het hsub h_arg_8237
    refine Or.inr ⟨j, hj, Function.update ρ j H'', fun i => ?_, h_loc_21322⟩
    have hXY : X ≤ max X ⌈Real.exp (J / m)⌉₊ := le_max_left _ _
    have hY : 1 ≤ max X ⌈Real.exp (J / m)⌉₊ := by omega
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self]
      have hcard : card (Fin s ⊕ U) ≤ a := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
        have := Finset.card_le_univ U
        omega
      have hbound := h_arg_6554 (Fin s ⊕ U) a ℓ m X J H hcard h_loc_20891 hm hX h_arg_5562
      refine ⟨exists_weighted_homogeneous_monic_relation.trans (h_arg_5562.1.trans (polynomial_size_bounds_mono_2 (by omega))), hnorm.trans (le_trans ?_ hbound)⟩
      exact Nat.mul_le_mul_right _ (pow_self_le_prime_power_window h_arg_5562.1 (size_pos_1 ℓ))
    · rw [Function.update_of_ne hij]
      exact projective_point_field_condition_mono_1 (hρ i) hXY hY h_arg_9038

end w_arith.V.number_field_polynomial_2.exponential_integrability_inequality
