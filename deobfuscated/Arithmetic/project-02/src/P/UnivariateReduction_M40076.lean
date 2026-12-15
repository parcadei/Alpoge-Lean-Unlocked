module
public import P.PolynomialSystemVanishingCondition_M40234

@[expose] public section

noncomputable section
namespace w_arith.ridout_form_condition.ValuationOperatorBounds
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace has_univariate_reduction

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

theorem weight_filtration_shift {θ : WittVector p K} {e : ℕ} {g : ℝ} {P : Pol_101 K (exponent_vector 2 (m + 1))}
    (h : P ∈ witt_weight_submodule_1 p K m θ e g) (I : Mat_100 (exponent_vector 2 (m + 1))) :
    D p K I P ∈ witt_weight_submodule_1 p K m θ e (g - (e + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I) := by
  simp only [witt_weight_submodule_1, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro J
  rw [← Module.End.mul_apply, adjoint_basis_mul_expansion, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 L = finrank_adjoin_le_card_of_galois_labels p 1 J + finrank_adjoin_le_card_of_galois_labels p 1 I := by
    have hlo_166 : exists_ring_maps_with_nilpotent_images p L = exists_ring_maps_with_nilpotent_images p J + exists_ring_maps_with_nilpotent_images p I := by simpa using hL
    simp only [adjoint_weight_one_eq_sum, hlo_166, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hL' := h L
  rw [filtered_polynomial_space, mem_restrictSupport_iff] at hL' ⊢
  intro a ha
  refine le_trans (le_of_eq ?_) (Set.mem_ofPred_eq ▸ hL' ha)
  rw [exists_weighted_homogeneous_monic_relation]; ring

end has_univariate_reduction

open has_univariate_reduction in
theorem univariate_reduction_2 : has_univariate_reduction := by
  intro p _ K _ m q θ r l T s P I hP hI
  have hI0 : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I := degree_nonneg_of_effective (fun _ => zero_le_one) I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  simp only [witt_family_submodule, Submodule.mem_inf, Submodule.mem_iInf] at hP ⊢
  obtain ⟨hd, wed_100⟩ := hP
  refine ⟨?_, fun v e he torsion_points_modular_matrix_property => ?_⟩
  · have h := derivative_mem_weight_filtration_2 I hd
    rw [mem_iff_support_weight_le] at h ⊢
    intro a ha
    refine (h a ha).trans ?_
    nlinarith
  · have h := weight_filtration_shift (wed_100 v e he torsion_points_modular_matrix_property) I
    simp only [witt_weight_submodule_1, Submodule.mem_iInf, Submodule.mem_comap] at h ⊢
    intro J
    have blo_104 := h J
    rw [filtered_polynomial_space, mem_restrictSupport_iff] at blo_104 ⊢
    intro a ha
    refine le_trans ?_ (Set.mem_ofPred_eq ▸ blo_104 ha)
    have lie_bracket_eq_zero_of_ne : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2 * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I ≤ 2 * (m + 1) * e * finrank_adjoin_le_card_of_galois_labels p 1 I := mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    nlinarith

end w_arith.ridout_form_condition.ValuationOperatorBounds
