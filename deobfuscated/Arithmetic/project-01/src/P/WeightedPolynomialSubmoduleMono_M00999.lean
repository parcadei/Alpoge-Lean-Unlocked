import P.WittCoefficientSubmoduleMembership_M14404

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData wronskian_bounds_of_group_data)

namespace is_polynomial_relation

private theorem weighted_polynomial_submodule_mono {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {t t' : ℝ} (h : t' ≤ t) :
    weighted_polynomial_submodule_1 p dep K 1 t ≤ weighted_polynomial_submodule_1 p dep K 1 t' :=
  restrictSupport_mono K fun _ ha => le_trans h ha

private theorem mem_weight_filtration_of_le_5 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {k k' : ℝ} (h : k ≤ k') :
    weight_filtration_1 p dep K 1 k ≤ weight_filtration_1 p dep K 1 k' :=
  restrictSupport_mono K fun _ ha => le_trans ha h

private theorem wronskian_bounds_mono_1 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {ι κ : Type}
    {t t' : ℝ} {k k' : ℕ} (ht : t' ≤ t) (hk : k ≤ k') (r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)) :
    wronskian_bounds_of_group_data p K n t k r ≤ wronskian_bounds_of_group_data p K n t' k' r :=
  Submodule.map_mono (inf_le_inf (weighted_polynomial_submodule_mono ht) (mem_weight_filtration_of_le_5 (by exact_mod_cast hk)))

end is_polynomial_relation

open is_polynomial_relation in
theorem polynomial_relation_holds : is_polynomial_relation := by
  intro p _ m K σ ν _ _ _ _ ρ θ θ' k k' Q hθ hk ⟨E, hE, hQ⟩
  exact ⟨E, hE.trans hk, mul_le_mul' (wronskian_bounds_mono_1 p K (m + 1) (by exact_mod_cast hθ) hk _)
    (mem_weight_filtration_of_le_5 (by exact_mod_cast hk)) hQ⟩

end w_arith.FixedDegree_1
