module

public import P.ExistsLocalReconstructionChart_M01257
public import P.PairedWeightedOrderEstimates_M58930

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.dedekind_number_ring_condition
variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k') {ι : Type}

theorem projective_combination_commutes_with_map (l : OnePoint k) (x y : k[X]) : projective_polynomial_combination (l.map φ) (x.map φ) (y.map φ) = (projective_polynomial_combination l x y).map φ := by
  cases l <;> simp [projective_polynomial_combination]

theorem finite_place_order_map_eq (b : OnePoint k) (D : ℕ) (q : k[X]) : finite_place_order (b.map φ) D (q.map φ) = finite_place_order b D q := by
  cases b
  · simp [finite_place_order]
  · exact (eq_rootMultiplicity_map φ.injective _).symm

theorem analytic_evaluation_map {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D : ℕ} {x y : k[X]} (h : is_analytic_evaluation n N b l D x y) :
    is_analytic_evaluation n N (fun v => (b v).map φ) (fun v => (l v).map φ) D (x.map φ) (y.map φ) := by
  refine ⟨natDegree_map_le.trans h.1, natDegree_map_le.trans h.2.1, fun v wed_100 => ?_⟩
  simpa only [projective_combination_commutes_with_map, finite_place_order_map_eq, Polynomial.map_eq_zero] using h.2.2 v wed_100

theorem weighted_root_polynomial_map (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    weighted_root_polynomial n N (fun v => (b v).map φ) = (weighted_root_polynomial n N b).map φ := by
  rw [weighted_root_polynomial, weighted_root_polynomial, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases b v <;> simp

theorem weighted_order_difference_map_le {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : local_reconstruction_condition (fun v => 2 * n v) N f g) {f' g' : k'[X]} (h' : IsCoprime f' g') :
    weighted_order_difference (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ weighted_order_sum (fun v => 2 * n v) N f g := by
  obtain ⟨G, x, y, x', y', hG, s, s', hd⟩ := exists_analytic_evaluation_pair n N id id (Set.injOn_id _)
  have up : weighted_order_difference (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ 2 * G := by
    have field_tower_derivation_property_of_uniformity := analytic_evaluation_comparison (Option.map_injective φ.injective).injOn hG (analytic_evaluation_map φ s) (analytic_evaluation_map φ s')
      ((by simp [← hd] : _ = (weighted_root_polynomial n N id).map φ).trans (weighted_root_polynomial_map φ n N id).symm) h'
    by_cases to_homogeneous_elimination_data : f' * y.map φ = g' * x.map φ
    · exact (field_tower_derivation_property_of_uniformity.1 to_homogeneous_elimination_data).le
    · exact (field_tower_derivation_property_of_uniformity.2 to_homogeneous_elimination_data).trans (by omega)
  obtain ⟨f₀, g₀, exists_integral_tuple_of_valuation_bounds, nonneg⟩ := exists_local_reconstruction_chart (fun v => 2 * n v) (fun v => even_two_mul _) N
  have := h.2 f₀ g₀ exists_integral_tuple_of_valuation_bounds.1
  have field_tower_derivation_property_of_uniformity := analytic_evaluation_comparison (Set.injOn_id _) hG s s' hd h.1
  rw [← weighted_order_sum] at field_tower_derivation_property_of_uniformity
  by_cases to_homogeneous_elimination_data : f * y = g * x
  · exact up.trans (field_tower_derivation_property_of_uniformity.1 to_homogeneous_elimination_data).ge
  · have := field_tower_derivation_property_of_uniformity.2 to_homogeneous_elimination_data
    omega

theorem weighted_order_difference_reindex_fin (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    weighted_order_difference (fun v => a (N.equivFin.symm v)) Finset.univ (fun v => b (N.equivFin.symm v))
      (fun v => l (N.equivFin.symm v)) f g = weighted_order_difference a N b l f g := by
  rw [weighted_order_difference, weighted_order_difference, ← Finset.sum_coe_sort N, ← N.equivFin.symm.sum_comp]

variable [DecidableEq k']
theorem exists_affine_lift_after_projective_action [Finite k] [Infinite k'] : ∃ (γ : GL (Fin 2) k') (b : OnePoint k → k'),
    ∀ v, γ • (b v : OnePoint k') = v.map φ := by
  obtain ⟨c, hc⟩ := (Set.finite_range φ).exists_notMem
  let γ : GL (Fin 2) k' := GeneralLinearGroup.mkOfDetNeZero !![c, 1; 1, 0] (by simp [det_fin_two])
  have infty : γ • (OnePoint.infty : OnePoint k') = c := by simp [γ, OnePoint.smul_infty_eq_ite]
  have fin : ∀ v : OnePoint k, ∃ b : k', γ • (b : OnePoint k') = v.map φ := fun v => by
    refine (OnePoint.ne_infty_iff_exists (x := γ⁻¹ • v.map φ)).1 (fun h => ?_) |>.imp fun b hb => ?_
    · rw [inv_smul_eq_iff, infty] at h
      cases v
      · simp at h
      · exact hc ⟨_, by simpa using h⟩
    · rw [hb, smul_inv_smul]
  choose b hb using fin
  exact ⟨γ, b, hb⟩

theorem exists_coprime_polynomial_pair {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : local_reconstruction_condition (fun v => 2 * n v) N f g) (γ : GL (Fin 2) k') (b : OnePoint k → OnePoint k')
    (hb : ∀ v, γ • b v = v.map φ) : ∃ F G : k'[X], IsCoprime F G ∧
      weighted_order_difference (fun v => 2 * n v) N b (fun v => v.map φ) F G = weighted_order_sum (fun v => 2 * n v) N f g ∧
      (∀ s, rational_map_apply F G (b s) = (rational_map_apply f g s).map φ) ∧
      ∀ F' G', IsCoprime F' G' →
        weighted_order_difference (fun v => 2 * n v) N b (fun v => v.map φ) F' G' ≤ weighted_order_sum (fun v => 2 * n v) N f g := by
  obtain ⟨co, field_tower_derivation_property_of_uniformity, val⟩ := paired_weighted_order_estimates γ (fun v => 2 * n v) N b (fun v => v.map φ) ((isCoprime_map φ).2 h.1)
  obtain ⟨h_loc_6732, val'⟩ := weighted_order_and_evaluation_map φ (fun v => 2 * n v) N id id f g
  refine ⟨_, _, co, ?_, fun s => by rw [val, hb, val'], fun F' G' h' => ?_⟩
  · simp only [field_tower_derivation_property_of_uniformity, hb]
    exact h_loc_6732
  · obtain ⟨homogeneous_coeff_of_weighted_homogeneous, back, -⟩ := paired_weighted_order_estimates γ⁻¹ (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) h'
    have move : (fun v : OnePoint k => γ⁻¹ • v.map φ) = b := funext fun v => by rw [← hb, inv_smul_smul]
    rw [← move, ← back]
    exact weighted_order_difference_map_le φ h homogeneous_coeff_of_weighted_homogeneous

end Ari_102.PrimeLocalAnalysis.dedekind_number_ring_condition
