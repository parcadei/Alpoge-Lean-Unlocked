import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem finite_support_polynomial_valuation : discriminant_valuation_bound_1 := by
  intro hK k F _ _ _ b m ξ ρ δ i hρ hδ con integral_and_residue_independent s hs wed_100
  have m1 : m ξ = 1 := by simpa using integral_and_residue_independent {1} fun _ => 1
  have h_loc_24935 : ξ ≠ 0 := fun h => by simp [h] at m1
  let D : ℕ → F →ₗ[k] F := fun j => (δ : F →ₗ[k] F) ^ j
  have LieDirectSumDecomposition : ∀ j f, D (j + 1) f = δ (D j f) := fun j f => by simp only [D, pow_succ']; rfl
  have Dc : ∀ j f, m (D j f) ≤ m f := fun j f => by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact LieDirectSumDecomposition j f ▸ (con _).trans ih
  have ReductionBounds : ∀ j (l : ℤ), D j (ξ ^ l) = (l : k) ^ j • ξ ^ l := fun j l => by
    induction j with
    | zero => simp [D]
    | succ j ih =>
      rw [LieDirectSumDecomposition, ih, δ.map_smul, δ.leibniz_zpow, hδ, smul_eq_mul, zpow_sub_one₀ h_loc_24935, inv_mul_cancel_right₀ h_loc_24935,
        ← Int.cast_smul_eq_zsmul k, smul_smul, pow_succ]
  let lc := fun j : ℕ => Finsupp.linearCombination k fun x : ℤ × ℤ => (x.2 : k) ^ j • ξ ^ x.1
  have p1 : ∀ n : ℕ, ρ ^ n ≤ 1 := fun n => pow_le_one₀ zero_le hρ
  obtain ⟨γ, g1, g2⟩ := tensor_sums_induction (p := fun s => ∃ γ : ℤ × ℤ →₀ k,
      (∀ x, b (γ x) ≤ ρ ^ ((x.1 - x.2).natAbs + x.2.natAbs)) ∧ ∀ j, m (exists_congruent_lift_of_small_coordinates δ j s - lc j γ) ≤ ρ ^ i)
    (by
      rintro u ⟨α, a1, a2⟩ q ⟨β, evr_100, blm_100⟩
      have le : ∀ α : ℤ →₀ k, (∀ j, b (α j) ≤ ρ ^ j.natAbs) → m (α.sum fun j e => e • ξ ^ j) ≤ 1 := fun α h =>
        (integral_and_residue_independent _ _).trans_le (Finset.sup_le fun l _ => (h l).trans (p1 _))
      refine ⟨∑ a ∈ α.support, ∑ l ∈ β.support, Finsupp.single (a + l, l) (α a * β l), fun x => ?_, fun j => ?_⟩
      · simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
        refine b.map_sum_le fun a _ => b.map_sum_le fun l _ => ?_
        split_ifs with h
        · rw [← h, map_mul, pow_add, add_sub_cancel_right]
          exact mul_le_mul' (a1 a) (evr_100 l)
        · simp
      · have e : lc j (∑ a ∈ α.support, ∑ l ∈ β.support, Finsupp.single (a + l, l) (α a * β l)) =
            (α.sum fun j e => e • ξ ^ j) * D j (β.sum fun j e => e • ξ ^ j) := by
          simp only [lc, map_sum, Finsupp.linearCombination_single, Finsupp.sum, map_smul, ReductionBounds, Finset.sum_mul_sum,
            zpow_add₀ h_loc_24935, smul_smul, smul_mul_smul_comm, mul_assoc]
        have bracket_quadratic_form_le : m q ≤ 1 := by simpa using m.map_add_le (blm_100.trans (p1 i)) (le β evr_100)
        have h1 := mul_le_mul' a2 ((Dc j q).trans bracket_quadratic_form_le)
        have h2 := mul_le_mul' (le α a1) ((Dc j _).trans blm_100)
        rw [← map_mul] at h1 h2
        convert m.map_add_le (h1.trans (mul_one _).le) (h2.trans (one_mul _).le) using 2
        rw [e, map_sub, show exists_congruent_lift_of_small_coordinates δ j (u ⊗ₜ[k] q) = u * D j q from by simp [exists_congruent_lift_of_small_coordinates, D]]
        ring)
    ⟨0, by simp, by simp⟩
    (by
      rintro s t ⟨γ, g1, g2⟩ ⟨γ', backward_orbit_level_compatibility, h_loc_24544⟩
      refine ⟨γ + γ', fun x => b.map_add_le (g1 x) (backward_orbit_level_compatibility x), fun j => ?_⟩
      rw [map_add, map_add, add_sub_add_comm]
      exact m.map_add_le (g2 j) (h_loc_24544 j))
    (by
      rintro s ⟨γ, g1, g2⟩
      exact ⟨-γ, fun x => by simpa using g1 x, fun j => by
        rw [map_neg, map_neg, neg_sub_neg, m.map_sub_swap]; exact g2 j⟩)
    hs
  have e : ∀ j, m (lc j γ) = (γ.support.image Prod.fst).sup fun N =>
      b (∑ l ∈ γ.support.image Prod.snd, (l : k) ^ j * γ (N, l)) := fun j => by
    rw [← integral_and_residue_independent, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ Finset.subset_product _ (by simp),
      Finset.sum_product]
    simp only [Finset.sum_smul, smul_smul, mul_comm]
  have h1 : m (lc i γ) ≤ ρ ^ i := (e i).trans_le (Finset.sup_le fun N hN => hK k b ρ N i _ _ hρ (fun l => g1 (N, l))
    fun j hj => (Finset.le_sup (f := fun N => b (∑ l ∈ γ.support.image Prod.snd, (l : k) ^ j * γ (N, l))) hN).trans
      ((e j).ge.trans (by simpa [mem_cone_ideal_iff_1.1 wed_100 j hj] using g2 j)))
  simpa using m.map_add_le (g2 i) h1

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
