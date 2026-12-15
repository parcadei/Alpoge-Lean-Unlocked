import P.ArithmeticAction_M05916
import P.TendstoOfFlatValuationTransfer_M72922

namespace SmoothHypersurfaces_1
open MvPolynomial uniform_lie_comparison

theorem valuation_of_radical_module : arithmetic_action_intermediate_valuation := by
  intro n d
  obtain ⟨U, hU⟩ : ∃ U : MvPolynomial (Fin n) (MvPolynomial (bounded_family_indices n d) ℤ), U = ∑ α : bounded_family_indices n d, monomial α.1 (X α) := ⟨_, rfl⟩
  have hom : U.IsHomogeneous d := by rw [hU]; exact IsHomogeneous.sum _ _ _ fun α _ => isHomogeneous_monomial _ (pow_mul_mem_of_span_mul_le.1 α.2)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : MvPolynomial (bounded_family_indices n d) ℤ →+* MvPolynomial (finite_family_count_condition n) ℤ, ∀ α, ρ (X α) = X α.1 := ⟨(rename Subtype.val).toRingHom, fun α => rename_X _ α⟩
  have e : ∀ (A : Type) [CommRing A] (F : MvPolynomial (Fin n) A), F.IsHomogeneous d → ∀ j, map ((val F).comp ρ) (pderiv j U) = pderiv j F := fun A _ F hF j => by
    rw [← pderiv_map, hU, map_sum]
    refine congrArg _ (Eq.trans (Finset.sum_congr rfl fun α _ => ?_) ((weighted_sum_on_count_fibre (e := d) hF).trans (if_pos rfl)))
    rw [map_monomial, RingHom.comp_apply, hρ, val, eval₂Hom_X']
  obtain ⟨s, N, φ, G, h1, h2⟩ := elim (U := fun j => pderiv j U) fun j => hom.pderiv
  refine ⟨⟨s, N, fun l => ρ (φ l), fun l i j => map ρ (G l i j), fun A _ F hF l i => ?_, fun L _ F h0 hF cont_diff_at_smul_fderiv_apply => h2 L ((val F).comp ρ) fun i => ?_⟩⟩
  · have := congrArg (map ((val F).comp ρ)) (h1 l i)
    simp only [map_sum, map_mul, map_pow, map_C, map_X, e A F hF] at this
    simp only [map_map]
    exact this.symm
  · simp only [e L F hF]
    exact inv_product_pos_and_le_inv_mul_pow h0 hF i fun k _ ψ a b => congrFun (cont_diff_at_smul_fderiv_apply k (ψ.comp C) (ψ ∘ X) ((ev ψ F).trans a) fun j => (ev ψ _).trans (b j)) i

end SmoothHypersurfaces_1
