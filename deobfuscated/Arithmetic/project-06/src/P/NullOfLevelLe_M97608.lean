import P.LiftWittPolynomials_M08444

noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index aeval_sum_eq_zero_iff exists_integral_lift_of_integer trace_projected_ad_mul_ad transform_filtered_polynomial augmented_weights weighted_polynomial_atlas_transform augmented_variable_hom IsRelativeDerivation_1)

namespace polynomial_witness_of_weight_and_ring

theorem null_of_level_le {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → Pol_101 K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)

end polynomial_witness_of_weight_and_ring

theorem polynomial_family_bound_holds_1 : polynomial_witness_of_weight_and_ring := by
  intro h_arg_1876 h_arg_12345 ι κ _ _ n s k _ _ hn hnk hs τ γ u g p _ ρ E hτ hg hρ m z' h_le_8158 h_loc_5765
  have key : ∀ j ≤ s, ∀ F ∈ weighted_poly_filtration p n k ρ u g τ γ j,
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (fun l => m ^ exists_integral_lift_of_integer n k τ l * z' (Sum.inl l)) F = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ F hF
      rw [(Submodule.mem_bot _).1 hF, map_zero]
    | succ j ih =>
      intro hj F hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
      rw [map_add, ih (by omega) a ha, zero_add]
      obtain ⟨hle, h_loc_13536⟩ := h_arg_1876 ι κ n s k hn hnk hs τ γ u g p ρ E hτ hg hρ j (by omega) b hb
      exact h_arg_12345 ι s n k hn τ p (IsRelativeDerivation_1 n k γ j) b hle m z' h_le_8158
        (h_loc_5765 _ (polynomial_witness_of_weight_and_ring.null_of_level_le p _ n (trace_projected_ad_mul_ad k) _ _ _ _ (by omega : j + 1 ≤ s) h_loc_13536))
  exact key s le_rfl

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
