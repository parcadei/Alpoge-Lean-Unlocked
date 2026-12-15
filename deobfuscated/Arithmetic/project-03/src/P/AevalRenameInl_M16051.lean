module
public import P.EliminationOfContinuousPolynomials_M21670

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial

private theorem weighted_homogeneous_frame_transform {g M k : ℕ}
    {G : MvPolynomial (Der_100 g M) ℂ} (hG : G.IsHomogeneous k) :
    (rename (Sum.inl : Der_100 g M → Der_100 g M ⊕ Frame g M)
      G).IsWeightedHomogeneous (frame_index_degree g M) k := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
  have h := hG hu
  simp only [Finsupp.weight_apply, Pi.one_apply] at h
  rw [Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun i c => c • frame_index_degree g M i)
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  simpa [frame_index_degree] using h

private theorem aeval_rename_inl {g M : ℕ} (G : MvPolynomial (Der_100 g M) ℂ)
    (u : Der_100 g M → ℂ) (v : Frame g M → ℂ) :
    aeval (Sum.elim u v) (rename Sum.inl G) = eval u G := by
  rw [aeval_rename]
  rfl

theorem continuous_polynomial_condition_14 : continuous_polynomial_condition_implication := by
  intro hV g M hM first_period_eq L hL
  obtain ⟨ρ, hρ⟩ := hV g M hM first_period_eq L hL
  refine ⟨ρ, fun k G hk hG hF τ hτ => ?_⟩
  have key := hρ k (rename Sum.inl G) hk (weighted_homogeneous_frame_transform hG) (fun σ ζ hζ => by
    obtain ⟨a, ha, hs⟩ := hF σ ζ hζ
    exact ⟨a, ha, fun τ hτ => by rw [aeval_rename_inl]; exact hs τ hτ⟩) τ hτ
  rwa [period_frame_coordinates, aeval_rename_inl] at key

end w_arith.AbelianHeights_1
