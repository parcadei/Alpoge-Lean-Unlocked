module
public import P.ComplexLevelCoefficient_M43957

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

private lemma rank_coefficient_one (aev_102 : level_coefficient_degree_condition) (g M : ℕ) (hM : 0 < M) :
    (rank_condition_coefficient M 1 : Der_100 g M → ℂ) = fun _ => 1 :=
  funext ((aev_102 g M hM 1).2.2)

theorem uniform_level_of_degree_bound : arithmetic_polynomial_bound_22 := by
  intro hcyc hbij aev_102 hrefl g M hM N₁ hC hN hB τ hτ L _ _ i y hy hζ _
  refine ⟨L, inferInstance, inferInstance, Algebra.id L, i, RingHom.ext fun _ => rfl, ?_, ?_⟩
  · rw [Module.finrank_self]
    norm_num
  intro F _ _ ρ hρ
  have e : (algebraMap L L ∘ y) = y := funext fun _ => rfl
  rw [e]
  obtain ⟨m₀, H⟩ := hN τ hτ L i y hy hζ F ρ hρ
  refine ⟨m₀, ?_, ?_⟩
  · obtain ⟨infinite_place_bounds_1, h_ne_zero_697⟩ := hy
    have bounded_field_representation_one := rank_coefficient_one aev_102 g M hM
    have exists_det_difference_representation : RingHom.ker ρ =
        twisted_theta_relation_ideal L i τ M (Equiv.refl _) (rank_condition_coefficient M 1) := by
      rw [bounded_field_representation_one, hrefl]
      exact hρ
    have h_loc_13536 : (fun c => rank_condition_coefficient M 1 c * theta_value_at_level M τ (Equiv.refl _ c)) =
        infinite_place_bounds_1 • (i ∘ y) := by
      funext c
      rw [bounded_field_representation_one, one_mul, Equiv.refl_apply, h_ne_zero_697]
    have h_loc_23040 := H i 1 (Nat.coprime_one_left M) (fun _ h => h) (Equiv.refl _)
      (fun c => ((aev_102 g M hM 1).2.1 c).symm) τ infinite_place_bounds_1 hτ exists_det_difference_representation h_loc_13536
    rw [bounded_field_representation_one] at h_loc_23040
    exact hB τ hτ L i y infinite_place_bounds_1 h_ne_zero_697 hζ F ρ hρ m₀ h_loc_23040
  · intro s
    obtain ⟨k, hk, galois_compatibility_of_surjective_hom⟩ := (hcyc M hM L i s hζ).2
    obtain ⟨σ, hσ⟩ := hbij g M hM k hk
    obtain ⟨τ', κ, hτ', exists_det_difference_representation, h_loc_13536⟩ := hC τ hτ L i y hy hζ F ρ hρ s k hk galois_compatibility_of_surjective_hom σ hσ
    exact ⟨τ', σ, rank_condition_coefficient M k, κ, hτ', (aev_102 g M hM k).1, exists_det_difference_representation, h_loc_13536,
      H s k hk galois_compatibility_of_surjective_hom σ hσ τ' κ hτ' exists_det_difference_representation h_loc_13536⟩

end w_arith.AbelianHeights_1
