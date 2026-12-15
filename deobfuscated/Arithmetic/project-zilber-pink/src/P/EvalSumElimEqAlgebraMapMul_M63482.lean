import P.EtaleSolutionProductRatio_M22934
import P.AdActionEqCommutator_M46687

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicIntertwinerCompatibility.X
open Matrix Filter Topology
theorem eval_sum_elim_eq_algebra_map_mul {A : Type} [NormedCommRing A] {κ : Type} [DecidableEq κ] {r : ℝ} (tendsto_inv_pow_at_top_zero : 0 ≤ r) {X Y Z : Matrix κ κ A} (x : NormalizedWeightCoordinates r (X - 1))
    (y : NormalizedWeightCoordinates r Y) (z : NormalizedWeightCoordinates r (Z - 1)) : NormalizedWeightCoordinates r (fromBlocks X Y 0 Z - 1) := by
  rw [← fromBlocks_one]
  rintro (i | i) (j | j)
  · exact x i j
  · simpa using y i j
  · simpa using tendsto_inv_pow_at_top_zero
  · exact z i j
theorem estimate_of_single_depth_weight : period_tuple_condition_of_height_data := by
  intro HE weighted_atlas_transform p _ S ζ A c T κ _ _ ρ N hN Θ ε hc hm hS e
  have q0 := quadratic_form_pos (p := p)
  obtain ⟨commutator_eq_generator, ha, ha'⟩ := hc ((p : ℝ)⁻¹ ^ 20) (by positivity)
  obtain ⟨M, hM, exists_uniform_length_of_degree_growth⟩ := (T.exists_spanning_field_generators N hN).2.2.1 commutator_eq_generator ha
  obtain ⟨C, hC⟩ := HE p S ζ A c T M hM
  have m0 : 0 < max C 1 := one_pos.trans_le (le_max_right _ _)
  obtain ⟨d, d0, d1⟩ := NormedField.exists_norm_lt ℚ_[p] (r := min 1 (ε / max C 1)) (by positivity)
  have exi_145 : d ≠ 0 := norm_pos_iff.1 d0
  have d2 : ‖d‖ ≤ 1 := d1.le.trans (min_le_left _ _)
  refine ⟨‖d‖ * (p : ℝ)⁻¹ ^ 20, by positivity, fun ρ' scale_eq_1 hc' hm' hS' h => ?_⟩
  have key : ∀ (g : S.G) (r : ℝ), 0 ≤ r → NormalizedWeightCoordinates r (ρ g - 1) → NormalizedWeightCoordinates (‖d‖ * r) (ρ' g - ρ g) →
      NormalizedWeightCoordinates r (fromBlocks (ρ g) (d⁻¹ • (ρ' g - ρ g)) 0 (ρ' g) - 1) := fun g r tendsto_inv_pow_at_top_zero a b => by
    refine eval_sum_elim_eq_algebra_map_mul tendsto_inv_pow_at_top_zero a (mono (quadratic_sub_and_cross_le (norm_inv d).le b) (le_of_eq (by field_simp))) ?_
    simpa using add (mono b (mul_le_of_le_one_left tendsto_inv_pow_at_top_zero d2)) a
  obtain ⟨h_arg_14000, s2, power_growth_estimate_of_le_pow⟩ := hC (κ ⊕ κ) (fun g => fromBlocks (ρ g) (d⁻¹ • (ρ' g - ρ g)) 0 (ρ' g)) (fun η eta_pos => by
      obtain ⟨N₁, h1, a1⟩ := hc (‖d‖ * η) (by positivity)
      obtain ⟨N₂, h2, a2⟩ := hc' (‖d‖ * η) (by positivity)
      obtain ⟨N₃, h3, exi_119⟩ := (T.exists_spanning_field_generators N₁ h1).2.2.1 N₂ h2
      refine ⟨N₃, h3, fun g hg => key g η eta_pos.le (mono (a1 g (exi_119 hg).1) (mul_le_of_le_one_left eta_pos.le d2)) ?_⟩
      simpa using fg_adjoin_and_is_transcendence_basis (a2 g (exi_119 hg).2) (a1 g (exi_119 hg).1))
    ⟨by simp [hm.1, hm'.1], fun g hg k hk => by
      simp only [fromBlocks_multiply, hm.2 g (exists_uniform_length_of_degree_growth hg).1 k (exists_uniform_length_of_degree_growth hk).1, hm'.2 g (exists_uniform_length_of_degree_growth hg).1 k (exists_uniform_length_of_degree_growth hk).1, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.mul_sub, Matrix.sub_mul,
        sub_self, smul_zero, sub_add_sub_cancel']⟩
    fun g hg => key g _ (by positivity) (ha' g (exists_uniform_length_of_degree_growth hg).2) (h g (exists_uniform_length_of_degree_growth hg).1)
  have x := weighted_atlas_transform p S ζ A c T κ ρ (κ ⊕ κ) _ (fromRows 1 0) Θ h_arg_14000 hS s2 ⟨M, hM, fun g _ => by
    simp [fromBlocks_mul_fromRows, fromRows_mul]⟩
  have y := weighted_atlas_transform p S ζ A c T κ ρ' (κ ⊕ κ) _ (fromRows 1 (d • 1)) scale_eq_1 h_arg_14000 hS' s2 ⟨M, hM, fun g _ => by
    simp [fromBlocks_mul_fromRows, fromRows_mul, smul_smul, exi_145]⟩
  intro i j
  have x' := congrFun (congrFun x (.inl i)) j
  have y' := congrFun (congrFun y (.inl i)) j
  simp [LocalMatrixApproximation.up, Matrix.mul_apply, Matrix.one_apply, apply_ite (algebraMap ℚ_[p] S.Λ)] at x' y'
  rw [Matrix.sub_apply, x', y', add_sub_cancel_left]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_algebraMap', mul_comm]
  exact (mul_le_mul_of_nonneg_left ((power_growth_estimate_of_le_pow _ _).trans (le_max_left C 1)) d0.le).trans
    ((le_div_iff₀ m0).1 (d1.le.trans (min_le_right _ _)))
end finite_scale_index.PadicIntertwinerCompatibility.X
