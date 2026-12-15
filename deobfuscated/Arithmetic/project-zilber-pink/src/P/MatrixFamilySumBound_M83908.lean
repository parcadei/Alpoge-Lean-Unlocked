module

public import P.ExtendAlgebraicallyIndependentCoordina_M67531

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteAverages_2
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ} {j n : ℕ}
  {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {τ : real_matrix_index E → κ ⊕ ρ → ℕ}

abbrev theta_entry (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (r : ρ) (i : κ) : ℝ := |(s.v r i : ℝ)|

theorem matrix_family_sum_bound {M : ℝ} (first_period_eq : 0 ≤ M)
    (hM : ∀ (r : Fin n → ρ) (U : Finset (Fin n → κ)), (∀ i ∈ U, ThetaIndexPattern s τ r i) →
      ∑ i ∈ U, ∏ k, theta_entry s (r k) (i k) ≤ M)
    (a : Fin n → matrix_family_index ρ κ I j) (W : Finset (real_matrix_index E → Fin n → matrix_family_index ρ κ I j))
    (hW : ∀ x ∈ W, x (.inl true) = a) :
    ∑ x ∈ W, |(rational_configuration_weight_1 s I E j n τ x : ℝ)| ≤ M := by
  classical
  by_cases h0 : ∃ x ∈ W, rational_configuration_weight_1 s I E j n τ x ≠ 0
  · obtain ⟨x₀, hx₀, h₀⟩ := h0
    obtain ⟨r, i₀, ω, -, rfl⟩ := exists_coordinate_factor_of_nonzero h₀
    rw [← sum_filter_ne_zero]
    refine (sum_le_sum_of_subset_of_nonneg
      (t := (univ.filter (ThetaIndexPattern s τ r)).image (eval2_pderiv_sum_smul_map s E r · ω)) ?_
      fun _ _ _ => abs_nonneg _).trans ?_
    · intro x hx
      obtain ⟨hxW, eva_108⟩ := mem_filter.1 hx
      obtain ⟨r', i, ω', ho, rfl⟩ := exists_coordinate_factor_of_nonzero (Rat.cast_ne_zero.1 (abs_ne_zero.1 eva_108))
      obtain ⟨rfl, rfl⟩ := coordinate_factor_data_injective ((hW _ hxW).trans (hW _ hx₀).symm)
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, ho⟩)
    rw [sum_image fun i _ i' _ h => (coordinate_factor_injective (congrFun h (.inl false))).1]
    refine (sum_congr rfl fun i hi => ?_).trans_le (hM r _ fun i hi => (mem_filter.1 hi).2)
    rw [(mem_filter.1 hi).2.configuration_weight_eq_prod]
    push_cast
    exact abs_prod _ _
  · push_neg at h0
    rw [sum_eq_zero fun x hx => by simp [h0 x hx]]
    exact first_period_eq

theorem exists_theta_pattern_with_fiber_sum_bound (hn : 0 < n) (h : rational_configuration_weight_1 s I E j n τ ≠ 0) :
    ∃ (r₀ : Fin n → ρ) (i₀ : Fin n → κ), ThetaIndexPattern s τ r₀ i₀ ∧ ∀ (a : Fin n → matrix_family_index ρ κ I j)
      (W : Finset (real_matrix_index E → Fin n → matrix_family_index ρ κ I j)), (∀ x ∈ W, x (.inl true) = a) →
      ∑ x ∈ W, |(rational_configuration_weight_1 s I E j n τ x : ℝ)| ≤
        Real.exp (weighted_multiplicity_sum (theta_entry s) n (mem_and_valuation_lt_one_of_specialization r₀ i₀) +
          Fintype.card ρ * Fintype.card κ * Real.log (n + 1)) := by
  classical
  obtain ⟨r, i, -, ho⟩ := exists_theta_index_pattern h
  obtain ⟨⟨r₀, i₀⟩, hm, hmax⟩ :=
    (univ.filter fun p : (Fin n → ρ) × (Fin n → κ) => ThetaIndexPattern s τ p.1 p.2).exists_max_image
      (fun p => weighted_multiplicity_sum (theta_entry s) n (mem_and_valuation_lt_one_of_specialization p.1 p.2)) ⟨(r, i), mem_filter.2 ⟨mem_univ _, ho⟩⟩
  refine ⟨r₀, i₀, (mem_filter.1 hm).2, fun a W hW =>
    matrix_family_sum_bound (by positivity) (fun r U hU => ?_) a W hW⟩
  refine (sum_le_joint_type_bound r U (fun i => ∏ k, theta_entry s (r k) (i k))
    (Real.exp_nonneg (weighted_multiplicity_sum (theta_entry s) n (mem_and_valuation_lt_one_of_specialization r₀ i₀))) fun i hi => ?_).trans_eq ?_
  · refine (sum_prod_le_exp_weight (theta_entry s) hn r (mem_and_valuation_lt_one_of_specialization r i) _ (fun i' hi' => (mem_filter.1 hi').2)
      fun i' hi' k => ?_).trans
      (Real.exp_le_exp.2 (hmax (r, i) (mem_filter.2 ⟨mem_univ _, hU i hi⟩)))
    exact abs_pos.2 (by exact_mod_cast (hU i' (mem_filter.1 hi').1).ne k)
  · rw [add_comm (weighted_multiplicity_sum _ _ _), Real.exp_add, mul_comm (_ * _ : ℝ) (Real.log _), Real.exp_mul,
      Real.exp_log (by positivity)]
    norm_cast

end Ari_102.FiniteConfigurations.FiniteAverages_2
