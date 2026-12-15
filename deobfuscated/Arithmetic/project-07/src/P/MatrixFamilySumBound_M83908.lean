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
    (hM : ∀ (r : Fin n → ρ) (U : Finset (Fin n → κ)), (∀ i ∈ U, ThetaIndexPattern s τ r i) → ∑ i ∈ U, ∏ k, theta_entry s (r k) (i k) ≤ M)
    (a : Fin n → matrix_family_index ρ κ I j) (W : Finset (real_matrix_index E → Fin n → matrix_family_index ρ κ I j)) (hW : ∀ x ∈ W, x (.inl true) = a) :
    ∑ x ∈ W, |(rational_configuration_weight_1 s I E j n τ x : ℝ)| ≤ M := by
  classical
  by_cases h : ∀ x ∈ W, rational_configuration_weight_1 s I E j n τ x = 0
  · rwa [sum_eq_zero fun x hx => by rw [h x hx, Rat.cast_zero, abs_zero]]
  push Not at h
  obtain ⟨x₀, hx₀, eva_108⟩ := h
  obtain ⟨r, i₀, ω, -, rfl⟩ := exists_coordinate_factor_of_nonzero eva_108
  let U : Finset (Fin n → κ) := {i | ThetaIndexPattern s τ r i}
  have hU (i) (hi : i ∈ U) : ThetaIndexPattern s τ r i := (mem_filter.1 hi).2
  calc ∑ x ∈ W, |(rational_configuration_weight_1 s I E j n τ x : ℝ)|
      ≤ ∑ x ∈ U.image fun i => eval2_pderiv_sum_smul_map s E r i ω, |(rational_configuration_weight_1 s I E j n τ x : ℝ)| := by
        rw [← sum_filter_ne_zero W]
        refine sum_le_sum_of_subset_of_nonneg (fun x hx' => ?_) fun _ _ _ => abs_nonneg _
        obtain ⟨hx, hx0⟩ := mem_filter.1 hx'
        obtain ⟨r', i, ω', ho, rfl⟩ := exists_coordinate_factor_of_nonzero (Rat.cast_ne_zero.1 (abs_ne_zero.1 hx0))
        obtain ⟨rfl, rfl⟩ := coordinate_factor_data_injective ((hW _ hx).trans (hW _ hx₀).symm)
        exact mem_image_of_mem _ (by simpa [U] using ho)
    _ = ∑ i ∈ U, ∏ k, theta_entry s (r k) (i k) := by
        rw [sum_image fun i _ i' _ e => (coordinate_factor_injective (congrFun e _)).1]
        refine sum_congr rfl fun i hi => ?_
        rw [(hU i hi).configuration_weight_eq_prod, Rat.cast_prod, abs_prod]
        simp only [Rat.cast_intCast]
    _ ≤ M := hM r U hU

theorem exists_theta_pattern_with_fiber_sum_bound (hn : 0 < n) (h : rational_configuration_weight_1 s I E j n τ ≠ 0) :
    ∃ (r₀ : Fin n → ρ) (i₀ : Fin n → κ), ThetaIndexPattern s τ r₀ i₀ ∧ ∀ (a : Fin n → matrix_family_index ρ κ I j)
      (W : Finset (real_matrix_index E → Fin n → matrix_family_index ρ κ I j)), (∀ x ∈ W, x (.inl true) = a) →
      ∑ x ∈ W, |(rational_configuration_weight_1 s I E j n τ x : ℝ)| ≤
        Real.exp (weighted_multiplicity_sum (theta_entry s) n (mem_and_valuation_lt_one_of_specialization r₀ i₀) + Fintype.card ρ * Fintype.card κ * Real.log (n + 1)) := by
  classical
  obtain ⟨r₁, i₁, -, h₁⟩ := exists_theta_index_pattern h
  obtain ⟨⟨r₀, i₀⟩, h₀, hmax⟩ := exists_max_image
    (univ.filter fun p : (Fin n → ρ) × (Fin n → κ) => ThetaIndexPattern s τ p.1 p.2)
    (fun p => weighted_multiplicity_sum (theta_entry s) n (mem_and_valuation_lt_one_of_specialization p.1 p.2)) ⟨(r₁, i₁), by simpa using h₁⟩
  refine ⟨r₀, i₀, (mem_filter.1 h₀).2, matrix_family_sum_bound (Real.exp_pos _).le fun r U hU => ?_⟩
  rw [Real.exp_add, mul_comm, ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log (by positivity)]
  refine sum_le_joint_type_bound r U _ (Real.exp_pos _).le fun i hi => ?_
  refine (sum_prod_le_exp_weight (theta_entry s) hn r (mem_and_valuation_lt_one_of_specialization r i) _ (fun i' hi' => (mem_filter.1 hi').2) fun i' hi' k => ?_).trans
    (Real.exp_le_exp.2 (hmax (r, i) (by simpa using hU i hi)))
  exact abs_pos.2 (Int.cast_ne_zero.2 ((hU i' (mem_filter.1 hi').1).ne k))

end Ari_102.FiniteConfigurations.FiniteAverages_2
