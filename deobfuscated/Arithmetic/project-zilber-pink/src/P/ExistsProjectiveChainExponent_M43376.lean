module
public import P.AuxiliarySizeBounds_M63914
public import P.LocalExponentSumSubCorrection_M52190
import P.TruncatedOrbitApproximation_M26034

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace PrimeBoundParameters

theorem exists_projective_chain_exponent (hR : galois_number_field_condition_4) : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (Lp : ℕ) (t : Tow_100 g Lp)
    (L : PrimeBoundParameters) (G₀ e₀ ε₀ : ℝ), L.AuxiliarySizeBounds c sc g t G₀ e₀ ε₀ →
    ∀ (ExtendedLieSubalgebraData : ∀ r k, w.EquivariantApproximation sc.ω (L.MonotoneOrbitBounds k) sc.n (t.trunc r).concatenate_intervals G₀ G₀ e₀ sc.τ ε₀)
      (coordinate_relation_set : ∀ r k, w.EquivariantApproximation sc.ω (L.M k) sc.n (t.trunc r).concatenate_intervals G₀ G₀ e₀ sc.τ ε₀),
      dist ((w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • L.galois_approximation_vector w (fun r => (t.trunc r).concatenate_intervals) coordinate_relation_set))
          ((w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • L.point_x_coord w (fun r => (t.trunc r).concatenate_intervals) ExtendedLieSubalgebraData)) ≤
        L.n * g.β / sc.T := by
  obtain ⟨c, hc⟩ := exists_chain_approximation_exponent hR
  exact ⟨c, fun w sc g Lp t L G₀ e₀ ε₀ hF ExtendedLieSubalgebraData coordinate_relation_set => L.tower_approximation_of_size_bounds w t hF L.exi_138 L.M ExtendedLieSubalgebraData coordinate_relation_set
    (fun j hj => L.uniform_basis_coordinates hj.le) (fun j hj => L.reconstruct_basis_coordinates_mod hj.le)
    (fun k hk => (hc w sc g Lp t L G₀ e₀ ε₀ hF k hk).1)⟩

theorem exists_galois_chain_bound (hR : galois_number_field_condition_4) : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (Lp : ℕ) (t : Tow_100 g Lp)
    (L : PrimeBoundParameters) (G₀ e₀ ε₀ : ℝ), L.AuxiliarySizeBounds c sc g t G₀ e₀ ε₀ →
    ∀ (ExtendedLieSubalgebraData : ∀ r k, w.EquivariantApproximation sc.ω (L.MonotoneOrbitBounds k) sc.n (t.trunc r).concatenate_intervals G₀ G₀ e₀ sc.τ ε₀) (γ : residue_coordinate_space),
      (∀ k < L.n, prime_power_lift_condition_reindex γ (L.X k) = valuation_of_directional_difference (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * exists_uniform_adjoint_residual_bound L.R ω) →
      dist ((w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • (γ • L.point_x_coord w (fun r => (t.trunc r).concatenate_intervals) ExtendedLieSubalgebraData)))
          ((w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • L.point_x_coord w (fun r => (t.trunc r).concatenate_intervals) ExtendedLieSubalgebraData)) ≤
        2 * L.n * g.β / sc.T + 20 * L.n * sc.e * g.β := by
  obtain ⟨c, hc⟩ := exists_chain_approximation_exponent hR
  refine ⟨c, fun w sc g Lp t L G₀ e₀ ε₀ hF ExtendedLieSubalgebraData γ hγ => ?_⟩
  classical
  rcases Nat.eq_zero_or_pos L.n with form_nonneg_of_mem | hnpos
  · have h0 : L.point_x_coord w (fun r => (t.trunc r).concatenate_intervals) ExtendedLieSubalgebraData = 0 := by simp [point_x_coord, form_nonneg_of_mem, prime_power_fiber_scaling_finset_sum]
    rw [h0, pri_109]
    simp [form_nonneg_of_mem]
  obtain ⟨γ₀, h_arg_1800, -, -, -, h_arg_3217⟩ := L.reindex_admissible_parameter_pair
  let ν : w.A.M.F → w.A.X L.q₀ := fun y => (w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • y)
  have h_loc_17816 : ∀ (h : residue_coordinate_space) (y : w.A.M.F), ν (h • y) = h • ν y := by
    intro h y
    show (w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • h • y) = h • (w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • y)
    rw [(smul_comm h g.β.toNNReal y).symm]
    exact (w.A.action_equivariant_and_weight_invariant L.q₀ h (g.β.toNNReal • y) 0 ProjectiveKobayashiChain.o).1
  let x₀ := L.point_x_coord w (fun r => (t.trunc r).concatenate_intervals) ExtendedLieSubalgebraData
  let S₀ := prime_power_fiber_scaling_finset_sum (Finset.range L.n) fun k => (ExtendedLieSubalgebraData (L.n - k) k).Y (derivation_residue_set (L.MonotoneOrbitBounds k) (L.small (L.witt_root_polynomial_bounds 0) k))
  let S₁ := prime_power_fiber_scaling_finset_sum (Finset.range L.n) fun k => (ExtendedLieSubalgebraData (L.n - k) k).Y (derivation_residue_set (L.MonotoneOrbitBounds k) (L.small (L.witt_root_polynomial_bounds 1) k))
  let P₁ := prime_power_fiber_scaling_finset_sum (Finset.range L.n) fun k => (ExtendedLieSubalgebraData (L.n - k) k).Y (prime_power_lift_condition_reindex γ₀ (prime_power_lift_condition_reindex γ (L.X k)))
  have h_ne_zero_8 : L.small (L.witt_root_polynomial_bounds 0) = L.small (fun _ => 0) := by
    congr 1
    funext ω
    simp [witt_root_polynomial_bounds]
  have h_loc_5334 : γ₀ • x₀ = S₀ := by
    show γ₀ • prime_power_fiber_scaling_finset_sum _ _ = _
    rw [smul_finset_sum_character_1]
    refine finset_sum_character_congr_1 _ fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [(ExtendedLieSubalgebraData (L.n - k) k).eqv γ₀ (L.X k) (L.siegel_uniformization_coordinate_2 hk'), h_arg_1800 k hk', h_ne_zero_8]
  have hP₁ : γ₀ • γ • x₀ = P₁ := by
    show γ₀ • γ • prime_power_fiber_scaling_finset_sum _ _ = _
    rw [smul_finset_sum_character_1, smul_finset_sum_character_1]
    refine finset_sum_character_congr_1 _ fun k hk => ?_
    have hu := L.siegel_uniformization_coordinate_2 (Finset.mem_range.1 hk)
    rw [(ExtendedLieSubalgebraData (L.n - k) k).eqv γ (L.X k) hu, (ExtendedLieSubalgebraData (L.n - k) k).eqv γ₀ _ (hu.prime_power_lift_condition_reindex γ)]
  have iso : dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := by
    rw [← hP₁, ← h_loc_5334, h_loc_17816 γ₀ (γ • x₀), h_loc_17816 γ₀ x₀, _root_.dist_smul]
  have h_loc_18716 : ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
      dist (ν (prime_power_fiber_scaling_finset_sum (Finset.range L.n) fun k => (ExtendedLieSubalgebraData (L.n - k) k).Y (derivation_residue_set (L.MonotoneOrbitBounds k) (L.small (L.witt_root_polynomial_bounds c') k))))
        (ν x₀) ≤ L.n * g.β / sc.T := by
    intro c' hc'
    let v : ℕ → characteristic_locus → ℤ := fun j => if j = L.n then exists_uniform_adjoint_residual_bound L.R else L.small (L.witt_root_polynomial_bounds c') j
    have wed_100 : ∀ j < L.n, v j = L.small (L.witt_root_polynomial_bounds c') j := fun j hj => if_neg (by omega)
    have key := L.tower_approximation_of_size_bounds w t hF v L.MonotoneOrbitBounds ExtendedLieSubalgebraData ExtendedLieSubalgebraData
      (fun j hj => by rw [wed_100 j hj]; exact L.small_basis_coordinates_mod hc' hj)
      (fun j hj => by rw [wed_100 j hj]; exact L.small_set_preimage hc' hj)
      (fun k hk x x' h1 h2 => (hc w sc g Lp t L G₀ e₀ ε₀ hF k hk).2 c' hc' x x' h1 (by rw [wed_100 k hk] at h2; exact h2))
    rwa [finset_sum_character_congr_1 (Finset.range L.n) fun k hk => by rw [wed_100 k (Finset.mem_range.1 hk)]] at key
  have h_loc_21451 : ∀ y : w.A.M.F, y = P₁ ∨ y = S₁ → (g.β.toNNReal • y).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rintro y (rfl | rfl) <;> rw [Mri_100.residue_weight_eq_succ, projection_finset_sum_eq_zero _ _ fun k hk => ?_, mul_zero]
    · exact (ExtendedLieSubalgebraData (L.n - k) k).mean _ ((L.siegel_uniformization_coordinate_2 (Finset.mem_range.1 hk)).prime_power_lift_condition_reindex γ |>.prime_power_lift_condition_reindex γ₀)
    · exact (ExtendedLieSubalgebraData (L.n - k) k).mean _ (L.small_basis_coordinates_mod (Or.inr rfl) (Finset.mem_range.1 hk))
  have hβ : (g.β.toNNReal : ℝ) = g.β := Real.coe_toNNReal _ g.beta_condition.le
  have h_loc_6260 : dist (ν P₁) (ν S₁) ≤ g.β * (20 * sc.e) := by
    have h1 := ((w.A.pl L.q₀).filtration_projection_properties (g.β.toNNReal • P₁) (g.β.toNNReal • S₁)).1
    rw [normalize_eq_self_of_zero (h_loc_21451 _ (Or.inl rfl)), normalize_eq_self_of_zero (h_loc_21451 _ (Or.inr rfl)), MetricCone.dist_smul_smul, hβ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (L.equivariant_approximation_truncation w t hF hnpos ExtendedLieSubalgebraData γ γ₀ hγ h_arg_3217) g.beta_condition.le)
  have h1 := h_loc_18716 1 (Or.inr rfl)
  have h0 := h_loc_18716 0 (Or.inl rfl)
  have hn1 : (1 : ℝ) ≤ L.n := by exact_mod_cast hnpos
  have he : 0 ≤ sc.e := sc.ramification_index_pos.le
  have h_lt_186 : 0 ≤ g.β := g.beta_condition.le
  calc dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := iso
    _ ≤ dist (ν P₁) (ν S₁) + dist (ν S₁) (ν x₀) + dist (ν x₀) (ν S₀) := dist_triangle4 _ _ _ _
    _ ≤ g.β * (20 * sc.e) + L.n * g.β / sc.T + L.n * g.β / sc.T := by
        rw [dist_comm (ν x₀) (ν S₀)]
        gcongr
    _ ≤ 2 * L.n * g.β / sc.T + 20 * L.n * sc.e * g.β := by
        have : g.β * (20 * sc.e) ≤ 20 * L.n * sc.e * g.β := by nlinarith [mul_nonneg he h_lt_186]
        have e2 : 2 * L.n * g.β / sc.T = L.n * g.β / sc.T + L.n * g.β / sc.T := by ring
        linarith

end PrimeBoundParameters
end com_125
