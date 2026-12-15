module
public import P.FiniteSystemHypotheses_M63480
public import P.SpanNatCastMulLe_M05607
public import P.FinsetSumMemCone_M52545
public import P.EntropyLeLogCardOfLoc_M03106

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1.AdelicHaarMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {add_le_pow_add_succ : κ → ℕ} [∀ α, NeZero (add_le_pow_add_succ α)] {representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair]

theorem valuation_matrix_comp {K : Type} [Field K] (W : NormalizedMeasureAction K) {Γ Δ Δ' : Type} (Y : characteristic_locus → Γ) {f : Γ → Δ}
    {g : Γ → Δ'} (h : Setoid.ker f = Setoid.ker g) :
    witt_lift_matrix_condition W (fun o => f (Y o)) = witt_lift_matrix_condition W (fun o => g (Y o)) := by
  apply valuation_matrix_eq_of_same_fibers
  · intro ω ω' he
    exact (Setoid.ext_iff.mp h (Y ω) (Y ω')).mpr he
  · intro ω ω' he
    exact (Setoid.ext_iff.mp h (Y ω) (Y ω')).mp he

variable (D : RankOneComparisonData w c c₁ k κ add_le_pow_add_succ representation_mem_of_pair) {X : κ × Fin D.N → characteristic_locus → mem_of_coordinate_extension w.D representation_mem_of_pair}

theorem coordinate_factor_eq_mul (α : κ) : add_le_pow_add_succ α = w.m0 * D.M α * D.v₁ := by
  rw [D.factor_eq_prime_prod α]
  simp only [RankOneComparisonData.M, RankOneComparisonData.N₀]
  ring

theorem comparison_factors_ne_zero (α : κ) : w.m0 ≠ 0 ∧ D.M α ≠ 0 ∧ D.v₁ ≠ 0 ∧ D.v' α ≠ 0 := by
  have h1 : add_le_pow_add_succ α ≠ 0 := NeZero.ne _
  have h2 : representation_mem_of_pair ≠ 0 := NeZero.ne _
  rw [coordinate_factor_eq_mul D α] at h1
  rw [D.eq_mul_factor α] at h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; apply h1; simp [h]
  · intro h; apply h1; simp [h]
  · intro h; apply h1; simp [h]
  · intro h; apply h2; simp [h]

open Classical in
theorem sum_reduced_combined_coordinates (hX : siegel_uniformization_1 fun o i => X i o) {p : PadicComplexValuation L} (hp : p ∈ D.Ps ∪ D.P₂) :
    prime_power_fiber_scaling_finset_sum Finset.univ (fun i : κ × Fin D.N => (D.affine_product_remainder_le i.1 p).toNNReal • witt_lift_matrix_condition w.W (fun o =>
      (Ideal.Quotient.mk (D.padic_prime_ideal p) (w.conjugate_integer_family 1 (fun o => reduce_coordinates (add_le_pow_add_succ i.1) (X i o)) o),
        optional_coordinate_row (D.Ω i.1) (reduce_coordinates (add_le_pow_add_succ i.1) (X i o)), integral_coordinate_lift_1 (add_le_pow_add_succ i.1) (D.v' i.1) (X i o)))) = D.padic_coordinate_value X p := by
  haveI : NeZero w.m0 := ⟨w.radial_contraction.initial_index_pos_1.ne'⟩
  have h_le_5808 := joint_iff_marginals_and_independence.1 hX
  have h_loc_24996 : ∀ i : κ × Fin D.N, observable_relation (D.split_fiber_coordinates X i) (X i) := by
    intro i ω ω' h
    simp only [RankOneComparisonData.split_fiber_coordinates, RankOneComparisonData.integral_coordinate_lift, RankOneComparisonData.coordinate_system_data, FlatUltrafilterModel.conjugate_integer_family, h]
  unfold RankOneComparisonData.padic_coordinate_value
  by_cases hPs : p ∈ D.Ps
  · rw [if_pos hPs]
    unfold exists_iterate_close_to_constant
    refine congrArg (prime_power_fiber_scaling_finset_sum Finset.univ) (funext fun i => ?_)
    beta_reduce
    haveI : NeZero (D.M i.1) := ⟨(comparison_factors_ne_zero D i.1).2.1⟩
    haveI : NeZero D.v₁ := ⟨(comparison_factors_ne_zero D i.1).2.2.1⟩
    haveI : NeZero (D.v' i.1) := ⟨(comparison_factors_ne_zero D i.1).2.2.2⟩
    have h_le_329 : D.affine_product_remainder_le i.1 p = D.s i.1 p := by simp only [RankOneComparisonData.affine_product_remainder_le, if_pos hPs]
    rw [h_le_329]
    congr 1
    have hι : p.1.ι ((w.m0 : ℕ) : 𝓞 L) ≠ 0 := by
      rw [map_natCast]
      intro h0
      rw [CharP.cast_eq_zero_iff (prime_field_alg_closure p.1.P) (p.1.P : ℕ)] at h0
      have hlt : (w.m0 : ℝ) < ((p.1.P : ℕ) : ℝ) := lt_of_le_of_lt w.radial_contraction.initial_mass_le_extension (D.frobenius_at_places p hPs).2.1
      have hlt' : w.m0 < (p.1.P : ℕ) := by exact_mod_cast hlt
      exact absurd (Nat.le_of_dvd w.radial_contraction.initial_index_pos_1 h0) (not_le.mpr hlt')
    have hn : D.padic_prime_ideal p = RingHom.ker p.1.ι * Ideal.span {((w.m0 : ℕ) : 𝓞 L)} := by
      simp only [RankOneComparisonData.padic_prime_ideal, if_pos hPs]
    exact valuation_matrix_comp w.W (X i)
      (residue_kernel_of_prime_product (coordinate_factor_eq_mul D i.1) (D.eq_mul_factor i.1) (w.is_transcendence_basis_sum_elim 1) p.1.ι hι hn)
  · have hP2 : p ∈ D.P₂ := by
      rcases Finset.mem_union.1 hp with h | h
      · exact absurd h hPs
      · exact h
    rw [if_neg hPs]
    have hI : joint_observable_condition (D.split_fiber_coordinates X) := com_125.joint_observable_condition.joint_observable_of_related h_le_5808.2 h_loc_24996
    have hL : ∀ i, Loc (D.split_fiber_coordinates X i) := fun i => Loc.smooth_curve_pair_function (h_le_5808.1 i).1 (h_loc_24996 i)
    calc _ = exists_iterate_close_to_constant w.W (D.split_fiber_coordinates X) (D.a₂.toNNReal • 1) := by
          unfold exists_iterate_close_to_constant
          refine congrArg (prime_power_fiber_scaling_finset_sum Finset.univ) (funext fun i => ?_)
          haveI : NeZero (D.M i.1) := ⟨(comparison_factors_ne_zero D i.1).2.1⟩
          haveI : NeZero D.v₁ := ⟨(comparison_factors_ne_zero D i.1).2.2.1⟩
          haveI : NeZero (D.v' i.1) := ⟨(comparison_factors_ne_zero D i.1).2.2.2⟩
          have h_le_329 : D.affine_product_remainder_le i.1 p = D.a₂ := by simp only [RankOneComparisonData.affine_product_remainder_le, if_neg hPs, if_pos hP2]
          rw [h_le_329, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
          congr 1
          have hn : D.padic_prime_ideal p = Ideal.span {((w.m0 * D.N₀ : ℕ) : 𝓞 L)} := by
            simp only [RankOneComparisonData.padic_prime_ideal, if_neg hPs]
          exact valuation_matrix_comp w.W (X i)
            (residue_kernel_of_principal_ideal (coordinate_factor_eq_mul D i.1) (D.eq_mul_factor i.1) (w.is_transcendence_basis_sum_elim 1) ⟨D.u i.1, rfl⟩ hn)
      _ = D.a₂.toNNReal • exists_iterate_close_to_constant w.W (D.split_fiber_coordinates X) 1 := close_to_constant_smul w.W _ _
      _ = D.a₂.toNNReal • D.section_coordinate_condition X := by
          rw [first_iterate_eq_joint_value w.W hI hL]
          rfl

end com_125.Field.Quantitative_1.AdelicHaarMeasure
