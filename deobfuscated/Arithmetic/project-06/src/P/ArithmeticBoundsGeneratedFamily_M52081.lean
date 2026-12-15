module

public import P.Local_M53721
public import P.Core_M98024
import P.ExistsBoundedRationalWitness_M58771

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

theorem Full_1.arithmetic_bounds_generated_family (Z : Full_1) (D : ∀ ℓ : Nat.Primes, Z.Local_1 ℓ) {ρ : Type} [Fintype ρ] [DecidableEq ρ] (n : ℕ)
    (U : ρ → Z.M.Sub Unit) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ)
    (hU : ∀ j, U j ∈ Z.rational_measure_action.arithmetic_bounds_of_common_scale) (h0 : S 0 = weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U)
    (hS : ∀ i : Fin n, S (i + 1) = S i ⊔ int_102.Sub.homogeneous_gradient_estimate (fun j => (v j i : ℚ)) ⊤) (hn : S n = ⊤) :
    ∃ w, SupportedStochasticMatrix (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => Fin_101.eta_100 (U j)) fun i : Fin n => Fin_101.eta_100 (S (i + 1)) - Fin_101.eta_100 (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n, (D ℓ).R.T.rel ((D ℓ).prime_measure_data_1.disjoint_average_norm_dist_bounds (S (i + 1)))
        ((D ℓ).prime_measure_data_1.disjoint_average_norm_dist_bounds (S i) ⊔ int_102.Sub.homogeneous_gradient_estimate (fun j => v j i) (D ℓ).R.T.o) ≤
      ENNReal.ofReal (int_real_matrix_pairing (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) := by
  choose x b hx e using hU
  obtain rfl : U = fun j => (Z.F (x j)).step (b j) := funext e
  have h : ThetaMeasureMatrices.ColumnJoinFiltration (fun j => Z.F (x j)) b v S := ⟨h0.trans (ThetaMeasureMatrices.coordinate_sum_eq_identity_block _), hS, hn⟩
  obtain ⟨w, hw, le⟩ := ThetaMeasureMatrices.exists_supported_stochastic_matrix_1 (A := Finset Nat.Primes × Set.Ioi (0 : ℝ))
    (h.sum_assignments_eq_double_sum Z.rep.mass).le
    (fun a => ∑ ℓ ∈ a.1, ENNReal.ofReal (Real.log ℓ) * ThetaMeasureMatrices.local_subspace_measure (D ℓ) v S a.2)
    fun a ε hε => ThetaMeasureMatrices.step_family_multiplier_bound hx h a.2.2 D a.1 hε
  refine ⟨w, hw, ?_⟩
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun P => le_of_tendsto (tendsto_finsetSum P fun ℓ _ =>
    ENNReal.Tendsto.const_mul (ThetaMeasureMatrices.gradient_sup_estimate (D ℓ)) (.inr ENNReal.ofReal_ne_top)) ?_
  filter_upwards [eventually_gt_atTop 0] with ϑ theta_pos_1 using le (P, ⟨ϑ, theta_pos_1⟩)

end Ari_102
