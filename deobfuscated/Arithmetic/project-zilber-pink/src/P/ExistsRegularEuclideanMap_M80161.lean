module

public import P.VariableConditionExtend_M12880
public import P.ProductTransferLeft_M99404
import P.PolynomialExpressionBoundMapOfMonomial_M02063

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations
open FiniteBlockFamilies

theorem exists_regular_euclidean_map (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ) (he : ∀ i, 0 < e i)
    (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i))) :
    ∃ r : FinitelyGeneratedRelAlgClosedBase (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q)), MatrixNormConvexity r ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ))
        (m : Matrix κ ι ℚ),
        (∀ k i, 0 ≤ (b k).c i) → (∀ k i, 0 ≤ (a k).c i) →
        Tendsto (fun j => (homogeneous_zero_of_linear_tests 1 (fun k => (product_index_transfer (n j) j (b k).c).up (-(b k).h))
          (fun i => (product_index_transfer (n j) j (a i).c).up (a i).h) m).ex F 1) bounded_polynomial_field_transfer
          (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
            (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hle : (bounded_polynomial_field_transfer : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
  have h_loc_20222 : binary_lattice_criterion (bounded_polynomial_field_transfer : Filter ℕ) (local_transfer_at n e) := fun c => (binary_lattice_limit n e c).mono_left hle
  obtain ⟨r, hr, hs⟩ := eventually_trace_bounded F bounded_polynomial_field_transfer one_pos (local_transfer_at n e) (local_transfer_at n e) h_loc_20222 h_loc_20222 fun c k =>
      ⟨_, ((exponential_moment_tendsto F he hn c k).eventually
        (eventually_le_nhds (lt_add_one _))).filter_mono hle⟩
  refine ⟨r, ⟨hs, fun b a m ξ coordinate_values β β' θ hθ => ?_, fun b a m ζ ζ' β β' θ hθ => ?_, fun ξ ζ => ?_⟩,
    rational_tag_relation F he hn hle hr⟩
  · exact convex_matrix_estimate F n e hr m hθ (fun k => tag_angle_self θ (b k))
      (by rintro (_ | i) <;> first | rfl | exact tag_angle_self θ _)
  · exact convex_matrix_estimate F n e hr m hθ (by rintro (_ | k) <;> first | rfl | exact tag_angle_self θ _)
      fun i => tag_angle_self θ (a i)
  · exact tendsto_nhds_unique (flat_valuation_transfer.tendsto_of_flat_valuation_transfer F hr ξ ζ) ((exponential_moment_tendsto F he hn ξ ζ).mono_left hle)

end Ari_102.FiniteConfigurations
