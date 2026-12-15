module

public import P.VariableConditionExtend_M12880
public import P.ProductTransferLeft_M99404
import P.PolynomialExpressionBoundMapOfMonomial_M02063

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations

theorem exists_regular_euclidean_map (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ) (he : ∀ i, 0 < e i)
    (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i))) :
    ∃ r : FinitelyGeneratedRelAlgClosedBase (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q)), MatrixNormConvexity r ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ)) (m : Matrix κ ι ℚ),
        (∀ k i, 0 ≤ (b k).c i) → (∀ k i, 0 ≤ (a k).c i) →
        Tendsto (fun j => (homogeneous_zero_of_linear_tests 1 (fun k => (product_index_transfer (n j) j (b k).c).up (-(b k).h))
          (fun i => (product_index_transfer (n j) j (a i).c).up (a i).h) m).ex F 1) bounded_polynomial_field_transfer
          (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
            (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hhy : (bounded_polynomial_field_transfer : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have h_loc_8930 : binary_lattice_criterion (bounded_polynomial_field_transfer : Filter ℕ) (FiniteBlockFamilies.local_transfer_at n e) := fun ξ => (FiniteBlockFamilies.binary_lattice_limit n e ξ).mono_left hhy
  have h_loc_7251 := fun ξ ζ => (FiniteBlockFamilies.exponential_moment_tendsto F he hn ξ ζ).mono_left hhy
  obtain ⟨r, hr, hshift⟩ := eventually_trace_bounded F bounded_polynomial_field_transfer one_pos (FiniteBlockFamilies.local_transfer_at n e) (FiniteBlockFamilies.local_transfer_at n e) h_loc_8930 h_loc_8930
    fun ξ ζ => ⟨_, (h_loc_7251 ξ ζ).eventually_le_const (lt_add_one _)⟩
  refine ⟨r, ⟨hshift, fun b a m ξ coordinate_values β β' θ hθ => ?_, fun b a m ζ ζ' β β' θ hθ => ?_,
    fun ξ ζ => tendsto_nhds_unique (hr.tendsto_of_flat_valuation_transfer F ξ ζ) (h_loc_7251 ξ ζ)⟩,
    fun b a m hb ha => FiniteBlockFamilies.rational_tag_relation F he hn hhy hr b a m hb ha⟩
  · refine FiniteBlockFamilies.convex_matrix_estimate F n e hr m hθ (fun _ => FiniteBlockFamilies.tag_angle_self θ _) ?_
    rintro (_ | i)
    exacts [rfl, FiniteBlockFamilies.tag_angle_self θ _]
  · refine FiniteBlockFamilies.convex_matrix_estimate F n e hr m hθ ?_ fun _ => FiniteBlockFamilies.tag_angle_self θ _
    rintro (_ | k)
    exacts [rfl, FiniteBlockFamilies.tag_angle_self θ _]

end Ari_102.FiniteConfigurations
