import P.ModelLiftingPrinciples_M50454

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Count_1

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace number_field_finset_measure

variable {X : Type}

def ultrametric_theta_torsion_criterion (s : Set X) : Submodule ℂ (X → ℂ) where
  carrier := {f | ∀ x ∉ s, f x = 0}
  add_mem' := by
    intro f g hf hg x hx
    simp [hf x hx, hg x hx]
  zero_mem' := by
    intro x _
    rfl
  smul_mem' := by
    intro c f hf x hx
    simp [hf x hx]

def exists_bounded_stabilizer_lift (s : Set X) : ultrametric_theta_torsion_criterion s ≃ₗ[ℂ] (s → ℂ) := by
  classical
  exact
    { toFun := fun f x => f.1 x
      invFun := fun g => ⟨fun x => if h : x ∈ s then g ⟨x, h⟩ else 0, by
        intro x hx
        simp [hx]⟩
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl
      left_inv := by
        intro f
        apply Subtype.ext
        funext x
        by_cases hx : x ∈ s
        · simp [hx]
        · simp only [hx, dite_false]
          exact (f.2 x hx).symm
      right_inv := by
        intro g
        funext x
        simp }

theorem finrank_finite_support (s : Set X) (hs : s.Finite) : Module.finrank ℂ (ultrametric_theta_torsion_criterion s) = s.ncard := by
  have := hs.fintype
  rw [(exists_bounded_stabilizer_lift s).finrank_eq, Module.finrank_fintype_fun_eq_card, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]

end number_field_finset_measure

theorem number_field_finset_measure : has_continuous_derivative := by
  intro _ X _ U φ hU
  have hlo_133 : ∀ ξ, U.exists_nearby_value_with_bounded_finset ξ = U.Ω := by
    intro ξ
    ext x
    simp only [BoundaryClosedFlags.exists_nearby_value_with_bounded_finset, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩
  have hfin : U.Ω.Finite := by
    have := hU.2.2.2 0
    rwa [hlo_133] at this
  have hadj : U.exists_spanning_families_of_power_bound φ = (number_field_finset_measure.ultrametric_theta_torsion_criterion U.Ω : Set (X → ℂ)) := by
    ext f
    constructor
    · intro hf
      exact hf.2.1
    · intro hf
      refine ⟨?_, hf, ?_⟩
      · intro O σ _
        exact (differentiable_of_subsingleton (𝕜 := ℂ)).differentiableOn
      · unfold BoundaryClosedFlags.paired_integrals_eq_diagonal
        have hconst : ∀ ξ : Space_1 0, (∑' x : U.exists_nearby_value_with_bounded_finset ξ,
            ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
            ∑' x : U.exists_nearby_value_with_bounded_finset 0, ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)) := by
          intro ξ
          rw [Subsingleton.elim ξ 0]
        simp_rw [hconst]
        rw [lintegral_const]
        refine ENNReal.mul_lt_top ?_ ?_
        · have : Fintype (U.exists_nearby_value_with_bounded_finset 0) := (hU.2.2.2 0).fintype
          rw [tsum_fintype]
          refine ENNReal.sum_lt_top.mpr fun x _ => ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
          exact ENNReal.pow_lt_top enorm_lt_top
        · simp [MeasureTheory.volume_pi]
  have exists_weighted_homogeneous_monic_relation : U.finrank_adjoin_le_card_of_galois_labels = U.Ω.ncard := by
    unfold BoundaryClosedFlags.finrank_adjoin_le_card_of_galois_labels
    simp_rw [hlo_133]
    exact ciSup_const
  unfold dim
  rw [hadj, Submodule.span_eq, number_field_finset_measure.finrank_finite_support _ hfin, exists_weighted_homogeneous_monic_relation]

end w_arith.PolynomialLinearAlgebra_1.Count_1
