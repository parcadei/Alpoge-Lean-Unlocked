import P.AdmissibleSubobjectAction_M14858
import P.LieWordBoundOfInjectiveSumElim_M54676

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

theorem modular_independence_weight_bound : modular_quotient_condition := by
  intro hS hA hB hK L _ S G e ζ lam D β hβ
  obtain ⟨-, -, -, h_le_8549, h_arg_5286, -, -⟩ := hS L S
  obtain ⟨-, -, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, -⟩ := hK L S G e ζ lam D
  have hn := (mem_filter.1 hβ).1
  obtain ⟨wed_100, hfe⟩ := (h_arg_5286 D.submodule_valuation_law β hn).2 hβ
  obtain ⟨pairing_neg_left, eva_108, hff, hγ⟩ := h_le_8549 β hn wed_100
  have hw := (hγ _ (S.adjoint_mem_iff.2 pairing_neg_left)).2 (.inr rfl)
  have hd : S.d (S.adj_100 β).1 = 0 := (D.submodule_valuation_law.2 _ (S.adjoint_mem_iff.2 hn)).2 (by
    rw [S.pointwise_refl_eq_1]; exact (mem_filter.1 hβ).2)
  have hPQ : S.adj_100 β ≠ S.adj_100 (S.nonproportional_of_distinct_unit_residues β) := fun h => eva_108 (S.adjoint_relation_injective_1 h).symm
  have e1 := D.edge β hn
  have e2 := D.edge _ pairing_neg_left
  have def_101 := fun k => shifted_commutator_sandwich_eq_zero k β
  have ist_100 := fun k => shifted_commutator_sandwich_eq_zero k (S.nonproportional_of_distinct_unit_residues β)
  have matrix_criterion_of_valuation_reduction := fun k => (shifted_commutator_sandwich_eq_zero k (S.adj_100 β)).1
  have kf : ∀ (k : ℕ), ∀ β ∈ S.level_seven_fiber_relations, (G.π ^ k) β ∈ S.level_seven_fiber_relations ∧ S.nonproportional_of_distinct_unit_residues ((G.π ^ k) β) = (G.π ^ k) (S.nonproportional_of_distinct_unit_residues β) := by
    intro k
    induction k with
    | zero => exact fun β h => ⟨h, rfl⟩
    | succ k ih =>
      intro β h
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← (ih β h).2]
      exact ⟨(mul_106 _).2.2 (ih β h).1, ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ (ih β h).1⟩
  rcases hP : S.adj_100 β with ⟨w, P⟩
  rcases hQ : S.adj_100 (S.nonproportional_of_distinct_unit_residues β) with ⟨w', Q⟩
  rw [hP] at e1 hd
  rw [hQ] at e2
  rw [hP, hQ] at hw hPQ
  obtain rfl : w' = w := hw
  have hg := (D.submodule_valuation_law.1 w').2 hd
  have hB' := (hB L (S.K w') (S.X w') P Q hg fun h => hPQ (h ▸ rfl)).1
  have inj : ∀ {A B : Place_1 L (S.K w')}, (⟨w', A⟩ : S.monodromy_comparison_condition) = ⟨w', B⟩ → A = B := fun h => by simpa using h
  refine ⟨fun k φ φ' h h1 h2 => ?_, fun φ h h1 => ?_⟩
  · have h' : (G.π ^ k) (S.nonproportional_of_distinct_unit_residues β) = S.nonproportional_of_distinct_unit_residues β := by rw [← (kf k β hβ).2, h]
    have p1 := (def_101 k).2
    have p2 := (ist_100 k).2
    have projection_eq_of_bracket_eq_zero := matrix_criterion_of_valuation_reduction k
    rw [h] at p1
    rw [h'] at p2
    rw [p1, hP] at projection_eq_of_bracket_eq_zero
    obtain ⟨ψ, hψ⟩ := scaled_product_le_scaled_sq k w' projection_eq_of_bracket_eq_zero.symm
    rw [hP, hψ.2.2] at p1
    rw [hQ, hψ.2.2] at p2
    have evr_100 := (hB' ψ).1 (inj p1) (inj p2)
    have a1 := e1 k φ ψ h h1 hψ
    have a2 := e2 k φ' ψ h' h2 hψ
    rw [mul_add, pow_add, ← a1, ← a2]
    linear_combination (-(eventually_exists_algebraic_model φ β.2 * eventually_exists_algebraic_model φ' (S.nonproportional_of_distinct_unit_residues β).2)) * evr_100
  · have h' : G.π (S.nonproportional_of_distinct_unit_residues β) = β := by rw [← ad_mul_vec_eq_inclusion_mul_ad_mul_projection β hβ, h, hff]
    have p1 := (def_101 1).2
    have p2 := (ist_100 1).2
    have projection_eq_of_bracket_eq_zero := matrix_criterion_of_valuation_reduction 1
    rw [show (G.π ^ 1) β = S.nonproportional_of_distinct_unit_residues β from h] at p1
    rw [show (G.π ^ 1) (S.nonproportional_of_distinct_unit_residues β) = β from h'] at p2
    rw [p1, hP, hQ] at projection_eq_of_bracket_eq_zero
    obtain ⟨ψ, hψ⟩ := scaled_product_le_scaled_sq 1 w' projection_eq_of_bracket_eq_zero.symm
    rw [hP, hQ, hψ.2.2] at p1 p2
    have h2 := (connected_invariant_open_comparison 1 w' ψ hψ).2.1 2
    rw [(hB' ψ).2 (inj p1) (inj p2)] at    h2
    have a1 := e1 2 φ 1 (by rw [pow_two,   Equiv.Perm.mul_apply, h, h']) h1 h2
    rw [((hA L _ (S.X w')).1 P).2, mul_one] at a1
    rw [a1, ← h, (D.len β hn).2, two_mul]

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
