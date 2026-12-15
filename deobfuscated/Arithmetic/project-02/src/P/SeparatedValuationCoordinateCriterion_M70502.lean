module
public import P.AnalyticGroupCoordinatesAtOne_M09964

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Mie_100 k L]

theorem separated_valuation_coordinate_criterion {x y : L} (P : PadicComplexValuation k L) {a b : k}
    (hx : P.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k L a) = 1) (hy : P.1 (y - algebraMap k L b) < 1)
    (hsep : ∀ Q : PadicComplexValuation k L, Q.1 (x - algebraMap k L a) < 1 → Q.1 (y - algebraMap k L b) < 1 → Q = P) :
    adjoin k {x, y} = ⊤ := by
  set M := adjoin k {x, y}
  have h_loc_19113 : x ∈ M := subset_adjoin k _ (Set.mem_insert x {y})
  have h_mem_436 : y ∈ M := subset_adjoin k _ (Set.mem_insert_of_mem x rfl)
  have hM : M ≠ ⊥ := fun h => by
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (h ▸ h_loc_19113)
    rw [← hc, ← map_sub, P.order_constant_eq_zero] at hx
    exact zero_ne_one hx
  have := Mie_100.fg_adjoin_and_is_transcendence_basis M hM
  let m := DifferentialLieComparison.polynomial_expression_bound_map_of_monomials (k := k) M.val
  have hφ : ∀ f : M, m.φ f = f := fun _ => rfl
  have hlo_133 : ∀ Q, m.exists_residue_specialization Q = m.exists_residue_specialization P → Q = P := fun Q hQ => by
    have key : ∀ (z : L) (hz : z ∈ M) (c : k), P.1 (z - algebraMap k L c) < 1 →
        Q.1 (z - algebraMap k L c) < 1 := fun z hz c h => by
      have e : z - algebraMap k L c = m.φ (⟨z, hz⟩ - algebraMap k M c) := rfl
      rw [e, valuation_map_lt_one_iff, hQ, ← valuation_map_lt_one_iff, ← e] at *
      exact h
    refine hsep Q (key x h_loc_19113 a ?_) (key y h_mem_436 b hy)
    rw [← P.valuation_factor_pos_of_finite (fun h => by simp [h, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at hx), hx]
    exact one_pos
  have hx' : x - algebraMap k L a = m.φ (⟨x, h_loc_19113⟩ - algebraMap k M a) := rfl
  have he : m.e P = 1 := by
    have := m.subgroup_invariant_map_injective P (⟨x, h_loc_19113⟩ - algebraMap k M a)
    rw [← hx', hx] at this
    exact Int.eq_one_of_mul_eq_one_right (m.ramification_index_pos P).le this.symm
  have hs : (m.exists_finite_field_parameters (m.exists_residue_specialization P)).toFinset = {P} :=
    Finset.ext fun Q => by simpa using ⟨hlo_133 Q, fun h => h ▸ rfl⟩
  have exists_weighted_homogeneous_monic_relation := ramification_index_eq_1 m (m.exists_residue_specialization P)
  rw [hs, Finset.sum_singleton, he] at exists_weighted_homogeneous_monic_relation
  have hsurj := (m.degree_eq_one_iff_surjective).1 (by exact_mod_cast exists_weighted_homogeneous_monic_relation.symm)
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨w, rfl⟩ := hsurj z
  exact w.2

end w_arith.scalar_extension_condition_1
