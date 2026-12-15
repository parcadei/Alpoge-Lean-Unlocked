import P.WeightedSequenceRelations_M45545
import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154

set_option autoImplicit false
namespace UniformPoints_1.FiniteFieldGenerators_1.C
open IntermediateField UniformBounds_1 UniformPoints_1.ValuedFieldPolynomials_2 Set

theorem valuation_property_of_weighted_relations (exi_138 : UniformBounds_1.eventual_linear_change_height_criterion) (h : WeightedSequenceRelations) : weighted_sequence_valuation_extension_condition := by
  intro n k K _ _ _ _ z D fg exists_iterate_stable_prime_subset tb du gt m hm
  have e : ∀ m g, valuation_level_condition D (fun _ => 1) m g ↔ ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
      ∃ u : Fin n → O, O.valuation g ≤ O.valuation (Matrix.of fun i j => D i (u j)).det ^ m := fun m g => forall₃_congr fun O _ _ => by
    simp only [ceilDiv_one, Nat.sub_self, pow_zero, mul_one]
    exact ⟨fun p => (IsDiscreteValuationRing.exists_irreducible O).elim p, fun p _ _ => p⟩
  have e' : ∀ g, GT.Regular_1 D m g ↔ valuation_level_condition D (fun _ => 1) m g := fun g => Iff.trans (forall₃_congr fun O _ _ => exists_comm.trans (exists_congr fun u => by
    rw [← map_pow, O.valuation_le_iff]
    exact exists_congr fun _ => eq_comm)) (e m g).symm
  simp only [e']
  obtain ⟨l, -, g, symmetric_shear_conjugation, q⟩ := (exi_138 k K fg (Fin n) z D ⟨fg, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ _ z).1 gt
  have s : ∀ a, (∀ O : ValuationSubring K, O.valuation a ≤ ht z O) → valuation_level_condition D (fun _ => 1) l (a * g) := fun a p => (e l _).2 fun O d c => by
    obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := (q O ⟨d, c⟩).smul (γ' := 1) (mul_inv_le_one_of_le₀ (p O) zero_le)
    exact ⟨fun i => ⟨u i, u1 i⟩, mem_subfield_of_algebraic_sequence.trans_eq (one_mul _)⟩
  refine h n k K z D fg exists_iterate_stable_prime_subset tb du (fun _ => 1) ∅ (fun _ _ => rfl) ⟨l, ⟨fun a => (tb.isAlgebraic.1 a).tower_top_of_subalgebra_le (B := (adjoin_ratios_of_span D (fun _ => 1) l).toSubalgebra)
    (Algebra.adjoin_le (range_subset_iff.2 fun i => subset_adjoin _ _ ⟨_, _, s _ (log_height_le_of_comparison z · i), s 1 fun O => (map_one _).trans_le (one_le_height z O), ?_⟩))⟩⟩ m hm
  rw [one_mul, mul_div_cancel_right₀ _ symmetric_shear_conjugation]

end UniformPoints_1.FiniteFieldGenerators_1.C
