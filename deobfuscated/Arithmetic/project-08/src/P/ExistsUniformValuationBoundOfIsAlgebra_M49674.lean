module

public import P.SublatticeShiftAndTailConditions_M18939

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

private theorem rational_weight_compatibility_trans (h : rational_weight_compatibility S T) (h' : rational_weight_compatibility T U) : rational_weight_compatibility S U := ⟨h.1.trans h'.1, h'.2.trans h.2⟩

def integral_functional_condition (T : (∀ v, Y v) → ℚ) : Prop := ∃ w : WeightedFiniteSets V, rational_weight_compatibility w.exists_ring_model_of_product_independence T

namespace integral_functional_condition

theorem exists_ring_model_of_product_independence (z : WeightedFiniteSets V) : integral_functional_condition z.exists_ring_model_of_product_independence := ⟨z, tensor_comparison.exists_root_reflection_matrix _, tensor_comparison.exists_root_reflection_matrix _⟩

theorem congr (h : integral_functional_condition S) (e : rational_weight_compatibility S T) : integral_functional_condition T := let ⟨w, hw⟩ := h; ⟨w, rational_weight_compatibility_trans hw e⟩

theorem local_factor_congruence (h : integral_functional_condition T) : T ≠ 0 := let ⟨w, hw⟩ := h; hw.1.exists_residue_specialization.local_factor_congruence w.model_ne_zero_of_coeff_ne_zero

theorem finite_monomial_family_bound (h : integral_functional_condition T) : Integral T := let ⟨w, hw⟩ := h; hw.2.finite_monomial_family_bound w.finite_monomial_family_bound

private theorem valuation_comparison_of_transcendental {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Finset V) (n : ι → ℕ) :
    integral_functional_condition (family_comparison_of_pointwise (X := fun i _ => Fin (n i + 1)) fun i => finite_product_integrality (S i)) := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨⟨_, fun k => S (e k), fun k => n (e k)⟩,
    rational_weight_compatibility.finite_blowup_sequence_of_relation (fun _ => Equiv.piCongrLeft (fun i => Fin (n i + 1)) e) fun x => ?_⟩
  rw [family_comparison_of_pointwise, ← e.prod_comp]
  simp only [Equiv.piCongrLeft_apply_apply]
  rfl

protected theorem family_comparison_of_pointwise {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, integral_functional_condition (T i)) : integral_functional_condition (family_comparison_of_pointwise T) := by
  choose z hz using h
  refine integral_functional_condition.congr ?_ ⟨tensor_comparison.family_comparison_of_pointwise fun i => (hz i).1, tensor_comparison.family_comparison_of_pointwise fun i => (hz i).2⟩
  refine (valuation_comparison_of_transcendental (fun p : Σ i, Fin (z i).m => (z p.1).S p.2) fun p => (z p.1).n p.2).congr
    (rational_weight_compatibility.finite_blowup_sequence_of_relation (fun _ => Equiv.piCurry fun i j => Fin ((z i).n j + 1)) fun x => ?_)
  rw [family_comparison_of_pointwise, Fintype.prod_sigma]
  rfl

protected theorem exists_uniform_valuation_bound_of_is_algebraic (h : integral_functional_condition T) (n : ℕ) : integral_functional_condition (exists_uniform_valuation_bound_of_is_algebraic n T) := integral_functional_condition.family_comparison_of_pointwise (X := fun _ : Fin n => Y) fun _ => h

protected theorem exists_bounded_integer_kernel_generators (hS : integral_functional_condition S) (hT : integral_functional_condition T) : integral_functional_condition (exists_bounded_integer_kernel_generators S T) := by
  obtain ⟨z, hz⟩ := hS
  obtain ⟨w, hw⟩ := hT
  refine integral_functional_condition.congr ?_ ⟨hz.1.exists_bounded_integer_kernel_generators hw.1, hz.2.exists_bounded_integer_kernel_generators hw.2⟩
  exact (integral_functional_condition.family_comparison_of_pointwise fun b : Bool => exists_ring_model_of_product_independence (cond b z w)).congr
    ⟨tensor_comparison.sub' (fun _ x => (x true, x false)) fun x => Fintype.prod_bool _,
      tensor_comparison.sub' (fun _ x b => match b with | true => x.1 | false => x.2) fun x => by
        rw [Ari_102.family_comparison_of_pointwise, Fintype.prod_bool]
        rfl⟩

protected theorem finite_product_integrality {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (S : Finset V) :
    integral_functional_condition (finite_product_integrality (A := M) S) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := M))
  refine integral_functional_condition.congr (S := finite_product_integrality (A := Fin (n + 1)) S) ?_
    ⟨tensor_comparison_of_card_le S (by simp [hn]), tensor_comparison_of_card_le S (by simp [hn])⟩
  exact ⟨⟨1, fun _ => S, fun _ => n⟩, endomorphism_product_single _⟩

end integral_functional_condition
end Ari_102.FiniteConfigurations
