module

public import P.SublatticeShiftAndTailConditions_M18939

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {U : (∀ v, Z v) → ℚ}

def integral_functional_condition (T : (∀ v, Y v) → ℚ) : Prop := ∃ w : WeightedFiniteSets V, rational_weight_compatibility w.exists_ring_model_of_product_independence T

namespace integral_functional_condition

theorem exists_ring_model_of_product_independence (z : WeightedFiniteSets V) : integral_functional_condition z.exists_ring_model_of_product_independence := ⟨z, tensor_comparison.exists_root_reflection_matrix _, tensor_comparison.exists_root_reflection_matrix _⟩

theorem congr (h : integral_functional_condition S) (e : rational_weight_compatibility S T) : integral_functional_condition T :=
  let ⟨w, h₁, h₂⟩ := h; ⟨w, h₁.trans e.1, e.2.trans h₂⟩

theorem local_factor_congruence (h : integral_functional_condition T) : T ≠ 0 :=
  let ⟨w, h₁, _⟩ := h; h₁.exists_residue_specialization.local_factor_congruence w.model_ne_zero_of_coeff_ne_zero

theorem finite_monomial_family_bound (h : integral_functional_condition T) : Integral T := let ⟨w, _, h₂⟩ := h; h₂.finite_monomial_family_bound w.finite_monomial_family_bound

private theorem valuation_comparison_of_transcendental {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Finset V) (n : ι → ℕ) :
    integral_functional_condition (family_comparison_of_pointwise (X := fun i _ => Fin (n i + 1)) fun i => finite_product_integrality (S i)) := by
  let e := Fintype.equivFin ι
  refine ⟨⟨_, S ∘ e.symm, n ∘ e.symm⟩, rational_weight_compatibility.finite_blowup_sequence_of_relation
    (fun _ => Equiv.piCongrLeft (fun i => Fin (n i + 1)) e.symm) fun x => ?_⟩
  exact Fintype.prod_equiv e.symm _ _ fun j => by simp

protected theorem family_comparison_of_pointwise {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, integral_functional_condition (T i)) :
    integral_functional_condition (family_comparison_of_pointwise T) := by
  choose w hw using h
  refine ((valuation_comparison_of_transcendental (fun p : Σ i, Fin (w i).m => (w p.1).S p.2) fun p => (w p.1).n p.2).congr
    (rational_weight_compatibility.finite_blowup_sequence_of_relation (fun _ => Equiv.piCurry fun i j => Fin ((w i).n j + 1)) fun _ => ?_)).congr
    ⟨tensor_comparison.family_comparison_of_pointwise fun i => (hw i).1, tensor_comparison.family_comparison_of_pointwise fun i => (hw i).2⟩
  exact Fintype.prod_sigma _

protected theorem exists_uniform_valuation_bound_of_is_algebraic (h : integral_functional_condition T) (n : ℕ) : integral_functional_condition (exists_uniform_valuation_bound_of_is_algebraic n T) :=
  integral_functional_condition.family_comparison_of_pointwise fun _ => h

protected theorem exists_bounded_integer_kernel_generators (hS : integral_functional_condition S) (hT : integral_functional_condition T) : integral_functional_condition (exists_bounded_integer_kernel_generators S T) := by
  letI : ∀ b v, Fintype (cond b (X v) (Y v)) := fun b v => by
    cases b <;> dsimp only [cond] <;> infer_instance
  refine (integral_functional_condition.family_comparison_of_pointwise (X := fun b v => cond b (X v) (Y v))
    (T := fun b => match b with | true => S | false => T) fun b => b.rec hT hS).congr
    ⟨tensor_comparison.sub' (fun _ z => (z true, z false)) fun _ => Fintype.prod_bool _,
      tensor_comparison.sub' (fun v p b => (Bool.rec p.2 p.1 b : cond b (X v) (Y v))) fun _ => by
        simp only [family_comparison_of_pointwise, Fintype.prod_bool]; rfl⟩

protected theorem finite_product_integrality {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (S : Finset V) :
    integral_functional_condition (finite_product_integrality (A := M) S) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := M))
  refine ((integral_functional_condition.exists_ring_model_of_product_independence ⟨1, fun _ => S, fun _ => n⟩).congr
    (endomorphism_product_single (finite_product_integrality (A := Fin (n + 1)) S))).congr
    ⟨tensor_comparison_of_card_le S ?_, tensor_comparison_of_card_le S ?_⟩ <;> simp [hn]

end integral_functional_condition
end Ari_102.FiniteConfigurations
