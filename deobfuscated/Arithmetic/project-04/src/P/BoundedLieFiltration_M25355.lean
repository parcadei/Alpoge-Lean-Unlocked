module

public import P.SubspaceDivisorData_M61141

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1.DirectionalValuationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev BoundedLieFiltration := Bool ⊕ Unit → F

def exists_bounded_projection_code (b : BoundedLieFiltration) : Bool ⊕ Bool :=
  if b (.inl false) = 1 then .inr false else if b (.inl true) = 1 then .inr true else .inl (b (.inr ()) = 1)
def valid (b : BoundedLieFiltration) : Prop :=
  (b (.inl false) = 1 → b (.inl true) = 0 ∧ b (.inr ()) = 0) ∧ (b (.inl true) = 1 → b (.inr ()) = 0)
def filtered_action_condition (act : Prop) (b : BoundedLieFiltration) : Prop := (act → valid b) ∧ (¬ act → b = 0)

lemma sum_binary {K : Type} [AddCommMonoid K] (f : F → K) : ∑ t, f t = f 0 + f 1 := Fin.sum_univ_two f
lemma sum_binary_functions {K : Type} [AddCommMonoid K] (f : BoundedLieFiltration → K) :
    ∑ b, f b = ∑ u : F, ∑ v : F, ∑ w : F, f (Sum.elim (fun c => cond c v u) fun _ => w) := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun b => (b (.inl false), b (.inl true), b (.inr ())),
    fun p => Sum.elim (fun c => cond c p.2.1 p.1) fun _ => p.2.2, fun b => by ext ((_ | _) | _) <;> rfl,
    fun _ => rfl⟩ _ _ fun b => by congr 1; ext ((_ | _) | _) <;> rfl

variable (ψ : Bool ⊕ Bool → DifferentialHeightData) (act : Prop)
def matrix_lattice_of_coprime_level (s : finite_support_data) : DifferentialHeightData :=
  if act then s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b) else algebraic_independent_of_adjoin_eq_top (s = none)
def filtration_height_data (b : BoundedLieFiltration) : DifferentialHeightData := algebraic_independent_of_adjoin_eq_top (filtered_action_condition act b) * if act then ψ (exists_bounded_projection_code b) else 1

variable {ψ act}
lemma indicator_decomposition_of_action {D i : ℕ} {p : MonomialParameters} {I : Prop}
    (h : IndicatorDecomposition D i p I fun s => s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b)) :
    IndicatorDecomposition D i p (act → I) (matrix_lattice_of_coprime_level ψ act) := by
  unfold matrix_lattice_of_coprime_level
  by_cases ha : act
  · simpa only [ha, ite_true, forall_true_left] using h
  · simpa only [ha, ite_false, false_imp_iff] using IndicatorDecomposition.prime_measure_scale_estimate p

lemma filtration_height_indicator (s : finite_support_data) :
    matrix_lattice_of_coprime_level ψ act s = ∑ b : BoundedLieFiltration, algebraic_independent_of_adjoin_eq_top (∀ c, b (.inl c) = algebraic_independent_of_adjoin_eq_top (s = some c)) * filtration_height_data ψ act b := by
  rw [sum_binary_functions]
  by_cases ha : act <;> rcases s with _ | _ | _ <;>
    simp [sum_binary, matrix_lattice_of_coprime_level, filtration_height_data, filtered_action_condition, valid, exists_bounded_projection_code, ha, funext_iff]

lemma filtration_height_eq_zero {b : BoundedLieFiltration} (h0 : b (.inl false) = 1) (h1 : b (.inl true) = 1) : filtration_height_data ψ act b = 0 := by
  have : ¬ filtered_action_condition act b := fun h => by
    by_cases ha : act
    · simpa [h1] using ((h.1 ha).1 h0).1
    · simp [h.2 ha] at h0
  simp [filtration_height_data, this]

lemma unit_coord_of_is_right {b : BoundedLieFiltration} (h : (exists_bounded_projection_code b).isRight) : b (.inl false) = 1 ∨ b (.inl true) = 1 := by
  unfold exists_bounded_projection_code at h; split_ifs at h <;> simp_all

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1.DirectionalValuationData
