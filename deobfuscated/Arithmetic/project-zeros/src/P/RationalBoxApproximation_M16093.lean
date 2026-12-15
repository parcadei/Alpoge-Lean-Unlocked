module

public import P.ExistsUniformTraceBound_M88266
public import P.ExistsCombinedThetaData_M77173
public import Mathlib.Data.Fintype.Sort

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteFamilies_6
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

variable {I J J' PrimeAdicLiftingHypotheses Kv h_arg_10907 : Type}

def RationalBoxApproximation [LinearOrder I] (f : I → ℕ) (σ : I → I) : Prop :=
  ∀ p q, p < q → f (σ p) < f (σ q) ∨ f (σ p) = f (σ q) ∧ σ p < σ q

def exists_perm_iff_constant_on_classes (σ : (I × Kv → F) → Equiv.Perm I) (x : I × Kv → F) (p : I × Kv) : F := x (σ x p.1, p.2)

def generic_point_degree_comparison (e : J → J') (f : h_arg_10907 → Kv) (y : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F)
    (p : J' × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ h_arg_10907)) : F :=
  if o : ∃ j, e j = p.1 then y (o.choose, p.2.map id f) else 0

lemma generic_point_reindex_apply {e : J → J'} (he : e.Injective) (f : h_arg_10907 → Kv) (y : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F)
    (j k) :
    generic_point_degree_comparison e f y (e j, k) = y (j, k.map id f) := by
  have o : ∃ j', e j' = e j := ⟨j, rfl⟩
  simp only [generic_point_degree_comparison, o, dite_true, he o.choose_spec]

lemma integral_realization_invariant {e : J → J'} (he : e.Injective) {f : h_arg_10907 → Kv} (hf : f.Surjective)
    (y : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F) :
    IntegralFieldRealization y = IntegralFieldRealization (generic_point_degree_comparison e f y) := by
  rw [selected_coordinate_lift (K := Unit) (fun _ p => y (p.1, p.2.map id f)) (generic_point_degree_comparison e f y) (fun _ => e) ?_ ?_,
    Fintype.prod_unique]
  · simp only [IntegralFieldRealization, Sum.map_inl, Sum.map_inr, id_eq, hf.forall]
  · intro j h
    by_cases o : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := o
      exact ⟨(), i, by simpa [generic_point_reindex_apply he] using h, rfl⟩
    · simp [generic_point_degree_comparison, o] at h
  · intro _ i _
    refine ⟨fun b => generic_point_reindex_apply he f y i _, fun k => generic_point_reindex_apply he f y i _, fun _ _ _ => rfl,
      fun j _ => ⟨fun h => he h, by simp only [generic_point_reindex_apply he, Sum.map_inl, id_eq]⟩⟩

variable [Fintype I] [LinearOrder I] [Fintype Kv] {h n N τ v : ℕ}

lemma differential_height_comparison [Nonempty Kv] (eventually_residue_span_bound : Fin h → Kv) (hn : n + 1 ≤ N) (hN : N ≤ 2 ^ τ)
    (wed_100 : card Kv ≤ v) :
    height_comparison (N * (5 * (h + τ) + 3)) (N * τ) (differential_height_data (n := n + 1) eventually_residue_span_bound)
      (IntegralFieldRealization (J := Fin (2 * N)) (PrimeAdicLiftingHypotheses := Fin τ) (Kv := Fin v)) := by
  obtain ⟨L, r, hr, hL, sg, e⟩ := exists_coordinatewise_family (τ := τ) eventually_residue_span_bound (hn.trans hN)
  obtain ⟨e1⟩ :=
    Function.Embedding.nonempty_of_card_le (α := Bool × Fin (n + 1)) (β := Fin (2 * N))
      (by simp; omega)
  obtain ⟨e2⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin v) (by simpa using wed_100)
  refine height_comparison.target (height_comparison.mono ⟨_, inferInstance, L, r, by simp, hL, sg, hr, e⟩
    (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ hn)) (generic_point_degree_comparison e1 (Function.invFun e2))
    (fun _ => depends_on_one_coordinate.depends_on_one_coordinate_dite (fun _ => .exists_complex_lattice_realization _) fun _ => .const 0)
    (integral_realization_invariant e1.injective (Function.invFun_surjective e2.injective))

lemma exists_bounded_coordinate_family_1 [Nonempty I] [Nonempty Kv] (eventually_residue_span_bound : Fin h → Kv) (hI : card I ≤ N) (hN : N ≤ 2 ^ τ)
    (wed_100 : card Kv ≤ v) :
    ∃ σ : (I × Kv → F) → Equiv.Perm I, (∀ x, RationalBoxApproximation (fun p => integral_field_realization_norm_of_coords fun b => x (p, eventually_residue_span_bound b)) (σ x)) ∧
      differential_height_family_condition_1 (N * (5 * (h + τ) + 3)) (N * τ) (exists_perm_iff_constant_on_classes σ)
        (IntegralFieldRealization (J := Fin (2 * N)) (PrimeAdicLiftingHypotheses := Fin τ) (Kv := Fin v)) := by
  obtain ⟨n, hn⟩ : ∃ n, card I = n + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  let o := monoEquivOfFin I hn
  refine ⟨fun x => o.toEquiv.permCongr (Tuple.sort fun q => integral_field_realization_norm_of_coords fun b => x (o q, eventually_residue_span_bound b)),
    fun x p q hpq => ?_, ?_⟩
  · obtain ⟨m, st⟩ :=
      Tuple.eq_sort_iff.mp (rfl : Tuple.sort (fun q => integral_field_realization_norm_of_coords fun b => x (o q, eventually_residue_span_bound b)) = _)
    have hab : o.symm p < o.symm q := o.symm.lt_iff_lt.mpr hpq
    simp only [Equiv.permCongr_apply]
    rcases (m hab.le).lt_or_eq with h | h
    · exact .inl h
    · exact .inr ⟨h, o.lt_iff_lt.mpr (st _ _ hab h)⟩
  · unfold differential_height_family_condition_1
    refine ((differential_height_comparison (n := n) eventually_residue_span_bound (by omega) hN wed_100).comp
      (fun x (z : Bool × Fin (n + 1) × Kv) =>
        x (cond z.1 (.inr (o z.2.1, z.2.2)) (.inl (o z.2.1, z.2.2))))
      fun _ => .exists_complex_lattice_realization _).congr fun x => indicator_congr ?_
    simp [funext_iff, exists_perm_iff_constant_on_classes, o.surjective.forall]

end
end Ari_102.PolynomialEliminationData.FiniteFamilies_6
