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

def generic_point_degree_comparison (e : J → J') (f : h_arg_10907 → Kv) (y : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F) (p : J' × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ h_arg_10907)) : F :=
  if o : ∃ j, e j = p.1 then y (o.choose, p.2.map id f) else 0

lemma generic_point_coordinate_comparison [Nonempty J] (e : J → J') (f : h_arg_10907 → Kv) (p : J' × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ h_arg_10907)) : depends_on_one_coordinate (generic_point_degree_comparison e f · p) :=
  depends_on_one_coordinate.depends_on_one_coordinate_dite (fun _ => .exists_complex_lattice_realization _) fun _ => .const _

lemma generic_point_reindex_apply {e : J → J'} (he : e.Injective) (f : h_arg_10907 → Kv) (y : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F) (j k) :
    generic_point_degree_comparison e f y (e j, k) = y (j, k.map id f) := by
  have o : ∃ i, e i = e j := ⟨j, rfl⟩
  rw [generic_point_degree_comparison, dite_eq_left o, he o.choose_spec]

lemma integral_realization_invariant {e : J → J'} (he : e.Injective) {f : h_arg_10907 → Kv} (hf : f.Surjective) (y : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F) :
    IntegralFieldRealization y = IntegralFieldRealization (generic_point_degree_comparison e f y) := by
  have h1 : IntegralFieldRealization y = IntegralFieldRealization fun p : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ h_arg_10907) => y (p.1, p.2.map id f) := by
    simp only [IntegralFieldRealization, hf.forall, Sum.map_inl, Sum.map_inr, id]
  rw [h1, selected_coordinate_lift (K := Unit) (fun _ (p : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ h_arg_10907)) => y (p.1, p.2.map id f)) (generic_point_degree_comparison e f y) fun _ => e]
  · simp
  · intro j hj
    by_cases o : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := o
      exact ⟨(), i, (generic_point_reindex_apply he ..).symm.trans hj, rfl⟩
    · simp [generic_point_degree_comparison, o] at hj
  · intro _ i _
    simp only [generic_point_reindex_apply he]
    exact ⟨fun _ => trivial, fun _ => trivial, fun _ _ _ => trivial, fun j _ => ⟨fun o => he o, trivial⟩⟩

variable [Fintype I] [LinearOrder I] [Fintype Kv] {h n N τ v : ℕ}

lemma differential_height_comparison [Nonempty Kv] (eventually_residue_span_bound : Fin h → Kv) (hn : n + 1 ≤ N) (hN : N ≤ 2 ^ τ) (wed_100 : card Kv ≤ v) :
    height_comparison (N * (5 * (h + τ) + 3)) (N * τ) (differential_height_data (n := n + 1) eventually_residue_span_bound) (IntegralFieldRealization (J := Fin (2 * N)) (PrimeAdicLiftingHypotheses := Fin τ) (Kv := Fin v)) := by
  obtain ⟨L, r, h1, h2, h3, h4⟩ := exists_coordinatewise_family eventually_residue_span_bound (hn.trans hN)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool × Fin (n + 1)) (β := Fin (2 * N))
    (by simp; omega)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin v) (by simpa using wed_100)
  refine height_comparison.target ⟨_, inferInstance, L, r, ?_, growth_le_of_power_bound h2 ?_, h3, h1, h4⟩ _ (generic_point_coordinate_comparison e _)
    (integral_realization_invariant e.injective (Function.invFun_surjective e'.injective))
  · simpa using Nat.mul_le_mul_right τ hn
  · exact Nat.mul_le_mul_right _ (by omega)

lemma exists_bounded_coordinate_family_1 [Nonempty I] [Nonempty Kv] (eventually_residue_span_bound : Fin h → Kv) (hI : card I ≤ N) (hN : N ≤ 2 ^ τ) (wed_100 : card Kv ≤ v) :
    ∃ σ : (I × Kv → F) → Equiv.Perm I, (∀ x, RationalBoxApproximation (fun p => integral_field_realization_norm_of_coords fun b => x (p, eventually_residue_span_bound b)) (σ x)) ∧
      differential_height_family_condition_1 (N * (5 * (h + τ) + 3)) (N * τ) (exists_perm_iff_constant_on_classes σ) (IntegralFieldRealization (J := Fin (2 * N)) (PrimeAdicLiftingHypotheses := Fin τ) (Kv := Fin v)) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  refine ⟨fun x => o.toEquiv.permCongr (Tuple.sort fun q => integral_field_realization_norm_of_coords fun b => x (o q, eventually_residue_span_bound b)), fun x p q l => ?_, ?_⟩
  · obtain ⟨a, b⟩ := Tuple.eq_sort_iff.1 (rfl : Tuple.sort (fun q => integral_field_realization_norm_of_coords fun b => x (o q, eventually_residue_span_bound b)) = _)
    have l := o.symm.strictMono l
    exact (a l.le).lt_or_eq.imp id fun c => ⟨c, o.strictMono (b _ _ l c)⟩
  · refine ((differential_height_comparison eventually_residue_span_bound (e.symm.trans_le hI) hN wed_100).comp (fun (x : I × Kv ⊕ I × Kv → F) y =>
      x (cond y.1 Sum.inr Sum.inl (o y.2.1, y.2.2))) fun _ => .exists_complex_lattice_realization _).congr fun x => indicator_congr ?_
    rw [funext_iff, Prod.forall, o.surjective.forall]
    simp [exists_perm_iff_constant_on_classes]

end
end Ari_102.PolynomialEliminationData.FiniteFamilies_6
