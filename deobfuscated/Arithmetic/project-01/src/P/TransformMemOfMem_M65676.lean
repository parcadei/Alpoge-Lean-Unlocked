module

public import P.Closed_M52314
public import P.BasePowMono_M19577

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Ari_102.FiniteMatrixBounds_1
open Closed_1
variable {T : Closed_1} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem eq_shift_neg_val (t : ℝ) (hS : S ∈ T.L ι) : T.exists_uniform_valuation_bound_of_is_algebraic t S = (T.shift (-t) ι ⟨S, hS⟩).1 := T.matrix_family_identity t ⟨S, hS⟩

theorem transform_mem_of_mem (t : ℝ) (hS : S ∈ T.L ι) : T.exists_uniform_valuation_bound_of_is_algebraic t S ∈ T.L ι := by
  rw [eq_shift_neg_val t hS]
  exact Subtype.prop _

theorem filtration_action_add (s t : ℝ) (hS : S ∈ T.L ι) : T.exists_uniform_valuation_bound_of_is_algebraic (s + t) S = T.exists_uniform_valuation_bound_of_is_algebraic s (T.exists_uniform_valuation_bound_of_is_algebraic t S) := by
  rw [eq_shift_neg_val _ hS, eq_shift_neg_val t hS, T.matrix_family_identity, neg_add, T.shift_add]

theorem abs_le_pow_of_mem_span_pow_zero_of_mem (hS : S ∈ T.L ι) : T.exists_uniform_valuation_bound_of_is_algebraic 0 S = S := by
  have h : T.shift 0 ι ⟨S, hS⟩ = ⟨S, hS⟩ := (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])
  rw [eq_shift_neg_val _ hS, neg_zero, h]

theorem span_power_bound_mono (t : ℝ) (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (h : S ≤ S') : T.exists_uniform_valuation_bound_of_is_algebraic t S ≤ T.exists_uniform_valuation_bound_of_is_algebraic t S' := by
  rw [eq_shift_neg_val t hS, eq_shift_neg_val t hS']
  exact (T.shift (-t) ι).monotone (show (⟨S, hS⟩ : T.L ι) ≤ ⟨S', hS'⟩ from h)

theorem rel_shift_eq_1 (t : ℝ) (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel (T.exists_uniform_valuation_bound_of_is_algebraic t S) (T.exists_uniform_valuation_bound_of_is_algebraic t S') = T.rel S S' := by
  rw [eq_shift_neg_val t hS, eq_shift_neg_val t hS', T.rel_shift_shift]

theorem filtration_action_map_sup (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.L ι) {B : T.Sub κ} (hB : B ∈ T.L κ) :
    T.exists_uniform_valuation_bound_of_is_algebraic t (S.map g ⊔ B) = (T.exists_uniform_valuation_bound_of_is_algebraic t S).map g ⊔ T.exists_uniform_valuation_bound_of_is_algebraic t B := by
  rw [eq_shift_neg_val t (T.map_sup_mem g S hS B hB), eq_shift_neg_val t hS, eq_shift_neg_val t hB]
  exact T.shift_map (-t) g ⟨S, hS⟩ ⟨B, hB⟩

theorem scaled_power_mem_lattice (φ : ℝ) : T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι) ∈ T.L ι := transform_mem_of_mem φ (T.mem_valuation_subring_of_is_integral_2 ι)

theorem scale_scale_pow (t φ : ℝ) : T.exists_uniform_valuation_bound_of_is_algebraic t (T.exists_uniform_valuation_bound_of_is_algebraic (φ - t) (T.o.pow ι)) = T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι) := by
  rw [← filtration_action_add _ _ (T.mem_valuation_subring_of_is_integral_2 ι), add_sub_cancel]

theorem span_power_bound_antitone {φ φ' : ℝ} (h : φ ≤ φ') : T.exists_uniform_valuation_bound_of_is_algebraic φ' (T.o.pow ι) ≤ T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι) := by
  rw [← scale_scale_pow (φ' - φ) φ', sub_sub_cancel]
  exact T.ackermann_iterate_bound _ (sub_nonneg.2 h) _ (T.matrix_card_le ι (scaled_power_mem_lattice φ))

theorem map_scaled_power_le (φ : ℝ) (g : Matrix κ ι ℤ) : (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)).map g ≤ T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow κ) := by
  have h := filtration_action_map_sup φ g (T.mem_valuation_subring_of_is_integral_2 ι) (T.mem_valuation_subring_of_is_integral_2 κ)
  rw [sup_eq_right.2 (int_102.Sub.map_pow_le_pow_1 g T.o)] at h
  exact le_sup_left.trans h.ge

theorem one_action_mem (φ : ℝ) (hS : S ∈ T.C ι) : T.exists_group_factorization φ S ∈ T.L ι := T.matrix_mem φ S hS

theorem le_factorized_value (φ : ℝ) (S : T.Sub ι) : S ≤ T.exists_group_factorization φ S := le_sup_left

theorem filtration_bound_le_factorization (φ : ℝ) (S : T.Sub ι) : T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι) ≤ T.exists_group_factorization φ S := le_sup_right

theorem group_bound_mono (φ : ℝ) (h : S ≤ S') : T.exists_group_factorization φ S ≤ T.exists_group_factorization φ S' := sup_le_sup_right h _

theorem group_factorization_monotone {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.exists_group_factorization φ' S ≤ T.exists_group_factorization φ S := sup_le_sup_left (span_power_bound_antitone h) _

theorem group_factorization_absorb {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.exists_group_factorization φ (T.exists_group_factorization φ' S) = T.exists_group_factorization φ S := by
  rw [exists_group_factorization, exists_group_factorization, exists_group_factorization, sup_assoc, sup_eq_right.2 (span_power_bound_antitone h)]

theorem translate_phase_shift (t φ : ℝ) (hS : S ∈ T.C ι) : T.exists_group_factorization φ (T.exists_uniform_valuation_bound_of_is_algebraic t S) = T.exists_uniform_valuation_bound_of_is_algebraic t (T.exists_group_factorization (φ - t) S) := T.shift_sup_initial t φ S hS

theorem factorization_map_sup (φ : ℝ) (g : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.exists_group_factorization φ (S.map g) = (T.exists_group_factorization φ S).map g ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow κ) := by
  rw [exists_group_factorization, exists_group_factorization, int_102.Sub.subspace_correspondence_map_sup, sup_assoc, sup_eq_right.2 (map_scaled_power_le φ g)]

theorem relation_eq_sup_common_joins (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ n : ℕ, T.rel (T.exists_group_factorization n S) (T.exists_group_factorization n S') := by
  rw [T.relative_measure_eq_of_le S hS S' hS']
  refine iSup_congr fun n => ?_
  rw [← T.toRelativeSubmoduleMeasure.rel_sup_right_1 (T.exists_group_factorization n S), exists_group_factorization, exists_group_factorization, ← sup_sup_distrib_right]

theorem eventually_related_factorizations (S S' : T.Sub ι) : Monotone fun φ : ℝ => T.rel (T.exists_group_factorization φ S) (T.exists_group_factorization φ S') := fun φ φ' h => by
  have := T.toRelativeSubmoduleMeasure.rel_finset_sup_le_integral (T.exists_group_factorization φ' S) (T.exists_group_factorization φ' S') (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι))
  change T.rel (T.exists_group_factorization φ (T.exists_group_factorization φ' S)) (T.exists_group_factorization φ (T.exists_group_factorization φ' S')) ≤ _ at this
  rwa [group_factorization_absorb h, group_factorization_absorb h] at this

theorem le_of_forall_le_sup (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ n : ℕ, S ≤ T.exists_group_factorization n S') : S ≤ S' := by
  refine T.strict ?_
  rw [relation_eq_sup_common_joins hS hS', ENNReal.iSup_eq_zero]
  exact fun n => T.ree_100 (sup_le (h n) (filtration_bound_le_factorization _ _))

theorem eq_of_sup_eq_all (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℝ, T.exists_group_factorization φ S = T.exists_group_factorization φ S') : S = S' :=
  le_antisymm (le_of_forall_le_sup hS hS' fun n => (le_factorized_value _ S).trans (h n).le)
    (le_of_forall_le_sup hS' hS fun n => (le_factorized_value _ S').trans (h n).ge)

end Ari_102.FiniteMatrixBounds_1
