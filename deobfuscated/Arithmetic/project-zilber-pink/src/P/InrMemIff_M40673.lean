module

public import P.Eval2PderivSumSmulMap_M25584

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSelections
variable {B V : Type} {D : FiniteFamilyData B}

def trace_adjoint_mul_nonneg_and_eq_zero (D : FiniteFamilyData B) : Q D → double_block_equiv :=
  Sum.elim D.pos (Sum.elim (fun j => D.pos (D.kronecker_mul_vec_apply_1 j)) D.tripotent_period_estimate)

open Classical in
def sum_filtered_indices (V : Type) [Fintype V] (r : Q D → Prop) : Finset (V ⊕ Q D) :=
  {p | ∃ q, p = .inr q ∧ r q}

variable [Fintype V] {r r' : Q D → Prop}

@[simp] theorem inl_not_mem_filtered_indices (v : V) : (Sum.inl v : V ⊕ Q D) ∉ sum_filtered_indices V r := by
  simp [sum_filtered_indices]
@[simp] theorem inr_mem_iff {q : Q D} : (Sum.inr q : V ⊕ Q D) ∈ sum_filtered_indices V r ↔ r q := by
  simp [sum_filtered_indices]

theorem sum_filtered_indices_mono (h : ∀ q, r q → r' q) : sum_filtered_indices V r ⊆ sum_filtered_indices V r' := by
  rintro (v | q) hp
  · simp at hp
  · exact inr_mem_iff.2 (h q (inr_mem_iff.1 hp))

theorem witness_indices_eq_image (y : V → double_block_equiv) : D.extend_block_coordinates y '' (sum_filtered_indices V r : Finset _) = trace_adjoint_mul_nonneg_and_eq_zero D '' {q | r q} := by
  ext x
  constructor
  · rintro ⟨v | q, hp, rfl⟩
    · simp at hp
    · exact ⟨q, inr_mem_iff.1 hp, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨.inr q, inr_mem_iff.2 hq, rfl⟩

theorem bounded_trace_adjoint_image (r : Q D → Prop) : Bornology.IsBounded (trace_adjoint_mul_nonneg_and_eq_zero D '' {q | r q}) :=
  ((Set.toFinite _).image _).isBounded

theorem bounded_valuation_test (b : B) : Bornology.IsBounded (D.exists_finite_valuation_test b) :=
  ((Set.toFinite {a | D.node a = b}).image D.pos).isBounded

theorem image_left_fiber (b : B) : trace_adjoint_mul_nonneg_and_eq_zero D '' {q | q.isLeft ∧ faithful_killing_representation D q = b} = D.exists_finite_valuation_test b := by
  ext x
  constructor
  · rintro ⟨a | j, ⟨hl, hn⟩, rfl⟩
    · exact ⟨a, hn, rfl⟩
    · simp at hl
  · rintro ⟨a, ha, rfl⟩
    exact ⟨.inl a, ⟨rfl, ha⟩, rfl⟩

theorem paired_image_measure (j : D.J) :
    witt_lift_binary_variable_weight (trace_adjoint_mul_nonneg_and_eq_zero D '' {q | q = .inr (.inl j) ∨ q = .inr (.inr j)}) = D.sum_nat_abs_coeff_le j := by
  change witt_lift_binary_variable_weight (trace_adjoint_mul_nonneg_and_eq_zero D '' {.inr (.inl j), .inr (.inr j)}) = _
  rw [Set.image_pair, ← Matrix.range_cons_cons_empty _ _ ![], ← half_support_integral_eq_range, half_support_integral_pair]
  rfl

theorem singleton_image_measure_zero (q₀ : Q D) : witt_lift_binary_variable_weight (trace_adjoint_mul_nonneg_and_eq_zero D '' {q | q = q₀}) = 0 := by
  change witt_lift_binary_variable_weight (trace_adjoint_mul_nonneg_and_eq_zero D '' {q₀}) = 0
  rw [Set.image_singleton, singleton_content_eq_zero]

theorem optional_coordinate_weight_le [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.Num_100 ε γ₀) (i : D.C) :
    witt_lift_binary_variable_weight (trace_adjoint_mul_nonneg_and_eq_zero D '' {q | optional_coordinate_1 D q = some i}) ≤ witt_lift_binary_variable_weight (D.pos '' {a | D.partial_map a = some i}) := by
  refine bounded_set_bound_mono ?_ ((Set.toFinite _).image _).isBounded
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact ⟨a, hq, rfl⟩
  · exact ⟨D.kronecker_mul_vec_apply_1 j, (hD.lookup_eq_some j).trans hq, rfl⟩
  · cases hq

theorem witt_lift_image_le [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.Num_100 ε γ₀) {b : B}
    (h : ∀ q, r q → faithful_killing_representation D q = b) :
    witt_lift_binary_variable_weight (trace_adjoint_mul_nonneg_and_eq_zero D '' {q | r q}) ≤ witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) := by
  rw [← width_convex_hull (bounded_valuation_test b)]
  refine bounded_set_bound_mono ?_ (isBounded_convexHull.2 (bounded_valuation_test b))
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact subset_convexHull ℝ (D.exists_finite_valuation_test b) ⟨a, h _ hq, rfl⟩
  · exact subset_convexHull ℝ (D.exists_finite_valuation_test b) ⟨D.kronecker_mul_vec_apply_1 j, h _ hq, rfl⟩
  · obtain rfl : D.indexed_value j = b := h _ hq
    exact hD.coordinate_mem_1 j

end Ari_102.FiniteConfigurations.FiniteSelections
