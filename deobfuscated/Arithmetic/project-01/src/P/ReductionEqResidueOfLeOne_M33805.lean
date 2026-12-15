module
public import P.AlgebraicIndependenceTransfer_M88073

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.independent_triple_of_composition
open SemilinearNormComparison
open scoped NNReal

variable {Ω : Type} [Field Ω]

private theorem reduction_eq_residue_of_le_one (w : Valuation Ω ℝ≥0) {x : Ω} (hx : w x ≤ 1) :
    prime_local_projector w x = IsLocalRing.residue w.valuationSubring ⟨x, (w.mem_valuationSubring_iff x).2 hx⟩ :=
  dif_pos hx

private theorem prime_local_projector_eq_zero_iff (w : Valuation Ω ℝ≥0) {x : Ω} (hx : w x ≤ 1) :
    prime_local_projector w x = 0 ↔ w x < 1 := by
  rw [reduction_eq_residue_of_le_one w hx, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring w).lt_one_iff_lt_one]

private theorem prime_local_projector_zero (w : Valuation Ω ℝ≥0) : prime_local_projector w 0 = 0 :=
  (prime_local_projector_eq_zero_iff w (by simp)).2 (by simp)

private theorem prime_local_projector_one_1 (w : Valuation Ω ℝ≥0) : prime_local_projector w 1 = 1 := by
  rw [reduction_eq_residue_of_le_one w (by simp)]
  exact map_one _

private theorem projector_add (w : Valuation Ω ℝ≥0) {x y : Ω} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    prime_local_projector w (x + y) = prime_local_projector w x + prime_local_projector w y := by
  rw [reduction_eq_residue_of_le_one w ((w.map_add x y).trans (max_le hx hy)), reduction_eq_residue_of_le_one w hx, reduction_eq_residue_of_le_one w hy,
    ← map_add (IsLocalRing.residue w.valuationSubring)]
  rfl

private theorem local_projector_mul (w : Valuation Ω ℝ≥0) {x y : Ω} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    prime_local_projector w (x * y) = prime_local_projector w x * prime_local_projector w y := by
  rw [reduction_eq_residue_of_le_one w ((map_mul w x y).trans_le (mul_le_one' hx hy)), reduction_eq_residue_of_le_one w hx, reduction_eq_residue_of_le_one w hy,
    ← map_mul (IsLocalRing.residue w.valuationSubring)]
  rfl

private theorem prime_projector_neg (w : Valuation Ω ℝ≥0) {x : Ω} (hx : w x ≤ 1) :
    prime_local_projector w (-x) = -prime_local_projector w x := by
  rw [reduction_eq_residue_of_le_one w ((Valuation.map_neg w x).trans_le hx), reduction_eq_residue_of_le_one w hx,
    ← map_neg (IsLocalRing.residue w.valuationSubring)]
  rfl

private def residue_subfield_preimage {Φ : Type} [Field Φ] (l : Φ →+* Ω) (w : Valuation Ω ℝ≥0)
    (K : Subfield (IsLocalRing.ResidueField w.valuationSubring)) : Subring Φ where
  carrier := {y | w (l y) ≤ 1 ∧ prime_local_projector w (l y) ∈ K}
  mul_mem' := by
    rintro y z ⟨hy, hy'⟩ ⟨hz, hz'⟩
    refine ⟨by rw [map_mul, map_mul]; exact mul_le_one' hy hz, ?_⟩
    rw [map_mul, local_projector_mul w hy hz]
    exact K.mul_mem hy' hz'
  one_mem' := ⟨by simp, by rw [map_one, prime_local_projector_one_1]; exact K.one_mem⟩
  add_mem' := by
    rintro y z ⟨hy, hy'⟩ ⟨hz, hz'⟩
    refine ⟨by rw [map_add]; exact (w.map_add _ _).trans (max_le hy hz), ?_⟩
    rw [map_add, projector_add w hy hz]
    exact K.add_mem hy' hz'
  zero_mem' := ⟨by simp, by rw [map_zero, prime_local_projector_zero]; exact K.zero_mem⟩
  neg_mem' := by
    rintro y ⟨hy, hy'⟩
    refine ⟨by rw [map_neg, Valuation.map_neg]; exact hy, ?_⟩
    rw [map_neg, prime_projector_neg w hy]
    exact K.neg_mem hy'

private theorem mem_local_set_iff {Φ : Type} [Field Φ] (l : Φ →+* Ω) (w : Valuation Ω ℝ≥0)
    (K : Subfield (IsLocalRing.ResidueField w.valuationSubring)) {y : Φ} :
    y ∈ residue_subfield_preimage l w K ↔ w (l y) ≤ 1 ∧ prime_local_projector w (l y) ∈ K :=
  Iff.rfl

theorem field_valuation_compatibility_2 : projected_element_mem_subfield_closure := by
  intro Φ Ω _ _ _ l w S hS hF x hx
  set K := Subfield.closure (prime_local_projector w '' (l '' S)) with hK
  have hsub : Subring.closure S ≤ residue_subfield_preimage l w K :=
    Subring.closure_le.2 fun y hy => (mem_local_set_iff l w K).2
      ⟨hS y hy, Subfield.subset_closure ⟨l y, ⟨y, hy, rfl⟩, rfl⟩⟩
  obtain ⟨a, ha, b, hb, hb1, hxb⟩ := hF x (Set.mem_univ x) (by rwa [Valuation.comap_apply])
  rw [Valuation.comap_apply] at hb1
  have haK := ((mem_local_set_iff l w K).1 (hsub ha)).2
  have h_le_7069 := ((mem_local_set_iff l w K).1 (hsub hb)).2
  have hmul : prime_local_projector w (l x) * prime_local_projector w (l b) = prime_local_projector w (l a) := by
    rw [← local_projector_mul w hx hb1.le, ← map_mul, hxb]
  have eva_108 : prime_local_projector w (l b) ≠ 0 := fun h => by
    have h' := (prime_local_projector_eq_zero_iff w hb1.le).1 h
    rw [hb1] at h'
    exact lt_irrefl _ h'
  have hx' : prime_local_projector w (l x) = prime_local_projector w (l a) * (prime_local_projector w (l b))⁻¹ := by
    rw [← hmul, mul_inv_cancel_right₀ eva_108]
  rw [hx']
  exact K.mul_mem haK (K.inv_mem h_le_7069)

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.independent_triple_of_composition
