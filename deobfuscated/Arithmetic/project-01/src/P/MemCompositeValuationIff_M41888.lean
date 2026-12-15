import P.PointTransferHypotheses_M36082
import P.ResidueCongrMul_M12290
import P.ExistsAffineGermFraction_M66671

noncomputable section

open MvPolynomial w_arith.V w_arith.V.SchemeSetting_1 NumberField Module Height

namespace w_arith.dyadic_derivation_condition.AlgebraicPoint

open w_arith.dyadic_derivation_condition.FinitePlaces_1

section four_term_growth_condition

variable {K F E : Type} [Field K] [Field F] [Field E]

theorem point_val_zero (z : FieldValuedPoint K F) : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z (zero_mem _)]
  exact map_zero z.φ

theorem val_neg' (z : FieldValuedPoint K F) {a : K} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [eq_neg_iff_add_eq_zero, ← has_value_at_add z (neg_mem ha) ha, neg_add_cancel, point_val_zero]

def composite_point_subring (π : FieldValuedPoint F E) (s : FieldValuedPoint K F) : Subring K where
  carrier := {a | a ∈ s.A ∧ s.val a ∈ π.A}
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by rw [residue_congr_mul s ha.1 hb.1]; exact mul_mem ha.2 hb.2⟩
  one_mem' := ⟨one_mem _, by rw [val_100]; exact one_mem _⟩
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, by rw [has_value_at_add s ha.1 hb.1]; exact add_mem ha.2 hb.2⟩
  zero_mem' := ⟨zero_mem _, by rw [point_val_zero]; exact zero_mem _⟩
  neg_mem' {a} ha := ⟨neg_mem ha.1, by rw [val_neg' s ha.1]; exact neg_mem ha.2⟩

def comp (π : FieldValuedPoint F E) (s : FieldValuedPoint K F) : FieldValuedPoint K E where
  A := composite_point_subring π s
  φ := { toFun := fun a => π.val (s.val a)
         map_one' := by simp only [OneMemClass.coe_one, val_100]
         map_mul' := fun a b => by
           simp only [MulMemClass.coe_mul]
           rw [residue_congr_mul s a.2.1 b.2.1, residue_congr_mul π a.2.2 b.2.2]
         map_zero' := by simp only [ZeroMemClass.coe_zero, point_val_zero]
         map_add' := fun a b => by
           simp only [AddMemClass.coe_add]
           rw [has_value_at_add s a.2.1 b.2.1, has_value_at_add π a.2.2 b.2.2] }


theorem value_eq_zero_of_not_mem_1 (z : FieldValuedPoint K F) {a : K} (ha : a ∉ z.A) : z.val a = 0 := by
  simp [FieldValuedPoint.val, ha]

theorem point_val_int_cast (z : FieldValuedPoint K F) (n : ℤ) : z.val (n : K) = n := by
  rw [val_eq_hom_of_mem z (intCast_mem _ n)]
  exact map_intCast z.φ n

theorem mem_composite_valuation_iff {π : FieldValuedPoint F E} {s : FieldValuedPoint K F} {a : K} : a ∈ (comp π s).A ↔ a ∈ s.A ∧ s.val a ∈ π.A := Iff.rfl

theorem comp_val_apply (π : FieldValuedPoint F E) (s : FieldValuedPoint K F) (a : K) : (comp π s).val a = π.val (s.val a) := by
  by_cases ha : a ∈ s.A
  · by_cases hb : s.val a ∈ π.A
    · rw [val_eq_hom_of_mem (comp π s) (mem_composite_valuation_iff.2 ⟨ha, hb⟩)]
      rfl
    · rw [value_eq_zero_of_not_mem_1 (comp π s) (fun h => hb (mem_composite_valuation_iff.1 h).2), value_eq_zero_of_not_mem_1 π hb]
  · rw [value_eq_zero_of_not_mem_1 (comp π s) (fun h => ha (mem_composite_valuation_iff.1 h).1), value_eq_zero_of_not_mem_1 s ha, point_val_zero]

theorem mem_comp_or_inverse_vanishes {π : FieldValuedPoint F E} (hπ : LocallyScaledValuation π) {s : FieldValuedPoint K F} {a : K} (ha : a ∈ s.A) (ha' : a⁻¹ ∈ s.A) :
    a ∈ (comp π s).A ∨ (a⁻¹ ∈ (comp π s).A ∧ (comp π s).val a⁻¹ = 0) := by
  rcases hπ (s.val a) with h | ⟨h1, h2⟩
  · exact Or.inl (mem_composite_valuation_iff.2 ⟨ha, h⟩)
  · right
    have wed_100 : s.val a⁻¹ = (s.val a)⁻¹ := map_inv_of_mem s ha ha'
    exact ⟨mem_composite_valuation_iff.2 ⟨ha', wed_100 ▸ h1⟩, by rw [comp_val_apply, wed_100, h2]⟩

theorem rat_cast_mem_comp [CharZero E] {k : Type} [Field k] [Algebra k K] [Algebra k F] {π : FieldValuedPoint F E}
    (hπ : LocallyScaledValuation π) {s : FieldValuedPoint K F} (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a) (q : ℚ) :
    (q : K) ∈ (comp π s).A := by
  have hq : (q : K) = algebraMap k K (q : k) := (map_ratCast (algebraMap k K) q).symm
  have hmem : (q : K) ∈ s.A := hq ▸ algebra_map_mem_of_generator_mem s hk (q : k)
  refine mem_composite_valuation_iff.2 ⟨hmem, ?_⟩
  rw [hq, hk, map_ratCast]
  rcases hπ ((q.den : ℕ) : F)⁻¹ with h | ⟨h1, h2⟩
  · rw [Rat.cast_def, div_eq_mul_inv]
    exact mul_mem (intCast_mem _ _) h
  · exfalso
    rw [inv_inv] at h1 h2
    rw [show (((q.den : ℕ) : F)) = ((q.den : ℤ) : F) by push_cast; rfl] at h2
    have := point_val_int_cast π (q.den : ℤ)
    rw [h2] at this
    exact (Nat.cast_ne_zero.2 q.den_nz) (by exact_mod_cast this.symm)

theorem specialization_scaled_coordinates {k : Type} [Field k] [Algebra k K] [Algebra k F] {M : ℕ} (s : FieldValuedPoint K F)
    (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a) (x : Fin (M + 1) → K) (y : Fin (M + 1) → F)
    (hx : ∀ i, x i ∈ s.A ∧ y i = y 0 * s.val (x i)) {Q : MvPolynomial (Fin (M + 1)) k} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : aeval x Q ∈ s.A ∧ aeval y Q = y 0 ^ n * s.val (aeval x Q) := by
  obtain ⟨hmem, com_102⟩ := valuation_aeval s hk x (fun i => (hx i).1) Q
  refine ⟨hmem, ?_⟩
  have hy : y = fun i => y 0 * s.val (x i) := funext fun i => (hx i).2
  rw [com_102]
  conv_lhs => rw [hy]
  exact FieldPolynomialRelations_1.aeval_scaled_algebra_map_of_homogeneous hQ _ _

end four_term_growth_condition

end w_arith.dyadic_derivation_condition.AlgebraicPoint
