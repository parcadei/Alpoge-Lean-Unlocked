import P.Count_M51156

noncomputable section
namespace w_arith.LogarithmicHeights_1
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1

namespace has_bounded_degree

variable {K F ι : Type} [Field K] [CharZero K] [Field F] [CharZero F] (x : ι → K) (y : ι → F)

theorem rational_eval_of_projective_valuation {x : ι → K} {y : ι → F} (hxy : Specialises_1 x y) {q : MvPolynomial ι ℤ}
    (hq : aeval y q ≠ 0) : aeval x q ≠ 0 := fun h => hq (hxy q h)

def specialization_subring (hxy : Specialises_1 x y) : Subring K where
  carrier := {f | ∃ p q : MvPolynomial ι ℤ, aeval y q ≠ 0 ∧ f = aeval x p / aeval x q}
  one_mem' := ⟨1, 1, by simp, by simp⟩
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    exact ⟨p * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq',
      by rw [map_mul, map_mul, mul_div_mul_comm]⟩
  add_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    refine ⟨p * q' + q * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq', ?_⟩
    rw [div_add_div _ _ (rational_eval_of_projective_valuation hxy hq) (rational_eval_of_projective_valuation hxy hq')]
    simp only [map_add, map_mul]
  neg_mem' := by
    rintro _ ⟨p, q, hq, rfl⟩
    exact ⟨-p, q, hq, by rw [map_neg, neg_div]⟩

open Classical in
def value_1 (f : K) : F :=
  if h : ∃ p q : MvPolynomial ι ℤ, aeval y q ≠ 0 ∧ f = aeval x p / aeval x q then
    aeval y h.choose / aeval y h.choose_spec.choose else 0

theorem derivation_vanishes_of_empty_support {x : ι → K} {y : ι → F} (hxy : Specialises_1 x y) {p q : MvPolynomial ι ℤ}
    (hq : aeval y q ≠ 0) : value_1 x y (aeval x p / aeval x q) = aeval y p / aeval y q := by
  have h : ∃ p' q' : MvPolynomial ι ℤ, aeval y q' ≠ 0 ∧ aeval x p / aeval x q = aeval x p' / aeval x q' :=
    ⟨p, q, hq, rfl⟩
  unfold value_1
  rw [dif_pos h]
  obtain ⟨hq', he⟩ := h.choose_spec.choose_spec
  set p' := h.choose
  set q' := h.choose_spec.choose
  rw [div_eq_div_iff (rational_eval_of_projective_valuation hxy hq) (rational_eval_of_projective_valuation hxy hq')] at he
  have h0 : aeval y (p * q' - p' * q) = 0 := hxy _ (by rw [map_sub, map_mul, map_mul, he, sub_self])
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
  rw [div_eq_div_iff hq' hq]
  exact h0.symm

def specialization_hom (hxy : Specialises_1 x y) : specialization_subring x y hxy →+* F where
  toFun f := value_1 x y f
  map_one' := by
    have h := derivation_vanishes_of_empty_support (p := 1) (q := 1) hxy (by simp)
    simpa using h
  map_zero' := by
    have h := derivation_vanishes_of_empty_support (p := 0) (q := 1) hxy (by simp)
    simpa using h
  map_mul' := by
    rintro ⟨_, p, q, hq, rfl⟩ ⟨_, p', q', hq', rfl⟩
    have hlo_172 : aeval y (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq'
    change value_1 x y (aeval x p / aeval x q * (aeval x p' / aeval x q')) =
      value_1 x y (aeval x p / aeval x q) * value_1 x y (aeval x p' / aeval x q')
    rw [← mul_div_mul_comm, ← map_mul, ← map_mul, derivation_vanishes_of_empty_support hxy hlo_172, derivation_vanishes_of_empty_support hxy hq, derivation_vanishes_of_empty_support hxy hq',
      map_mul, map_mul, mul_div_mul_comm]
  map_add' := by
    rintro ⟨_, p, q, hq, rfl⟩ ⟨_, p', q', hq', rfl⟩
    have hlo_172 : aeval y (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq'
    change value_1 x y (aeval x p / aeval x q + aeval x p' / aeval x q') =
      value_1 x y (aeval x p / aeval x q) + value_1 x y (aeval x p' / aeval x q')
    rw [div_add_div _ _ (rational_eval_of_projective_valuation hxy hq) (rational_eval_of_projective_valuation hxy hq'), ← map_mul, ← map_mul, ← map_mul,
      ← map_add, derivation_vanishes_of_empty_support hxy hlo_172, derivation_vanishes_of_empty_support hxy hq, derivation_vanishes_of_empty_support hxy hq', div_add_div _ _ hq hq', map_add,
      map_mul, map_mul, map_mul]

def exi_109 (hxy : Specialises_1 x y) : FieldValuedPoint K F := ⟨specialization_subring x y hxy, specialization_hom x y hxy⟩

theorem specialization_eval_div {x : ι → K} {y : ι → F} (hxy : Specialises_1 x y) {p q : MvPolynomial ι ℤ}
    (hq : aeval y q ≠ 0) : (exi_109 x y hxy).val (aeval x p / aeval x q) = aeval y p / aeval y q := by
  have hmem : aeval x p / aeval x q ∈ (exi_109 x y hxy).A := ⟨p, q, hq, rfl⟩
  rw [FieldValuedPoint.val, dif_pos hmem]
  exact derivation_vanishes_of_empty_support hxy hq

theorem generic_point_closure_eq_top {x : ι → K} {y : ι → F} (hx : gen x = ⊤) (hxy : Specialises_1 x y) :
    Subfield.closure ((exi_109 x y hxy).A : Set K) = ⊤ := by
  set S := Subfield.closure ((exi_109 x y hxy).A : Set K)
  let L : IntermediateField ℚ K := S.toIntermediateField fun q => by
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem S q
  have hL : gen x ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨b, rfl⟩
    refine Subfield.subset_closure ⟨X b, 1, by simp, by simp⟩
  rw [hx] at hL
  exact eq_top_iff.2 fun f _ => hL (IntermediateField.mem_top (x := f))

end has_bounded_degree

open has_bounded_degree in
theorem bounded_degree : has_bounded_degree := by
  intro K F ι _ _ _ _ x y hx hxy
  refine ⟨exi_109 x y hxy, fun b => ⟨X b, 1, by simp, by simp⟩, ?_, ?_, generic_point_closure_eq_top hx hxy⟩
  · funext b
    have h := specialization_eval_div (p := X b) (q := 1) hxy (by simp)
    simpa using h
  · rintro _ ⟨p, q, hq, rfl⟩ wed_100
    rw [specialization_eval_div hxy hq] at wed_100
    have hp : aeval y p ≠ 0 := fun h => wed_100 (by rw [h, zero_div])
    exact ⟨q, p, hp, by rw [inv_div]⟩

end w_arith.LogarithmicHeights_1
