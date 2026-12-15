module
public import P.FinitePlaceSumLe_M83490
public import P.FieldValuedPoint_M53298

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.intermediate_condition_of_number_field_extension
open NumberField MvPolynomial w_arith.V

section Point
variable {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F)

theorem val_eq_hom_of_mem {a : K} (ha : a ∈ z.A) : z.val a = z.φ ⟨a, ha⟩ := by
  simp [FieldValuedPoint.val, ha]

theorem has_value_at_add {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [val_eq_hom_of_mem z (z.A.add_mem ha hb), val_eq_hom_of_mem z ha, val_eq_hom_of_mem z hb, ← map_add]
  rfl

theorem residue_congr_mul {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_hom_of_mem z (z.A.mul_mem ha hb), val_eq_hom_of_mem z ha, val_eq_hom_of_mem z hb, ← map_mul]
  rfl

theorem val_sub_1 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a - b) = z.val a - z.val b := by
  rw [val_eq_hom_of_mem z (z.A.sub_mem ha hb), val_eq_hom_of_mem z ha, val_eq_hom_of_mem z hb, ← map_sub]
  rfl

theorem val_100 : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem z z.A.one_mem, ← map_one z.φ]
  rfl

theorem place_val_zero : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z z.A.zero_mem, ← map_zero z.φ]
  rfl

variable {k : Type} [Field k] [Algebra k K] {r : ℕ}

def integer_to_subring (hk : ∀ c : k, algebraMap k K c ∈ z.A) : k →+* F :=
  z.φ.comp ((algebraMap k K).codRestrict z.A hk)

variable {z} (hk : ∀ c : k, algebraMap k K c ∈ z.A) {y : Fin (r + 1) → K} (hy : ∀ l, y l ∈ z.A)
include hk hy

theorem aeval_mem_of_integral_coeffs (p : MvPolynomial (Fin (r + 1)) k) : aeval y p ∈ z.A := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hk a
  | add p q hp hq => rw [map_add]; exact z.A.add_mem hp hq
  | mul_X p l hp => rw [map_mul, aeval_X]; exact z.A.mul_mem hp (hy l)

theorem place_aeval (p : MvPolynomial (Fin (r + 1)) k) :
    z.val (aeval y p) = eval₂ (integer_to_subring z hk) (fun l => z.val (y l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, eval₂_C, val_eq_hom_of_mem z (hk a)]
    rfl
  | add p q hp hq =>
    rw [map_add, has_value_at_add z (aeval_mem_of_integral_coeffs hk hy p) (aeval_mem_of_integral_coeffs hk hy q), hp, hq, eval₂_add]
  | mul_X p l hp =>
    rw [map_mul, aeval_X, residue_congr_mul z (aeval_mem_of_integral_coeffs hk hy p) (hy l), hp, eval₂_mul, eval₂_X]

theorem place_mul_eval_le_one [NumberField F] (w : FinitePlace F) (R : ℕ) (p : MvPolynomial (Fin (r + 1)) k)
    (hp : ∀ m, w ((R : F) * integer_to_subring z hk (p.coeff m)) ≤ 1) (hw : ∀ l, w (z.val (y l)) ≤ 1) :
    w (R : F) * w (z.val (aeval y p)) ≤ 1 := by
  letI : Algebra k F := (integer_to_subring z hk).toAlgebra
  have h := valuation_approximation_property_1.scaled_eval_le_one w (R : F) p (fun l => z.val (y l)) hp hw
  rw [place_aeval hk hy, ← map_mul]
  exact h

theorem eval_sum_mul {ι' : Type} [Fintype ι'] (a τ : ι' → MvPolynomial (Fin (r + 1)) k) :
    z.val (aeval y (∑ i, a i * τ i)) = ∑ i, z.val (aeval y (a i)) * z.val (aeval y (τ i)) := by
  rw [place_aeval hk hy, eval₂_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval₂_mul, place_aeval hk hy, place_aeval hk hy]

end Point

theorem polynomial_of_mem_span_sup {k K : Type} [Field k] [Field K] [Algebra k K] {r : ℕ} {y : Fin (r + 1) → K}
    {ι' : Type} [Fintype ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k) {p : MvPolynomial (Fin (r + 1)) k}
    (hp : p ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval y : MvPolynomial (Fin (r + 1)) k →ₐ[k] K)) :
    ∃ a : ι' → MvPolynomial (Fin (r + 1)) k, aeval y p = aeval y (∑ i, a i * τ i) := by
  obtain ⟨q, hq, κ, hκ, rfl⟩ := Submodule.mem_sup.1 hp
  obtain ⟨a, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hq
  exact ⟨a, by rw [map_add, RingHom.mem_ker.1 hκ, add_zero]⟩


end Corollaries_1.LogCotangent_1.intermediate_condition_of_number_field_extension
