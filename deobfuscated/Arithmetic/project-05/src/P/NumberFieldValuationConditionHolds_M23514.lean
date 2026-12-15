module
public import P.IsDedekindBound_M41487

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField IsDedekindDomain

open scoped Classical in
private theorem finite_prime_weight_bi_union_le {F ι : Type} [Field F] [NumberField F] (Y : Finset ι)
    (f : ι → Finset (HeightOneSpectrum (𝓞 F))) :
    finite_prime_weight (Y.biUnion f) ≤ ∑ y ∈ Y, finite_prime_weight (f y) := by
  classical
  induction Y using Finset.induction_on with
  | empty => simp [finite_prime_weight]
  | insert a Y ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (ideal_bound_union_le _ _).trans (add_le_add le_rfl ih)

theorem number_field_valuation_condition_holds_23 : valuation_condition_on_number_fields_2 := by
  classical
  intro F _ _ Y b hY
  refine ⟨Y.biUnion prime_support, ?_, fun v wed_100 y hy hy0 ↦ ?_⟩
  · calc finite_prime_weight (Y.biUnion prime_support)
        ≤ ∑ y ∈ Y, finite_prime_weight (prime_support y) := finite_prime_weight_bi_union_le Y prime_support
      _ ≤ ∑ _y ∈ Y, 2 * b :=
        Finset.sum_le_sum fun y hy ↦ (ideal_height_le_twice_height y).trans (by linarith [hY y hy])
      _ = 2 * Y.card * b := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  · by_contra h
    exact wed_100 (Finset.mem_biUnion.mpr ⟨y, hy, (mem_valuation_support_iff hy0).mpr h⟩)

end Corollaries_1.NumberFieldPolynomials_4
