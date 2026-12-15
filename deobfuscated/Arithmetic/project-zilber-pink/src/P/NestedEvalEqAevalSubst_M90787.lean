import P.PolynomialCoefficientBound_M55684
import P.MapEvalNestedMvPolynomial_M23190

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.V.CoprimeSumHypotheses.ArithmeticPolynomials_8
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)

namespace has_common_zero_1

theorem nested_eval_eq_aeval_subst {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : eval_nested_mv_polynomial (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [eval_nested_mv_polynomial, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [eval_nested_mv_polynomial, subst] at hp ⊢ <;> rw [hp]

end has_common_zero_1

open has_common_zero_1 in
theorem exists_common_zero : has_common_zero_1 := by
  intro F γ ι K _ _ _ _ _ A φ c isa_101 h_loc_24499 hφc T ρ xA x h_loc_20884 house_zero_2 hx
  classical
  let J : {i // i ∉ T} → {i // i ∉ T} → A := fun i l => eval_nested_mv_polynomial isa_101 xA (pderiv (.inr l.1) (ρ i.1))
  have com_102 : ∀ {S : Type} [Field S] [Algebra F S] (y : ι → S) (i l : ι),
      aeval y (pderiv l (subst c (ρ i))) = eval_nested_mv_polynomial (algebraMap F S ∘ c) y (pderiv (.inr l) (ρ i)) := by
    intro S _ _ y i l; rw [nested_eval_eq_aeval_subst, subst_pderiv_right]
  have hK : ∀ i l, (A.subtype (J i l) : K) = aeval (fun l => (xA l : K)) (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [com_102, map_eval_nested_mv_polynomial]
    have e1 : (A.subtype ∘ isa_101) = algebraMap F K ∘ c := funext h_loc_24499
    rw [e1]; rfl
  have hQ : ∀ i l, φ (J i l) = aeval x (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [com_102, map_eval_nested_mv_polynomial]
    have e1 : (φ ∘ isa_101) = algebraMap F F ∘ c := funext fun k => by simp [hφc k]
    have e2 : (φ ∘ xA) = x := funext h_loc_20884
    rw [e1, e2]
  have hsum : ∀ (v : {i // i ∉ T} → F) (a : ι → F),
      ∑ l, (if h : l ∈ T then 0 else v ⟨l, h⟩) * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [dite_eq_left i.2, zero_mul]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dite_eq_right l.2]
  have h_loc_743 : ∀ (v : ι → K) (a : ι → K), (∀ l ∈ T, v l = 0) →
      ∑ l, v l * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a h_loc_17048
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [h_loc_17048 i i.2, zero_mul]), zero_add]
  have dif_105 : (Matrix.of fun i l => φ (J i l)).det ≠ 0 := by
    intro h0
    obtain ⟨v, wed_100, h_lt_451⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have height_cons_one_le_sum := hx.2 (fun l => if h : l ∈ T then 0 else v ⟨l, h⟩) (fun l hl => by simp [hl]) (fun i hi => by
      rw [hsum]
      have h1 := congrFun h_lt_451 ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hQ, Pi.zero_apply] at h1
      rw [← h1]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _)
    apply wed_100; funext l
    simpa [dite_eq_right l.2] using congrFun height_cons_one_le_sum l.1
  have h_loc_10199 : (Matrix.of fun i l => (J i l : K)).det ≠ 0 := by
    have e : (Matrix.of fun i l => (J i l : K)).det = A.subtype (Matrix.of J).det := by
      rw [RingHom.map_det]; rfl
    have e' : φ (Matrix.of J).det = (Matrix.of fun i l => φ (J i l)).det := by
      rw [RingHom.map_det]; rfl
    rw [e]; intro h0; apply dif_105; rw [← e']
    have : (Matrix.of J).det = 0 := Subtype.ext (by simpa using h0)
    rw [this, map_zero]
  refine ⟨house_zero_2, fun v h_loc_17048 wed_100 => ?_⟩
  have hw := Matrix.eq_zero_of_mulVec_eq_zero h_loc_10199 (v := fun l : {i // i ∉ T} => v l) (funext fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have h1 := wed_100 i.1 i.2
    rw [h_loc_743 v _ h_loc_17048] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm, ← hK]; rfl)
  funext l
  by_cases hl : l ∈ T
  · exact h_loc_17048 l hl
  · exact congrFun hw ⟨l, hl⟩

end w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
