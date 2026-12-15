import P.LinearSystemSolutionQuotSizeBound_M25056
import P.EffectiveFormBoundMono_M66836

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
open w_arith MvPolynomial w_arith.V.EffectiveForm_1
open Fintype (card)

namespace mv_polynomial_coefficient_condition_1

variable {τ Ψ : Type}

def split (P : MvPolynomial (τ ⊕ Ψ) ℤ) : MvPolynomial Ψ (MvPolynomial τ ℤ) :=
  sumAlgEquiv ℤ Ψ τ (rename Sum.swap P)

def cyc_100 [Fintype Ψ] (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ β ∈ (split P).support, (split P).coeff β * ∏ f, num f ^ β f * den f ^ (g - β f)

theorem eval_split_eq_aeval {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    eval₂ (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q (split P) = aeval (Sum.elim w q) P := by
  have key : (eval₂Hom (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q).comp
      ((sumAlgEquiv ℤ Ψ τ).toRingHom.comp (rename Sum.swap).toRingHom) =
      (aeval (Sum.elim w q) : MvPolynomial (τ ⊕ Ψ) ℤ →ₐ[ℤ] K).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) ?_
    · simp
    · rintro (t | f) <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  exact RingHom.congr_fun key P

theorem uni_113 {P : MvPolynomial (τ ⊕ Ψ) ℤ} {β : Ψ →₀ ℕ} (hβ : β ∈ (split P).support) (f : Ψ) :
    β f ≤ P.totalDegree := by
  obtain ⟨γ, hγ⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hβ)
  rw [split, MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.coeff_coeff_sum_alg_equiv] at hγ
  have h := MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.support_coord_le_total_degree _ (mem_support_iff.mpr hγ)
      (Sum.inl f)
  simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h
  exact h.trans (totalDegree_rename_le _ _)

theorem sum_coefficient_height_split (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    ∑ β ∈ (split P).support, MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.coefficient_height ((split P).coeff β) ≤
        MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.coefficient_height P := by
  classical
  set R := rename Sum.swap P
  have hinj : Set.InjOn (fun x : (_ : Ψ →₀ ℕ) × (τ →₀ ℕ) => Finsupp.sumElim x.1 x.2)
      ((split P).support.sigma fun β => ((split P).coeff β).support) := by
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    have h1 : a = a' := by ext i; simpa using DFunLike.congr_fun h (Sum.inl i)
    have h2 : b = b' := by ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
    subst h1 h2
    rfl
  refine le_trans ?_ (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.coefficient_height_rename_le Sum.swap P)
  unfold MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.coefficient_height
  rw [Finset.sum_sigma']
  calc _ = ∑ x ∈ (split P).support.sigma (fun β => ((split P).coeff β).support),
        (R.coeff (Finsupp.sumElim x.1 x.2)).natAbs :=
        Finset.sum_congr rfl
            fun x _ => by rw [split, MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.coeff_coeff_sum_alg_equiv]
    _ = ∑ y ∈ ((split P).support.sigma (fun β => ((split P).coeff β).support)).image
        (fun x => Finsupp.sumElim x.1 x.2), (R.coeff y).natAbs :=
            (Finset.sum_image (f := fun y => (R.coeff y).natAbs) hinj).symm
    _ ≤ ∑ y ∈ R.support, (R.coeff y).natAbs := by
        refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun x hx => ?_)
        rw [Finset.mem_sigma] at hx
        have h := mem_support_iff.mp hx.2
        rw [split, MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.coeff_coeff_sum_alg_equiv] at h
        exact mem_support_iff.mpr h

theorem bounded_cyclotomic_substitution [Fintype Ψ] {g e : ℕ} {num den : Ψ → MvPolynomial τ ℤ}
    (hnd : ∀ f, Bounded_1 e (num f) ∧ Bounded_1 e (den f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : Bounded_1 g P) :
    Bounded_1 (g + card Ψ * (g * e)) (cyc_100 g num den P) := by
  have h_loc_5629 : ∀ β ∈ (split P).support,
      Bounded_1 (card Ψ * (g * e)) (∏ f, num f ^ β f * den f ^ (g - β f)) := by
    intro β hβ
    have h := MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_finset_prod Finset.univ
        (fun f => num f ^ β f * den f ^ (g - β f))
        (g := g * e) fun f _ => by
      have hb := MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add
          (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_pow_1 (hnd f).1 (β f))
              (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_pow_1 (hnd f).2 (g - β f))
      rwa [← add_mul, Nat.add_sub_cancel' ((uni_113 hβ f).trans hP.1)] at hb
    simpa [Finset.card_univ] using h
  have hcoeff : ∀ β, Bounded_1 g ((split P).coeff β) := fun β =>
    MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_sum_equiv_coeff_2
        (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_rename_of_le hP Sum.swap) β
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ => ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hcoeff β).1 (h_loc_5629 β hβ).1)
  · change MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.coefficient_height _ ≤ _
    calc MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.coefficient_height (cyc_100 g num den P)
        ≤ ∑ β ∈ (split P).support, MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.coefficient_height ((split P).coeff β) * 2 ^
            (card Ψ * (g * e)) :=
          (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.coefficient_height_sum_le_2 _ _).trans (Finset.sum_le_sum fun β hβ =>
            (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.coefficient_height_mul_le _ _).trans (Nat.mul_le_mul_left _ (h_loc_5629 β
                hβ).2))
      _ ≤ MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.coefficient_height P * 2 ^ (card Ψ * (g * e)) := by
          rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (sum_coefficient_height_split P)
      _ ≤ 2 ^ g * 2 ^ (card Ψ * (g * e)) := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + card Ψ * (g * e)) := (pow_add _ _ _).symm

theorem aeval_clear_denominators [Fintype Ψ] {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) {g : ℕ}
    {num den : Ψ → MvPolynomial τ ℤ}
    (hq : ∀ f, aeval w (den f) * q f = aeval w (num f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : P.totalDegree ≤ g) :
    aeval w (cyc_100 g num den P) = (∏ f, aeval w (den f)) ^ g * aeval (Sum.elim w q) P := by
  rw [← eval_split_eq_aeval, eval₂_eq', cyc_100, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [map_mul, map_prod, ← Finset.prod_pow, mul_left_comm, ← Finset.prod_mul_distrib]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  congr 1
  refine Finset.prod_congr rfl fun f _ => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ((uni_113 hβ f).trans hP)
  rw [map_mul, map_pow, map_pow, ← hq f, hm, Nat.add_sub_cancel_left]
  ring

end mv_polynomial_coefficient_condition_1

open mv_polynomial_coefficient_condition_1 in
theorem polynomial_coefficients_satisfy_condition : mv_polynomial_coefficient_condition_1 := by
  intro _ g e τ Ψ K _ _ w q P Q hq hP hQ h_ne_zero_368
  choose num den hnum hden eva_108 hrel using hq
  have hnd : ∀ f, Bounded_1 e (num f) ∧ Bounded_1 e (den f) := fun f => ⟨hnum f, hden f⟩
  have hsize : g + card Ψ * (g * e) ≤ 2 * (g + 1) * (card Ψ * e + 1) := by
    nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le g]
  have hD : (∏ f, aeval w (den f)) ^ g ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun f _ => eva_108 f)
  refine ⟨cyc_100 g num den P, cyc_100 g num den Q, MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono hsize
      (bounded_cyclotomic_substitution hnd hP),
    MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono hsize (bounded_cyclotomic_substitution hnd hQ), ?_, ?_⟩
  · rw [aeval_clear_denominators w q hrel hQ.1]
    exact mul_ne_zero hD h_ne_zero_368
  · rw [aeval_clear_denominators w q hrel hQ.1, aeval_clear_denominators w q hrel hP.1]
    field_simp

end ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
