import P.LinearSystemSolutionQuotSizeBound_M25056
import P.EffectiveFormBoundMono_M66836

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
open w_arith MvPolynomial w_arith.V.EffectiveForm_1
open Fintype (card)

namespace polynomial_atlas_condition_6

variable {τ Ψ : Type} [Fintype Ψ]

def cyc_100 (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (h : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ a ∈ h.support, C (h.coeff a) * (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1 1 *
    ∏ f, num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f)))

theorem exists_filtered_matrix_family {R : Type} [CommRing R] (a : τ ⊕ Ψ →₀ ℕ) (x : τ ⊕ Ψ → R) :
    ∏ i ∈ a.support, x i ^ a i =
      ((Finsupp.sumFinsuppEquivProdFinsupp a).1.prod fun i k => x (Sum.inl i) ^ k) *
        ∏ f, x (Sum.inr f) ^ a (Sum.inr f) := by
  change a.prod (fun i k => x i ^ k) = _
  obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
  rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.prod_sumElim]
  simp only [Function.comp_def, Finsupp.sumElim_inr]
  rw [Finsupp.prod_fintype p.2 _ fun _ => pow_zero _]

theorem aeval_clear_denominators {R : Type} [CommRing R] {g : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g) (u : τ → R) (z : Ψ → R)
    (hz : ∀ f, aeval u (den f) * z f = aeval u (num f)) :
    aeval u (cyc_100 g num den h) = (∏ f, aeval u (den f)) ^ g * aeval (Sum.elim u z) h := by
  classical
  conv_rhs => rw [h.as_sum]
  rw [cyc_100, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : ∀ f, a (Sum.inr f) ≤ g :=
      fun f => (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.support_coord_le_total_degree h ha _).trans hg
  have hf : ∀ f, aeval u (num f) ^ a (Sum.inr f) * aeval u (den f) ^ (g - a (Sum.inr f)) =
      z f ^ a (Sum.inr f) * aeval u (den f) ^ g := fun f => by
    rw [← hz, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (hle f), mul_comm]
  simp only [map_mul, map_prod, map_pow, aeval_C, aeval_monomial, map_one, one_mul, hf]
  change _ = _ * (_ * ∏ i ∈ a.support, Sum.elim u z i ^ a i)
  rw [exists_filtered_matrix_family, Finset.prod_mul_distrib, Finset.prod_pow]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

omit [Fintype Ψ] in
theorem bounded_support_monomial {g : ℕ} {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g)
    {a : τ ⊕ Ψ →₀ ℕ}
    (ha : a ∈ h.support) : Bounded_1 g (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1
        (1 : ℤ)) := by
  refine ⟨?_, ?_⟩
  · rw [totalDegree_monomial _ one_ne_zero]
    refine le_trans ?_ ((le_totalDegree ha).trans hg)
    obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
    rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.sum_sumElim]
    exact Nat.le_add_right _ _
  · change MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.coefficient_height _ ≤ _
    rw [MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.coefficient_height_monomial_le]
    simpa using Nat.one_le_two_pow

theorem bounded_pow_mul_pow {g e k : ℕ} {num den : MvPolynomial τ ℤ} (hn : Bounded_1 e num)
    (hd : Bounded_1 e den)
    (hk : k ≤ g) : Bounded_1 (g * e) (num ^ k * den ^ (g - k)) := by
  have := MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_pow_1 hn k)
      (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_pow_1 hd (g - k))
  rwa [← add_mul, Nat.add_sub_cancel' hk] at this

theorem bounded_sum_const_mul {ι σ : Type} {g G : ℕ} (s : Finset ι) (c : ι → ℤ)
    (T : ι → MvPolynomial σ ℤ)
    (hc : ∑ a ∈ s, (c a).natAbs ≤ 2 ^ g) (hT : ∀ a ∈ s, Bounded_1 G (T a)) :
    Bounded_1 (g + G) (∑ a ∈ s, C (c a) * T a) := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hT a ha).1.trans (Nat.le_add_left _ _)
  · change MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.coefficient_height _ ≤ _
    have h_loc_5629 : ∀ a ∈ s, MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.coefficient_height (C (c a) * T a) ≤ (c a).natAbs * 2 ^
        G := fun a ha => by
      refine (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.coefficient_height_mul_le _ _).trans ?_
      rw [C_apply, MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.coefficient_height_monomial_le]
      exact Nat.mul_le_mul_left _ (hT a ha).2
    calc MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.coefficient_height (∑ a ∈ s, C (c a) * T a) ≤ ∑ a ∈ s, (c a).natAbs * 2 ^
          G :=
          (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.coefficient_height_sum_le_2 _ _).trans (Finset.sum_le_sum h_loc_5629)
      _ = (∑ a ∈ s, (c a).natAbs) * 2 ^ G := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ g * 2 ^ G := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (g + G) := (pow_add _ _ _).symm

theorem bounded_cyclotomic_substitution {g e : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    (hnd : ∀ f, Bounded_1 e (num f) ∧ Bounded_1 e (den f)) {h : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hh : Bounded_1 g h) :
    Bounded_1 (g + (g + card Ψ * (g * e))) (cyc_100 g num den h) := by
  refine bounded_sum_const_mul h.support (fun a => h.coeff a) _ hh.2 fun a ha =>
    MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add (bounded_support_monomial hh.1 ha) ?_
  have := MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_finset_prod (Finset.univ : Finset Ψ)
    (fun f => num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f))) fun f _ =>
      bounded_pow_mul_pow (hnd f).1 (hnd f).2 ((MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.support_coord_le_total_degree h
          ha _).trans hh.1)
  rwa [Finset.card_univ] at this

end polynomial_atlas_condition_6

theorem polynomial_atlas_condition_holds : polynomial_atlas_condition_6 := by
  intro _ g e τ Ψ K S _ _ _ y w num den q q' hnd hy hw h_arg_8866 h hh h0
  have hK := polynomial_atlas_condition_6.aeval_clear_denominators num den hh.1 y q fun f => (hy f).2
  have hS := polynomial_atlas_condition_6.aeval_clear_denominators num den hh.1 w q' fun f => (hw f).2
  have hB : Bounded_1 (2 * (g + 1) * (card Ψ * e + 1)) (polynomial_atlas_condition_6.cyc_100 g num den h) :=
    MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono
        (by nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le (card Ψ * g * e)])
      (polynomial_atlas_condition_6.bounded_cyclotomic_substitution num den hnd hh)
  have h1 := h_arg_8866 _ hB (by rw [hK, h0, mul_zero])
  rw [hS] at h1
  exact ((IsUnit.prod_iff.mpr fun f _ => (hw f).1).pow g).mul_right_eq_zero.mp h1

end ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
