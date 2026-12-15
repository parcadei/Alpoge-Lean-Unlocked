module
public import P.WeightedPolynomialHom_M51505

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 AbcStatement_1 UpperHalfPlane Matrix CongruenceSubgroup MvPolynomial
open scoped MatrixGroups ModularForm Classical Manifold

namespace invariant_weighted_modular_form_decomposition

def residue_matrix_pair_weight {ι : Type} (k : ι → ℕ) : ι ⊕ Fin 2 → ℕ := Sum.elim k ![4, 6]

noncomputable def extend_modular_family {ι : Type} (g : ι → ℍ → ℂ) (τ : ℍ) : ι ⊕ Fin 2 → ℂ :=
  Sum.elim (fun i => g i τ) ![ModularForm.E₄ τ, ModularForm.E₆ τ]

theorem augmented_weighted_family_apply {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (j : ι ⊕ Fin 2) (x : ℍ × ℂ) :
    augmented_weighted_family k g j x = x.2 ^ residue_matrix_pair_weight k j * extend_modular_family g x.1 j := by
  rcases j with i | j
  · rfl
  · fin_cases j <;> rfl

theorem eval_augmented_weighted_family {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (P : MvPolynomial (ι ⊕ Fin 2) ℂ)
    (x : ℍ × ℂ) :
    aeval (augmented_weighted_family k g) P x = eval (fun j => x.2 ^ residue_matrix_pair_weight k j * extend_modular_family g x.1 j) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp, augmented_weighted_family_apply]

theorem eval_weighted_homogeneous_smul_3 {σ : Type} [Fintype σ] (wt : σ → ℕ) {Q : MvPolynomial σ ℂ}
    {w : ℕ} (hQ : Q.IsWeightedHomogeneous wt w) (μ : ℂ) (v : σ → ℂ) :
    eval (fun j => μ ^ wt j * v j) Q = μ ^ w * eval v Q := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight wt d = w := hQ (mem_support_iff.mp hd)
  simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← hw, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [smul_eq_mul, mul_comm (wt _)]
  ring

theorem sum_weighted_components_1 {σ : Type} (wt : σ → ℕ) (P : MvPolynomial σ ℂ) :
    ∑ m ∈ Finset.range (weightedTotalDegree wt P + 1), weightedHomogeneousComponent wt m P = P := by
  conv_rhs => rw [← sum_weightedHomogeneousComponent wt P]
  refine (finsum_eq_sum_of_support_subset _ fun m hm => ?_).symm
  simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hm ⊢
  by_contra h
  exact hm (weightedHomogeneousComponent_eq_zero _ _ (by omega))


noncomputable def translated_frame_estimate_of_separation {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (P : MvPolynomial (ι ⊕ Fin 2) ℂ) (w : ℕ)
    (τ : ℍ) : ℂ :=
  eval (extend_modular_family g τ) (weightedHomogeneousComponent (residue_matrix_pair_weight k) w P)

theorem translated_frame_expansion {ι : Type} [Fintype ι] (k : ι → ℕ) (g : ι → ℍ → ℂ)
    (P : MvPolynomial (ι ⊕ Fin 2) ℂ) (x : ℍ × ℂ) :
    aeval (augmented_weighted_family k g) P x = ∑ w ∈ Finset.range (weightedTotalDegree (residue_matrix_pair_weight k) P + 1),
      x.2 ^ w * translated_frame_estimate_of_separation k g P w x.1 := by
  conv_lhs => rw [← sum_weighted_components_1 (residue_matrix_pair_weight k) P]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [eval_augmented_weighted_family, eval_weighted_homogeneous_smul_3 _
    (weightedHomogeneousComponent_isWeightedHomogeneous _ _)]
  rfl

theorem coeff_eq_of_power_sum_eq {W : ℕ} {a b : ℕ → ℂ}
    (h : ∀ μ : ℂ, ∑ w ∈ Finset.range (W + 1), μ ^ w * a w = ∑ w ∈ Finset.range (W + 1), μ ^ w * b w)
    {w : ℕ} (hw : w ≤ W) : a w = b w := by
  have hp : (∑ v ∈ Finset.range (W + 1), Polynomial.C (a v - b v) * Polynomial.X ^ v : Polynomial ℂ) = 0 := by
    refine Polynomial.funext fun μ => ?_
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_zero]
    rw [← sub_eq_zero.mpr (h μ), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff w) hp
  have hw' : w < W + 1 := by omega
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range, hw', ite_true, Polynomial.coeff_zero] at hc
  exact sub_eq_zero.mp hc

theorem weighted_component_smul {ι : Type} [Fintype ι] (k : ι → ℕ) (g : ι → ℍ → ℂ)
    (P : MvPolynomial (ι ⊕ Fin 2) ℂ)
    (hP : ∀ γ : SL(2, ℤ), jacobi_slash_action γ (aeval (augmented_weighted_family k g) P) = aeval (augmented_weighted_family k g) P)
    (γ : SL(2, ℤ)) (w : ℕ) (τ : ℍ) :
    translated_frame_estimate_of_separation k g P w (γ • τ) * denom γ τ ^ (-(w : ℤ)) = translated_frame_estimate_of_separation k g P w τ := by
  by_cases hw : w ≤ weightedTotalDegree (residue_matrix_pair_weight k) P
  · refine coeff_eq_of_power_sum_eq (a := fun v => translated_frame_estimate_of_separation k g P v (γ • τ) * denom γ τ ^ (-(v : ℤ)))
      (b := fun v => translated_frame_estimate_of_separation k g P v τ)
      (fun μ => ?_) hw
    have hμ := congrFun (hP γ) (τ, μ)
    simp only [jacobi_slash_action] at hμ
    rw [translated_frame_expansion, translated_frame_expansion] at hμ
    rw [← hμ]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hden : ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ) = denom γ τ := by simp [denom]
    simp only [hden, div_pow, _root_.zpow_neg, zpow_natCast]
    ring
  · have house_zero_2 : weightedHomogeneousComponent (residue_matrix_pair_weight k) w P = 0 :=
      weightedHomogeneousComponent_eq_zero _ _ (by omega)
    simp [translated_frame_estimate_of_separation, house_zero_2]


theorem slash_translated_frame {ι : Type} [Fintype ι] (k : ι → ℕ) (g : ι → ℍ → ℂ) (P : MvPolynomial (ι ⊕ Fin 2) ℂ)
    (hP : ∀ γ : SL(2, ℤ), jacobi_slash_action γ (aeval (augmented_weighted_family k g) P) = aeval (augmented_weighted_family k g) P)
    (γ : SL(2, ℤ)) (w : ℕ) : translated_frame_estimate_of_separation k g P w ∣[(w : ℤ)] γ = translated_frame_estimate_of_separation k g P w := by
  funext τ
  rw [ModularForm.SL_slash_apply]
  exact weighted_component_smul k g P hP γ w τ

theorem mdiff_eval_frame {N : ℕ} {ι : Type} {k : ι → ℕ} (g : ∀ i, ModularForm (Gamma N) (k i))
    (Q : MvPolynomial (ι ⊕ Fin 2) ℂ) : MDiff (fun τ => eval (extend_modular_family (fun i => ⇑(g i)) τ) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using mdifferentiable_const
  | add p q hp hq =>
    simp only [eval_add]
    have hsum := hp.add hq
    rwa [Pi.add_def] at hsum
  | mul_X p j hp =>
    simp only [eval_mul, eval_X]
    refine hp.mul ?_
    rcases j with i | j
    · exact (g i).holo'
    · fin_cases j
      · exact ModularForm.E₄.holo'
      · exact ModularForm.E₆.holo'

theorem bounded_eval_frame {N : ℕ} (hN : 1 ≤ N) {ι : Type} {k : ι → ℕ}
    (g : ∀ i, ModularForm (Gamma N) (k i)) (Q : MvPolynomial (ι ⊕ Fin 2) ℂ) :
    IsBoundedAtImInfty (fun τ => eval (extend_modular_family (fun i => ⇑(g i)) τ) Q) := by
  have : NeZero N := ⟨by omega⟩
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact Filter.const_boundedAtFilter _ a
  | add p q hp hq =>
    simp only [eval_add]
    have hsum := hp.add hq
    rwa [Pi.add_def] at hsum
  | mul_X p j hp =>
    simp only [eval_mul, eval_X]
    refine hp.mul ?_
    rcases j with i | j
    · exact ModularFormClass.bdd_at_infty (g i)
    · fin_cases j
      · exact ModularFormClass.bdd_at_infty ModularForm.E₄
      · exact ModularFormClass.bdd_at_infty ModularForm.E₆

noncomputable def weighted_frame_relation {N : ℕ} (hN : 1 ≤ N) {ι : Type} [Fintype ι] {k : ι → ℕ}
    (g : ∀ i, ModularForm (Gamma N) (k i)) (P : MvPolynomial (ι ⊕ Fin 2) ℂ)
    (hP : ∀ γ : SL(2, ℤ), jacobi_slash_action γ (aeval (augmented_weighted_family k fun i => ⇑(g i)) P) =
      aeval (augmented_weighted_family k fun i => ⇑(g i)) P) (w : ℕ) : ModularForm 𝒮ℒ w where
  toFun := translated_frame_estimate_of_separation k (fun i => ⇑(g i)) P w
  slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ slash_translated_frame k _ P hP γ w
  holo' := mdiff_eval_frame g _
  bdd_at_cusps' {c} hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [slash_translated_frame k _ P hP γ w]
    exact bounded_eval_frame hN g _

end invariant_weighted_modular_form_decomposition

theorem specialization_degree_bound_3 : invariant_weighted_modular_form_decomposition := by
  intro N ι _ k g hN F hF hinv
  rw [weighted_modular_subalgebra, Algebra.adjoin_range_eq_range_aeval] at hF
  obtain ⟨P, rfl⟩ := hF
  exact ⟨_, invariant_weighted_modular_form_decomposition.weighted_frame_relation hN g P hinv,
    invariant_weighted_modular_form_decomposition.translated_frame_expansion k _ P⟩

end w_arith.Variants_1.is_surjective_mod_prime
