import P.SublatticeShiftAndTailConditions_M88220
import P.EffectiveFormBoundMono_M66836

section

noncomputable section
namespace ExplicitBounds_1.CountingFieldsBounds_1
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1
namespace PolynomialNorms
open w_arith.V.AlgebraicSpecialization_1.PolynomialNorms
open MvPolynomial w_arith.V.EffectiveForm_1

namespace abs_value_condition_of_bombieri_lang

def tangent_finrank_eq_trdeg_of_adjoin_eq_top {d : ℕ} {τ : Type} (u : Fin d → τ) : Polynomial (MvPolynomial τ ℤ) :=
  Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (X (u i)) * Polynomial.X ^ (i : ℕ)

theorem tangent_coeff_bounded {d : ℕ} {τ : Type} (u : Fin d → τ) (k : ℕ) :
    Bounded_1 (d + 2) ((tangent_finrank_eq_trdeg_of_adjoin_eq_top u).coeff k) := by
  have h₁ : Bounded_1 (d + 1) ((Polynomial.X ^ d : Polynomial (MvPolynomial τ ℤ)).coeff k) := by
    rw [Polynomial.coeff_X_pow]
    split_ifs
    · exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (g := 1) (by omega)
        (by simpa using MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_int_const (σ := τ) (g := 1) (m := 1)
              (by norm_num))
    · exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_zero_1 _
  have h₂ : Bounded_1 (d + 1)
      ((∑ i : Fin d, Polynomial.C (X (u i) : MvPolynomial τ ℤ) * Polynomial.X ^
          (i : ℕ)).coeff k) := by
    rw [Polynomial.finsetSum_coeff]
    have h := MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_sum_of_card_le_pow_two (g := 1) Finset.univ
      (fun i : Fin d => (Polynomial.C (X (u i) : MvPolynomial τ ℤ) * Polynomial.X ^
          (i : ℕ)).coeff k)
      (fun i _ => by
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs
        · exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _
        · exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_zero_1 _)
    rw [Finset.card_univ, Fintype.card_fin, add_comm] at h
    exact h
  rw [tangent_finrank_eq_trdeg_of_adjoin_eq_top, Polynomial.coeff_add]
  exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono
      (by omega) (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_add_2 h₁ h₂)

theorem map_polynomial_eq_prod_linear {d : ℕ} {τ A : Type} [CommRing A] [Nontrivial A] (u : Fin d → τ)
    (z : Fin d → A) (y : τ → A)
    (hy : y ∘ u = PolynomialNorms.exists_sum_mul_of_mem_gen z) :
    (tangent_finrank_eq_trdeg_of_adjoin_eq_top u).map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] A).toRingHom =
      ∏ a, (Polynomial.X - Polynomial.C (z a)) := by
  set P : Polynomial A := ∏ a, (Polynomial.X - Polynomial.C (z a)) with hP
  have h_monic_17 : P.Monic := Polynomial.monic_prod_of_monic _ _ fun a _
      => Polynomial.monic_X_sub_C (z a)
  have exists_weighted_homogeneous_monic_relation : P.natDegree = d := by
    rw [hP, Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C (z a)]
    simp
  conv_rhs => rw [h_monic_17.as_sum, exists_weighted_homogeneous_monic_relation, ← Fin.sum_univ_eq_sum_range
      (fun i => Polynomial.C (P.coeff i) * Polynomial.X ^ i) d]
  rw [tangent_finrank_eq_trdeg_of_adjoin_eq_top, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  congr 2
  have := congrFun hy i
  simp only [Function.comp_apply] at this
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, this, PolynomialNorms.exists_sum_mul_of_mem_gen, hP]

theorem eval_map_option_equiv_left_eq_aeval {τ A : Type} [CommRing A] (x : A) (y : τ → A)
    (H : MvPolynomial (Option τ) ℤ) :
    ((optionEquivLeft ℤ τ H).map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] A).toRingHom).eval x =
      aeval (fun o : Option τ => o.elim x y) H := by
  simp only [AlgHom.toRingHom_eq_coe]
  induction H using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

end abs_value_condition_of_bombieri_lang

open abs_value_condition_of_bombieri_lang in
theorem global_absolute_value_bound_2 : PolynomialNorms.abs_value_condition_of_bombieri_lang := by
  intro _ g d τ u H hH
  classical
  have hh : height_polynomial_bound g (optionEquivLeft ℤ τ H) :=
      MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.height_bound_option_equiv_left_1 hH
  refine ⟨Polynomial.resultant (tangent_finrank_eq_trdeg_of_adjoin_eq_top u) (optionEquivLeft ℤ τ H) d g, ?_, ?_⟩
  · have hM : ∀ i j, Bounded_1 (d + g + 2)
      (Polynomial.sylvester (tangent_finrank_eq_trdeg_of_adjoin_eq_top u) (optionEquivLeft ℤ τ H) d g i j) := by
      intro i j
      induction j using Fin.addCases with
      | left j₁ =>
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
        split_ifs
        · exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (by omega) (hh.2 _)
        · exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_zero_1 _
      | right j₁ =>
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
        split_ifs
        · exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (by omega) (tangent_coeff_bounded u _)
        · exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_zero_1 _
    have dif_105 := MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_det_2 _ hM
    rw [Fintype.card_fin] at dif_105
    refine MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono ?_ dif_105
    nlinarith
  · intro A _ z y hy
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    set φ : MvPolynomial τ ℤ →+* A := (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] A).toRingHom with hφ
    have hle : ((optionEquivLeft ℤ τ H).map φ).natDegree ≤ g :=
        Polynomial.natDegree_map_le.trans hh.1
    have exists_weighted_homogeneous_monic_relation : (∏ a, (Polynomial.X - Polynomial.C (z a))).natDegree = d := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C (z a)]
      simp
    have height_bound_prod := Polynomial.resultant_prod_left Finset.univ
        (fun a => Polynomial.X - Polynomial.C (z a))
      ((optionEquivLeft ℤ τ H).map φ) g (by simp) hle
    rw [exists_weighted_homogeneous_monic_relation] at height_bound_prod
    calc aeval y (Polynomial.resultant (tangent_finrank_eq_trdeg_of_adjoin_eq_top u) (optionEquivLeft ℤ τ H) d g)
        = φ (Polynomial.resultant (tangent_finrank_eq_trdeg_of_adjoin_eq_top u) (optionEquivLeft ℤ τ H) d g) := rfl
      _ = Polynomial.resultant ((tangent_finrank_eq_trdeg_of_adjoin_eq_top u).map φ) ((optionEquivLeft ℤ τ H).map φ) d g :=
          (Polynomial.resultant_map_map _ _ _ _ φ).symm
      _ = ∏ a, aeval (fun o : Option τ => o.elim (z a) y) H := by
          rw [hφ, map_polynomial_eq_prod_linear u z y hy, ← hφ, height_bound_prod]
          refine Finset.prod_congr rfl fun a _ => ?_
          rw [Polynomial.natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left _ _ _ hle, hφ,
            eval_map_option_equiv_left_eq_aeval]

end ExplicitBounds_1.CountingFieldsBounds_1.PolynomialNorms
