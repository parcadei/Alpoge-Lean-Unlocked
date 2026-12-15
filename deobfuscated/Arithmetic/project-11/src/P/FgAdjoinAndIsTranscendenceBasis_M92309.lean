import P.ExistsUniformValuationBoundOfIsAlgebra_M95527

section

noncomputable section

namespace ExplicitBounds_1

open MvPolynomial
open Ari_102.Pri_101.PrimeSupport_2 (ex exp_div_mem_ball)

def integer_mv_polynomial_condition {σ : Type} (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop :=
  f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c

section h_arg_1435

variable {σ : Type} {f g : MvPolynomial σ ℤ} {m n n' : ℕ}

def unit_coeff_monomial_of_degree_le (f : MvPolynomial σ ℤ) (n : ℕ) : Prop :=
  f ∈ MonoidHom.mrange (monomialOneHom ℤ σ) ∧ f.totalDegree ≤ n

theorem variable_polynomial_bound (x : σ) : unit_coeff_monomial_of_degree_le (X x : MvPolynomial σ ℤ) 1 :=
  ⟨⟨Multiplicative.ofAdd (Finsupp.single x 1), rfl⟩, (totalDegree_X x).le⟩

theorem unit_coeff_monomial_of_degree_le.mono (hf : unit_coeff_monomial_of_degree_le f n) (h : n ≤ n') :
    unit_coeff_monomial_of_degree_le f n' :=
  ⟨hf.1, hf.2.trans h⟩

theorem unit_coeff_monomial_of_degree_le.mul (hf : unit_coeff_monomial_of_degree_le f m) (hg : unit_coeff_monomial_of_degree_le g n) :
    unit_coeff_monomial_of_degree_le (f * g) (m + n) :=
  ⟨mul_mem hf.1 hg.1, (totalDegree_mul f g).trans (add_le_add hf.2 hg.2)⟩

theorem unit_coeff_monomial_of_degree_le.pow (hf : unit_coeff_monomial_of_degree_le f n) (e : ℕ) :
    unit_coeff_monomial_of_degree_le (f ^ e) (e * n) :=
  ⟨pow_mem hf.1 e, (totalDegree_pow f e).trans (Nat.mul_le_mul_left e hf.2)⟩

theorem unit_coeff_monomial_of_degree_le.witt_filtration_finset_prod {ι : Type} (t : Finset ι) {F : ι → MvPolynomial σ ℤ}
    (h : ∀ i ∈ t, unit_coeff_monomial_of_degree_le (F i) n) : unit_coeff_monomial_of_degree_le (∏ i ∈ t, F i) (t.card * n) :=
  ⟨prod_mem fun i hi ↦ (h i hi).1, (totalDegree_finsetProd t F).trans <|
    (Finset.sum_le_card_nsmul t _ n fun i hi ↦ (h i hi).2).trans_eq (smul_eq_mul _ _)⟩

private theorem unit_coeff_monomial_of_degree_le.integer_polynomial_condition_mono (hf : unit_coeff_monomial_of_degree_le f n) (h : n ≤ n') :
    integer_mv_polynomial_condition f n' 1 := by
  classical
  obtain ⟨⟨s, rfl⟩, exists_weighted_homogeneous_monic_relation⟩ := hf
  refine ⟨exists_weighted_homogeneous_monic_relation.trans h, fun a ↦ ?_⟩
  change |(monomial s.toAdd 1 : MvPolynomial σ ℤ).coeff a| ≤ 1
  rw [coeff_monomial]
  split_ifs <;> simp

end h_arg_1435

namespace integer_mv_polynomial_condition

variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}

private theorem fg_adjoin_and_is_transcendence_basis (hf : integer_mv_polynomial_condition f n c) (hg : integer_mv_polynomial_condition g n c') :
    integer_mv_polynomial_condition (f - g) n (c + c') :=
  ⟨(totalDegree_sub f g).trans (max_le hf.1 hg.1), fun a ↦ by
    rw [MvPolynomial.coeff_sub]; exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))⟩

private theorem mono (hf : integer_mv_polynomial_condition f n c) (hn : n ≤ n') (hc : c ≤ c') :
    integer_mv_polynomial_condition f n' c' :=
  ⟨hf.1.trans hn, fun a ↦ (hf.2 a).trans hc⟩

end integer_mv_polynomial_condition

private theorem span_power_degree_bound {r : ℕ} (hr : 1 ≤ r) (v : Fin 3) :
    unit_coeff_monomial_of_degree_le (w_arith.translated_modular_norm.exists_uniform_valuation_bound_of_is_algebraic r v) (r ^ 4 + r ^ 2) := by
  have := unit_coeff_monomial_of_degree_le.witt_filtration_finset_prod (n := r ^ 2) Finset.univ fun j _ ↦
    ((variable_polynomial_bound (w_arith.translated_modular_norm.IntegralLieBracketBasis.u v j)).pow (ex r j)).mono
      (by simpa using (exp_div_mem_ball hr j).2)
  exact this.mono (le_of_eq (by simp; ring))

private theorem combined_weight_degree_bound {r : ℕ} (hr : 1 ≤ r) :
    unit_coeff_monomial_of_degree_le (w_arith.translated_modular_norm.local_exponent_sum_sub_correction r) (3 * (r ^ 4 + r ^ 2)) := by
  have := unit_coeff_monomial_of_degree_le.witt_filtration_finset_prod Finset.univ fun v _ ↦
    (unit_coeff_monomial_of_degree_le.witt_filtration_finset_prod (n := r ^ 2) Finset.univ fun j _ ↦
      ((variable_polynomial_bound (w_arith.translated_modular_norm.IntegralLieBracketBasis.u (r := r) v j)).pow (ex r j - 1)).mono
        (by simpa using (Nat.sub_le _ _).trans (exp_div_mem_ball hr j).2))
  exact this.mono (le_of_eq (by simp; ring))

theorem relation_polynomial_bound {r : ℕ} (hr : 2 ≤ r) (i : Fin 7) :
    integer_mv_polynomial_condition (w_arith.translated_modular_norm.rel r i) (6 * r ^ 4) 3 := by
  have h₂ : r ≤ r ^ 2 := by nlinarith
  have h₄ : 4 * r ^ 2 ≤ r ^ 4 := by
    rw [show r ^ 4 = r ^ 2 * r ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have hU := span_power_degree_bound (by omega : 1 ≤ r)
  have hX := variable_polynomial_bound (σ := w_arith.translated_modular_norm.IntegralLieBracketBasis r)
  have h_le_6741 x := (hX x).integer_polynomial_condition_mono (n' := 6 * r ^ 4) (by omega)
  fin_cases i <;> simp only [w_arith.translated_modular_norm.rel, Fin.reduceFinMk, Matrix.cons_val]
  · rw [mul_add, ← sub_sub]
    exact ((h_le_6741 _).fg_adjoin_and_is_transcendence_basis (((hU 0).mul ((hU 2).mul (hX _))).integer_polynomial_condition_mono (by omega))).fg_adjoin_and_is_transcendence_basis
      (((hU 0).mul ((((hX _).pow r).mul (hU 1)).mul (hX _))).integer_polynomial_condition_mono (by omega))
  · rw [mul_sub]
    exact (h_le_6741 _).fg_adjoin_and_is_transcendence_basis ((((hU 1).mul ((hU 2).mul (hX _))).integer_polynomial_condition_mono (by omega)).fg_adjoin_and_is_transcendence_basis
      (((hU 1).mul ((((hX _).pow r).mul (hU 0)).mul (hX _))).integer_polynomial_condition_mono (by omega)))
  · exact ((h_le_6741 _).fg_adjoin_and_is_transcendence_basis ((((hX _).pow r).mul (hX _)).integer_polynomial_condition_mono (by omega))).mono le_rfl
      (by norm_num)
  · exact ((h_le_6741 _).fg_adjoin_and_is_transcendence_basis ((((hX _).pow r).mul (hX _)).integer_polynomial_condition_mono (by omega))).mono le_rfl
      (by norm_num)
  · rw [← sub_sub]
    exact ((h_le_6741 _).fg_adjoin_and_is_transcendence_basis (h_le_6741 _)).fg_adjoin_and_is_transcendence_basis (h_le_6741 _)
  · rw [← sub_sub]
    exact ((h_le_6741 _).fg_adjoin_and_is_transcendence_basis (((hX _).mul (hX _)).integer_polynomial_condition_mono (by omega))).fg_adjoin_and_is_transcendence_basis
      (((hX _).mul (hX _)).integer_polynomial_condition_mono (by omega))
  · exact ((h_le_6741 _).fg_adjoin_and_is_transcendence_basis ((combined_weight_degree_bound (by omega)).integer_polynomial_condition_mono
      (by omega))).mono le_rfl (by norm_num)

end ExplicitBounds_1
