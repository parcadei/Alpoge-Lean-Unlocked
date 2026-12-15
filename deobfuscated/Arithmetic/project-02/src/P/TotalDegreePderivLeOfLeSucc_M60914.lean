module
public import P.ExistsNormalizedGenericPoint_M75169

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.coefficient_descent_condition.degree_bound_le_of_le_genus
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses
open Fintype (card)
open w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.coefficient_descent_condition.rational_shadow_condition

section Degrees
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] {s r : ℕ} (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))
  (arithmetic_analytic_parametrization_base_change : γ → k)

omit [Fintype γ] in
theorem total_degree_specialize_le (b : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (eval₂Hom (Int.castRingHom (MvPolynomial (Option (Fin s)) k))
      (Sum.elim (fun g => C (arithmetic_analytic_parametrization_base_change g)) (fun i => X (some i))) b).totalDegree ≤ b.totalDegree := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((Int.castRingHom (MvPolynomial (Option (Fin s)) k)) (b.coeff d)).totalDegree = 0 := by
    rw [eq_intCast, ← map_intCast (C : k →+* MvPolynomial (Option (Fin s)) k), totalDegree_C]
  rw [h1, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => totalDegree_pow _ _).trans ?_)
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hd)
  show _ ≤ d i
  calc d i * (Sum.elim (fun g => C (arithmetic_analytic_parametrization_base_change g)) (fun i => (X (some i) : MvPolynomial (Option (Fin s)) k)) i).totalDegree
      ≤ d i * 1 := by
        gcongr
        rcases i with g | i
        · simp
        · simp [totalDegree_X]
    _ = d i := mul_one _

omit [Fintype γ] in
theorem total_degree_subst_le_2 (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (e : ℕ)
    (he : ∀ n, h.coeff n ≠ 0 → n + (h.coeff n).totalDegree ≤ e) : (subst arithmetic_analytic_parametrization_base_change h).totalDegree ≤ e := by
  rw [subst, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun n hn => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have hn' := he n (Polynomial.mem_support_iff.mp hn)
  have := total_degree_specialize_le arithmetic_analytic_parametrization_base_change (h.coeff n)
  have hX : ((X none : MvPolynomial (Option (Fin s)) k) ^ n).totalDegree ≤ n :=
    (totalDegree_pow _ _).trans (by simp [totalDegree_X])
  omega

omit [Fintype γ] in
theorem total_degree_subst_le {g : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : height_polynomial_bound g h) : (subst arithmetic_analytic_parametrization_base_change h).totalDegree ≤ 2 * g := by
  refine total_degree_subst_le_2 arithmetic_analytic_parametrization_base_change h _ fun n hn => ?_
  have h1 : n ≤ g := (Polynomial.le_natDegree_of_ne_zero hn).trans hh.1
  have h2 := (hh.2 n).1
  omega

omit [Fintype γ] in
theorem total_degree_subst_derivative_le {g : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : height_polynomial_bound g h) : (subst arithmetic_analytic_parametrization_base_change (Polynomial.derivative h)).totalDegree ≤ 2 * g := by
  refine total_degree_subst_le_2 arithmetic_analytic_parametrization_base_change _ _ fun n hn => ?_
  rw [Polynomial.coeff_derivative] at hn ⊢
  have hn1 : h.coeff (n + 1) ≠ 0 := fun h0 => hn (by simp [h0])
  have h1 : n + 1 ≤ g := (Polynomial.le_natDegree_of_ne_zero hn1).trans hh.1
  have h2 : (h.coeff (n + 1) * ((n : MvPolynomial (γ ⊕ Fin s) ℤ) + 1)).totalDegree ≤ g := by
    refine (totalDegree_mul _ _).trans ?_
    have : ((n : MvPolynomial (γ ⊕ Fin s) ℤ) + 1).totalDegree = 0 := by
      rw [show ((n : MvPolynomial (γ ⊕ Fin s) ℤ) + 1) = C ((n : ℤ) + 1) by simp, totalDegree_C]
    rw [this, add_zero]
    exact (hh.2 (n + 1)).1
  omega

theorem total_degree_pderiv_le_of_le_succ {τ : Type} (m : τ) (b : MvPolynomial τ ℤ) :
    (pderiv m b).totalDegree ≤ b.totalDegree := by
  classical
  conv_lhs => rw [b.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hd))
  change Finsupp.degree (d - Finsupp.single m 1) ≤ Finsupp.degree d
  exact Finsupp.degree_mono tsub_le_self

omit [Fintype γ] in
theorem coeff_sum_monomial_partial_derivative (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (m : γ ⊕ Fin s) (n : ℕ) :
    (h.sum fun n b => Polynomial.monomial n (pderiv m b)).coeff n = pderiv m (h.coeff n) := by
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hn, map_zero]

omit [Fintype γ] in
theorem total_degree_subst_pderiv_le {g : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : height_polynomial_bound g h)
    (m : γ ⊕ Fin s) : (subst arithmetic_analytic_parametrization_base_change (h.sum fun n b => Polynomial.monomial n (pderiv m b))).totalDegree ≤ 2 * g := by
  refine total_degree_subst_le_2 arithmetic_analytic_parametrization_base_change _ _ fun n hn => ?_
  rw [coeff_sum_monomial_partial_derivative] at hn ⊢
  have hn1 : h.coeff n ≠ 0 := fun h0 => hn (by simp [h0])
  have h1 : n ≤ g := (Polynomial.le_natDegree_of_ne_zero hn1).trans hh.1
  have h2 := (total_degree_pderiv_le_of_le_succ m (h.coeff n)).trans (hh.2 n).1
  omega

theorem base_change_degree_le_twice_genus {g : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : height_polynomial_bound g h)
    (ζ : γ ⊕ Fin s → k) : (specialize_auxiliary_polynomial arithmetic_analytic_parametrization_base_change ζ h).totalDegree ≤ 2 * g := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact total_degree_subst_pderiv_le arithmetic_analytic_parametrization_base_change hh m

omit [Fintype σ] [DecidableEq σ] in
theorem matrix_degree_le_four_times_genus {g : ℕ} (hW : height_polynomial_bound g 𝒮.W) {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : height_polynomial_bound g h) (ζ : γ ⊕ Fin s → k) : (substitute_coefficients_1 𝒮 arithmetic_analytic_parametrization_base_change ζ h).totalDegree ≤ 4 * g := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    have := base_change_degree_le_twice_genus arithmetic_analytic_parametrization_base_change hh ζ
    have := total_degree_subst_derivative_le arithmetic_analytic_parametrization_base_change hW
    omega
  · refine (totalDegree_mul _ _).trans ?_
    have := total_degree_subst_derivative_le arithmetic_analytic_parametrization_base_change hh
    have := base_change_degree_le_twice_genus arithmetic_analytic_parametrization_base_change hW ζ
    omega

omit [Fintype γ] [DecidableEq σ] in
theorem total_degree_auxiliary_option_le {g : ℕ} (hW : height_polynomial_bound g 𝒮.W) (hB : height_polynomial_bound g 𝒮.B)
    (hA : ∀ l, height_polynomial_bound g (𝒮.A l)) : (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change).totalDegree ≤ (card (σ ⊕ Fin r) + 2) * (2 * g) := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 := totalDegree_mul (subst arithmetic_analytic_parametrization_base_change (Polynomial.derivative 𝒮.W)) (subst arithmetic_analytic_parametrization_base_change 𝒮.B)
  have h2 := total_degree_subst_derivative_le arithmetic_analytic_parametrization_base_change hW
  have h3 := total_degree_subst_le arithmetic_analytic_parametrization_base_change hB
  have h4 : (∏ l, subst arithmetic_analytic_parametrization_base_change (𝒮.A l)).totalDegree ≤ card (σ ⊕ Fin r) * (2 * g) := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ => total_degree_subst_le arithmetic_analytic_parametrization_base_change (hA l)).trans ?_
    simp
  nlinarith

theorem relation_degree_le_card_mul {g : ℕ} (hW : height_polynomial_bound g 𝒮.W) (hB : height_polynomial_bound g 𝒮.B)
    (hA : ∀ l, height_polynomial_bound g (𝒮.A l)) (ζ : γ ⊕ Fin s → k) (l : σ ⊕ Fin r) :
    (substitution_coordinate_polynomial 𝒮 arithmetic_analytic_parametrization_base_change ζ l).totalDegree ≤ (card (σ ⊕ Fin r) + 2) * (2 * g) := by
  have hN : 1 ≤ card (σ ⊕ Fin r) := Fintype.card_pos_iff.mpr ⟨l⟩
  obtain ⟨N, hN'⟩ : ∃ N, card (σ ⊕ Fin r) = N + 1 := ⟨_, (Nat.sub_add_cancel hN).symm⟩
  refine (totalDegree_mul _ _).trans ?_
  have h1 : (substitute_coefficients_1 𝒮 arithmetic_analytic_parametrization_base_change ζ (𝒮.A l) * subst arithmetic_analytic_parametrization_base_change 𝒮.B - substitute_coefficients_1 𝒮 arithmetic_analytic_parametrization_base_change ζ 𝒮.B * subst arithmetic_analytic_parametrization_base_change (𝒮.A l)).totalDegree ≤
      6 * g := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := matrix_degree_le_four_times_genus 𝒮 arithmetic_analytic_parametrization_base_change hW (hA l) ζ
      have := total_degree_subst_le arithmetic_analytic_parametrization_base_change hB
      omega
    · refine (totalDegree_mul _ _).trans ?_
      have := matrix_degree_le_four_times_genus 𝒮 arithmetic_analytic_parametrization_base_change hW hB ζ
      have := total_degree_subst_le arithmetic_analytic_parametrization_base_change (hA l)
      omega
  have h2 : (∏ l' ∈ Finset.univ.erase l, subst arithmetic_analytic_parametrization_base_change (𝒮.A l')).totalDegree ≤ N * (2 * g) := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun l' _ => total_degree_subst_le arithmetic_analytic_parametrization_base_change (hA l')).trans ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hN', smul_eq_mul]
    simp
  rw [hN']
  nlinarith

theorem total_degree_index_polynomial_le {g : ℕ} (hW : height_polynomial_bound g 𝒮.W) (hB : height_polynomial_bound g 𝒮.B)
    (hA : ∀ l, height_polynomial_bound g (𝒮.A l)) (I : Fin s → σ ⊕ Fin r) :
    (augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I).totalDegree ≤ s * ((card (σ ⊕ Fin r) + 2) * (2 * g)) := by
  rw [augmented_index_polynomial, Matrix.det_apply']
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have h0 : ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Option (Fin s)) k).totalDegree = 0 := by
    rw [← map_intCast (C : k →+* MvPolynomial (Option (Fin s)) k), totalDegree_C]
  rw [h0, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => relation_degree_le_card_mul 𝒮 arithmetic_analytic_parametrization_base_change hW hB hA _ _).trans ?_
  simp

theorem degree_sum_le_power_growth {a g s N : ℕ} (hs : s ≤ a) (hN : N ≤ a) :
    (N + 2) * (2 * g) + s * ((N + 2) * (2 * g)) ≤ power_growth_bound a g := by
  have h1 : (N + 2) * (2 * g) + s * ((N + 2) * (2 * g)) = (s + 1) * (N + 2) * (2 * g) := by ring
  have h2 : (s + 1) * (N + 2) * (2 * g) ≤ (a + 2) * (a + 2) * ((g + 2) * (g + 2)) := by
    gcongr
    · omega
    · omega
    · nlinarith
  have h3 : (a + 2) * (g + 2) ≤ (a + g + 2) ^ 2 := by nlinarith
  have h4 : (a + 2) * (a + 2) * ((g + 2) * (g + 2)) ≤ (a + g + 2) ^ 4 := by
    calc (a + 2) * (a + 2) * ((g + 2) * (g + 2)) = ((a + 2) * (g + 2)) ^ 2 := by ring
      _ ≤ ((a + g + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = (a + g + 2) ^ 4 := by ring
  have h5 : (a + g + 2) ^ 4 ≤ (a + g + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  rw [h1]
  exact h2.trans (h4.trans (h5.trans (le_of_eq rfl)))

theorem substitution_degree_and_growth_bound {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {a g : ℕ} (hg : 𝒮.Pol_100 ρ g) (hs : s ≤ card σ)
    (ha : card σ + r ≤ a) (scaled_product_le : γ → k) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    (subst arithmetic_analytic_parametrization_base_change 𝒮.W).totalDegree ≤ power_growth_bound a g ∧ (auxiliary_option_poly 𝒮 arithmetic_analytic_parametrization_base_change * augmented_index_polynomial 𝒮 arithmetic_analytic_parametrization_base_change I).totalDegree ≤ power_growth_bound a g ∧
      (indexed_substitution_polynomial_1 𝒮 arithmetic_analytic_parametrization_base_change scaled_product_le I l).totalDegree ≤ power_growth_bound a g := by
  obtain ⟨-, hW, hB, hA, -⟩ := hg
  have hN : card (σ ⊕ Fin r) ≤ a := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have h_le_3110 := degree_sum_le_power_growth (g := g) (hs.trans (by omega)) hN
  have hD := total_degree_auxiliary_option_le 𝒮 arithmetic_analytic_parametrization_base_change hW hB hA
  have hM := fun I => total_degree_index_polynomial_le 𝒮 arithmetic_analytic_parametrization_base_change hW hB hA I
  have hL := fun ζ l => relation_degree_le_card_mul 𝒮 arithmetic_analytic_parametrization_base_change hW hB hA ζ l
  refine ⟨?_, ?_, ?_⟩
  · refine (total_degree_subst_le arithmetic_analytic_parametrization_base_change hW).trans (le_trans ?_ h_le_3110)
    nlinarith
  · exact (totalDegree_mul _ _).trans ((add_le_add hD (hM I)).trans h_le_3110)
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans ((add_le_add (hL _ l) (hM I)).trans h_le_3110)
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      exact (totalDegree_mul _ _).trans ((add_le_add (hL _ (I i)) (hM _)).trans h_le_3110)
end Degrees
end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.coefficient_descent_condition.degree_bound_le_of_le_genus
