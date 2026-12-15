import P.BoundedCoordinatesOrEvalNeZero_M29136

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
open MvPolynomial NumberField AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses
open Fintype (card)

variable {F : Type} [Field F] {γ : Type} [Fintype γ] {s : ℕ}

private def sum_nat_abs_coeff {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_norm_eq_sum_of_support_subset {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    sum_nat_abs_coeff P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

private theorem polynomial_height_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) : sum_nat_abs_coeff (P + Q) ≤ sum_nat_abs_coeff P + sum_nat_abs_coeff Q := by
  classical
  rw [coeff_norm_eq_sum_of_support_subset (P + Q) support_add, coeff_norm_eq_sum_of_support_subset P Finset.subset_union_left,
    coeff_norm_eq_sum_of_support_subset Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem polynomial_height_sum_le_1 {σ ι : Type} (S : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    sum_nat_abs_coeff (∑ i ∈ S, P i) ≤ ∑ i ∈ S, sum_nat_abs_coeff (P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sum_nat_abs_coeff]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (polynomial_height_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem monomial_height_eq_nat_abs {σ : Type} (n : σ →₀ ℕ) (a : ℤ) : sum_nat_abs_coeff (monomial n a) ≤ a.natAbs := by
  classical
  rw [coeff_norm_eq_sum_of_support_subset _ support_monomial_subset]
  simp

private def left_exponent (m : γ ⊕ Fin s →₀ ℕ) : γ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k => m (.inl k)

private def right_exponent (m : γ ⊕ Fin s →₀ ℕ) : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m (.inr i)

private theorem right_exponent_sum_le (m : γ ⊕ Fin s →₀ ℕ) :
    ((left_exponent m).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
  simp [left_exponent]

private theorem left_exponent_sum_le (m : γ ⊕ Fin s →₀ ℕ) :
    ((right_exponent m).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
  simp [right_exponent]

private def specialise_1 (c : γ → F) : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) F :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun k => C (c k)) X)

omit [Fintype γ] in
private theorem eval_nested_clear_denominators {A : Type} [CommRing A] [Algebra F A] (c : γ → F) (x : Fin s → A)
    (p : MvPolynomial (γ ⊕ Fin s) ℤ) : eval_nested_mv_polynomial (algebraMap F A ∘ c) x p = aeval x (specialise_1 c p) := by
  have h : eval_nested_mv_polynomial (algebraMap F A ∘ c) x = (aeval x).toRingHom.comp (specialise_1 c) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [eval_nested_mv_polynomial, specialise_1]
    · rintro (k | i) <;> simp [eval_nested_mv_polynomial, specialise_1]
  exact RingHom.congr_fun h p

omit [Fintype γ] in
private theorem eval_nested_eq_eval_specialise (c : γ → F) (t : Fin s → F) (p : MvPolynomial (γ ⊕ Fin s) ℤ) :
    eval_nested_mv_polynomial c t p = eval t (specialise_1 c p) := by
  simpa [coe_aeval_eq_eval] using eval_nested_clear_denominators c t p

private theorem specialise_option_monomial (c : γ → F) (m : γ ⊕ Fin s →₀ ℕ) (a : ℤ) :
    specialise_1 c (monomial m a) = monomial (right_exponent m) (aeval c (monomial (left_exponent m) a)) := by
  rw [specialise_1, coe_eval₂Hom, eval₂_monomial, aeval_monomial, monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp [left_exponent, right_exponent, map_prod, map_pow, mul_assoc]

private theorem specialise_monomial_coeff (c : γ → F) (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    specialise_1 c q = ∑ m ∈ q.support, monomial (right_exponent m) (aeval c (monomial (left_exponent m) (q.coeff m))) := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  simp only [specialise_option_monomial]

open Classical in
private def coeff_auxiliary_monomial (q : MvPolynomial (γ ⊕ Fin s) ℤ) (α : Fin s →₀ ℕ) : MvPolynomial γ ℤ :=
  ∑ m ∈ q.support, if right_exponent m = α then monomial (left_exponent m) (q.coeff m) else 0

private theorem witt_coordinate_evaluation_formula (c : γ → F) (q : MvPolynomial (γ ⊕ Fin s) ℤ) (α : Fin s →₀ ℕ) :
    (specialise_1 c q).coeff α = aeval c (coeff_auxiliary_monomial q α) := by
  classical
  rw [specialise_monomial_coeff, coeff_auxiliary_monomial, coeff_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_monomial]
  split_ifs <;> simp_all

private theorem total_degree_specialization_le (c : γ → F) (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (specialise_1 c q).totalDegree ≤ q.totalDegree := by
  rw [specialise_monomial_coeff]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans ((left_exponent_sum_le m).trans (le_totalDegree hm))

private theorem bounded_auxiliary_monomial_coeff {e : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ} (hq : Bounded_1 e q) (α : Fin s →₀ ℕ) :
    Bounded_1 e (coeff_auxiliary_monomial q α) := by
  classical
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_), ?_⟩
  · split_ifs
    · exact (totalDegree_monomial_le _ _).trans ((right_exponent_sum_le m).trans ((le_totalDegree hm).trans hq.1))
    · simp
  · refine (polynomial_height_sum_le_1 _ _).trans ((Finset.sum_le_sum fun m _ => ?_).trans hq.2)
    split_ifs
    · exact monomial_height_eq_nat_abs _ _
    · simp [sum_nat_abs_coeff]

omit [Fintype γ] in
private theorem nested_eval_zero_of_coeff_zero {c : γ → F} {t : Fin s → F} (ϑ : F)
    {p : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (h : ∀ k, eval_nested_mv_polynomial c t (p.coeff k) = 0) : eval_polynomial_mv_polynomial c t ϑ p = 0 := by
  simp [eval_polynomial_mv_polynomial, Polynomial.eval₂_eq_sum_range, h]

omit [Fintype γ] in
private theorem nested_eval_zero_under_base_change {K : Type} [Field K] [Algebra F K] {c : γ → F} {T : Fin s → K}
    (hT : AlgebraicIndependent F T) (t : Fin s → F) {p : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hp : eval_nested_mv_polynomial (algebraMap F K ∘ c) T p = 0) : eval_nested_mv_polynomial c t p = 0 := by
  rw [eval_nested_clear_denominators] at hp
  rw [eval_nested_eq_eval_specialise, (map_eq_zero_iff _ hT).mp hp, map_zero]

private theorem le_majorant_of_le_pow_1 {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (b : ℕ) : b * (1 + b) ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  have h2 : 2 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
  calc b * (1 + b) ≤ (a + b + 2) * (a + b + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (a + b + 2) ^ 2 := (sq _).symm
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h2

theorem growth_of_triple_iterate_of_coset_bound : growth_condition_of_triple_iterate := by
  intro _ a G hG hinv hquot F γ _ _ _ s g W f c H K _ _ T Θ t ϑ hγ h_loc_23711 hW hf hH hc hT h_arg_14598 stable_subspace_of_commuting_span h_arg_13662 h_ne_zero_73
  obtain ⟨q, b', hq, -, tan_101, hqb⟩ := hinv g K γ (Fin s) (algebraMap F K ∘ c) T Θ W f h_loc_23711 hW hf h_arg_14598 stable_subspace_of_commuting_span h_arg_13662
  by_cases h_arg_12711 : eval_polynomial_mv_polynomial c t ϑ f = 0
  swap
  · exact Or.inr h_arg_12711
  left
  set R := Polynomial.C q - b' * f with hR
  have orbit_height := Polynomial.modByMonic_add_div R W
  have h_loc_5105 : eval_polynomial_mv_polynomial (algebraMap F K ∘ c) T Θ R = 0 := by
    simp only [eval_polynomial_mv_polynomial, hR, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul] at hqb ⊢
    rw [hqb, sub_self]
  have h_loc_3275 : eval_polynomial_mv_polynomial (algebraMap F K ∘ c) T Θ (R %ₘ W) = 0 := by
    rw [← orbit_height] at h_loc_5105
    simp only [eval_polynomial_mv_polynomial, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h_loc_5105 h_arg_14598 ⊢
    rwa [h_arg_14598, zero_mul, add_zero] at h_loc_5105
  have h_loc_16179 := stable_subspace_of_commuting_span (R %ₘ W) (Polynomial.degree_modByMonic_lt R h_loc_23711) h_loc_3275
  have h_loc_13904 : eval_polynomial_mv_polynomial c t ϑ (R %ₘ W) = 0 :=
    nested_eval_zero_of_coeff_zero ϑ fun k => nested_eval_zero_under_base_change hT t (h_loc_16179 k)
  have hqt : eval_nested_mv_polynomial c t q = 0 := by
    have h_loc_3870 : eval_polynomial_mv_polynomial c t ϑ R = 0 := by
      rw [← orbit_height]
      simp only [eval_polynomial_mv_polynomial, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h_loc_13904 h_ne_zero_73 ⊢
      rw [h_loc_13904, h_ne_zero_73, zero_mul, add_zero]
    simp only [eval_polynomial_mv_polynomial, hR, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul] at h_loc_3870 h_arg_12711
    rwa [h_arg_12711, mul_zero, sub_zero] at h_loc_3870
  have homogeneous_component_eq_self_1 : ∀ b, b ≤ G b := fun b => le_trans (Nat.le_mul_of_pos_right b (by omega)) (le_majorant_of_le_pow_1 hG b)
  have hB : G (G g) * (1 + g) ≤ G^[3] g :=
    le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ((homogeneous_component_eq_self_1 g).trans (homogeneous_component_eq_self_1 (G g))) 1)) (le_majorant_of_le_pow_1 hG _)
  have hsum : ∑ l, ht (c l) ≤ g * H := by
    refine (Finset.sum_le_sum fun l _ => hc l).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) (by linarith)
  have h_loc_22355 : (G (G g) : ℝ) * (1 + g) ≤ (G^[3] g : ℕ) := by exact_mod_cast hB
  refine ⟨specialise_1 c q, fun h0 => tan_101 ?_, ?_, fun α => ?_, ?_⟩
  · rw [eval_nested_clear_denominators, h0, map_zero]
  · exact (total_degree_specialization_le c q).trans (hq.1.trans ((homogeneous_component_eq_self_1 _).trans (homogeneous_component_eq_self_1 _)))
  · have hQ : Quo_100 (G g) c (aeval c (coeff_auxiliary_monomial q α)) :=
      ⟨coeff_auxiliary_monomial q α, 1, bounded_auxiliary_monomial_coeff hq α, by simp [Bounded_1, Nat.one_le_two_pow], by simp, by simp⟩
    rw [witt_coordinate_evaluation_formula]
    refine (hquot (G g) F γ c _ hQ).trans ?_
    calc (G (G g) : ℝ) * (1 + ∑ l, ht (c l)) ≤ G (G g) * ((1 + g) * H) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
      _ = (G (G g) * (1 + g)) * H := by ring
      _ ≤ (G^[3] g : ℕ) * H := mul_le_mul_of_nonneg_right h_loc_22355 (by linarith)
  · rw [← eval_nested_eq_eval_specialise]
    exact hqt

end w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
