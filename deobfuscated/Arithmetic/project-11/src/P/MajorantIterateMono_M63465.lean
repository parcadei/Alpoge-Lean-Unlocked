import P.NumberFieldPolynomialCondition_M57034

noncomputable section
namespace ExplicitBounds_1.ArithmeticPolynomials.PrimePowerWindowBounds

open MvPolynomial NumberField _root_.AbcStatement_1
open Fintype (card)

section Bounds
variable {G : ℕ → ℕ}

theorem prime_power_window_bounds_1 (hG : w_arith.V.EffectiveForm_1.Num_100 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ (b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem add_two_sq_le_window (hG : w_arith.V.EffectiveForm_1.Num_100 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

theorem maj_100 (hG : w_arith.V.EffectiveForm_1.Num_100 G) {i j : ℕ} (b : ℕ) (h : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  Monotone.monotone_iterate_of_le_map hG.1 (prime_power_window_bounds_1 hG b) h

theorem add_mul_le_later_iterate_1 (hG : w_arith.V.EffectiveForm_1.Num_100 G) {x y i j m b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i < m) (hj : j < m) : x + y ≤ G^[m] b ∧ x * y ≤ G^[m] b := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hx' := hx.trans (maj_100 hG b (Nat.lt_succ_iff.mp hi))
  have hy' := hy.trans (maj_100 hG b (Nat.lt_succ_iff.mp hj))
  have h2 := add_two_sq_le_window hG (G^[m] b)
  rw [Function.iterate_succ_apply']
  constructor <;> nlinarith

end Bounds

section CommonModulusApproximation_1
variable {ι : Type}

theorem sum_nat_abs_coeff_add_le (P Q : MvPolynomial ι ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by simp [notMem_support_iff.mp ha]
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by simp [notMem_support_iff.mp ha]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem coeff_norm_sum_le_1 {κ : Type} (s : Finset κ) (P : κ → MvPolynomial ι ℤ) :
    ∑ a ∈ (∑ i ∈ s, P i).support, ((∑ i ∈ s, P i).coeff a).natAbs ≤
      ∑ i ∈ s, ∑ a ∈ (P i).support, ((P i).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (sum_nat_abs_coeff_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem sum_nat_abs_coeff_monomial_le_1 (a : ι →₀ ℕ) (m : ℤ) :
    ∑ b ∈ (monomial a m).support, ((monomial a m).coeff b).natAbs ≤ m.natAbs := by
  classical
  rw [support_monomial]
  split_ifs <;> simp

theorem coeff_sum_rename_mul_pow_le (P : MvPolynomial ι ℤ) (k : ℕ) :
    ∑ a ∈ (rename some P * X none ^ k).support, ((rename some P * X none ^ k).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  have h : rename some P * X none ^ k =
      ∑ a ∈ P.support, monomial (Finsupp.mapDomain some a + Finsupp.single none k) (P.coeff a) := by
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, rename_monomial, Finset.sum_mul, X_pow_eq_monomial, monomial_mul_monomial,
      mul_one]
  rw [h]
  exact (coeff_norm_sum_le_1 _ _).trans
    (Finset.sum_le_sum fun a _ => sum_nat_abs_coeff_monomial_le_1 _ _)

theorem bounded_rename_some {g : ℕ} {P : MvPolynomial ι ℤ} (h : w_arith.V.EffectiveForm_1.Bounded_1 g P) :
    w_arith.V.EffectiveForm_1.Bounded_1 g (rename some P) := by
  refine ⟨(totalDegree_rename_le _ _).trans h.1, le_trans ?_ h.2⟩
  simpa using coeff_sum_rename_mul_pow_le P 0

def lift_polynomial_variables (g : ℕ) (q : Polynomial (MvPolynomial ι ℤ)) : MvPolynomial (Option ι) ℤ :=
  ∑ k ∈ Finset.range (g + 1), rename some (q.coeff k) * X none ^ k

theorem bounded_nested_polynomial {g : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (h : w_arith.V.EffectiveForm_1.height_polynomial_bound g q) :
    w_arith.V.EffectiveForm_1.Bounded_1 (2 * g) (lift_polynomial_variables g q) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_), ?_⟩
  · have hk' : k ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc (rename some (q.coeff k) * X none ^ k).totalDegree
        ≤ (rename some (q.coeff k)).totalDegree +
            (X (none : Option ι) ^ k : MvPolynomial _ ℤ).totalDegree :=
          totalDegree_mul _ _
      _ ≤ g + k :=
          Nat.add_le_add ((totalDegree_rename_le _ _).trans (h.2 k).1) (by rw [totalDegree_X_pow])
      _ ≤ 2 * g := by omega
  · calc _ ≤ ∑ k ∈ Finset.range (g + 1),
          ∑ a ∈ (rename some (q.coeff k) * X none ^ k).support,
            ((rename some (q.coeff k) * X none ^ k).coeff a).natAbs := coeff_norm_sum_le_1 _ _
      _ ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g :=
          Finset.sum_le_sum fun k _ => (coeff_sum_rename_mul_pow_le _ _).trans (h.2 k).2
      _ = (g + 1) * 2 ^ g := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self)
      _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

variable {γ F : Type} [Field F]

theorem aeval_rename_some (c : γ → F) (t : ι → F) (ϑ : F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (fun o : Option (γ ⊕ ι) => o.elim ϑ (Sum.elim c t)) (rename some P) =
      eval_sum_vars c t P := by
  rw [aeval_rename, aeval_eq_eval₂Hom, algebraMap_int_eq]
  rfl

theorem eval_nested_polynomial_eq (c : γ → F) (t : ι → F) (ϑ : F) {g : ℕ}
    {q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (h : q.natDegree ≤ g) :
    aeval (fun o : Option (γ ⊕ ι) => o.elim ϑ (Sum.elim c t)) (lift_polynomial_variables g q) =
      eval_parameter_polynomial c t ϑ q := by
  rw [eval_parameter_polynomial, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le h), lift_polynomial_variables,
      map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, aeval_rename_some, aeval_X]
  rfl

end CommonModulusApproximation_1
section Growth
variable {ι : Type}

theorem bounded_of_lift {g g' : ℕ} {P : MvPolynomial ι ℤ} (hg : g ≤ g') (h : w_arith.V.EffectiveForm_1.Bounded_1 g P) :
    w_arith.V.EffectiveForm_1.Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem height_polynomial_bound_mono_1 {g g' : ℕ} {q : Polynomial (MvPolynomial ι ℤ)} (hg : g ≤ g')
    (h : w_arith.V.EffectiveForm_1.height_polynomial_bound g q) : w_arith.V.EffectiveForm_1.height_polynomial_bound g' q :=
  ⟨h.1.trans hg, fun k => bounded_of_lift hg (h.2 k)⟩

theorem invariant_family_condition_mono {γ ζ φ : Type} {g g' : ℕ} {𝒜 : ParametricPolynomialData γ ι ζ φ} (hg : g ≤ g')
    (h : parametric_polynomial_condition g 𝒜) : parametric_polynomial_condition g' 𝒜 :=
  ⟨bounded_of_lift hg h.1, height_polynomial_bound_mono_1 hg h.2.1, fun f i => height_polynomial_bound_mono_1 hg (h.2.2.1 f i),
    fun f => height_polynomial_bound_mono_1 hg (h.2.2.2 f)⟩

end Growth

theorem bounded_quotient_specialization {G : ℕ → ℕ} (quot : w_arith.V.EffectiveForm_1.quot_of_size_height_bound G) {γ ι F : Type} [Fintype γ]
    [Fintype ι] [Field F] [NumberField F] {g : ℕ} {J : ℝ} (blo_104 : 1 ≤ J) {D : MvPolynomial (γ ⊕ ι) ℤ}
    {q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (h_loc_2606 : w_arith.V.EffectiveForm_1.Bounded_1 g D)
    (hq : w_arith.V.EffectiveForm_1.height_polynomial_bound g q)
    {c : γ → F} {t : ι → F} {ϑ : F} (hc : ∀ j, ht (c j) ≤ g * J) (ht' : ∀ l, ht (t l) ≤ g * J)
    (theta_pos_1 : ht ϑ ≤ g * J) (hD : eval_sum_vars c t D ≠ 0) :
    ht (eval_parameter_polynomial c t ϑ q / eval_sum_vars c t D) ≤
      ((G (2 * g) * (1 + card (Option (γ ⊕ ι)) * g) : ℕ) : ℝ) * J := by
  have hx : w_arith.V.EffectiveForm_1.Quo_100 (2 * g) (fun o : Option (γ ⊕ ι) => o.elim ϑ (Sum.elim c t))
      (eval_parameter_polynomial c t ϑ q / eval_sum_vars c t D) := by
    refine ⟨lift_polynomial_variables g q, rename some D, bounded_nested_polynomial hq,
      bounded_of_lift (by omega) (bounded_rename_some h_loc_2606), ?_, ?_⟩
    · rwa [aeval_rename_some]
    · rw [aeval_rename_some, eval_nested_polynomial_eq c t ϑ hq.1, mul_div_cancel₀ _ hD]
  have hsum : ∑ o : Option (γ ⊕ ι), ht (o.elim ϑ (Sum.elim c t)) ≤
      card (Option (γ ⊕ ι)) * (g * J) := by
    calc ∑ o : Option (γ ⊕ ι), ht (o.elim ϑ (Sum.elim c t)) ≤ ∑ _o : Option (γ ⊕ ι), (g : ℝ) * J :=
          Finset.sum_le_sum fun o _ => by rcases o with _ | j | l; exacts [theta_pos_1, hc j, ht' l]
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne_106 : (0 : ℝ) ≤ G (2 * g) := Nat.cast_nonneg _
  have h_loc_10918 : 0 ≤ (card (Option (γ ⊕ ι)) : ℝ) * g * (J - 1) := by
    have : (0 : ℝ) ≤ J - 1 := by linarith
    positivity
  calc ht (eval_parameter_polynomial c t ϑ q / eval_sum_vars c t D)
      ≤ G (2 * g) * (1 + ∑ o : Option (γ ⊕ ι), ht (o.elim ϑ (Sum.elim c t))) := quot _ _ _ _ _ hx
    _ ≤ G (2 * g) * (1 + card (Option (γ ⊕ ι)) * (g * J)) := by gcongr
    _ ≤ G (2 * g) * ((1 + card (Option (γ ⊕ ι)) * g) * J) := by gcongr; nlinarith
    _ = _ := by push_cast; ring

end ExplicitBounds_1.ArithmeticPolynomials.PrimePowerWindowBounds
