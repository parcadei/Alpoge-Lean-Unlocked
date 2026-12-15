module
public import P.UniformTestBounds_M41613
public import P.EffectiveFormBoundMono_M06258

@[expose] public section

noncomputable section
namespace w_arith.polynomial_submodule_integrality_condition
namespace iterated_derivation_quotient_bounds
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_1

variable {n : ℕ}

private theorem aeval_option_eq_eval {σ K : Type} [CommRing K] (y : σ → K) (x : K)
    (H : MvPolynomial (Option σ) ℤ) :
    aeval (fun o => o.elim x y) H = (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x := by
  induction H using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq, Polynomial.eval₂_add]
  | mul_X p o hp =>
    cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some, Polynomial.eval₂_mul]

private theorem option_equiv_partial_derivative {σ : Type} (P : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none P) = Polynomial.derivative (optionEquivLeft ℤ σ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [hp, Derivation.leibniz, optionEquivLeft_X_none, optionEquivLeft_X_some,
      Polynomial.derivative_mul, pderiv_X, Pi.single_apply] <;> ring

private theorem derivation_aeval_option {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (z : Fin n → K)
    (y : K) (i : Fin n) (hz : ∀ j, D (z j) = if i = j then 1 else 0) (P : MvPolynomial (Option (Fin n)) ℤ) :
    D (aeval (fun o : Option (Fin n) => o.elim y z) P) =
      aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none P) * D y +
        aeval (fun o : Option (Fin n) => o.elim y z) (pderiv (some i) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : D (a : K) = 0 := by
      have h' := D.map_algebraMap (a : ℚ)
      simpa only [eq_ratCast, Rat.cast_intCast] using h'
    simp [algebraMap_int_eq, eq_intCast, h]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p o hp =>
    cases o with
    | none =>
      have hx : aeval (fun o : Option (Fin n) => o.elim y z) (X none : MvPolynomial (Option (Fin n)) ℤ) = y := by simp
      rw [map_mul, hx, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp]
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hx, pderiv_X, Pi.single_apply]
      simp <;> ring
    | some j =>
      have hx : aeval (fun o : Option (Fin n) => o.elim y z) (X (some j) : MvPolynomial (Option (Fin n)) ℤ) = z j := by simp
      rw [map_mul, hx, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hz j]
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hx, pderiv_X, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp <;> ring
      · simp [hij, Ne.symm hij] <;> ring

private def transform_option_polynomial (H : MvPolynomial (Option (Fin n)) ℤ) (i : Fin n)
    (P : MvPolynomial (Option (Fin n)) ℤ) : MvPolynomial (Option (Fin n)) ℤ :=
  pderiv (some i) P * pderiv none H - pderiv none P * pderiv (some i) H

private def exists_cleared_numerator (H : MvPolynomial (Option (Fin n)) ℤ) (i : Fin n) :
    ℕ → MvPolynomial (Option (Fin n)) ℤ
  | 0 => X none
  | k + 1 => pderiv none H * transform_option_polynomial H i (exists_cleared_numerator H i k) -
      C (2 * k : ℤ) * exists_cleared_numerator H i k * transform_option_polynomial H i (pderiv none H)

private theorem derivation_of_polynomial_relation_2 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (z : Fin n → K) (y : K) (i : Fin n) (hz : ∀ j, D (z j) = if i = j then 1 else 0)
    {H : MvPolynomial (Option (Fin n)) ℤ} (hH : aeval (fun o : Option (Fin n) => o.elim y z) H = 0)
    (P : MvPolynomial (Option (Fin n)) ℤ) :
    aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) *
        D (aeval (fun o : Option (Fin n) => o.elim y z) P) =
      aeval (fun o : Option (Fin n) => o.elim y z) (transform_option_polynomial H i P) := by
  have h0 := derivation_aeval_option D z y i hz H
  rw [hH, map_zero] at h0
  rw [derivation_aeval_option D z y i hz P, transform_option_polynomial, map_sub, map_mul, map_mul]
  linear_combination (-(aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none P))) * h0

private theorem mul_derivation_pow {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (q : K) (m : ℕ) :
    q * D (q ^ m) = m * q ^ m * D q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination q * ih

private theorem derivation_polynomial_relation {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (z : Fin n → K) (y : K) (i : Fin n) (hz : ∀ j, D (z j) = if i = j then 1 else 0)
    {H : MvPolynomial (Option (Fin n)) ℤ} (hH : aeval (fun o : Option (Fin n) => o.elim y z) H = 0)
    (k : ℕ) :
    aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) ^ (2 * k) * D^[k] y =
      aeval (fun o : Option (Fin n) => o.elim y z) (exists_cleared_numerator H i k) := by
  induction k with
  | zero => simp [exists_cleared_numerator]
  | succ k ih =>
    have e1 := derivation_of_polynomial_relation_2 D z y i hz hH (exists_cleared_numerator H i k)
    have e2 := derivation_of_polynomial_relation_2 D z y i hz hH (pderiv none H)
    have spe_100 := mul_derivation_pow D (aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H)) (2 * k)
    have finite_prime_condition_of_max_valuation_diff : D (aeval (fun o : Option (Fin n) => o.elim y z) (exists_cleared_numerator H i k)) =
        aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) ^ (2 * k) * D (D^[k] y) +
          D^[k] y * D (aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) ^ (2 * k)) := by
      rw [← ih, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [Function.iterate_succ_apply', exists_cleared_numerator, map_sub, map_mul, map_mul, map_mul, ← e1, ← e2,
      aeval_C]
    simp only [algebraMap_int_eq, eq_intCast] at *
    push_cast at *
    rw [← ih] at finite_prime_condition_of_max_valuation_diff ⊢
    linear_combination -(aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H)) ^ 2 * finite_prime_condition_of_max_valuation_diff -
      (D^[k] y) * (aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H)) * spe_100

private theorem degree_height_homogenization_le {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : height_polynomial_bound g (optionEquivLeft ℤ σ R)) : R.totalDegree ≤ 2 * g ∧ coefficient_height R ≤ 2 ^ (2 * g) := by
  set q := optionEquivLeft ℤ σ R
  rw [option_polynomial_expansion_1 R]
  have h_loc_5629 : ∀ k ∈ Finset.range (q.natDegree + 1),
      (rename some (q.coeff k) * X none ^ k).totalDegree ≤ 2 * g ∧
        coefficient_height (rename some (q.coeff k) * X none ^ k) ≤ 2 ^ g := fun k hk => by
    have hk' : k ≤ g := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hR.1
    have hq := bounded_rename_of_le (hR.2 k) (some : σ → Option σ)
    refine ⟨(totalDegree_mul _ _).trans ?_, (coefficient_height_mul_le _ _).trans ?_⟩
    · rw [totalDegree_X_pow]
      have := hq.1
      omega
    · rw [X_pow_eq_monomial, coefficient_height_monomial_le, Int.natAbs_one, mul_one]
      exact hq.2
  obtain ⟨h1, h2⟩ := bound_of_disjoint_prime_supports _ _ h_loc_5629
  refine ⟨h1, h2.trans ?_⟩
  rw [Finset.card_range]
  calc (q.natDegree + 1) * 2 ^ g ≤ 2 ^ g * 2 ^ g :=
        Nat.mul_le_mul_right _ ((Nat.succ_le_succ hR.1).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self))
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

private theorem substitution_degree_bound_1 {H P : MvPolynomial (Option (Fin n)) ℤ} {g a M : ℕ} (i : Fin n)
    (has_deriv_at_radial_eval : ∀ o, (pderiv o H).totalDegree ≤ 2 * g ∧ coefficient_height (pderiv o H) ≤ 2 ^ (4 * g))
    (ha : P.totalDegree ≤ a) (hM : coefficient_height P ≤ M) :
    (transform_option_polynomial H i P).totalDegree ≤ a + 2 * g ∧
      coefficient_height (transform_option_polynomial H i P) ≤ 2 * (a * M * 2 ^ (4 * g)) := by
  have hp : ∀ o, (pderiv o P).totalDegree ≤ a ∧ coefficient_height (pderiv o P) ≤ a * M := fun o =>
    ⟨(total_degree_pderiv_le_of_le_succ P o).trans ha, (coefficient_height_pderiv_le P o).trans (Nat.mul_le_mul ha hM)⟩
  have h_loc_5629 : ∀ o o', (pderiv o P * pderiv o' H).totalDegree ≤ a + 2 * g ∧
      coefficient_height (pderiv o P * pderiv o' H) ≤ a * M * 2 ^ (4 * g) := fun o o' =>
    ⟨(totalDegree_mul _ _).trans (add_le_add (hp o).1 (has_deriv_at_radial_eval o').1),
      (coefficient_height_mul_le _ _).trans (Nat.mul_le_mul (hp o).2 (has_deriv_at_radial_eval o').2)⟩
  unfold transform_option_polynomial
  rw [sub_eq_add_neg]
  refine ⟨(totalDegree_add _ _).trans (max_le (h_loc_5629 _ _).1 ((totalDegree_neg _).le.trans (h_loc_5629 _ _).1)),
    (coefficient_height_add_le _ _).trans ?_⟩
  rw [coefficient_height_neg]
  have h1 := (h_loc_5629 (some i) none).2
  have h2 := (h_loc_5629 none (some i)).2
  omega

private theorem cleared_numerator_degree_height_le {H : MvPolynomial (Option (Fin n)) ℤ} {g : ℕ} (i : Fin n)
    (has_deriv_at_radial_eval : ∀ o, (pderiv o H).totalDegree ≤ 2 * g ∧ coefficient_height (pderiv o H) ≤ 2 ^ (4 * g)) (k : ℕ) :
    (exists_cleared_numerator H i k).totalDegree ≤ 1 + 4 * g * k ∧
      coefficient_height (exists_cleared_numerator H i k) ≤ 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) := by
  induction k with
  | zero => simp [exists_cleared_numerator, X, coefficient_height_monomial_le]
  | succ k ih =>
    obtain ⟨ha, hM⟩ := ih
    obtain ⟨exists_normalized_moment_derivative, hn1⟩ := substitution_degree_bound_1 i has_deriv_at_radial_eval ha hM
    obtain ⟨has_deriv_at_linear_mul_difference, hn2⟩ := substitution_degree_bound_1 i has_deriv_at_radial_eval (has_deriv_at_radial_eval none).1 (has_deriv_at_radial_eval none).2
    have h_loc_18580 : 1 ≤ 2 ^ (4 * g) := Nat.one_le_two_pow
    have hC : coefficient_height (C (2 * k : ℤ) : MvPolynomial (Option (Fin n)) ℤ) = 2 * k := by
      rw [C_apply, coefficient_height_monomial_le]; omega
    have h_loc_18780 : (C (2 * k : ℤ) : MvPolynomial (Option (Fin n)) ℤ).totalDegree = 0 := totalDegree_C _
    rw [exists_cleared_numerator, sub_eq_add_neg]
    constructor
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        have := (has_deriv_at_radial_eval none).1
        nlinarith
      · rw [totalDegree_neg]
        refine (totalDegree_mul _ _).trans ?_
        have h3 := (totalDegree_mul (C (2 * k : ℤ) : MvPolynomial (Option (Fin n)) ℤ) (exists_cleared_numerator H i k))
        nlinarith
    · have hN := (coefficient_height_add_le _ _).trans (add_le_add ((coefficient_height_mul_le _ _).trans
        (Nat.mul_le_mul (has_deriv_at_radial_eval none).2 hn1)) ((coefficient_height_neg _).le.trans ((coefficient_height_mul_le _ _).trans
          (Nat.mul_le_mul ((coefficient_height_mul_le _ _).trans (Nat.mul_le_mul hC.le hM)) hn2))))
      refine hN.trans ?_
      have hE : 2 + 16 * g * k ≤ 2 ^ (2 + 16 * g * k) := Nat.lt_two_pow_self.le
      have combined_bound_eq : 2 ^ (4 * g) * 2 ^ (4 * g) * 2 ^ (4 * g) = 2 ^ (12 * g) := by
        rw [← pow_add, ← pow_add]; ring_nf
      calc 2 ^ (4 * g) * (2 * ((1 + 4 * g * k) * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) * 2 ^ (4 * g))) +
            2 * k * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) * (2 * (2 * g * 2 ^ (4 * g) * 2 ^ (4 * g)))
          = (2 + 16 * g * k) * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) * (2 ^ (4 * g) * 2 ^ (4 * g)) := by
            ring
        _ ≤ (2 + 16 * g * k) * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) *
            (2 ^ (4 * g) * 2 ^ (4 * g) * 2 ^ (4 * g)) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ h_loc_18580)
        _ ≤ 2 ^ (2 + 16 * g * k) * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) * 2 ^ (12 * g) := by
            rw [combined_bound_eq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hE)
        _ = 2 ^ (2 + 16 * g * k + (k * (12 * g + 2) + 16 * g * k ^ 2) + 12 * g) := by
            rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ ((k + 1) * (12 * g + 2) + 16 * g * (k + 1) ^ 2) :=
            Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end iterated_derivation_quotient_bounds

open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_1 iterated_derivation_quotient_bounds in
theorem valuation_integrality_condition_holds_1 : iterated_derivation_quotient_bounds := by
  intro K _ _ n g k z D i y W hD hgen hW
  have hz : ∀ j, D i (z j) = if i = j then 1 else 0 := hD i
  set H := (optionEquivLeft ℤ (Fin n)).symm W with h_arg_11003
  have h_le_4621 : optionEquivLeft ℤ (Fin n) H = W := by simp [h_arg_11003]
  have com_102 : ∀ P, aeval (fun o : Option (Fin n) => o.elim y z) P =
      (optionEquivLeft ℤ (Fin n) P).eval₂ (aeval z).toRingHom y := aeval_option_eq_eval z y
  have h_ne_zero_173 : aeval (fun o : Option (Fin n) => o.elim y z) H = 0 := by
    rw [com_102, h_le_4621]; exact hgen.2.1
  have hQ : aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) = eval_section_at_point z y W.derivative := by
    rw [com_102, option_equiv_partial_derivative, h_le_4621]; rfl
  have h_ne_zero_368 : aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) ≠ 0 := hQ ▸ hgen.2.2.1
  have h_loc_24104 := degree_height_homogenization_le (R := H) (h_le_4621 ▸ hW)
  have has_deriv_at_radial_eval : ∀ o, (pderiv o H).totalDegree ≤ 2 * g ∧ coefficient_height (pderiv o H) ≤ 2 ^ (4 * g) := fun o =>
    ⟨(total_degree_pderiv_le_of_le_succ H o).trans h_loc_24104.1, (coefficient_height_pderiv_le H o).trans (by
      calc H.totalDegree * coefficient_height H ≤ 2 ^ (2 * g) * 2 ^ (2 * g) :=
            Nat.mul_le_mul (h_loc_24104.1.trans Nat.lt_two_pow_self.le) h_loc_24104.2
        _ = 2 ^ (4 * g) := by rw [← pow_add]; ring_nf)⟩
  have hQb : Bounded_1 (4 * g) (pderiv none H) := ⟨(has_deriv_at_radial_eval none).1.trans (by omega), (has_deriv_at_radial_eval none).2⟩
  have hB : 8 * g * k ≤ 30 * (g + k + 1) ^ 3 ∧ 1 + 4 * g * k ≤ 30 * (g + k + 1) ^ 3 ∧
      k * (12 * g + 2) + 16 * g * k ^ 2 ≤ 30 * (g + k + 1) ^ 3 := by
    obtain ⟨s, hs⟩ : ∃ s, s = g + k + 1 := ⟨_, rfl⟩
    rw [← hs]
    have hg : g ≤ s := by omega
    have hk : k ≤ s := by omega
    have h1 : 1 ≤ s := by omega
    have hgk : g * k ≤ s * s := Nat.mul_le_mul hg hk
    have h_le_1068 : g * k ^ 2 ≤ s * s * s := by
      rw [sq, ← mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul hg hk) hk
    have hss : s * s ≤ s * s * s := Nat.le_mul_of_pos_right _ h1
    have hsq : s ≤ s * s := Nat.le_mul_of_pos_right _ h1
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  obtain ⟨hn1, hn2⟩ := cleared_numerator_degree_height_le (n := n) i has_deriv_at_radial_eval k
  refine ⟨⟨exists_cleared_numerator H i k, pderiv none H ^ (2 * k), ⟨hn1.trans hB.2.1,
    hn2.trans (Nat.pow_le_pow_right (by norm_num) hB.2.2)⟩, effective_form_bound_mono (by nlinarith [hB.1]) (bounded_pow_1 hQb (2 * k)),
    by rw [map_pow]; exact pow_ne_zero _ h_ne_zero_368, by rw [map_pow]; exact derivation_polynomial_relation (D i) z y i hz h_ne_zero_173 k⟩,
    ⟨pderiv none H, 1, hQb, ⟨by simp, by simp [Nat.one_le_two_pow]⟩, by simp, by simp [hQ]⟩⟩

end w_arith.polynomial_submodule_integrality_condition
