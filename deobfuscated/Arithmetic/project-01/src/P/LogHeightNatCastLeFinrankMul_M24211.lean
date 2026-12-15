import P.HomogeneousEliminationData_M09772
set_option autoImplicit false

attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images

namespace ValuedPolynomialAlgebra.PolynomialCoordinates_7
open MvPolynomial Height Matrix
open E291425 (base_field)
noncomputable section

theorem height_one_pair_eq_normalized_log_height (x : ℚ) : AlgebraicCoordinates_1.lie_hom_of_commutator ![1, x] = logHeight₁ x := by
  rw [AlgebraicCoordinates_1.lie_hom_of_commutator, Module.finrank_self, Nat.cast_one, div_one, logHeight_swap, ← logHeight₁_eq_logHeight]

theorem rational_height_eq_log_height {κ : Type} [Fintype κ] (x : κ → ℚ) : AlgebraicCoordinates_1.lie_hom_of_commutator x = logHeight x := by
  rw [AlgebraicCoordinates_1.lie_hom_of_commutator, Module.finrank_self, Nat.cast_one, div_one]

theorem log_height_nat_cast_le_finrank_mul (n : ℕ) : logHeight₁ (n : ℚ) ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [logHeight₁_zero]
  · haveI : NeZero n := ⟨hn.ne'⟩
    rw [Rat.logHeight₁_natCast]
    exact Real.log_le_self (Nat.cast_nonneg n)

theorem hint (k : ℤ) : logHeight₁ (k : ℚ) ≤ k.natAbs := by
  have e2 : logHeight₁ (k : ℚ) = logHeight₁ |(k : ℚ)| := by
    rcases abs_choice (k : ℚ) with h | h <;> rw [h]
    rw [logHeight₁_neg]
  have spe_100 : |(k : ℚ)| = ((k.natAbs : ℕ) : ℚ) := by simp
  rw [e2, spe_100]
  exact log_height_nat_cast_le_finrank_mul _

theorem quadratic_mul_pow_le_arithmetic_bound (g : ℕ) : (2 + g * g) * 2 ^ g ≤ ArithmeticPolynomials_5.T 6 g := by
  have a0 : ArithmeticPolynomials_5.Le 0 (ArithmeticPolynomials_5.T 0 g) g := ArithmeticPolynomials_5.Le.measure_singleton_eq_zero (ArithmeticPolynomials_5.le_iterate 0 g)
  have h2 : ArithmeticPolynomials_5.Le 2 (ArithmeticPolynomials_5.T 0 g) (2 + g * g) := (ArithmeticPolynomials_5.Le.exists_exponential_counting_parameters (j := 1) (a := 2)).add (a0.mul a0)
  have h3 : ArithmeticPolynomials_5.Le 2 (ArithmeticPolynomials_5.T 0 g) (2 ^ g) := (ArithmeticPolynomials_5.Le.exists_exponential_counting_parameters (j := 0) (a := 2)).pow a0
  exact ArithmeticPolynomials_5.flat_local_transfer_1 3 0 (h2.mul h3)

theorem twice_sq_le_arithmetic_bound (n : ℕ) : 2 * n * n ≤ ArithmeticPolynomials_5.T 10 n := by
  have a0 : ArithmeticPolynomials_5.Le 0 (ArithmeticPolynomials_5.T 0 n) n := ArithmeticPolynomials_5.Le.measure_singleton_eq_zero (ArithmeticPolynomials_5.le_iterate 0 n)
  have h1 : ArithmeticPolynomials_5.Le 1 (ArithmeticPolynomials_5.T 0 n) (2 * n) := (ArithmeticPolynomials_5.Le.exists_exponential_counting_parameters (j := 0) (a := 2)).mul a0
  exact ArithmeticPolynomials_5.flat_local_transfer_1 2 0 (h1.mul (a0.mono (k := 1)))

theorem weighted_scale_value {κ : Type} [Fintype κ] (x : κ → ℚ) : logHeight x ≤ ∑ l, logHeight₁ (x l) := by
  classical
  let t : κ → Fin 2 → ℚ := fun l => ![1, x l]
  have t0 : ∀ l, t l ≠ 0 := fun l h => one_ne_zero (congrFun h 0)
  have e := logHeight_fun_prod_eq (K := ℚ) (x := t) t0
  let f : κ → κ → Fin 2 := fun l l' => if l' = l then 1 else 0
  have hx : x = (fun I : κ → Fin 2 => ∏ a, t a (I a)) ∘ f := by
    funext l
    simp only [Function.comp, f, t]
    rw [Finset.prod_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
    simp
  calc logHeight x = logHeight ((fun I : κ → Fin 2 => ∏ a, t a (I a)) ∘ f) := congrArg logHeight hx
    _ ≤ _ := logHeight_comp_le _ _
    _ = ∑ l, logHeight (t l) := e
    _ = ∑ l, logHeight₁ (x l) := Finset.sum_congr rfl fun l _ => by
        rw [logHeight₁_eq_logHeight, logHeight_swap]

theorem height_aeval_le (γ : Type) [Fintype γ] (g : ℕ) (R : MvPolynomial γ ℤ) (c : γ → ℚ) (U : ℝ)
    (hγ : Fintype.card γ ≤ g) (hR : w_arith.V.EffectiveForm_1.Bounded_1 g R) (hU : 1 ≤ U) (hc : ValuedPolynomialAlgebra.M.Moc_103 U c) :
    AlgebraicCoordinates_1.lie_hom_of_commutator ![1, aeval c R] ≤ (ArithmeticPolynomials_5.T 6 g : ℕ) * U := by
  classical
  obtain ⟨exists_weighted_homogeneous_monic_relation, hsum⟩ := hR
  have h_loc_10578 : (0 : ℝ) ≤ U := by linarith
  have hc' : ∀ i, logHeight₁ (c i) ≤ U := fun i => by rw [← height_one_pair_eq_normalized_log_height]; exact hc i
  have hcard : R.support.card ≤ 2 ^ g := by
    refine le_trans ?_ hsum
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun a ha =>
      Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 (MvPolynomial.mem_support_iff.1 ha))
  have h_loc_5629 : ∀ a ∈ R.support, logHeight₁ ((R.coeff a : ℚ) * ∏ i, c i ^ a i) ≤
      (R.coeff a).natAbs + (g * g * U : ℝ) := by
    intro a ha
    refine (logHeight₁_mul_le _ _).trans (add_le_add (hint _) ?_)
    calc logHeight₁ (∏ i, c i ^ a i) ≤ ∑ i, logHeight₁ (c i ^ a i) := logHeight₁_prod_le _ _
      _ = ∑ i, (a i : ℝ) * logHeight₁ (c i) := Finset.sum_congr rfl fun i _ => logHeight₁_pow _ _
      _ ≤ ∑ _i : γ, (g : ℝ) * U := Finset.sum_le_sum fun i _ => mul_le_mul
          (by exact_mod_cast ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree R i)).trans exists_weighted_homogeneous_monic_relation)
          (hc' i) (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      _ = Fintype.card γ * ((g : ℝ) * U) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * ((g : ℝ) * U) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ)
          (mul_nonneg (Nat.cast_nonneg _) h_loc_10578)
      _ = g * g * U := by ring
  rw [height_one_pair_eq_normalized_log_height, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp only [eq_intCast]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [NumberField.totalWeight_eq_finrank, Module.finrank_self, Nat.cast_one, one_mul]
  have hs := Finset.sum_le_sum h_loc_5629
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
  have hS1 : (∑ a ∈ R.support, ((R.coeff a).natAbs : ℝ)) ≤ 2 ^ g := by exact_mod_cast hsum
  have hA : (R.support.card : ℝ) ≤ 2 ^ g := by exact_mod_cast hcard
  have exh_100 : Real.log (R.support.card : ℝ) ≤ R.support.card := Real.log_le_self (Nat.cast_nonneg _)
  have hB : (0 : ℝ) ≤ g * g * U := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h_loc_10578
  have hT : (((2 + g * g) * 2 ^ g : ℕ) : ℝ) ≤ (ArithmeticPolynomials_5.T 6 g : ℕ) := by exact_mod_cast quadratic_mul_pow_le_arithmetic_bound g
  push_cast at hT
  have hAB : (R.support.card : ℝ) * (g * g * U) ≤ 2 ^ g * (g * g * U) := mul_le_mul_of_nonneg_right hA hB
  have h2U : (2 : ℝ) ^ g * 2 ≤ 2 ^ g * 2 * U := le_mul_of_one_le_right (by positivity) hU
  have hTU := mul_le_mul_of_nonneg_right hT h_loc_10578
  nlinarith

theorem ev : ValuedPolynomialAlgebra.M.restricted_exponent_type := by
  refine ⟨fun γ _ g R c U hγ hR hU hc => height_aeval_le γ g R c U hγ hR hU hc, fun a b => ?_, fun n => ?_⟩
  · rw [height_one_pair_eq_normalized_log_height, height_one_pair_eq_normalized_log_height, height_one_pair_eq_normalized_log_height, div_eq_mul_inv]
    exact (logHeight₁_mul_le _ _).trans_eq (by rw [logHeight₁_inv])
  · rw [height_one_pair_eq_normalized_log_height]; exact log_height_nat_cast_le_finrank_mul n

end
end ValuedPolynomialAlgebra.PolynomialCoordinates_7
