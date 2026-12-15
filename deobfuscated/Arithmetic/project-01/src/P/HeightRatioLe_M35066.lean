import P.AffineRelationSystem_M41489
import P.HomogeneousEliminationData_M87227
set_option autoImplicit false

attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images

namespace ValuedPolynomialAlgebra.PolynomialCoordinates_7
end ValuedPolynomialAlgebra.PolynomialCoordinates_7
namespace AlgebraicCoordinates.PolynomialCoordinates_7
open ValuedPolynomialAlgebra ValuedPolynomialAlgebra.PolynomialCoordinates_7
variable [lie_coordinate_transform]
open MvPolynomial Height Matrix
open E291425 (base_field)
noncomputable section

theorem coe_div_1 (a b : matrix_index_space) : ((a / b : matrix_index_space) : base_field) = (a : base_field) / (b : base_field) := map_div₀ (algebraMap matrix_index_space base_field) a b
theorem valuation_bound_of_finset_bound {a : matrix_index_space} (h : a ≠ 0) : (a : base_field) ≠ 0 := (map_ne_zero (algebraMap matrix_index_space base_field)).2 h
theorem uniform_points_of_coefficient_bounds (a : matrix_index_space) (x : base_field) : a • x = (a : base_field) * x := Algebra.smul_def a x
theorem adjoin_right_coordinate_eq_one : (0 : ℝ) < Module.finrank ℚ matrix_index_space := Nat.cast_pos.2 Module.finrank_pos

theorem height_one_pair_eq_normalized_log_height (x : matrix_index_space) : AlgebraicCoordinates_1.lie_hom_of_commutator ![1, x] = logHeight₁ x / Module.finrank ℚ matrix_index_space := by
  rw [AlgebraicCoordinates_1.lie_hom_of_commutator, logHeight_swap, ← logHeight₁_eq_logHeight]

theorem log_height_nat_cast_le_finrank_mul (n : ℕ) : logHeight₁ (n : matrix_index_space) ≤ Module.finrank ℚ matrix_index_space * n := by
  have := logHeight₁_sum_le (Finset.range n) fun _ => (1 : matrix_index_space)
  rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_one, logHeight₁_one, smul_zero, add_zero,
    NumberField.totalWeight_eq_finrank] at this
  exact this.trans (mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg n)) adjoin_right_coordinate_eq_one.le)

theorem hint (k : ℤ) : logHeight₁ (k : matrix_index_space) ≤ Module.finrank ℚ matrix_index_space * k.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [Int.cast_natCast, Int.natAbs_natCast]; exact log_height_nat_cast_le_finrank_mul n
  · rw [Int.cast_neg, logHeight₁_neg, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast]; exact log_height_nat_cast_le_finrank_mul n

theorem height_ratio_le {κ : Type} [Fintype κ] (r : κ → matrix_index_space) (i j : κ) : AlgebraicCoordinates_1.lie_hom_of_commutator ![1, r i / r j] ≤ AlgebraicCoordinates_1.lie_hom_of_commutator r := by
  rw [height_one_pair_eq_normalized_log_height, logHeight₁_div_eq_logHeight, AlgebraicCoordinates_1.lie_hom_of_commutator]
  refine div_le_div_of_nonneg_right ?_ adjoin_right_coordinate_eq_one.le
  calc logHeight ![r i, r j] = logHeight (r ∘ ![i, j]) := by
        congr 1; funext l; fin_cases l <;> rfl
    _ ≤ logHeight r := logHeight_comp_le _ _

theorem quadratic_mul_pow_le_arithmetic_bound (g : ℕ) : (2 + g * g) * 2 ^ g ≤ ArithmeticPolynomials_5.T 6 g := by
  have a0 : ArithmeticPolynomials_5.Le 0 (ArithmeticPolynomials_5.T 0 g) g := ArithmeticPolynomials_5.Le.measure_singleton_eq_zero (ArithmeticPolynomials_5.le_iterate 0 g)
  have h2 : ArithmeticPolynomials_5.Le 2 (ArithmeticPolynomials_5.T 0 g) (2 + g * g) := (ArithmeticPolynomials_5.Le.exists_exponential_counting_parameters (j := 1) (a := 2)).add (a0.mul a0)
  have h3 : ArithmeticPolynomials_5.Le 2 (ArithmeticPolynomials_5.T 0 g) (2 ^ g) := (ArithmeticPolynomials_5.Le.exists_exponential_counting_parameters (j := 0) (a := 2)).pow a0
  exact ArithmeticPolynomials_5.flat_local_transfer_1 3 0 (h2.mul h3)

theorem twice_sq_le_arithmetic_bound (n : ℕ) : 2 * n * n ≤ ArithmeticPolynomials_5.T 10 n := by
  have a0 : ArithmeticPolynomials_5.Le 0 (ArithmeticPolynomials_5.T 0 n) n := ArithmeticPolynomials_5.Le.measure_singleton_eq_zero (ArithmeticPolynomials_5.le_iterate 0 n)
  have h1 : ArithmeticPolynomials_5.Le 1 (ArithmeticPolynomials_5.T 0 n) (2 * n) := (ArithmeticPolynomials_5.Le.exists_exponential_counting_parameters (j := 0) (a := 2)).mul a0
  exact ArithmeticPolynomials_5.flat_local_transfer_1 2 0 (h1.mul (a0.mono (k := 1)))

theorem weighted_scale_value {κ : Type} [Fintype κ] (x : κ → matrix_index_space) : logHeight x ≤ ∑ l, logHeight₁ (x l) := by
  classical
  let t : κ → Fin 2 → matrix_index_space := fun l => ![1, x l]
  have t0 : ∀ l, t l ≠ 0 := fun l h => one_ne_zero (congrFun h 0)
  have e := logHeight_fun_prod_eq (K := matrix_index_space) (x := t) t0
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

theorem height_aeval_le (γ : Type) [Fintype γ] (g : ℕ) (R : MvPolynomial γ ℤ) (c : γ → matrix_index_space) (U : ℝ)
    (hγ : Fintype.card γ ≤ g) (hR : w_arith.V.EffectiveForm_1.Bounded_1 g R) (hU : 1 ≤ U) (hc : AlgebraicCoordinates.M.Moc_103 U c) :
    AlgebraicCoordinates_1.lie_hom_of_commutator ![1, aeval c R] ≤ (ArithmeticPolynomials_5.T 6 g : ℕ) * U := by
  classical
  obtain ⟨exists_weighted_homogeneous_monic_relation, hsum⟩ := hR
  rw [height_one_pair_eq_normalized_log_height, div_le_iff₀ adjoin_right_coordinate_eq_one, mul_assoc]
  have hc' : ∀ i, logHeight₁ (c i) ≤ U * Module.finrank ℚ matrix_index_space := fun i => (div_le_iff₀ adjoin_right_coordinate_eq_one).1 (height_one_pair_eq_normalized_log_height (c i) ▸ hc i)
  have hd : (Module.finrank ℚ matrix_index_space : ℝ) ≤ U * Module.finrank ℚ matrix_index_space := le_mul_of_one_le_left adjoin_right_coordinate_eq_one.le hU
  clear hc hU
  generalize U * Module.finrank ℚ matrix_index_space = U at hc' hd ⊢
  have h_loc_10578 : (0 : ℝ) ≤ U := adjoin_right_coordinate_eq_one.le.trans hd
  have hcard : R.support.card ≤ 2 ^ g := by
    refine le_trans ?_ hsum
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun a ha =>
      Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 (MvPolynomial.mem_support_iff.1 ha))
  have h_loc_5629 : ∀ a ∈ R.support, logHeight₁ ((R.coeff a : matrix_index_space) * ∏ i, c i ^ a i) ≤
      U * (R.coeff a).natAbs + (g * g * U : ℝ) := by
    intro a ha
    refine (logHeight₁_mul_le _ _).trans (add_le_add ((hint _).trans (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))) ?_)
    calc logHeight₁ (∏ i, c i ^ a i) ≤ ∑ i, logHeight₁ (c i ^ a i) := logHeight₁_prod_le _ _
      _ = ∑ i, (a i : ℝ) * logHeight₁ (c i) := Finset.sum_congr rfl fun i _ => logHeight₁_pow _ _
      _ ≤ ∑ _i : γ, (g : ℝ) * U := Finset.sum_le_sum fun i _ => mul_le_mul
          (by exact_mod_cast ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree R i)).trans exists_weighted_homogeneous_monic_relation)
          (hc' i) (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      _ = Fintype.card γ * ((g : ℝ) * U) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * ((g : ℝ) * U) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ)
          (mul_nonneg (Nat.cast_nonneg _) h_loc_10578)
      _ = g * g * U := by ring
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp only [eq_intCast]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [NumberField.totalWeight_eq_finrank]
  have hs := Finset.sum_le_sum h_loc_5629
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
  have hS1 : (∑ a ∈ R.support, ((R.coeff a).natAbs : ℝ)) ≤ 2 ^ g := by exact_mod_cast hsum
  have hA : (R.support.card : ℝ) ≤ 2 ^ g := by exact_mod_cast hcard
  have exh_100 : Real.log (R.support.card : ℝ) ≤ R.support.card := Real.log_le_self (Nat.cast_nonneg _)
  have hB : (0 : ℝ) ≤ g * g * U := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h_loc_10578
  have hT : (((2 + g * g) * 2 ^ g : ℕ) : ℝ) ≤ (ArithmeticPolynomials_5.T 6 g : ℕ) := by exact_mod_cast quadratic_mul_pow_le_arithmetic_bound g
  push_cast at hT
  have hAB : (R.support.card : ℝ) * (g * g * U) ≤ 2 ^ g * (g * g * U) := mul_le_mul_of_nonneg_right hA hB
  have h1 := mul_le_mul hd (exh_100.trans hA) (Real.log_natCast_nonneg _) h_loc_10578
  have h2 := mul_le_mul_of_nonneg_left hS1 h_loc_10578
  have hTU := mul_le_mul_of_nonneg_right hT h_loc_10578
  linarith

theorem ev : AlgebraicCoordinates.M.restricted_exponent_type := by
  refine ⟨fun γ _ g R c U hγ hR hU hc => height_aeval_le γ g R c U hγ hR hU hc, fun a b => ?_, fun n => ?_⟩
  · rw [height_one_pair_eq_normalized_log_height, height_one_pair_eq_normalized_log_height, height_one_pair_eq_normalized_log_height, ← add_div, div_eq_mul_inv a]
    exact div_le_div_of_nonneg_right ((logHeight₁_mul_le _ _).trans_eq (by rw [logHeight₁_inv])) adjoin_right_coordinate_eq_one.le
  · rw [height_one_pair_eq_normalized_log_height, div_le_iff₀' adjoin_right_coordinate_eq_one]; exact log_height_nat_cast_le_finrank_mul n

end
end AlgebraicCoordinates.PolynomialCoordinates_7

