import P.BasicHypothesis_M94436
import P.FinprodLeOne_M08403
import P.LogHeightLeSumLogHeight_M20164

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.DifferentialMatrixModel
open w_arith w_arith.V.EffectiveForm_1 NumberFieldPolynomials_7.FiltrationBreakpoints NumberFieldPolynomials_7.bivariate_height_bound _root_.AbcStatement_1
  NumberField Height MvPolynomial Module

private def mvp_100 {σ : Type} (P : MvPolynomial σ ℤ) : ℝ := ∑ t ∈ P.support, |(P.coeff t : ℝ)|

private theorem absolute_size_eq_sum_of_support_subset_1 {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (hS : P.support ⊆ S) : mvp_100 P = ∑ t ∈ S, |(P.coeff t : ℝ)| := by
  refine Finset.sum_subset hS fun t _ ht => ?_
  rw [MvPolynomial.notMem_support_iff.mp ht]
  simp

private theorem coe_107 {σ : Type} [DecidableEq σ] (P Q : MvPolynomial σ ℤ) :
    mvp_100 (P + Q) ≤ mvp_100 P + mvp_100 Q := by
  classical
  set S := P.support ∪ Q.support
  rw [absolute_size_eq_sum_of_support_subset_1 (P + Q) (support_add), absolute_size_eq_sum_of_support_subset_1 P Finset.subset_union_left,
    absolute_size_eq_sum_of_support_subset_1 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [show (P + Q).coeff t = P.coeff t + Q.coeff t by simp, Int.cast_add]
  exact abs_add_le _ _

private theorem sum_101 {σ α : Type} [DecidableEq σ] (S : Finset α)
    (f : α → MvPolynomial σ ℤ) :
    mvp_100 (∑ s ∈ S, f s) ≤ ∑ s ∈ S, mvp_100 (f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mvp_100]
  | insert s S hs ih =>
    rw [Finset.sum_insert hs, Finset.sum_insert hs]
    exact (coe_107 _ _).trans (by linarith)

private theorem sum_nat_abs_coeff_monomial_2 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    mvp_100 (monomial m c) = |(c : ℝ)| := by
  classical
  by_cases hc : c = 0
  · simp [mvp_100, hc]
  · simp [mvp_100, support_monomial, hc, coeff_monomial]

private theorem absolute_size_homogenize_le {σ : Type} (D : ℕ) (b : MvPolynomial σ ℤ) :
    mvp_100 (bivariate_height_bound.homogenize_to_degree D b) ≤ mvp_100 b := by
  classical
  refine (sum_101 _ _).trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
  rw [rename_monomial, monomial_mul_monomial, mul_one, sum_nat_abs_coeff_monomial_2]

private theorem log_height_le_sum_1 {F ι : Type} [Field F] [NumberField F] [Fintype ι] (y : ι → F) :
    logHeight y ≤ ∑ i, logHeight₁ (y i) := by
  set e := Fintype.equivFin ι
  rw [← logHeight_comp_equiv e.symm y]
  refine (FinitePolynomialEvaluation.number_field_zeta_condition.log_height_le_sum_log_height (y ∘ e.symm)).trans (le_of_eq ?_)
  exact Equiv.sum_comp e.symm fun i => logHeight₁ (y i)

private theorem log_height_ratio_le_1 {F ι : Type} [Field F] [NumberField F] [Fintype ι] {g : ℕ}
    (w : ι → F) {x : F}
    {p q : MvPolynomial ι ℤ} (hp : Bounded_1 g p) (hq : Bounded_1 g q) (tan_101 : aeval w q ≠ 0)
    (hx : aeval w q * x = aeval w p) :
    logHeight₁ x ≤ finrank ℚ F * (g * Real.log 2) + g * ∑ l, logHeight₁ (w l) := by
  classical
  set h : Fin 2 → MvPolynomial (Option ι) ℤ := fun j => bivariate_height_bound.homogenize_to_degree g (![p, q] j)
  have hb : ∀ j, Bounded_1 g (![p, q] j) := by
    intro j
    fin_cases j
    exacts [hp, hq]
  have hH : ∀ j, (map (Int.castRingHom F) (h j)).IsHomogeneous g := fun j =>
    (bivariate_height_bound.homogenize_to_degree_is_homogeneous fun s hs => (le_totalDegree hs).trans (hb j).1).map _
  have key := logHeight_eval_le hH (fun o : Option ι => o.elim 1 w)
  have com_102 : (fun j => eval (fun o : Option ι => o.elim 1 w) (map (Int.castRingHom F) (h j))) =
      ![aeval w p, aeval w q] := by
    funext j
    rw [eval_map, bivariate_height_bound.eval_homogenize_one]
    fin_cases j <;> simp [aeval_def]
  have hsum : ∀ j, ∑ s ∈ (h j).support, |((h j).coeff s : ℝ)| ≤ (2 : ℝ) ^ g := by
    intro j
    refine (absolute_size_homogenize_le g _).trans ?_
    have h2 : ((∑ t ∈ (![p, q] j).support, ((![p, q] j).coeff t).natAbs : ℕ) : ℝ) ≤ 2 ^ g := by
      exact_mod_cast (hb j).2
    refine le_of_eq_of_le ?_ h2
    unfold mvp_100
    push_cast [Nat.cast_natAbs, Int.cast_abs]
    rfl
  have hB := bivariate_height_bound.mul_height_bound_map_int (F := F) h (one_le_pow₀
      (by norm_num : (1 : ℝ) ≤ 2)) hsum
  have h_le_7457 : Real.log (max (mulHeightBound fun j => map (Int.castRingHom F) (h j)) 1) ≤
      finrank ℚ F * (g * Real.log 2) := by
    calc _ ≤ Real.log (((2 : ℝ) ^ g) ^ finrank ℚ F) := Real.log_le_log (by positivity) hB
      _ = _ := by rw [Real.log_pow, Real.log_pow]
  have hy : logHeight (fun o : Option ι => o.elim 1 w) ≤ ∑ l, logHeight₁ (w l) := by
    refine (log_height_le_sum_1 _).trans (le_of_eq ?_)
    rw [Fintype.sum_option]
    simp [logHeight₁_one]
  have hxq : x = aeval w p / aeval w q := by rw [eq_div_iff tan_101, mul_comm, hx]
  rw [com_102] at key
  rw [hxq, logHeight₁_div_eq_logHeight]
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  nlinarith [mul_le_mul_of_nonneg_left hy hg]

private theorem degree_expression_le_power_growth_bound (a b : ℕ) : b ≤ power_growth_bound a b :=
  (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow (by positivity) _)

theorem arithmetic_reduction_principle : core_hypotheses := by
  intro a G G' hs g F ι _ _ _ w x ⟨p, q, hp, hq, tan_101, hx⟩
  have local_valuation_transfer_of_variable_family : ∀ b, id b ≤ G b := fun b => (degree_expression_le_power_growth_bound a b).trans (hs.1.2 b)
  have h_le_7478 : (g : ℝ) ≤ G' g := by
    exact_mod_cast (Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 9 g).trans (hs.2 g)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have key := log_height_ratio_le_1 w hp hq tan_101 hx
  have hsum : ∑ l, logHeight₁ (w l) = finrank ℚ F * ∑ l, ht (w l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold ht
    field_simp
  have hH : 0 ≤ ∑ l, ht (w l) := Finset.sum_nonneg fun l _ => by
    unfold ht
    exact div_nonneg (zero_le_logHeight₁ _) hd.le
  have h_loc_5194 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 : (finrank ℚ F : ℝ) * (g * Real.log 2) ≤ finrank ℚ F * g :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hg h_loc_5194) hd.le
  have h2 : (g : ℝ) * ((1 + ∑ l, ht (w l)) * finrank ℚ F) ≤
      G' g * ((1 + ∑ l, ht (w l)) * finrank ℚ F) :=
    mul_le_mul_of_nonneg_right h_le_7478 (by positivity)
  rw [hsum] at key
  rw [show ht x = logHeight₁ x / finrank ℚ F from rfl, div_le_iff₀ hd]
  nlinarith

end ExplicitBounds_1.NumberFieldPolynomials_7.DifferentialMatrixModel
