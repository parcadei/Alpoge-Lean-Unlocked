module
public import P.PolynomialSizeBounds_M51912

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1
open AbcStatement_1 NumberField Height MvPolynomial Module

variable {F : Type} [Field F] [NumberField F]

private theorem log_height_int_le_of_abs_le (c : ℤ) :
    logHeight₁ (c : F) ≤ finrank ℚ F * c.natAbs := by
  have hn (n : ℕ) : logHeight₁ (n : F) ≤ finrank ℚ F * n := by
    have h := logHeight₁_sum_le (K := F) (Finset.range n) fun _ => 1
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, logHeight₁_one,
      mul_zero, add_zero, totalWeight_eq_finrank] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.log_le_self n.cast_nonneg) (by positivity))
  rcases Int.natAbs_eq c with h | h
  · rw [h, Int.natAbs_natCast, Int.cast_natCast]
    exact hn _
  · rw [h, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast, logHeight₁_neg]
    exact hn _

private theorem log_height_aeval_le_of_total_degree_le {ι : Type} [Fintype ι] (w : ι → F) {g : ℕ}
    {P : MvPolynomial ι ℤ} (hP : Bounded_1 g P) :
    logHeight₁ (aeval w P) ≤
      finrank ℚ F * 2 ^ (g + 1) + 2 ^ g * g * ∑ l, logHeight₁ (w l) := by
  set d : ℝ := (finrank ℚ F : ℝ)
  set H := ∑ l, logHeight₁ (w l)
  have hH : 0 ≤ H := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ (w l)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hcard : P.support.card ≤ 2 ^ g := by
    refine le_trans ?_ hP.2
    simpa using Finset.card_nsmul_le_sum P.support (fun m => (P.coeff m).natAbs) 1
      fun m hm => Int.natAbs_pos.mpr (mem_support_iff.mp hm)
  have h_loc_5629 (m) (hm : m ∈ P.support) :
      logHeight₁ ((P.coeff m : F) * ∏ l, w l ^ m l) ≤ d * (P.coeff m).natAbs + g * H := by
    refine (logHeight₁_mul_le _ _).trans (add_le_add (log_height_int_le_of_abs_le _) ?_)
    refine (logHeight₁_prod_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [logHeight₁_pow]
    gcongr
    exact_mod_cast ((Finsupp.le_degree l m).trans (le_totalDegree hm)).trans hP.1
  have hsum : aeval w P = ∑ m ∈ P.support, (P.coeff m : F) * ∏ l, w l ^ m l := by
    simp [aeval_def, eval₂_eq']
  rw [hsum]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [totalWeight_eq_finrank]
  have exh_100 : Real.log P.support.card ≤ 2 ^ g :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast hcard)
  have hs := Finset.sum_le_sum h_loc_5629
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hs
  have hc : (∑ m ∈ P.support, ((P.coeff m).natAbs : ℝ)) ≤ 2 ^ g := by exact_mod_cast hP.2
  have hk : (P.support.card : ℝ) ≤ 2 ^ g := by exact_mod_cast hcard
  have e : (2 : ℝ) ^ (g + 1) = 2 ^ g + 2 ^ g := by ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left exh_100 hd, mul_le_mul_of_nonneg_left hc hd,
    mul_le_mul_of_nonneg_right hk (mul_nonneg (Nat.cast_nonneg g) hH)]

private theorem scaled_power_le_two_pow (b : ℕ) : 2 ^ (b + 2) * (b + 1) ≤ (b + 2) ^ (b + 2) := by
  calc 2 ^ (b + 2) * (b + 1) = 2 ^ b * (4 * (b + 1)) := by ring
    _ ≤ (b + 2) ^ b * (b + 2) ^ 2 := by
      gcongr
      · omega
      · nlinarith
    _ = (b + 2) ^ (b + 2) := by ring

private theorem pow_self_le_of_lift {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) :
    (b + 2) ^ (b + 2) ≤ G' b := by
  have local_valuation_transfer_of_variable_family : id ≤ G := fun c =>
    (Nat.le_add_right c 2).trans ((Nat.le_self_pow (by omega) _).trans (h.1.2 c))
  calc (b + 2) ^ (b + 2) ≤ G b := h.1.2 b
    _ ≤ G^[98] (G b) := Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 98 (G b)
    _ = G^[99] b := (Function.iterate_succ_apply G 98 b).symm
    _ ≤ G' b := h.2 b

theorem effective_faltings_coset_bound_holds : effective_coset_bound_of_lift := by
  intro G G' hG g F ι _ _ _ w x ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hx⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  set H := ∑ l, logHeight₁ (w l)
  have hH : 0 ≤ H := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ (w l)
  have hK : ((2 : ℝ) ^ (g + 2) * (g + 1)) ≤ G' g := by
    exact_mod_cast (scaled_power_le_two_pow g).trans (pow_self_le_of_lift hG g)
  have exh_100 : logHeight₁ x ≤ logHeight₁ (aeval w a) + logHeight₁ (aeval w b) := by
    rw [eq_div_of_mul_eq analytic_polynomial_condition_of_special_linear (by rw [mul_comm, hx] : x * aeval w b = aeval w a), div_eq_mul_inv,
      ← logHeight₁_inv (aeval w b)]
    exact logHeight₁_mul_le _ _
  have hA := log_height_aeval_le_of_total_degree_le w ha
  have hB := log_height_aeval_le_of_total_degree_le w hb
  have hP : (0 : ℝ) ≤ 2 ^ g := by positivity
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  rw [show (2 : ℝ) ^ (g + 1) = 2 * 2 ^ g by ring] at hA hB
  rw [show (2 : ℝ) ^ (g + 2) = 4 * 2 ^ g by ring] at hK
  have key : logHeight₁ x ≤ G' g * finrank ℚ F + G' g * H := by
    nlinarith [mul_le_mul_of_nonneg_left hK hd.le, mul_le_mul_of_nonneg_right hK hH,
      mul_nonneg hP hH, mul_nonneg (mul_nonneg hP hH) hg, mul_nonneg hP hd.le,
      mul_nonneg (mul_nonneg hP hd.le) hg]
  unfold ht
  rw [← Finset.sum_div, div_le_iff₀ hd, mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ hd.ne',
    mul_add]
  exact key

end w_arith.V.EffectiveForm_1
