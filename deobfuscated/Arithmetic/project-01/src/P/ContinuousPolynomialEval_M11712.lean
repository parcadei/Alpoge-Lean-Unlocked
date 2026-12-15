module
public import P.ChartFunctionRationalRepresentation_M25486

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {d : ℕ}

private lemma chart_pair_evaluation_eq_eval (r : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : chart_pair_evaluation r s y = Polynomial.eval₂ (MvPolynomial.eval s) y r := by
  unfold chart_pair_evaluation
  rw [Polynomial.eval_map]

private lemma continuous_polynomial_eval_1 (r : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => chart_pair_evaluation r p.1 p.2 := by
  have h : ∀ p : (Fin d → ℂ) × ℂ, chart_pair_evaluation r p.1 p.2 =
      ∑ i ∈ Finset.range (r.natDegree + 1), eval p.1 (r.coeff i) * p.2 ^ i := by
    intro p
    rw [chart_pair_evaluation_eq_eval, Polynomial.eval₂_eq_sum_range]
  simp_rw [h]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private lemma eval_coordinate_substitution_1 {ι : Type} (t : Fin d → MvPolynomial ι ℂ) (x : ι → ℂ)
    (R : MvPolynomial (Fin d) ℂ) : eval x (aeval t R) = eval (fun j => eval x (t j)) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, aeval_X, eval_X]

private lemma eval_chart_pair {ι : Type} (t : Fin d → MvPolynomial ι ℂ) (l : MvPolynomial ι ℂ)
    (x : ι → ℂ) (A : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (Polynomial.eval₂ (aeval t).toRingHom l A) =
      chart_pair_evaluation A (fun j => eval x (t j)) (eval x l) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval₂_add, map_add, hp, hq, chart_pair_evaluation_eq_eval]
  | monomial n a =>
    simp only [Polynomial.eval₂_monomial, chart_pair_evaluation_eq_eval, map_mul, map_pow,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval_coordinate_substitution_1]

private def homogenized_polynomial_substitution {ι : Type} [Fintype ι] (D : MvPolynomial (Fin d) ℂ)
    (G : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : ℕ) (r : MvPolynomial ι ℂ) :
    Polynomial (MvPolynomial (Fin d) ℂ) :=
  ∑ m ∈ r.support, Polynomial.C (MvPolynomial.C (r.coeff m) * D ^ (N - ∑ i, m i)) *
    ∏ i, G i ^ m i

private lemma chart_eval_polynomial_substitution {ι : Type} [Fintype ι] (D : MvPolynomial (Fin d) ℂ)
    (G : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : ℕ) (r : MvPolynomial ι ℂ)
    (hr : r.totalDegree ≤ N) (s : Fin d → ℂ) (y : ℂ) (hD : eval s D ≠ 0) :
    chart_pair_evaluation (homogenized_polynomial_substitution D G N r) s y =
      eval s D ^ N * eval (fun i => chart_pair_evaluation (G i) s y / eval s D) r := by
  rw [chart_pair_evaluation_eq_eval, MvPolynomial.eval_eq' _ r, Finset.mul_sum]
  simp only [homogenized_polynomial_substitution, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_finsetProd, Polynomial.eval₂_pow, ← chart_pair_evaluation_eq_eval]
  refine Finset.sum_congr rfl fun m hm => ?_
  have exists_weighted_homogeneous_monic_relation : (∑ i, m i) ≤ N := by
    have := (le_totalDegree hm).trans hr
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le exists_weighted_homogeneous_monic_relation
  rw [hj, Nat.add_sub_cancel_left]
  simp only [map_mul, MvPolynomial.eval_C, map_pow, div_pow, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, pow_add]
  field_simp

theorem continuous_polynomial_result : continuous_polynomial_condition_10 := by
  intro hcov ι _ P h d 𝒢 hP hpres q w hq scaled_root_bound hcont
  obtain ⟨h_monic_9, hFi, hD0, hind, -, h_loc_4150, hnum, hsurj, hsep⟩ := hpres
  set coordinate_combination : (Fin d → ℂ) × ℂ → ι → ℂ :=
    fun p i => chart_pair_evaluation (𝒢.auxiliary_variable_polynomial_transform i) p.1 p.2 / eval p.1 𝒢.scaled_ball_mean_le_integral with h_arg_10439
  have hlift : ∀ p : (Fin d → ℂ) × ℂ, eval p.1 𝒢.scaled_ball_mean_le_integral ≠ 0 → chart_pair_evaluation 𝒢.eqn p.1 p.2 = 0 →
      coordinate_combination p ∈ zeroLocus ℂ P ∧ 𝒢.exists_embedding_tensor_retraction (coordinate_combination p) = p.1 := by
    intro p hD hF
    obtain ⟨x, hx, hxs, hxy⟩ := hsurj p.1 p.2 hD hF
    have hxe : coordinate_combination p = x := by
      funext i
      have := (hnum x hx (by rw [hxs]; exact hD)).2 i
      rw [hxs, hxy] at this
      simp only [h_arg_10439]
      rw [← this]
      field_simp
    exact hxe ▸ ⟨hx, hxs⟩
  have hlo_120 : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0 →
      coordinate_combination (𝒢.exists_embedding_tensor_retraction x, eval x 𝒢.sep) = x := by
    intro x hx hD
    funext i
    simp only [h_arg_10439]
    rw [← (hnum x hx hD).2 i]
    field_simp
  have hmaps : Set.MapsTo coordinate_combination {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.scaled_ball_mean_le_integral ≠ 0 ∧
      chart_pair_evaluation 𝒢.eqn p.1 p.2 = 0} {x | x ∈ zeroLocus ℂ P ∧ eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0} :=
    fun p hp => by
      obtain ⟨h1, h2⟩ := hlift p hp.1 hp.2
      exact ⟨h1, by rw [h2]; exact hp.1⟩
  have h_cont_116 : ContinuousOn coordinate_combination {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.scaled_ball_mean_le_integral ≠ 0 ∧
      chart_pair_evaluation 𝒢.eqn p.1 p.2 = 0} := by
    refine continuousOn_pi.2 fun i => ?_
    exact (continuous_polynomial_eval_1 _).continuousOn.div
      ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousOn fun p hp => hp.1
  set n := q.natDegree
  set N := (Finset.range n).sup fun k => (q.coeff k).totalDegree
  set a : ℕ → Polynomial (MvPolynomial (Fin d) ℂ) := fun k =>
    Polynomial.C 𝒢.scaled_ball_mean_le_integral ^ (N * (n - 1 - k)) * homogenized_polynomial_substitution 𝒢.scaled_ball_mean_le_integral 𝒢.auxiliary_variable_polynomial_transform N (q.coeff k) with ha
  set Q : Polynomial (Polynomial (MvPolynomial (Fin d) ℂ)) :=
    Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (a k) * Polynomial.X ^ k with hQ
  have h_monic_31 : Q.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun k hk => ?_)
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
      (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hk))
  set v : (Fin d → ℂ) × ℂ → ℂ := fun p => eval p.1 𝒢.scaled_ball_mean_le_integral ^ N * w (coordinate_combination p) with wed_100
  have h_cont_139 : ContinuousOn v {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.scaled_ball_mean_le_integral ≠ 0 ∧
      chart_pair_evaluation 𝒢.eqn p.1 p.2 = 0} :=
    (((MvPolynomial.continuous_eval _).comp continuous_fst).pow N).continuousOn.mul
      (hcont.comp h_cont_116 hmaps)
  have h_loc_13065 : ∀ p : (Fin d → ℂ) × ℂ, eval p.1 𝒢.scaled_ball_mean_le_integral ≠ 0 → chart_pair_evaluation 𝒢.eqn p.1 p.2 = 0 →
      (Q.map (Polynomial.eval₂RingHom (MvPolynomial.eval p.1) p.2)).eval (v p) = 0 := by
    intro p hD hF
    have hr := scaled_root_bound (coordinate_combination p) (hmaps ⟨hD, hF⟩).1 (hmaps ⟨hD, hF⟩).2
    rw [hq.as_sum] at hr
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C] at hr
    simp only [hQ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    have h_loc_5629 : ∀ k ∈ Finset.range n,
        Polynomial.eval₂RingHom (MvPolynomial.eval p.1) p.2 (a k) * v p ^ k =
          eval p.1 𝒢.scaled_ball_mean_le_integral ^ (N * n) * (eval (coordinate_combination p) (q.coeff k) * w (coordinate_combination p) ^ k) := by
      intro k hk
      have analytic_bound_of_normalizer_reduction := Finset.mem_range.1 hk
      have h_le_6216 : (q.coeff k).totalDegree ≤ N :=
        Finset.le_sup (f := fun k => (q.coeff k).totalDegree) hk
      simp only [ha, wed_100, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        ← chart_pair_evaluation_eq_eval]
      rw [chart_eval_polynomial_substitution _ _ _ _ h_le_6216 _ _ hD]
      have parabolic_lie_automorphism_exp_of_nilpotent_ad : N * n = N * (n - 1 - k) + N + N * k := by
        have : n = (n - 1 - k) + 1 + k := by omega
        conv_lhs => rw [this]
        ring
      rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, pow_add, pow_add, mul_pow, ← pow_mul]
      simp only [h_arg_10439]
      ring
    rw [Finset.sum_congr rfl h_loc_5629, ← Finset.mul_sum]
    have hlead : v p ^ n = eval p.1 𝒢.scaled_ball_mean_le_integral ^ (N * n) * w (coordinate_combination p) ^ n := by
      simp only [wed_100, mul_pow, ← pow_mul]
    rw [hlead, ← mul_add]
    exact mul_eq_zero_of_right _ hr
  obtain ⟨B, A, hB, hBA⟩ := hcov d 𝒢.eqn 𝒢.scaled_ball_mean_le_integral h_monic_9 hFi hD0 hsep Q v h_monic_31 h_loc_13065 h_cont_139
  refine ⟨Polynomial.eval₂ (aeval 𝒢.coord).toRingHom 𝒢.sep A, aeval 𝒢.coord (B * 𝒢.scaled_ball_mean_le_integral ^ N),
    hind _ (mul_ne_zero hB (pow_ne_zero _ hD0)), fun x hx hD => ?_⟩
  have hF : chart_pair_evaluation 𝒢.eqn (𝒢.exists_embedding_tensor_retraction x) (eval x 𝒢.sep) = 0 := h_loc_4150 x hx
  have := hBA (𝒢.exists_embedding_tensor_retraction x, eval x 𝒢.sep) hD hF
  simp only [wed_100, hlo_120 x hx hD] at this
  rw [eval_coordinate_substitution_1, eval_chart_pair, map_mul, map_pow]
  change eval (𝒢.exists_embedding_tensor_retraction x) B * eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ^ N * w x = _
  rw [mul_assoc, this]
  rfl

end w_arith.AbelianHeights_1
