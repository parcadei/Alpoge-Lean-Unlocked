module
public import P.MvPolynomialReductionCondition_M00728
public import P.WittFiltrationFinsetProd_M27726
public import P.ResidueCongrMul_M76217
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
open AbcStatement_1 Module w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.weighted_order_bound w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
open w_arith.V.weighted_order_bound.MatrixImplicationChain (exists_eventual_affine_exponent exists_joint_modular_model)
open w_arith.V.weighted_order_bound.MatrixImplicationChain.Siegel_1

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P)
    (hg : g ≤ g') : Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : Alg_102 g y x) (hg : g ≤ g') : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, effective_form_bound_mono hb hg, he⟩

private theorem ht_nonneg_2 (q : ℚ) : 0 ≤ ht q := by
  rw [rat_height_eq_log_max_1]; exact Real.log_natCast_nonneg _

private theorem arithmetic_scale_of_bound_le {X : AnalyticLocalSection} {g g' e e' : ℕ} {J : ℝ} (h : X.ArithmeticScaleConditions g e J) (hg : g ≤ g')
    (he : e' ≤ e) : X.ArithmeticScaleConditions g' e' J := by
  unfold AnalyticLocalSection.ArithmeticScaleConditions AnalyticLocalSection.Pol_100 AnalyticLocalSection.genus_height_bound_2 AnalyticLocalSection.has_negligible_height at h ⊢
  obtain ⟨hs, hT, exists_bounded_automorphy_factor_1, hgen⟩ := h
  have blo_104 : (0 : ℝ) ≤ J := (Nat.cast_nonneg e).trans exists_bounded_automorphy_factor_1.1
  have h_loc_23712 : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have heR : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨⟨hs.indep, hs.base, hs.top, hs.card_le.trans hg, fun j => alg_111 (hs.size.1 j) hg,
    fun l => alg_111 (hs.size.2.1 l) hg, fun i => alg_111 (hs.size.2.2 i) hg⟩,
    ⟨fun l => (hT.1 l).trans (mul_le_mul_of_nonneg_right h_loc_23712 blo_104),
      fun i => (hT.2 i).trans (mul_le_mul_of_nonneg_right h_loc_23712 blo_104)⟩,
    ⟨heR.trans exists_bounded_automorphy_factor_1.1, fun k => (mul_le_mul_of_nonneg_right heR (ht_nonneg_2 _)).trans (exists_bounded_automorphy_factor_1.2 k)⟩,
    fun f hf => hgen f (alg_111 hf he)⟩

private theorem place_aeval {K : Type} [Field K] (z : FieldValuedPoint K ℚ) {N : ℕ} (u : Fin N → K)
    (hu : ∀ l, u l ∈ z.A) (P : MvPolynomial (Fin N) ℤ) :
    MvPolynomial.aeval u P ∈ z.A ∧
      z.val (MvPolynomial.aeval u P) = MvPolynomial.aeval (fun l => z.val (u l)) P := by
  induction P using MvPolynomial.induction_on
  next c =>
    simp only [eq_intCast, map_intCast]
    exact ⟨intCast_mem z.A c, w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.val_int_cast z c⟩
  next p q hp hq =>
    rw [map_add, map_add]
    exact ⟨z.A.add_mem hp.1 hq.1, by
      rw [w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.has_value_at_add z hp.1 hq.1, hp.2, hq.2]⟩
  next p n hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact ⟨z.A.mul_mem hp.1 (hu n), by
      rw [w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.residue_congr_mul z hp.1 (hu n), hp.2]⟩

private theorem cleared_eval_bound {N : ℕ} (P : MvPolynomial (Fin N) ℤ) (q : Fin N → ℚ) (d : ℕ) (B : ℝ)
    (hd : P.totalDegree ≤ d) (hq : ∀ n, ht (q n) ≤ B) :
    rational_bound ((∏ n, ((q n).den : ℚ) ^ d) * MvPolynomial.aeval q P)
      ((∑ α ∈ P.support, ((P.coeff α).natAbs : ℝ)) * Real.exp B ^ (N * d)) := by
  classical
  have hsum : MvPolynomial.aeval q P = ∑ α ∈ P.support, (P.coeff α : ℚ) * ∏ n, q n ^ α n := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp
  rw [hsum, Finset.mul_sum, Finset.sum_mul]
  refine rational_bound.pol_100 P.support
    (fun α => (∏ n, ((q n).den : ℚ) ^ d) * ((P.coeff α : ℚ) * ∏ n, q n ^ α n))
    (fun α => ((P.coeff α).natAbs : ℝ) * Real.exp B ^ (N * d)) fun α hα => ?_
  have h_loc_24502 : ∀ n, α n ≤ d := fun n => (MvPolynomial.monomial_le_degreeOf n hα).trans
    ((MvPolynomial.degreeOf_le_totalDegree _ n).trans hd)
  have hsplit : (∏ n, ((q n).den : ℚ) ^ d) * ((P.coeff α : ℚ) * ∏ n, q n ^ α n) =
      (P.coeff α : ℚ) * ∏ n, (((q n).den : ℚ) ^ (d - α n) * (((q n).den : ℚ) * q n) ^ α n) := by
    have h : ∀ n, ((q n).den : ℚ) ^ (d - α n) * (((q n).den : ℚ) * q n) ^ α n =
        ((q n).den : ℚ) ^ d * q n ^ α n := by
      intro n; rw [mul_pow, ← mul_assoc, pow_sub_mul_pow _ (h_loc_24502 n)]
    simp_rw [h, Finset.prod_mul_distrib]
    ring
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp B ^ (N * d) = ∏ n : Fin N, (Real.exp B ^ (d - α n) * Real.exp B ^ α n) := by
    rw [Finset.prod_congr rfl fun n _ => pow_sub_mul_pow _ (h_loc_24502 n), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm d N]
  rw [hsplit, parabolic_lie_automorphism_exp_of_nilpotent_ad]
  refine rational_bound.mul ⟨P.coeff α, rfl, by rw [Nat.cast_natAbs, Int.cast_abs]⟩
    (rational_bound.witt_filtration_finset_prod _ _ _ fun n _ => ?_)
  exact (((rational_bound.natCast _).mono ((den_le_exp_height _).trans (Real.exp_le_exp.2 (hq n)))).pow _).mul
    (((den_mul_rat_bound _).mono (Real.exp_le_exp.2 (hq n))).pow _)

private theorem finite_scale_estimate {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g ≤ G' g ∧
    g + 1 + G (g + (g + 1) + (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g +
      g * ((G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g)) ≤ G' g ∧
    G (G g) ≤ G' g := by
  have h := hL.1
  have e1 : g + 1 ≤ G^[1] g := h.weight_lt_of_boundary_bound g
  have h_loc_19995 : G g ≤ G^[1] g := le_rfl
  have g1 : g ≤ G^[1] g := h.le_iterate_of_growth 1 g
  have c1 : G (G g) ≤ G^[2] g := le_rfl
  have e2 : G g * g ≤ G^[2] g := h.mat_101 h_loc_19995 g1
  have curve_point_vanishing_of_fiber_hypotheses : g + 1 + G g * g ≤ G^[3] g := h.lev_100 (h.up (j := 2) e1 (by norm_num)) e2
  have number_field_polynomial_data_2 : G g * (g + 1 + G g * g) ≤ G^[4] g := h.mat_101 (h.up (j := 3) h_loc_19995 (by norm_num)) curve_point_vanishing_of_fiber_hypotheses
  have core_condition_22 : G g * (g + 1 + G g * g) * G (G g) ≤ G^[5] g :=
    h.mat_101 number_field_polynomial_data_2 (h.up (j := 4) c1 (by norm_num))
  have h_le_510 : 2 ≤ G^[5] g := by have := h.add_le_iterate_succ_of_le_iterate_2 5 g; omega
  have linear_independence_eq : G g * (g + 1 + G g * g) * G (G g) + 2 ≤ G^[6] g := h.lev_100 core_condition_22 h_le_510
  have p2 : (g + 1) ^ g ≤ G^[2] g := h.pow_le_span_bounded_monomials e1 g1
  have differential_generating_system_seven : (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g ≤ G^[7] g :=
    h.mat_101 linear_independence_eq (h.up (j := 6) p2 (by norm_num))
  have h_le_1775 : g * ((G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g) ≤ G^[8] g :=
    h.mat_101 (h.up (j := 7) g1 (by norm_num)) differential_generating_system_seven
  have s2 : g + (g + 1) ≤ G^[2] g := h.lev_100 g1 e1
  have h_loc_5823 : g + (g + 1) + (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g ≤ G^[8] g :=
    h.lev_100 (h.up (j := 7) s2 (by norm_num)) differential_generating_system_seven
  have h_loc_2295 := h.lev_100 h_loc_5823 h_le_1775
  have h_loc_24637 := h.apply_le_iterate_succ h_loc_2295
  have residue_bound := h.lev_100 (h.up (j := 10) e1 (by norm_num)) h_loc_24637
  exact ⟨hL.le differential_generating_system_seven (by norm_num), hL.le residue_bound (by norm_num), hL.le c1 (by norm_num)⟩

theorem polynomial_specialization_holds_2 : number_field_extension_of_elimination := by
  intro G G' hL values truncated_coefficient_linear_map degree g
  classical
  obtain ⟨h_loc_213, hbG, combine_polynomial_atlases⟩ := finite_scale_estimate hL g
  have hmono : Monotone G := hL.1.1
  set c1 : ℕ := G (G g) with hc1
  set curve_point_vanishing_of_fiber_hypotheses : ℕ := g + 1 + G g * g with hc3
  set entrywise_intertwining_condition : ℕ := G g * curve_point_vanishing_of_fiber_hypotheses * c1 with h_monic_27
  set k : ℕ := (entrywise_intertwining_condition + 2) * (g + 1) ^ g with hk
  set minpoly_estimate : ℕ := G (g + (g + 1) + k + g * k) with h_loc_1919
  have matrix_comparison_of_local_data : 0 < k := by positivity
  refine ⟨k, h_loc_213, matrix_comparison_of_local_data, fun X r v i J h_le_2285 hme_109 hcomm => ?_⟩
  have hr : X.Pol_100 g ∧ X.genus_height_bound_2 g J ∧ X.has_negligible_height (G' g) J ∧ point_complexity_bound (G' g) X.y X.z := h_le_2285
  have log_height_le_of_size_bound : Sized_1 g X.toFieldWithFinitelyGeneratedSubfield X.y X.c X.w := hr.1
  have blo_104 : ((G' g : ℕ) : ℝ) ≤ J := hr.2.2.1.1
  have h_loc_16021 : 0 ≤ J := (Nat.cast_nonneg _).trans blo_104
  have h_loc_21209 : r ≤ g := by
    have h1 := (truncated_coefficient_linear_map X g (Fin r) v hr.1 hme_109).1
    have h2 := log_height_le_of_size_bound.card_le
    simp only [Fintype.card_fin] at h1
    omega
  obtain ⟨N, u, hN, hu, hP⟩ := degree X r g v hr.1 hme_109
  have h_loc_6522 : X.ArithmeticScaleConditions (G g) (G (G g)) J := arithmetic_scale_of_bound_le h_le_2285 (hL.1.weight_lt_of_boundary_bound g).le combine_polynomial_atlases
  have h_loc_2328 : point_complexity_bound (G (G g)) X.y X.z := h_loc_6522.2.2.2
  have com_102 : ∀ l, u l ∈ X.z.A ∧ ht (X.z.val (u l)) ≤ (c1 : ℝ) * J := fun l =>
    ⟨h_loc_2328 (u l) (alg_111 (hu l) (hL.1.weight_lt_of_boundary_bound _).le),
      ((values X (G g) J).2 h_loc_6522 (u l) (hu l)).2.1⟩
  let x : (Fin r → Fin (g * k)) → (Fin (r + 1) → Fin k) → X.K := fun e b =>
    if h : ∃ p : Σ m : Fin (g * k), (Fin m → Fin r), ∀ j, count_1 p.2 j = e j then
      exists_eventual_affine_exponent (v ∘ h.choose.2) (exists_joint_modular_model (X.T ∘ i) b) else 0
  have hx : ∀ m < g * k, ∀ a : Fin m → Fin r, ∃ e, ∀ b,
      exists_eventual_affine_exponent (v ∘ a) (exists_joint_modular_model (X.T ∘ i) b) = x e b := by
    intro m hm a
    let e : Fin r → Fin (g * k) := fun j => ⟨count_1 a j, (period_series_relation a j).trans_lt hm⟩
    have h : ∃ p : Σ m : Fin (g * k), (Fin m → Fin r), ∀ j, count_1 p.2 j = e j :=
      ⟨⟨⟨m, hm⟩, a⟩, fun j => rfl⟩
    refine ⟨e, fun b => ?_⟩
    have hxe : x e b = exists_eventual_affine_exponent (v ∘ h.choose.2) (exists_joint_modular_model (X.T ∘ i) b) := by
      simp only [x, dite_eq_left h]
    rw [hxe, product_eq_of_equal_counts v hcomm a h.choose.2 fun j => (h.choose_spec j).symm]
  have hPx : ∀ e b, ∃ P : MvPolynomial (Fin N) ℤ, P.totalDegree ≤ curve_point_vanishing_of_fiber_hypotheses * k ∧
      ∑ α ∈ P.support, (P.coeff α).natAbs ≤ 2 ^ minpoly_estimate ∧ MvPolynomial.aeval u P = x e b := by
    intro e b
    by_cases h : ∃ p : Σ m : Fin (g * k), (Fin m → Fin r), ∀ j, count_1 p.2 j = e j
    · obtain ⟨P, h_loc_13041, hPb, hPe⟩ := hP (r + 1) k h.choose.1 i h.choose.2 b
      have hm : (h.choose.1 : ℕ) < g * k := h.choose.1.2
      refine ⟨P, h_loc_13041.trans ?_, hPb.2.trans (Nat.pow_le_pow_right two_pos (hmono ?_)), ?_⟩
      · calc (r + 1) * k + G g * (h.choose.1 : ℕ) ≤ (g + 1) * k + G g * (g * k) :=
              Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left _ hm.le)
          _ = curve_point_vanishing_of_fiber_hypotheses * k := by rw [hc3]; ring_nf
      · exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (by omega) g) k) hm.le
      · rw [hPe]; simp only [x, dite_eq_left h]
    · exact ⟨0, by simp, by simp, by simp only [x, dite_eq_right h, map_zero]⟩
  choose P h_loc_13041 hPc hPe using hPx
  set Δ : ℚ := ∏ l, ((X.z.val (u l)).den : ℚ) ^ (curve_point_vanishing_of_fiber_hypotheses * k) with hΔ
  have h_ne_zero_829 : Δ ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (Nat.cast_ne_zero.2 (Rat.den_nz _))
  have hvx : ∀ e b, X.z.val (x e b) = MvPolynomial.aeval (fun l => X.z.val (u l)) (P e b) :=
    fun e b => by rw [← hPe e b]; exact (place_aeval X.z u (fun l => (com_102 l).1) (P e b)).2
  set B : ℝ := minpoly_estimate + entrywise_intertwining_condition * k * J with hB
  have hB0 : 0 ≤ B := by positivity
  have hentry : ∀ e b, rational_bound (Δ * X.z.val (x e b)) (Real.exp B) := by
    intro e b
    rw [hvx]
    refine (cleared_eval_bound (P e b) _ (curve_point_vanishing_of_fiber_hypotheses * k) (c1 * J) (h_loc_13041 e b) fun l => (com_102 l).2).mono ?_
    have hc : (∑ α ∈ (P e b).support, (((P e b).coeff α).natAbs : ℝ)) ≤ Real.exp minpoly_estimate := by
      have h1 : (∑ α ∈ (P e b).support, (((P e b).coeff α).natAbs : ℝ)) ≤ (2 : ℝ) ^ minpoly_estimate := by
        exact_mod_cast hPc e b
      refine h1.trans ?_
      calc (2 : ℝ) ^ minpoly_estimate ≤ Real.exp 1 ^ minpoly_estimate :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
        _ = Real.exp minpoly_estimate := by rw [← Real.exp_nat_mul, mul_one]
    have he : Real.exp (c1 * J) ^ (N * (curve_point_vanishing_of_fiber_hypotheses * k)) ≤ Real.exp (entrywise_intertwining_condition * k * J) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have h_loc_19003 : (N : ℝ) ≤ G g := by exact_mod_cast hN
      have h0 : 0 ≤ (curve_point_vanishing_of_fiber_hypotheses : ℝ) * k * (c1 * J) := by positivity
      rw [h_monic_27]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right h_loc_19003 h0]
    calc _ ≤ Real.exp minpoly_estimate * Real.exp (entrywise_intertwining_condition * k * J) :=
          mul_le_mul hc he (by positivity) (by positivity)
      _ = Real.exp B := by rw [← Real.exp_add]
  let M : Matrix (Fin r → Fin (g * k)) (Fin (r + 1) → Fin k) ℤ := fun e b => (hentry e b).choose
  have h_loc_19620 : ∀ e b, (M e b : ℚ) = Δ * X.z.val (x e b) := fun e b => (hentry e b).choose_spec.1
  have hMb : ∀ e b, |(M e b : ℝ)| ≤ Real.exp B := fun e b => (hentry e b).choose_spec.2
  have log_height_nat_cast_le_finrank_mul : (entrywise_intertwining_condition + 2) * (g * k) ^ r ≤ k ^ (r + 1) := by
    have hg : g ^ r ≤ (g + 1) ^ g := (Nat.pow_le_pow_left (Nat.le_succ g) r).trans
      (Nat.pow_le_pow_right (Nat.succ_pos g) h_loc_21209)
    calc (entrywise_intertwining_condition + 2) * (g * k) ^ r = (entrywise_intertwining_condition + 2) * g ^ r * k ^ r := by ring_nf
      _ ≤ (entrywise_intertwining_condition + 2) * (g + 1) ^ g * k ^ r := Nat.mul_le_mul_right _     (Nat.mul_le_mul_left _ hg)
      _ = k ^ (r + 1) := by rw [hk]; ring_nf
  have h_loc_4179 : Fintype.card (Fin r → Fin (g * k)) = (g * k) ^ r := by simp
  have h_le_910 : Fintype.card (Fin (r + 1) → Fin k) = k ^ (r + 1) := by simp
  have hlt : (g * k) ^ r < k ^ (r + 1) := by
    have : 0 < k ^ (r + 1) := pow_pos matrix_comparison_of_local_data _
    rcases Nat.eq_zero_or_pos ((g * k) ^ r) with h0 | h0
    · omega
    · nlinarith [Nat.zero_le (entrywise_intertwining_condition * (g * k) ^ r)]
  have hsize : (((g * k) ^ r : ℕ) : ℝ) * (Real.log ((k ^ (r + 1) : ℕ) : ℝ) + B) ≤
      (((k ^ (r + 1) : ℕ) : ℝ) - ((g * k) ^ r : ℕ)) * (k * J) := by
    have h_mem_2328 : ((entrywise_intertwining_condition : ℝ) + 2) * (((g * k) ^ r : ℕ) : ℝ) ≤ ((k ^ (r + 1) : ℕ) : ℝ) := by
      exact_mod_cast log_height_nat_cast_le_finrank_mul
    have hlo_118 : (0 : ℝ) ≤ (((g * k) ^ r : ℕ) : ℝ) := Nat.cast_nonneg _
    have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast matrix_comparison_of_local_data
    have exh_100 : Real.log ((k ^ (r + 1) : ℕ) : ℝ) ≤ (g + 1) * k := by
      rw [Nat.cast_pow, Real.log_pow]
      have h1 : Real.log k ≤ k := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h2 : ((r + 1 : ℕ) : ℝ) ≤ g + 1 := by exact_mod_cast Nat.succ_le_succ h_loc_21209
      have h3 : 0 ≤ Real.log k := Real.log_nonneg val_151
      have h4 : (0 : ℝ) ≤ k := by positivity
      nlinarith [mul_le_mul h2 h1 h3 (by positivity)]
    have h_loc_19817 : (g : ℝ) + 1 + minpoly_estimate ≤ J := by
      have : ((g + 1 + minpoly_estimate : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hbG
      push_cast at this
      linarith
    have h_loc_12468 : 0 ≤ (k : ℝ) * J := by positivity
    have h_le_1257 : (0 : ℝ) ≤ minpoly_estimate := Nat.cast_nonneg _
    have h_loc_15793 : ((g : ℝ) + 1) * k + minpoly_estimate ≤ k * J := by
      nlinarith [mul_le_mul_of_nonneg_left h_loc_19817 (by positivity : (0 : ℝ) ≤ k),
        mul_le_mul_of_nonneg_right val_151 h_le_1257]
    have hL' : Real.log ((k ^ (r + 1) : ℕ) : ℝ) + B ≤ ((entrywise_intertwining_condition : ℝ) + 1) * (k * J) := by
      rw [hB]; nlinarith
    calc (((g * k) ^ r : ℕ) : ℝ) * (Real.log ((k ^ (r + 1) : ℕ) : ℝ) + B)
        ≤ (((g * k) ^ r : ℕ) : ℝ) * (((entrywise_intertwining_condition : ℝ) + 1) * (k * J)) := mul_le_mul_of_nonneg_left hL' hlo_118
      _ = ((entrywise_intertwining_condition : ℝ) + 1) * (((g * k) ^ r : ℕ) : ℝ) * (k * J) := by ring_nf
      _ ≤ (((k ^ (r + 1) : ℕ) : ℝ) - ((g * k) ^ r : ℕ)) * (k * J) :=
          mul_le_mul_of_nonneg_right (by linarith) h_loc_12468
  obtain ⟨t, exc_101, h_loc_6215, denominator_mul_height_le_prod⟩ := exists_small_kernel_vector_2 M B (k * J) hB0 hMb
    (by rw [h_loc_4179, h_le_910]; exact hlt) (by rw [h_loc_4179, h_le_910]; exact hsize)
  refine ⟨fun b => (t b : ℚ), fun h => exc_101 (funext fun b => by have := congrFun h b; simpa using this), ?_, ?_⟩
  · intro w b
    cases w with
    | none => simpa [rational_place_norm, bound] using denominator_mul_height_le_prod b
    | some q =>
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      have := padicNorm.of_int (p := q) (t b)
      simp only [rational_place_norm, bound, Option.elim]
      exact_mod_cast this
  · intro m hm a
    obtain ⟨e, he⟩ := hx m hm a
    have h := congrFun h_loc_6215 e
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
    have h' : Δ * ∑ b, (t b : ℚ) * X.z.val (x e b) = 0 := by
      rw [Finset.mul_sum]
      have h0 : ∑ b, ((M e b * t b : ℤ) : ℚ) = 0 := by exact_mod_cast h
      rw [← h0]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast
      rw [h_loc_19620]
      ring_nf
    rw [show (∑ b, (t b : ℚ) * X.z.val (exists_eventual_affine_exponent (v ∘ a) (exists_joint_modular_model (X.T ∘ i) b))) =
        ∑ b, (t b : ℚ) * X.z.val (x e b) from Finset.sum_congr rfl fun b _ => by rw [he b]]
    exact (mul_eq_zero.1 h').resolve_left h_ne_zero_829

end w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
