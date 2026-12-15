module
public import P.ExistsBoundedHomogeneousReduction_M15149

@[expose] public section

noncomputable section
namespace Corollaries_1.PolynomialAdjoin
open Polynomial Real Height w_arith.V.EffectiveForm_1 NumberFieldIntegralElement

namespace integer_family_bound_of_monic_polynomial

theorem integer_matrix_height_bound {G : ℕ → ℕ} (zero : bombieri_lang_growth_condition G) {n d d' N : ℕ} {J : ℝ} (blo_104 : 1 ≤ J)
    (hd : d ≤ n) (hd' : d' ≤ n) (hN : N = 2 * n ^ 2 + 1) (w : Fin N → Fin 2 → ℤ)
    (h_le_8654 : ∀ i k, |(w i k : ℝ)| ≤ exp J) {i₀ i₁ : Fin N} {pr exists_positive_trace_ratio : ℚ[X]} (hpr : pr.natDegree ≤ d)
    (hqr : exists_positive_trace_ratio.natDegree ≤ d') (τ : Fin N → ℚ) (hp : ∀ i, pr.eval (τ i) = w i 0)
    (hq : ∀ i, exists_positive_trace_ratio.eval (τ i) = w i 1) (h0 : τ i₀ = 0) (h1 : τ i₁ = 1) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : bid_100 d d' N → F), polynomial_system_at_point (presentation_relation d d' N w i₀ i₁) u ∧
      ∀ v, logHeight₁ (u v) ≤ G (2 * n ^ 2 + 2 * n + 3) * (1 + (J + log (n + 2))) := by
  have log_height_linear_family : 0 ≤ J + log (n + 2) := by
    have : 0 ≤ log ((n : ℝ) + 2) := log_nonneg (by linarith)
    linarith
  have h_loc_15745 : exp (J + log (n + 2)) = exp J * (n + 2) := by rw [exp_add, exp_log (by positivity)]
  set u₀ : bid_100 d d' N → ℚ := Sum.elim (fun j => pr.coeff j) (Sum.elim (fun j => exists_positive_trace_ratio.coeff j) τ) with h_mem_1062
  have hme_100 : polynomial_system_at_point (presentation_relation d d' N w i₀ i₁) (fun v => algebraMap ℚ (AlgebraicClosure ℚ) (u₀ v)) := by
    rw [int_111]
    refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
    · have h2 := hp i
      rw [eval_eq_sum_range' (n := d + 1) (by omega)] at h2
      simp only [h_mem_1062, Sum.elim_inl, Sum.elim_inr, ← map_pow, ← map_mul, ← map_sum]
      rw [Fin.sum_univ_eq_sum_range (fun j => pr.coeff j * τ i ^ j), h2]
      simp
    · have h2 := hq i
      rw [eval_eq_sum_range' (n := d' + 1) (by omega)] at h2
      simp only [h_mem_1062, Sum.elim_inl, Sum.elim_inr, ← map_pow, ← map_mul, ← map_sum]
      rw [Fin.sum_univ_eq_sum_range (fun j => exists_positive_trace_ratio.coeff j * τ i ^ j), h2]
      simp
    · simp [h_mem_1062, h0]
    · simp [h_mem_1062, h1]
  have h_loc_20395 : Fintype.card (bid_100 d d' N) ≤ 2 * n ^ 2 + 2 * n + 3 := by
    simp only [bid_100, Fintype.card_sum, Fintype.card_fin]
    omega
  have h_loc_17504 : ∀ f ∈ presentation_relation d d' N w i₀ i₁, Sized_1 (2 * n ^ 2 + 2 * n + 3) (J + log (n + 2)) f := by
    refine pre_102 (by omega) (fun i k => ?_) ?_
    · have hmax : ((max d d' + 1 : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : max d d' + 1 ≤ n + 1)
      have h_loc_23716 : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
      rw [h_loc_15745]
      push_cast at hmax ⊢
      nlinarith [h_le_8654 i k]
    · have h_loc_23716 : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
      rw [h_loc_15745]
      nlinarith
  obtain ⟨F, h_loc_19442, h_arg_2873, u, -, h_loc_4881, h_loc_19600⟩ := zero _ _ _ _ h_loc_20395 log_height_linear_family h_loc_17504 ⟨_, hme_100⟩
  exact ⟨F, h_loc_19442, h_arg_2873, u, h_loc_4881, h_loc_19600⟩

theorem polynomial_relation_specialization {F : Type} [Field F] [CharZero F] {n N : ℕ} {P A : ℚ[X][X]} {B p q : ℚ[X]}
    (hPdeg : Corollaries_1.Curves_1.DegreeLe_1 P n)
    (hlo_122 : ∀ (Ω : Type) [Field Ω] [CharZero Ω] (x y : Ω), aevalAeval x y P = 0 → aeval x B ≠ 0 →
      aeval (aevalAeval x y A / aeval x B) p = x ∧ aeval (aevalAeval x y A / aeval x B) q = y)
    (hp0 : 0 < p.natDegree) (hpn : p.natDegree ≤ n) (module_condition_of_extension : q.natDegree ≤ n) (hN : 2 * n ^ 2 < N)
    (w : Fin N → Fin 2 → ℤ) (h_inj_130 : Function.Injective w) (hw0 : ∀ i, P.evalEval (w i 0 : ℚ) (w i 1 : ℚ) = 0)
    (hwB : ∀ i, B.eval (w i 0 : ℚ) ≠ 0) (i₀ i₁ : Fin N) (u : bid_100 p.natDegree q.natDegree N → F)
    (hz : polynomial_system_at_point (presentation_relation p.natDegree q.natDegree N w i₀ i₁) u) (j : Fin (p.natDegree + 1)) :
    u (Sum.inl j) = algebraMap ℚ F ((p.comp (C (exists_bounded_homogeneous_reduction A B (w i₁) - exists_bounded_homogeneous_reduction A B (w i₀)) * X +
      C (exists_bounded_homogeneous_reduction A B (w i₀)))).coeff j) := by
  rw [int_111] at hz
  obtain ⟨hxF, definable_irreducible_chart_criterion, h_loc_906, h_loc_18094⟩ := hz
  set s : Fin N → ℚ := fun i => exists_bounded_homogeneous_reduction A B (w i) with hs
  set σ : Fin N → F := fun i => u (Sum.inr (Sum.inr i)) with hσ
  set pt : F[X] := ∑ j : Fin (p.natDegree + 1), C (u (Sum.inl j)) * X ^ (j : ℕ) with exists_ad_nilpotent_eigenvector_of_row_pairings
  set definable_chart_fiber_condition : F[X] := ∑ j : Fin (q.natDegree + 1), C (u (Sum.inr (Sum.inl j))) * X ^ (j : ℕ) with hqt
  have h_loc_17357 : ∀ m : ℤ, (m : F) = algebraMap ℚ F (m : ℚ) := fun m => by simp
  have h_loc_12733 : ∀ i, pt.eval (σ i) = algebraMap ℚ F (w i 0 : ℚ) := fun i => by
    rw [← h_loc_17357, ← hxF i]; simp [exists_ad_nilpotent_eigenvector_of_row_pairings, eval_finsetSum, hσ]
  have h_loc_21270 : ∀ i, definable_chart_fiber_condition.eval (σ i) = algebraMap ℚ F (w i 1 : ℚ) := fun i => by
    rw [← h_loc_17357, ← definable_irreducible_chart_criterion i]; simp [hqt, eval_finsetSum, hσ]
  have h_inj_80 : Function.Injective σ := by
    intro i j hij
    apply h_inj_130
    funext k
    fin_cases k
    · have h1 := (h_loc_12733 i).symm.trans ((congrArg pt.eval hij).trans (h_loc_12733 j))
      exact_mod_cast (algebraMap ℚ F).injective h1
    · have h1 := (h_loc_21270 i).symm.trans ((congrArg definable_chart_fiber_condition.eval hij).trans (h_loc_21270 j))
      exact_mod_cast (algebraMap ℚ F).injective h1
  have h_le_6148 : pt.natDegree ≤ p.natDegree :=
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have h_le_7336 : definable_chart_fiber_condition.natDegree ≤ q.natDegree :=
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have exi_115 : ∀ (r : F) (R : ℚ[X][X]), (aevalAeval pt definable_chart_fiber_condition R).eval r = aevalAeval (pt.eval r) (definable_chart_fiber_condition.eval r) R :=
    fun r R => by simpa [coe_aeval_eq_eval] using map_103 ((Polynomial.aeval r).restrictScalars ℚ) pt definable_chart_fiber_condition R
  have h_loc_4025 : ∀ (r : F) (R : ℚ[X]), (aeval pt R).eval r = aeval (pt.eval r) R := fun r R => by
    simpa [coe_aeval_eq_eval] using (aeval_algHom_apply ((Polynomial.aeval r).restrictScalars ℚ) pt R).symm
  have hcast : ∀ (x y : ℚ) (R : ℚ[X][X]),
      aevalAeval (algebraMap ℚ F x) (algebraMap ℚ F y) R = algebraMap ℚ F (R.evalEval x y) := fun x y R => by
    rw [← coe_aevalAeval_eq_evalEval]
    exact (map_103 (Algebra.ofId ℚ F) x y R).symm
  have h_loc_11745 : aevalAeval pt definable_chart_fiber_condition P = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ h_inj_80 (fun i => ?_) ?_
    · rw [exi_115, h_loc_12733, h_loc_21270, hcast, hw0 i, map_zero]
    · refine (nat_100 pt definable_chart_fiber_condition hPdeg).trans_lt ?_
      have h1 := Nat.mul_le_mul_left n (h_le_6148.trans hpn)
      have h2 := Nat.mul_le_mul_left n (h_le_7336.trans module_condition_of_extension)
      simp only [Fintype.card_fin]
      nlinarith
  have h_exists_12 : aeval pt B ≠ 0 := by
    intro h0
    have h1 := congrArg (eval (σ i₀)) h0
    rw [h_loc_4025, h_loc_12733, aeval_algebraMap_apply, eval_zero, coe_aeval_eq_eval] at h1
    exact hwB i₀ ((algebraMap ℚ F).injective (h1.trans (map_zero _).symm))
  obtain ⟨t, mem_base_of_mem_dvr_localizations, htp, -, htA⟩ := lin_103 hlo_122 hp0 h_le_6148 h_loc_11745 h_exists_12
  have h_loc_7398 : ∀ i, t.eval (σ i) = algebraMap ℚ F (s i) := by
    intro i
    have h1 := congrArg (eval (σ i)) htA
    rw [eval_mul, h_loc_4025, exi_115, h_loc_12733, h_loc_21270, hcast, aeval_algebraMap_apply, coe_aeval_eq_eval] at h1
    rw [hs]
    simp only [exists_bounded_homogeneous_reduction, map_div₀]
    exact eq_div_of_mul_eq (by simpa using hwB i) h1
  have exc_101 : t.coeff 0 = algebraMap ℚ F (s i₀) := by
    have h1 := h_loc_7398 i₀
    rw [eq_X_add_C_of_natDegree_le_one mem_base_of_mem_dvr_localizations] at h1
    simpa [hσ, h_loc_906] using h1
  have h_loc_21032 : t.coeff 1 = algebraMap ℚ F (s i₁ - s i₀) := by
    have h1 := h_loc_7398 i₁
    rw [eq_X_add_C_of_natDegree_le_one mem_base_of_mem_dvr_localizations] at h1
    simp only [hσ, h_loc_18094, eval_add, eval_mul, eval_C, eval_X, mul_one] at h1
    rw [map_sub, ← h1, exc_101]
    ring
  have h_loc_3701 : t = (C (s i₁ - s i₀) * X + C (s i₀)).map (algebraMap ℚ F) := by
    rw [eq_X_add_C_of_natDegree_le_one mem_base_of_mem_dvr_localizations, exc_101, h_loc_21032]
    simp [Polynomial.map_add, Polynomial.map_mul]
  have h_loc_16335 : pt = (p.comp (C (s i₁ - s i₀) * X + C (s i₀))).map (algebraMap ℚ F) := by
    rw [← htp, h_loc_3701, Polynomial.map_comp, ← aev_101]
  have hc : pt.coeff j = u (Sum.inl j) := by
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings, finsetSum_coeff, Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      rw [coeff_C_mul_X_pow]
      split_ifs with h'
      · exact absurd (Fin.ext h'.symm) hb
      · rfl
    · simp
  rw [← hc, h_loc_16335, coeff_map]

theorem exponent_growth_estimate {n : ℕ} {d J Γ G' H x : ℝ} {k : ℤ} (hH : H = Γ * (1 + (J + log (n + 2)))) (blo_104 : 1 ≤ J)
    (hd : d ≤ n) (hΓ : 1 ≤ Γ) (hG : (n + 5) ^ 2 * Γ ≤ G') (hx : |x| ≤ exp J)
    (hk : |(k : ℝ)| ≤ exp ((d + 4) * H) * (d + 1 + |x|)) : |(k : ℝ)| ≤ exp (G' * J) := by
  have h_loc_23716 : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
  have hsum : d + 1 + |x| ≤ exp (J + log (n + 2)) := by
    rw [exp_add, exp_log (by positivity)]
    have hnz : (0 : ℝ) ≤ n := by positivity
    nlinarith
  calc |(k : ℝ)| ≤ exp ((d + 4) * H) * (d + 1 + |x|) := hk
    _ ≤ exp ((d + 4) * H) * exp (J + log (n + 2)) := mul_le_mul_of_nonneg_left hsum (exp_pos _).le
    _ = exp ((d + 4) * H + (J + log (n + 2))) := (exp_add _ _).symm
    _ ≤ exp (G' * J) := exp_le_exp.2 (by rw [hH]; exact uni_113 blo_104 hd hΓ hG)

theorem finite_parametrization_bound {G' : ℕ → ℕ} {n : ℕ} {J : ℝ} {T T₀ : Finset (Fin 2 → ℤ)} (hT₀ : T₀ ⊆ T)
    (hcard : T.card ≤ G' n * T₀.card) {pr exists_positive_trace_ratio : ℚ[X]} (hpr : pr.natDegree ≤ G' n) (hqr : exists_positive_trace_ratio.natDegree ≤ G' n)
    (τ : (Fin 2 → ℤ) → ℚ) (hτ : ∀ z ∈ T₀, pr.eval (τ z) = z 0 ∧ exists_positive_trace_ratio.eval (τ z) = z 1) {a : ℤ} (ha : a ≠ 0)
    (hk : ∀ z ∈ T₀, ∃ k : ℤ, (k : ℚ) = a * τ z ∧ |(k : ℝ)| ≤ exp (G' n * J)) :
    ∃ (p : Fin 2 → ℚ[X]) (T' : Finset (Fin 2 → ℤ)), T' ⊆ T ∧ T.card ≤ G' n * T'.card ∧
      (∀ i, (p i).natDegree ≤ G' n) ∧ ∀ x ∈ T', ∃ s : ℤ, |(s : ℝ)| ≤ exp (G' n * J) ∧ ∀ i, (p i).eval (s : ℚ) = x i := by
  have coefficient_linear_map_3 : (C ((a : ℚ)⁻¹) * X).natDegree ≤ 1 := by simpa using natDegree_C_mul_X_pow_le ((a : ℚ)⁻¹) 1
  refine ⟨![pr.comp (C ((a : ℚ)⁻¹) * X), exists_positive_trace_ratio.comp (C ((a : ℚ)⁻¹) * X)], T₀, hT₀, hcard, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact natDegree_comp_le.trans ((Nat.mul_le_mul hpr coefficient_linear_map_3).trans (by simp))
    · exact natDegree_comp_le.trans ((Nat.mul_le_mul hqr coefficient_linear_map_3).trans (by simp))
  · intro z hz
    obtain ⟨k, h_le_5788, residue_matrix_finset_property⟩ := hk z hz
    refine ⟨k, residue_matrix_finset_property, ?_⟩
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    have hka : (a : ℚ)⁻¹ * k = τ z := by rw [h_le_5788, ← mul_assoc, inv_mul_cancel₀ ha', one_mul]
    intro i
    fin_cases i
    · simp [eval_comp, hka, (hτ z hz).1]
    · simp [eval_comp, hka, (hτ z hz).2]

end integer_family_bound_of_monic_polynomial

open integer_family_bound_of_monic_polynomial in
theorem ideal_bound_of_bombieri_lang (G G' : ℕ → ℕ) (hG : w_arith.V.EffectiveForm_1.Lift G G') (zero : bombieri_lang_growth_condition G) : integer_family_bound_of_monic_polynomial G' := by
  intro n J P T blo_104 h_loc_542 hPdeg int_109 h_arg_12482
  obtain ⟨A, B, p, q, hB0, h_le_952, hp0, hpn, module_condition_of_extension, hlo_122⟩ := h_arg_12482
  classical
  obtain ⟨continuous_matrix_eq, hco_100⟩ := pol_103 hG n
  have h_loc_10474 : ((n + 5) ^ 2 * G (2 * n ^ 2 + 2 * n + 3) : ℝ) ≤ G' n := by exact_mod_cast hco_100
  have h_loc_6209 : (1 : ℝ) ≤ G (2 * n ^ 2 + 2 * n + 3) := by exact_mod_cast continuous_matrix_eq
  have hn : 1 ≤ n := hp0.trans_le hpn
  have h_le_422 : 2 * n ^ 2 + 2 * n + 3 ≤ G (2 * n ^ 2 + 2 * n + 3) :=
    le_trans ((Nat.lt_pow_self (by omega : 1 < 2 * n ^ 2 + 2 * n + 3 + 2)).le.trans' (by omega)) (hG.1.2 _)
  have h_le_7775 : (n + 5) ^ 2 * (2 * n ^ 2 + 2 * n + 3) ≤ G' n := le_trans (Nat.mul_le_mul_left _ h_le_422) hco_100
  have h_ne_zero_496 : n * n + 1 ≤ G' n := by nlinarith
  have house_zero_2 : ∀ z ∈ T, P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 := fun z hz => (int_109 z hz).2
  set T₀ := T.filter (fun z => B.eval (z 0 : ℚ) ≠ 0) with hT₀
  have hcard : T.card ≤ T₀.card + n * n := by
    have h2 := car_100 h_loc_542 hPdeg.1 hB0 h_le_952 T house_zero_2
    have h1 : T ⊆ T₀ ∪ T.filter (fun z => B.eval (z 0 : ℚ) = 0) := by
      intro z hz
      by_cases h : B.eval (z 0 : ℚ) = 0 <;> simp [hT₀, hz, h]
    exact (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (by omega))
  by_cases h_loc_18716 : T₀.card ≤ 2 * n ^ 2
  · left
    have h1 : T.card ≤ G' n := by nlinarith
    have h2 : (1 : ℝ) ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
    have h3 : (T.card : ℝ) ≤ G' n := by exact_mod_cast h1
    have h4 : (0 : ℝ) ≤ G' n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h4]
  right
  set N := 2 * n ^ 2 + 1 with hN
  obtain ⟨S, hST, h_le_2444⟩ := Finset.exists_subset_card_eq (show N ≤ T₀.card by omega)
  let e : S ≃ Fin N := S.equivFin.trans (finCongr h_le_2444)
  set w : Fin N → Fin 2 → ℤ := fun i => (e.symm i : Fin 2 → ℤ) with hw
  have h_mem_1890 : ∀ i, w i ∈ T₀ := fun i => hST (e.symm i).2
  have h_inj_130 : Function.Injective w := fun i j h => e.symm.injective (Subtype.ext h)
  have hw0 : ∀ i, P.evalEval (w i 0 : ℚ) (w i 1 : ℚ) = 0 := fun i => house_zero_2 _ (Finset.mem_filter.1 (h_mem_1890 i)).1
  have hwB : ∀ i, B.eval (w i 0 : ℚ) ≠ 0 := fun i => (Finset.mem_filter.1 (h_mem_1890 i)).2
  have size_le_theta_pow : 3 ≤ N := by nlinarith
  set i₀ : Fin N := ⟨0, by omega⟩
  set i₁ : Fin N := ⟨1, by omega⟩
  set s : Fin N → ℚ := fun i => exists_bounded_homogeneous_reduction A B (w i) with hs
  have hlo_119 : ∀ i, p.eval (s i) = w i 0 ∧ q.eval (s i) = w i 1 := fun i => rec_101 hlo_122 (hw0 i) (hwB i)
  have h_inj_46 : Function.Injective s := by
    intro i j h
    apply h_inj_130
    funext k
    fin_cases k
    · exact_mod_cast (hlo_119 i).1.symm.trans ((congrArg p.eval h).trans (hlo_119 j).1)
    · exact_mod_cast (hlo_119 i).2.symm.trans ((congrArg q.eval h).trans (hlo_119 j).2)
  have h_loc_10447 : s i₁ - s i₀ ≠ 0 := sub_ne_zero.2 (h_inj_46.ne (by simp [i₀, i₁, Fin.ext_iff]))
  set tr : ℚ[X] := C (s i₁ - s i₀) * X + C (s i₀) with trace_bound_of_entry_bounds
  have h_loc_3081 : tr.natDegree = 1 := natDegree_linear h_loc_10447
  set pr := p.comp tr with hpr
  set exists_positive_trace_ratio := q.comp tr with hqr
  have h_loc_3771 : pr.natDegree = p.natDegree := by rw [hpr, natDegree_comp, h_loc_3081, mul_one]
  have h_loc_16902 : exists_positive_trace_ratio.natDegree = q.natDegree := by rw [hqr, natDegree_comp, h_loc_3081, mul_one]
  set τ : (Fin 2 → ℤ) → ℚ := fun z => (exists_bounded_homogeneous_reduction A B z - s i₀) / (s i₁ - s i₀) with hτ
  have h_mem_168 : ∀ z ∈ T₀, pr.eval (τ z) = z 0 ∧ exists_positive_trace_ratio.eval (τ z) = z 1 := by
    intro z hz
    have hz' := Finset.mem_filter.1 hz
    have h := rec_101 hlo_122 (house_zero_2 z hz'.1) hz'.2
    have h_loc_7232 : tr.eval (τ z) = exists_bounded_homogeneous_reduction A B z := by
      simp only [trace_bound_of_entry_bounds, hτ, eval_add, eval_mul, eval_C, eval_X]
      field_simp
      ring
    simp only [hpr, hqr, eval_comp, h_loc_7232]
    exact h
  have h_le_4907 : τ (w i₀) = 0 := by simp [hτ, s]
  have hτ1 : τ (w i₁) = 1 := by simp only [hτ]; exact div_self h_loc_10447
  obtain ⟨F, h_loc_19442, h_arg_2873, u, h_loc_4881, h_loc_19600⟩ := integer_matrix_height_bound zero blo_104 hpn module_condition_of_extension hN w
    (fun i k => (int_109 (w i) (Finset.mem_filter.1 (h_mem_1890 i)).1).1 k) h_loc_3771.le h_loc_16902.le (fun i => τ (w i))
    (fun i => (h_mem_168 _ (h_mem_1890 i)).1) (fun i => (h_mem_168 _ (h_mem_1890 i)).2) h_le_4907 hτ1
  set H : ℝ := G (2 * n ^ 2 + 2 * n + 3) * (1 + (J + log (n + 2))) with hH
  have h_ne_zero_173 : 0 ≤ H := by
    have : 0 ≤ log ((n : ℝ) + 2) := log_nonneg (by linarith)
    positivity
  have h_le_6334 : ∀ j, logHeight₁ (pr.coeff j) ≤ H := by
    intro j
    by_cases hj : j ≤ p.natDegree
    · calc logHeight₁ (pr.coeff j) ≤ logHeight₁ (algebraMap ℚ F (pr.coeff j)) := log_122 _
        _ = logHeight₁ (u (Sum.inl ⟨j, by omega⟩)) := by
          rw [polynomial_relation_specialization hPdeg hlo_122 hp0 hpn module_condition_of_extension (by omega) w h_inj_130 hw0 hwB i₀ i₁ u h_loc_4881]
        _ ≤ H := h_loc_19600 _
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), logHeight₁_zero]
      exact h_ne_zero_173
  obtain ⟨a, ha, hk⟩ := exi_123 pr (by omega) h_ne_zero_173 h_le_6334
  have h1 : 1 ≤ T₀.card := by omega
  refine finite_parametrization_bound (Finset.filter_subset _ _) (by nlinarith) (h_loc_3771.le.trans (by nlinarith))
    (h_loc_16902.le.trans (by nlinarith)) τ h_mem_168 ha (fun z hz => ?_)
  obtain ⟨k, h_le_5788, residue_matrix_finset_property⟩ := hk (τ z) (z 0) (h_mem_168 z hz).1
  rw [h_loc_3771] at residue_matrix_finset_property
  exact ⟨k, h_le_5788, exponent_growth_estimate hH blo_104 (by exact_mod_cast hpn) h_loc_6209 h_loc_10474 ((int_109 z (Finset.mem_filter.1 hz).1).1 0) residue_matrix_finset_property⟩

end Corollaries_1.PolynomialAdjoin
