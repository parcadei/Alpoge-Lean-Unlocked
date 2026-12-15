import P.MatrixBoundsOfEntrywiseApprox_M87772
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)
variable {g : ℕ}

theorem exists_common_power_bound_of_two_le (c₁ C c₀ : ℕ) : ∃ c : ℕ, ∀ X : ℝ, 2 ≤ X →
    3 * ((C + 3) * (X ^ (c₁ + 1)) ^ 3) ≤ X ^ c ∧ (X + X ^ c₁) ^ c₀ ≤ X ^ c := by
  refine ⟨3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀, fun X hX => ⟨?_, ?_⟩⟩
  · have h1 : ((3 * (C + 3) : ℕ) : ℝ) ≤ X ^ (3 * (C + 3)) :=
      le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := 3 * (C + 3))).le) (pow_le_pow_left₀ zero_le_two hX _)
    push_cast at h1
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
    rw [← mul_assoc, pow_add X (3 * (C + 3)), pow_mul X (c₁ + 1)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 : 1 ≤ X ^ c₁ := one_le_pow₀ (by linarith)
    have h2 : X + 1 ≤ X ^ 2 := by nlinarith
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1)]

theorem pow_and_sq_le_exp (k m : ℕ) (V : ℝ) (hk : (k : ℝ) + 2 ≤ V) (hm : 2 * (m : ℝ) + 2 ≤ V) :
    (2 : ℝ) ^ k * 3 ≤ Real.exp V ∧ (m : ℝ) ^ 2 + 4 ≤ Real.exp V := by
  constructor
  · refine le_trans ?_ (Real.exp_le_exp.2 hk)
    rw [Real.exp_add, ← Real.exp_one_pow]
    exact mul_le_mul (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) k)
      (by linarith [Real.add_one_le_exp 2]) zero_le_three (by positivity)
  · refine le_trans ?_ (Real.exp_le_exp.2 hm)
    have h1 := Real.add_one_le_exp ((m : ℝ) + 1)
    have h2 : (0 : ℝ) ≤ m := by positivity
    rw [show 2 * (m : ℝ) + 2 = (m + 1) + (m + 1) by ring, Real.exp_add]
    nlinarith

theorem polynomial_relation_of_analytic_bounds : analytic_differentiability_condition_1 := by
  classical
  intro deriv_eq_sub_base_value _ differential_extension_condition_holds specializes_of_normalized_monomials homogeneous_frobenius_lift short valuation_aeval_eq_one_map ch constant_prod_pow_pred_eq_one exists_integral_commutator_expansion mab_100 ind bp h_arg_10584 pro_100 g c₀
  obtain ⟨c₁, bp⟩ := bp
  obtain ⟨C, short⟩ := short
  obtain ⟨c, hc⟩ := exists_common_power_bound_of_two_le c₁ C c₀
  obtain ⟨_, -, decode_assignment⟩ := valuation_aeval_eq_one_map g
  obtain ⟨_, -, E2⟩ := valuation_aeval_eq_one_map (g + g)
  refine ⟨c, fun d e _ _ X h S Γ ρ hX log_height_le_of_size_bound hz hS hH hcon hB h4 hO hA => ?_⟩
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := hc X hX
  have hF := pro_100 g _ e _ S Γ ρ hS hH hcon hB h4
  obtain ⟨r, ε, a, o, D, hr, hε, eva_108, hD, ho, hfin, hnon, hcard, hsep, log_height_rat_cast_le_1⟩ :=
    bp d h X hX log_height_le_of_size_bound (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := eva_108 a (mem_ball_self hε) I identity_mem_compatible
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have h_le_6454 : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, h_loc_2816, hc0, hR, hk, h_loc_17868, hgen, hrep⟩ := short _ _ e _ S Γ _ o _ (X ^ (c₁ + 1)) hS hH hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg h_le_6454))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (differential_extension_condition_holds _ _ e _ S Γ hS hcon.nonempty _ hb)
    (homogeneous_frobenius_lift _ _ e _ D S Γ _ o hS hH hcon.isPreconnected hD ho)
  have h_le_5584 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have matrix_geometry_identity : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  have h_loc_19596 : (k : ℝ) + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have h_le_6203 : 2 * X + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have h_le_924 : X + X ^ c₁ ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  generalize (C + 3) * (X ^ (c₁ + 1)) ^ 3 = V at h_loc_19596 h_le_6203 h_le_924 n1
  generalize X ^ c = W at n1 power_growth_estimate_of_le_pow ⊢
  have hV1 : 1 ≤ Real.exp V := Real.one_le_exp (by linarith)
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h_le_5871 : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h_loc_4741 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have prime_measure_eq_4 := (pow_and_sq_le_exp k 0 V h_loc_19596 (by simp; linarith)).1
  obtain ⟨hπ, -, hpr, wed_100⟩ := h_arg_10584 g
  have han : ∀ j (D : Set (invariant_forms_submodule (g + g))), AnalyticOnNhd ℂ (invariant_form_block j) D := fun j D => by
    obtain ⟨π, hπ⟩ := hπ j
    rw [← funext hπ]
    exact π.analyticOnNhd D
  have hd : ∀ p ∈ S, p.2.1 = pair_invariant_forms fun j => invariant_form_block j p.2.1 := fun p hp => by
    obtain ⟨v, e0⟩ := hB.1 p hp
    rw [e0, funext (wed_100 v).1]
  have hm : ∀ p ∈ S, ∀ j, invariant_form_block j p.2.1 ∈ weight_submonoid g := fun p hp j => hpr j (hH p hp)
  have hact : ∀ p ∈ S, ∀ (γ : Γ) j, invariant_form_block j (act_on_analytic_coordinates γ.1 p.2.1) = act_on_analytic_coordinates (ρ j γ) (invariant_form_block j p.2.1) := fun p hp γ j => by
    have := ((wed_100 _).2 (hm p hp)).2.2.1 γ.1 _ (hB.2 γ)
    rw [← hd p hp] at this
    rw [this, (wed_100 _).1]
  have hE : ∀ p ∈ S, ∀ q ∈ S, ∀ κ, Eqv κ (sym p.2.1) (sym q.2.1) →
      ∀ j, Eqv κ (sym (invariant_form_block j p.2.1)) (sym (invariant_form_block j q.2.1)) := fun p hp q hq κ hκ =>
    ((wed_100 _).2 (hm p hp)).2.2.2 κ _ (hm q hq) (by rwa [← hd p hp, ← hd q hq])
  obtain ⟨h_loc_13854, h₀⟩ := h_loc_17868 0 (mem_ball_self h_loc_2816.1)
  obtain ⟨ε', hε', h_loc_19040⟩ := mab_100 _ _ e _ S Γ _ hS hH hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have h_loc_11986 := eva_108 y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : difference_eq_sum_self_pairings r y I ∈ ball (difference_eq_sum_self_pairings r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨h_le_2507, h_loc_19016⟩ := exists_integral_commutator_expansion _ d e _ S Γ X r y hS hH hO h_loc_11986
  obtain ⟨T₀, hT₀, hTS, h_loc_20086⟩ := hO (difference_eq_sum_self_pairings r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, PolynomialIdentityWitness S r y β ∧ β I = exists_rational_matrix_polynomials γ (T₀.equivFin.symm i).1 ∧
      Eqv (Real.exp V) (sym (a₀.β 0)) (sym (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', spe_100⟩ := h_loc_19040 _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := h_le_2507 I identity_mem_compatible _ (hS.der_100 γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, ?_⟩
    have e2 := ((ch _ k a₀ h_loc_2816).1 a' hst).2.1
    rw [hc0, e0] at e2
    have finite_prime_condition_of_max_valuation_diff := (((E2 _ (hH _ hq')).2.2.2 _ (hH _ hq)).2 3 (by norm_num) spe_100).2.2.2.1 γ
    rw [← sym_action_eq deriv_eq_sub_base_value γ _ (hH _ hq'), ← sym_action_eq deriv_eq_sub_base_value γ _ (hH _ hq)] at finite_prime_condition_of_max_valuation_diff
    have integral_polynomial_hypothesis_of_aux_conditions := (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.der_100 γ hγ _ hq'))).2 _ h_loc_4741 e2).2.2.1 3 _ zero_le_three finite_prime_condition_of_max_valuation_diff
    rw [e1]
    exact (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.der_100 γ hγ _ hq))).2 _ (by linarith) integral_polynomial_hypothesis_of_aux_conditions).2.1 _ prime_measure_eq_4
  choose β γ hγ hβ h_mem_2042 h_loc_3863 using h1
  have h2 := fun i => (h_loc_19016 _ (hβ i)).2
  choose eve_101 T hT hp0 hpX hper using h2
  have hM := fun i j => constant_prod_pow_pred_eq_one g (eve_101 i) (fun u => invariant_form_block j (β i u).1) (ρ j ⟨T i, hT i⟩)
    ((han j Set.univ).comp (analytic_on_nhd_fst (hβ i).1) (Set.mapsTo_univ _ _)) (fun u hu => hm _ ((hβ i).2 u hu) j) (hp0 i)
    (hF.four j _) fun u hu => by
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) ⟨T i, hT i⟩ j
  have hs₀ : ∀ j, sym (invariant_form_block j (a₀.β 0)) ∈ exi_130 g := hm _ h₀
  have hsa : ∀ v ∈ weight_submonoid g, ∀ δ : GermExpressionBound g, arithmeticAction_1 δ.1 (sym v) ∈ exi_130 g := fun v wed_100 δ => by
    rw [← sym_action_eq deriv_eq_sub_base_value δ v wed_100]
    exact ((deriv_eq_sub_base_value g).2.2.2 δ v wed_100).2.1
  have h_loc_12685 : (a₀.map (invariant_form_block false)).projective_chart_valuation_estimate :=
    (((ch _ 0 a₀ h_loc_2816).1 a₀ ⟨fun _ => a₀, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩).2.2 g _ (han false _)
      (hpr false)).1
  refine ⟨r, y, T₀.card, β, eve_101, fun i => ⟨T i, hT i⟩, _, a₀.map (invariant_form_block false), fun j => sym (invariant_form_block j (a₀.β 0)),
    ⟨hind, hr, h_loc_11986, hT₀, hβ, fun β' hβ' => ?_, h_le_2507, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => (hM i j).2.2.1, fun i j => (hM i j).2.2.2.1⟩,
    ⟨by linarith, hF, hgen, ⟨h_loc_12685, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, ⟨_, h₀, rfl⟩, rfl⟩,
      ⟨k + 1, by push_cast; linarith, fun δ hδ => ?_⟩, fun δ hδ j => ?_, fun m Q hQ h_loc_17958 hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I identity_mem_compatible
    obtain ⟨δ, hδ, hmem⟩ := h_loc_20086 _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (h_loc_19016 _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [h_mem_2042, Equiv.symm_apply_apply, ← action_mul_apply_of_mem_weight_submonoid deriv_eq_sub_base_value _ _ _ (hH _ hq), inverse_matrix_transform_cancel deriv_eq_sub_base_value _ _ (hH _ hq)]
  · have s1 := (((ch _ k a₀ h_loc_2816).1 _ hδ).2.2 g _ (han false _) (hpr false)).2
    have s2 := (ch g k _ ((ch g k _ h_loc_12685).1 _ s1).1).2.1 ((a₀.map (invariant_form_block false)).map (act_on_analytic_coordinates (ρ false δ))) rfl rfl
      fun t ht => by
        obtain ⟨ξ, hξ⟩ := h_loc_17868 t (hc0 ▸ ht)
        exact hact _ hξ δ false
    exact (specializes_of_normalized_monomials _ Unit SplitLieQuotient (fun _ _ => True) k 1 _ _ _).2.1 s1
      ((specializes_of_normalized_monomials _ Unit SplitLieQuotient (fun _ _ => True) k 1 _ _ (a₀.map (invariant_form_block false))).2.2.2.1.1 s2)
  · have e2 : Eqv (2 ^ k) (sym (a₀.β a₀.c)) (sym (act_on_analytic_coordinates δ.1 (a₀.β a₀.c))) := ((ch _ k a₀ h_loc_2816).1 _ hδ).2.1
    rw [hc0] at e2
    have spe_100 : Eqv (2 ^ k) (sym (invariant_form_block j (a₀.β 0))) (sym (invariant_form_block j (act_on_analytic_coordinates δ.1 (a₀.β 0)))) :=
      hE _ h₀ _ (hS.der_100 δ.1 δ.2 _ h₀) _ e2 j
    rw [hact _ h₀ δ j, sym_action_eq deriv_eq_sub_base_value _ _ (hm _ h₀ j)] at spe_100
    exact (((decode_assignment _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ h_loc_4741 spe_100).2.1 _
      (le_trans (by linarith) (prime_measure_eq_4.trans (Real.exp_le_exp.2 (by linarith))))
  · obtain ⟨ξ, hξ⟩ := h_loc_17868 ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨𝔥, N, a1, a2, a3⟩ := (hA _ (by linarith) _ hξ (log_height_rat_cast_le_1 m Q hQ h_loc_17958)).1
    exact ⟨_, ⟨_, hξ, rfl⟩, rfl, 𝔥, N, a1, a2, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := log_height_rat_cast_le_1 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, hα⟩ := (hA _ hx0 _ h₀ this).2
    refine ⟨α, fun i j => ?_⟩
    rw [← sym_action_eq deriv_eq_sub_base_value α _ (hm _ h₀ false)]
    exact (hα i j).trans (Real.exp_le_exp.2 power_growth_estimate_of_le_pow)
  · have hI := (hβ i).2 I identity_mem_compatible
    have e1 : Eqv (Real.exp V) (sym (invariant_form_block j (a₀.β 0))) (sym (invariant_form_block j (β i I).1)) := hE _ h₀ _ hI _ (h_loc_3863 i) j
    have h_mem_2399 : sym (invariant_form_block j (β i I).1) ∈ exi_130 g := hm _ hI j
    have hp := (pow_and_sq_le_exp k (eve_101 i) V h_loc_19596 (by linarith [hpX i])).2
    have hp1 : (1 : ℝ) ≤ eve_101 i := by exact_mod_cast hp0 i
    obtain ⟨f1, -, f2, -⟩ := ((decode_assignment _ (hs₀ j)).2.2.2 _ h_mem_2399).2 _ hV1 e1
    have h_le_4700 : 1 ≤ Real.exp V * Real.exp V := one_le_mul_of_one_le_of_one_le hV1 hV1
    refine ⟨?_, fun b hb => ?_⟩
    · have e2 := (((decode_assignment _ h_mem_2399).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ (by nlinarith) (hM i j).2.2.2.2.1).2.1 _ hp
      have spe_100 := (((decode_assignment _ h_mem_2399).2.2.2 _ (hs₀ j)).2 _ hV1 f1).2.2.2.1 (ρ j ⟨T i, hT i⟩)
      have finite_prime_condition_of_max_valuation_diff := (((decode_assignment _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ h_le_4700 (f2 _ _ (Real.exp_pos V).le e2)).2.2.1 _ _
        (Real.exp_pos V).le spe_100
      exact (((decode_assignment _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ (one_le_mul_of_one_le_of_one_le h_le_4700 hV1) finite_prime_condition_of_max_valuation_diff).2.1 _ hVW
    · have e2 := (((decode_assignment _ h_mem_2399).2.2.2 _ hb.1).2 _ (by linarith) ((hM i j).2.2.2.2.2 b hb)).2.1 _
        (le_trans (by nlinarith [sq_nonneg ((eve_101 i : ℝ) - 2)]) hp)
      exact (((decode_assignment _ (hs₀ j)).2.2.2 _ hb.1).2 _ h_le_4700 (f2 _ _ (Real.exp_pos V).le e2)).2.1 _ h_le_5871

end SiegelGeometry.weighted_degree_sequence_condition
