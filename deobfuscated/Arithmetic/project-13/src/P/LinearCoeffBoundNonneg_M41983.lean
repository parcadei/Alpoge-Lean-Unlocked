import P.LocalComponentLifting_M78262

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open w_arith.Pri_100 (Ari_100 hom_200 weight_pairing_of_twisted_conjugacy eval_append_rename_right finsum_over_fiber_eq_base_add_ite)

private theorem ari_101 [K : Ari_100] {n a : ℕ} {s : Sc} [Pri_100.has_normalized_inverse_data (n : ℝ)] (h : BoundedAdjointLattice n a s)
    (abv_100 : hom_200 s ^ 6 ≤ exi_112 n a s ^ 3 * s.lam) :
    10 ^ 6 * ((n : ℝ) + 1) ≤ hom_200 s ∧ 0 < exi_112 n a s ∧ hom_200 s * exi_112 n a s ≤ 1 ∧ hom_200 s ^ 6 ≤
        exi_112 n a s * s.lam ∧
      local_component_lifting n a s * hom_200 s = exi_112 n a s * s.lam ∧ 1 ≤ s.lam ∧ s.lam ^ 6 ≤ s.J := by
  obtain ⟨hT, dependent_of_height_axioms, hbe, -⟩ := h.ok
  unfold Ari_100.T at hT
  have hm : (n : ℝ) ≤ K.m := Pri_100.has_normalized_inverse_data.le
  have hm0 : (0 : ℝ) ≤ K.m := Nat.cast_nonneg _
  have mem_of_coordinate_extension : ((K.m : ℝ) + 1) ≤ ((K.m : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have ht : 10 ^ 6 * ((n : ℝ) + 1) ≤ hom_200 s := by nlinarith
  have mem_base_of_mem_dvr_localizations : 1 ≤ hom_200 s := by nlinarith
  have exc_101 : 0 < hom_200 s := by linarith
  have hinv : (hom_200 s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ mem_base_of_mem_dvr_localizations
  have he0 : 0 < exi_112 n a s := by unfold exi_112 eval_append_rename_right; positivity
  have he1 : exi_112 n a s ≤ (hom_200 s)⁻¹ := by
    unfold exi_112 eval_append_rename_right
    simpa using pow_le_pow_of_le_one (by positivity) hinv
        (show 1 ≤ (4 * a + 4) * (n + 1) + 1 by omega)
  have hte : hom_200 s * exi_112 n a s ≤ 1 := by
    calc hom_200 s * exi_112 n a s ≤ hom_200 s * (hom_200 s)⁻¹ := mul_le_mul_of_nonneg_left he1 exc_101.le
      _ = 1 := mul_inv_cancel₀ exc_101.ne'
  have h_le_3549 : exi_112 n a s ≤ 1 := he1.trans hinv
  have level_ne_one : 1 ≤ s.lam := (one_le_pow₀ mem_base_of_mem_dvr_localizations).trans dependent_of_height_axioms
  have spe_100 : exi_112 n a s ^ 3 ≤ exi_112 n a s := by
    calc exi_112 n a s ^ 3 = exi_112 n a s * exi_112 n a s ^ 2 := by ring
      _ ≤ exi_112 n a s * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ he0.le h_le_3549) he0.le
      _ = exi_112 n a s := mul_one _
  refine ⟨ht, he0, hte, abv_100.trans (mul_le_mul_of_nonneg_right spe_100 (by linarith)), ?_, level_ne_one, ?_⟩
  · unfold local_component_lifting; field_simp
  · exact (pow_le_pow_right₀ level_ne_one (by have := K.exponent_lower_bound; omega)).trans hbe

private theorem sqr_100 {t ε l τ ρ N : ℝ} (ht : 10 ^ 6 * (N + 1) ≤ t) (hN : 0 ≤ N)
    (he : 0 < ε)
    (hte : t * ε ≤ 1) (abv_100 : t ^ 6 ≤ ε * l) (hτ : τ * t = ε * l) (hρ : ρ ≤ 2) :
    2 * τ + 1 ≤ √(t * ε) * l ∧ 4 * N * (6 * τ) + 1 ≤ √(t * ε) * l ∧
      ρ * τ + 4 * N * (6 * τ) + 5 ≤ 2 * (ε * l) ∧ ρ * τ + 4 * N * (6 * τ) + 4 ≤ ε * l ∧
      ρ * (2 * l * t ^ 2) + l * t ^ 2 + 2 ≤ 6 * l * t ^ 2 ∧ ρ * l ^ 5 + l ^ 138 ≤ 3 * l ^ 255 ∧
      ρ * (2 * l * t ^ 2) ≤ l ^ 2 ∧ ρ * l ^ 5 ≤ l ^ 6 ∧ l⁻¹ ≤ ε ∧ 1 ≤ l := by
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := by nlinarith
  have exc_101 : 0 < t := by linarith
  have hle : ε ≤ 1 := le_trans (le_mul_of_one_le_left he.le mem_base_of_mem_dvr_localizations) hte
  have polynomial_criterion_of_valuation_reduction : t ≤ t ^ 6 := le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)
  have hlo_200 : 0 < l := (mul_pos_iff_of_pos_left he).1 (lt_of_lt_of_le (by positivity) abv_100)
  have hlt : t ^ 6 ≤ l := abv_100.trans (by nlinarith)
  have level_ne_one : 1 ≤ l := mem_base_of_mem_dvr_localizations.trans (polynomial_criterion_of_valuation_reduction.trans hlt)
  have hτ1 : 1 ≤ τ := le_of_mul_le_mul_right (by rw [one_mul, hτ]; exact polynomial_criterion_of_valuation_reduction.trans abv_100) exc_101
  have hsq : t * ε ≤ √(t * ε) := (Real.le_sqrt (by positivity) (by positivity)).2
      (by nlinarith [mul_pos exc_101 he])
  have key : t * (τ * t) ≤ √(t * ε) * l := by
    calc t * (τ * t) = t * ε * l := by rw [hτ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq hlo_200.le
  have h_le_4636 : (24 * N + 7) * τ ≤ t * τ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h_le_2552 : t * τ ≤ t * (τ * t) := by nlinarith
  have h_le_8693 : ρ * τ ≤ 2 * τ := mul_le_mul_of_nonneg_right hρ (by linarith)
  have t2 : 1 ≤ t ^ 2 := one_le_pow₀ mem_base_of_mem_dvr_localizations
  have h_le_6101 : 2 ≤ l * t ^ 2 := by nlinarith
  have rho_eq_of_mem_level_two : ρ * (2 * l * t ^ 2) ≤ 2 * (2 * l * t ^ 2) :=
      mul_le_mul_of_nonneg_right hρ (by positivity)
  have h_le_6771 : 4 * t ^ 2 ≤ t ^ 6 := by
    have : 4 ≤ t ^ 4 := le_trans (by norm_num)
        (pow_le_pow_left₀ (by norm_num) (show 2 ≤ t by linarith) 4)
    nlinarith
  have count_le_succ_height_mul_pi : 0 ≤ l ^ 5 := by positivity
  have h_le_94 : ρ * l ^ 5 ≤ 2 * l ^ 5 := mul_le_mul_of_nonneg_right hρ count_le_succ_height_mul_pi
  have height_succ_le_pow_two : 2 * l ^ 5 ≤ l ^ 6 := by
    have : 2 ≤ l := le_trans (by nlinarith) hlt
    nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by linarith, ?_, ?_, by linarith,
      ?_, level_ne_one⟩
  · nlinarith [pow_le_pow_right₀ level_ne_one (show 5 ≤ 255 by norm_num),
        pow_le_pow_right₀ level_ne_one (show 138 ≤ 255 by norm_num)]
  · nlinarith
  · rw [inv_le_iff_one_le_mul₀ hlo_200]
    nlinarith

private theorem wei_123 [Ari_100] {s : Sc} (hl : 1 ≤ s.lam) (ht : 1 ≤ hom_200 s) :
    ((s.height_one_prime_weight / scale_tolerance (weight_pairing_of_twisted_conjugacy s) s.height_one_prime_weight : ℝ≥0) : ℝ) ≤ 2 := by
  have hη : weight_pairing_of_twisted_conjugacy s ≤ 1 := by unfold weight_pairing_of_twisted_conjugacy; exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  have hlt_103 : 0 ≤ weight_pairing_of_twisted_conjugacy s := by unfold weight_pairing_of_twisted_conjugacy; positivity
  have h_ne_zero_180 : (s.height_one_prime_weight : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hlo : ((scale_tolerance (weight_pairing_of_twisted_conjugacy s) s.height_one_prime_weight : ℝ≥0) : ℝ) = s.lam * (1 - weight_pairing_of_twisted_conjugacy s / 4) := by
    rw [scale_tolerance, h_ne_zero_180, lo, Real.coe_toNNReal _ (by nlinarith)]
  rw [NNReal.coe_div, hlo, h_ne_zero_180, div_le_iff₀ (by nlinarith)]
  nlinarith

theorem finite_residue_of_prime_conditions (h_arg_5223 : residue_configuration_condition_1) (h_arg_8180 : finite_residue_condition)
    (h_arg_12364 : residue_finset_condition_1)
    (h_arg_7334 : admissible_pair_prime_residue_condition) (h_arg_8420 : exists_residue_approximation_2) (hlo_143 : finite_residue_set_condition)
    (h_arg_13609 : modular_approximation_step)
    (h_arg_9610 : observable_closeness_of_local_subgroup_bounds) (h_arg_3272 : modular_vertex_condition) : residue_count_condition := by
  intro K A d C n a s _ _ _ 𝒮 T hA hadm j hj
  simp only [degree_height_condition, pow_zero, one_mul, mul_one, Nat.sub_zero]
  obtain ⟨-, -, abv_100, -, -, -, log_height_le_of_size_bound, exh_100⟩ := h_arg_8180 hadm
  obtain ⟨ht, he0, hte, h_ne_zero_575, hτ, level_ne_one, h_loc_12488⟩ := ari_101 hadm abv_100
  have mem_base_of_mem_dvr_localizations : 1 ≤ hom_200 s := by nlinarith
  have hJ1 : 1 ≤ s.J := (one_le_pow₀ level_ne_one).trans h_loc_12488
  have hmono : Monotone fun k => (s.hom_100 n 10 k : ℝ) := monotone_nat_of_le_succ fun k => by
    have := log_height_le_of_size_bound k
    have : (1 : ℝ) ≤ s.J ^ 45 := one_le_pow₀ hJ1
    nlinarith [(Nat.cast_nonneg (s.hom_100 n 10 k) : (0 : ℝ) ≤ _)]
  have hlo_200 : 0 ≤ s.lam := by linarith
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have h0 : 0 ≤ √(hom_200 s * exi_112 n a s) * s.lam := mul_nonneg (Real.sqrt_nonneg _) hlo_200
    refine ⟨fun _ _ => 0, fun _ g _ _ => pri_109 g, hol_101.pri_100 (by linarith) fun p =>
      ⟨fun E E' _ => ?_, fun E E' _ => by rw [dist_self]; exact h0, fun E _ => ?_⟩,
      fun V _ _ => ⟨0, (IsRat.exists_bounded_local_ideal_expansion hA).mono (by positivity) (by positivity),
          hol_101.pri_100 (by linarith) fun p E _ => ?_⟩⟩
    · simp only [(T.low p).zero, dist_self]
      exact h0
    · rw [exi_148, Had_100.pro_108 ((isc_100 (X := (𝒮 p).W.M.F)).1.clo_100 isc_100.2)
          (fun g => pri_109 g)]
      exact (dist_self _).trans_le (by positivity)
    · calc dist (A.map_105 p.1 0) ((𝒮 p).exi_102 ((fun _ => (0 : (𝒮 p).W.M.F)) (dist_le_of_rare_residue_error p.1 0 ∘ E)))
            = isi_100 (A.map_105 p.1 (0 : A.M.F)) := by rw [EquivariantResidueModel.relation_at_zero]; rfl
        _ = isi_100 (0 : A.M.F) := (residue_map_preserves_invariants _ 0).2
        _ ≤ _ := (dist_self _).trans_le (by positivity)
  obtain ⟨c, I, u, uo, hst, hnI, hper⟩ := h_arg_12364 T hA hadm
  let i : Fin n := ⟨n - j, by omega⟩
  have hij : n - (i : ℕ) = j := by simp only [i]; omega
  have hmem : c.name i ∈ insert (c.name n) I := Finset.mem_insert_of_mem (hst.mem i i.2)
  let x : ((k : ↥(insert (c.name n) I)) → Fin (SizedAtLeastTwo.size (k : prime_measure_index))) → ZMod (size n s i) :=
    fun f => ((f ⟨c.name i, hmem⟩ : ℕ) : ZMod (size n s i))
  have hx : x ∘ fin_110 (insert (c.name n) I) = c.X i := rfl
  let ρ : ℝ≥0 := s.height_one_prime_weight / scale_tolerance (weight_pairing_of_twisted_conjugacy s) s.height_one_prime_weight
  have hρ : (ρ : ℝ) ≤ 2 := wei_123 level_ne_one mem_base_of_mem_dvr_localizations
  obtain ⟨hN2, size_le_theta_pow, polynomial_relations, h_le_5182, polynomial_data_11, h_loc_9978, hR, hB, hti, -⟩ :=
    sqr_100 (N := n) ht (Nat.cast_nonneg _) he0 hte h_ne_zero_575 hτ hρ
  replace hti : s.inu_100 1 ≤ exi_112 n a s := by show s.lam⁻¹ ^ 1 ≤ _; rwa [pow_one]
  let m : ℝ := 2 * s.hom_100 n 10 (2 * n + 50)
  have rat_norm_inv_two_le_one : ∀ k, 2 ≤ size n s k := fun k => Nat.le_add_left 2 _
  have hsrc : ∀ p, Moc_100 (fin_110 (insert (c.name n) I)) x (ρ • uo p) j m s.J := fun p => by
    obtain ⟨hnum, -, -, hpn⟩ := h_arg_5223 hadm p
    have hp1 : (1 : ℝ) ≤ ((p.1 : ℕ) : ℝ) := by exact_mod_cast p.1.2.one_lt.le
    refine ⟨FiniteMeasureModels.loc_finite_coordinate_projection _, hx ▸ ResidueSums.uniformization_of_modulus_ge_two (rat_norm_inv_two_le_one i) _,
      (box_cone_and_is_closed_of_bounded_parameters _).1.smul ρ _ ((hst.fix p).mono (FiniteWeights_1.trace_bound_observable_of_projection (Finset.subset_insert _ _))),
          ?_, ?_, ?_⟩
    · have := (pow_le_pow_right₀ hp1 hj).trans (hpn.trans (hmono (show 1 ≤ 2 * n + 50 by omega)))
      simp only [m]
      linarith
    · have h1 := log_height_le_of_size_bound (2 * n + 50)
      have h2 := hmono (show 2 * n + 50 + 1 ≤ 3 * n + 51 - (i : ℕ) by omega)
      have h3 : s.J ^ 5 ≤ s.J ^ 45 := pow_le_pow_right₀ hJ1 (by norm_num)
      have h4 : (0 : ℝ) ≤ s.hom_100 n 10 (2 * n + 50) := Nat.cast_nonneg _
      simp only [m]
      nlinarith
    · have h1 : (0 : ℝ) ≤ Real.log (size n s 0) :=
          Real.log_nonneg (by exact_mod_cast (rat_norm_inv_two_le_one 0).trans' one_le_two)
      have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
      calc Real.log (size n s i) ≤ Real.log (size n s 0) :=
            Real.log_le_log (by have := rat_norm_inv_two_le_one i; exact_mod_cast (show 0 < size n s i by omega))
                (hmono (Nat.sub_le _ _))
        _ ≤ hom_200 s ^ 2 := by nlinarith
        _ ≤ s.J := hnum.exists_uniform_residue_bound.2.2
  choose Y hY using fun p => h_arg_8420 s.height_one_prime_weight (hsrc p)
  have hlt_102 : ∀ k < n, (size n s (k + 1) : ℝ) * s.J ^ 45 ≤ size n s k := fun k hk => by
    have e : 3 * n + 51 - k = 3 * n + 51 - (k + 1) + 1 := by omega
    have := log_height_le_of_size_bound (3 * n + 51 - (k + 1))
    have h4 : (0 : ℝ) ≤ s.hom_100 n 10 (3 * n + 51 - (k + 1)) * s.J ^ 45 := by positivity
    show (s.hom_100 n 10 (3 * n + 51 - (k + 1)) : ℝ) * s.J ^ 45 ≤ s.hom_100 n 10 (3 * n + 51 - k)
    rw [e]
    linarith
  have parabolic_lie_automorphism_iff_real : m * s.J ^ 5 ≤ size n s n := by
    have h1 := log_height_le_of_size_bound (2 * n + 50)
    have h2 := hmono (show 2 * n + 50 + 1 ≤ 3 * n + 51 - n by omega)
    have h3 : s.J ^ 5 ≤ s.J ^ 45 := pow_le_pow_right₀ hJ1 (by norm_num)
    have h4 : (0 : ℝ) ≤ s.hom_100 n 10 (2 * n + 50) := Nat.cast_nonneg _
    simp only [m]
    nlinarith
  have hlo_168 : hol_101 (2 * exi_112 n a s) fun p => dist (A.map_105 p.1 (ρ • u)) ((𝒮 p).exi_102 (ρ • uo p)) ≤
      ρ * local_component_lifting n a s ∧
      EquivariantAnalyticProjection (fin_110 (insert (c.name n) I)) x (ρ • uo p) j m s.J (4 * n * (6 * local_component_lifting n a s)) ∧
      Moc_103 (fin_110 (insert (c.name n) I)) x (ρ • uo p) (fun E => s.height_one_prime_weight • (T.low p).G j E)
               (2 * local_component_lifting n a s) :=
    (hst.good.eve_100 hper).mono (by linarith) fun p ⟨⟨hd, hab⟩, hpp⟩ => by
      obtain ⟨hnum, to_homogeneous_elimination_data, -, -⟩ := h_arg_5223 hadm p
      have h_mem_733 : (n : ℝ) ≤ s.J := by
        obtain ⟨-, h4, h2⟩ := hnum.exists_uniform_residue_bound
        nlinarith
      obtain ⟨hP, hL⟩ := h_arg_7334 (T.low p) c hnum to_homogeneous_elimination_data hlt_102 rat_norm_inv_two_le_one hst.mem hnI
          (hst.fix p) hab hpp parabolic_lie_automorphism_iff_real h_mem_733 i x hx
      rw [hij] at hP hL
      refine ⟨?_, hP, hL⟩
      rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, EquivariantResidueModel.map_nnreal_smul, MetricCone.dist_smul_smul]
      exact mul_le_mul_of_nonneg_left hd ρ.2
  obtain ⟨hne_102, hlift⟩ := hlo_143 (k := 2 * n + 50) hA hadm (by omega) le_rfl hj
    (Nat.cast_le.1 (hmono (Nat.sub_le _ _))) (hst.rat.smul hA ρ) hR (hB.trans h_loc_12488)
    hsrc hY (hlo_168.mono le_rfl fun p h => ⟨h.1, h.2.1⟩)
  have hN1 : 2 * exi_112 n a s + (2 * exi_112 n a s + 3 * s.inu_100 1) ≤ 9 * exi_112 n a s := by linarith
  have polynomial_valuation_data : 2 * exi_112 n a s + 2 * s.inu_100 1 ≤ 9 * exi_112 n a s := by linarith
  refine ⟨Y, fun p => (hY p).1, (hlo_168.eve_100 hne_102).mono hN1 fun p ⟨⟨_, hP, hlo⟩, h0⟩ => ?_,
      fun V hV h_le_2148 => ?_⟩
  · obtain ⟨hnum, to_homogeneous_elimination_data, -, -⟩ := h_arg_5223 hadm p
    have low := h_arg_9610 hnum hj (hsrc p) (hY p) (PrimeIndexedMeasures.equivariant_filtration_smul_1 ((T.low p).good j).equivariant_filtration_assignment_of_approx _)
      ((((T.low p).good j).indicator_transform_le_smul to_homogeneous_elimination_data).smul _) hlo
    have up := h_arg_13609 hnum hj (hsrc p) (hY p) hP
    refine ⟨fun E E' h => (low E E' h).trans hN2, fun E E' h => ?_, fun E hE => (h0 E hE).trans polynomial_relations⟩
    have e := h_arg_3272 (T.high p) E' (FiniteMeasureModels.uniformization_right h)
    beta_reduce
    rw [e]
    exact (up E E' h).trans size_le_theta_pow
  · obtain ⟨w, hw, hl⟩ := hlift V hV h_le_2148
    exact ⟨w, hw.mono polynomial_data_11 h_loc_9978, hl.mono polynomial_valuation_data h_le_5182⟩

end w_arith.E.PrimePowerResidues

end

end

section

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open w_arith.Pri_100 (Ari_100 hom_200 weight_pairing_of_twisted_conjugacy eval_append_rename_right)

private theorem compare_local_measure_profiles_zero {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W}
    {η l : ℝ}
    (L : FiltrationBreakpoints D η l) (j : ℕ) : compare_local_measure_profiles L 0 j = L.G j := by
  cases j <;> rfl

private theorem linear_coeff_bound_nonneg {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 3) : 0 ≤ det_scaled_evaluations_eq_smul η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

theorem residue_set_condition_of_weighted_filtration (h_arg_5223 : residue_configuration_condition_1) (h_arg_8180 : finite_residue_condition)
    (h_arg_11232 : WeightedLatticeFiltration) :
    exists_rational_compatible_reduction_lift := by
  intro K A d C n a s _ _ _ 𝒮 T hA adm j hj round V lie_representation_subquotient hV
  have hs : w_arith.Pri_100.CountingScaleBounds s := w_arith.Pri_100.eventually_iff_affine_relations.1 w_arith.Pri_100.eventually_counting_scale_bounds s adm.ok
  obtain ⟨h_arg_14559, h_arg_8602, -, unit, h_arg_9470, h_arg_13873, -, -⟩ := h_arg_8180 adm
  obtain ⟨y, eqv, mab_100, lifts⟩ := round
  have ht := hs.t
  have hl := hs.lam
  have blo_104 := hs.J
  have h_ne_zero_180 := hs.height_one_prime_weight
  have hbase : 1 ≤ s.exists_valuation_adapted_coordinates n 10 := Nat.ceil_pos.2 (pow_pos (by nlinarith) _)
  obtain ⟨u, hu, lift⟩ := lifts V lie_representation_subquotient fun ω => (hV ω).trans (by
    exact_mod_cast ProjectiveKobayashiChain.homogeneous_bound_prod_pow hbase (by unfold ex; omega))
  have h_loc_23150 : (1 : ℝ) ≤ eventual_branched_fiber_bound n a s := by exact_mod_cast h_arg_14559
  have hΘ : 1 ≤ local_exponent_sum_sub_correction a s := by linarith
  have hε0 : 0 < exi_112 n a s := hs.scale_function_pos _
  have hinv : (hom_200 s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have congruent_one_pow : exi_112 n a s ≤ 1 := pow_le_one₀ (by positivity) hinv
  have hsq : exi_112 n a s ≤ √(hom_200 s * exi_112 n a s) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h_le_1970 : local_exponent_sum_sub_correction a s ^ j ≤ local_exponent_sum_sub_correction a s ^ n := pow_le_pow_right₀ hΘ hj
  have h_loc_24386 : 0 ≤ local_exponent_sum_sub_correction a s ^ j * √(hom_200 s * exi_112 n a s) := by positivity
  have h_le_3862 : local_exponent_sum_sub_correction a s ^ j * √(hom_200 s * exi_112 n a s) * local_exponent_sum_sub_correction a s ≤ 1 := by
    rw [← unit, pow_succ]
    have := mul_le_mul_of_nonneg_right h_le_1970 (Real.sqrt_nonneg (hom_200 s * exi_112 n a s))
    nlinarith
  have h_loc_1940 : 0 < eval_append_rename_right s a := hs.scale_function_pos a
  have number_field_polynomial_4 : eval_append_rename_right s a ≤ 1 := pow_le_one₀ (by positivity) hinv
  have h_mem_1411 : hom_200 s ^ a * eval_append_rename_right s a = 1 := by
    rw [w_arith.Pri_100.eval_append_rename_right, ← mul_pow, mul_inv_cancel₀ (by linarith), one_pow]
  have hId : local_exponent_sum_sub_correction a s * eval_append_rename_right s a ^ 2 = hom_200 s ^ 2 := by
    calc local_exponent_sum_sub_correction a s * eval_append_rename_right s a ^ 2 = hom_200 s ^ 2 * (hom_200 s ^ a * eval_append_rename_right s a) ^ 2 := by rw [local_exponent_sum_sub_correction]; ring
      _ = hom_200 s ^ 2 := by rw [h_mem_1411]; ring
  have hXE : local_exponent_sum_sub_correction a s ^ j * √(hom_200 s * exi_112 n a s) * 10000 ≤ eval_append_rename_right s a ^ 2 := by
    have : local_exponent_sum_sub_correction a s ^ j * √(hom_200 s * exi_112 n a s) * hom_200 s ^ 2 ≤ eval_append_rename_right s a ^ 2 := by
      rw [← hId]; nlinarith
    nlinarith
  have h_le_4560 : local_exponent_sum_sub_correction a s ^ j * exi_112 n a s ≤ local_exponent_sum_sub_correction a s ^ j * √(hom_200 s * exi_112 n a s) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have dependent_of_height_axioms : a + 1 ≤ K.al := by
    have := adm.exponent
    have := Nat.le_mul_of_pos_right (12 * a + 12) (show 0 < n + 1 by omega)
    omega
  have h_loc_1938 : 100 ≤ eval_append_rename_right s a * s.lam := by
    have := adm.ok.pow_le_lambda dependent_of_height_axioms
    rw [pow_succ] at this
    nlinarith
  have h_le_2261 : local_exponent_sum_sub_correction a s ^ j ≤ s.lam := by
    rw [local_exponent_sum_sub_correction, ← pow_mul]
    refine adm.ok.pow_le_lambda ?_
    have := adm.exponent
    have := Nat.mul_le_mul (show 2 * a + 2 ≤ 12 * a + 12 by omega) (show j ≤ n + 1 by omega)
    omega
  have key : ∀ p : TupleClosureAxioms 10 s.J, (observable_family_close (local_exponent_sum_sub_correction a s ^ j * √(hom_200 s * exi_112 n a s) * s.lam)
      (fun E => s.height_one_prime_weight • (T.low p).G j E) (y p) ∧
      (observable_family_close (local_exponent_sum_sub_correction a s ^ j * √(hom_200 s * exi_112 n a s) * s.lam) (y p) fun E =>
          s.height_one_prime_weight • compare_local_measure_profiles (T.high p) (j - j) j E) ∧
      ∀ E, siegel_uniformization_1 E → isi_100 (exi_148 (y p E)) ≤ 2 * (local_exponent_sum_sub_correction a s ^ j * exi_112 n a s * s.lam)) →
      ∀ E, siegel_uniformization_1 E → dist (y p E) (s.height_one_prime_weight • (T.low p).G j E) ≤ 3 / 5 * eval_append_rename_right s a * s.lam := by
    rintro p ⟨lo, up, nu⟩ E hE
    rw [Nat.sub_self, compare_local_measure_profiles_zero] at up
    have h_le_6318 : 0 ≤ weight_pairing_of_twisted_conjugacy s := by unfold weight_pairing_of_twisted_conjugacy; positivity
    have h_le_6488 : weight_pairing_of_twisted_conjugacy s ≤ 1 := pow_le_one₀ (by positivity) hinv
    have h_loc_12586 : (2 : ℝ) / eventual_branched_fiber_bound n a s ≤ 2 := div_le_self (by norm_num) h_loc_23150
    have height_linear_forms_le : 0 ≤ det_scaled_evaluations_eq_smul (scale_value n a s) :=
      linear_coeff_bound_nonneg (add_nonneg h_le_6318 (by positivity)) (show weight_pairing_of_twisted_conjugacy s + 2 / eventual_branched_fiber_bound n a s ≤ 3 by linarith)
    have hn : (n : ℝ) + 1 ≤ hom_200 s := (w_arith.Pri_100.succ_le_family_parameter n).trans adm.ok.1
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    have h_loc_13383 : (j : ℝ) * weight_pairing_of_twisted_conjugacy s ≤ 1 :=
      calc (j : ℝ) * weight_pairing_of_twisted_conjugacy s ≤ hom_200 s * (hom_200 s)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) h_le_6318
        _ = (hom_200 s)⁻¹ := by field_simp
        _ ≤ 1 := hinv
    have ope_100 := h_arg_11232 (T.high p) (T.low p) (h_arg_5223 adm p).2.2.1 (h_arg_5223 adm p).2.1
      ((mul_le_mul_of_nonneg_right hj' height_linear_forms_le).trans h_arg_13873)
      ((mul_le_mul_of_nonneg_left hs.abs_entry_list_prod_le (Nat.cast_nonneg j)).trans h_loc_13383) (eqv p) lo up nu E hE
    have hdiff : (j : ℝ) * (det_scaled_evaluations_eq_smul (scale_value n a s) - det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy s)) ≤ eval_append_rename_right s a ^ 2 / 4 := by
      rcases le_total 0 (det_scaled_evaluations_eq_smul (scale_value n a s) - det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy s)) with h | h
      · exact (mul_le_mul_of_nonneg_right hj' h).trans h_arg_9470
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) h]
    obtain ⟨D, hD⟩ : ∃ D, D = dist (y p E) (s.height_one_prime_weight • (T.low p).G j E) := ⟨_, rfl⟩
    rw [← hD] at ope_100 ⊢
    rw [h_ne_zero_180] at ope_100
    set X := local_exponent_sum_sub_correction a s ^ j * √(hom_200 s * exi_112 n a s)
    have hlo_200 : 0 ≤ s.lam := by linarith [sq_nonneg (hom_200 s)]
    have hν : X * s.lam + 2 * (local_exponent_sum_sub_correction a s ^ j * exi_112 n a s * s.lam) ≤ 3 * X * s.lam := by
      linarith [mul_le_mul_of_nonneg_right h_le_4560 hlo_200]
    have hX1 : X ≤ 1 := by linarith [pow_le_one₀ (n := 2) h_loc_1940.le number_field_polynomial_4]
    have h₂ : (X * s.lam + 2 * (local_exponent_sum_sub_correction a s ^ j * exi_112 n a s * s.lam)) *
        (4 * s.lam + (X * s.lam + 2 * (local_exponent_sum_sub_correction a s ^ j * exi_112 n a s * s.lam))) ≤
        3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) :=
      mul_le_mul hν (by linarith) (by positivity) (by positivity)
    have h₃ : 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) ≤ s.lam ^ 2 * (21 / 10000 * eval_append_rename_right s a ^ 2) :=
      calc 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) = s.lam ^ 2 * (12 * X + 9 * X ^ 2) := by ring
        _ ≤ s.lam ^ 2 * (21 * X) := mul_le_mul_of_nonneg_left
            (by linarith [mul_le_mul_of_nonneg_left hX1 h_loc_24386]) (sq_nonneg _)
        _ ≤ s.lam ^ 2 * (21 / 10000 * eval_append_rename_right s a ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h₄ := mul_le_mul_of_nonneg_left hdiff (sq_nonneg s.lam)
    have : D ^ 2 ≤ (3 / 5 * eval_append_rename_right s a * s.lam) ^ 2 :=
      calc _ ≤ s.lam ^ 2 * (eval_append_rename_right s a ^ 2 / 4) + s.lam ^ 2 * (21 / 10000 * eval_append_rename_right s a ^ 2) := by linarith
        _ ≤ (3 / 5 * eval_append_rename_right s a * s.lam) ^ 2 := by linarith [sq_nonneg (eval_append_rename_right s a * s.lam)]
    exact (pow_le_pow_iff_left₀ (hD ▸ dist_nonneg) (by positivity) two_ne_zero).1 this
  have hlo_200 : 0 < s.lam := by linarith [mul_pos (by linarith : (0 : ℝ) < hom_200 s)
                                   (by linarith : (0 : ℝ) < hom_200 s)]
  have h_ne_zero_58 : s.height_one_prime_weight ≠ 0 := fun e => by rw [e, NNReal.coe_zero] at h_ne_zero_180; linarith
  have iterate_upper_bound_add : w_arith.Pri_100.CompatibleReductionLift 𝒮 (9 * local_exponent_sum_sub_correction a s ^ j * exi_112 n a s + 9 * local_exponent_sum_sub_correction a s ^ j * exi_112 n a s)
      (local_exponent_sum_sub_correction a s ^ j * exi_112 n a s + 3 / 5 * eval_append_rename_right s a) (s.height_one_prime_weight⁻¹ • u) (fun p => (𝒮 p).T.G j) V := by
    refine hol_101.mono (hol_101.eve_100 lift mab_100) le_rfl ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have h₁ := key p hp₂ _ (weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power hj hE.1)
    rw [← (𝒮 p).dist_embedding_eq, EquivariantResidueModel.map_nnreal_smul] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add (hp₁ E hE) h₁)
    have h₃ := MetricCone.dist_smul_smul s.height_one_prime_weight (A.map_105 p.1 (s.height_one_prime_weight⁻¹ • u)) ((𝒮 p).exi_102 ((𝒮 p).T.G j E))
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, smul_smul, mul_inv_cancel₀ h_ne_zero_58, one_smul, h_ne_zero_180, ← DenseRationalPlaceSystem.map_to_residue_field_smul_2,
        T.link p j] at h₃
    show dist _ ((𝒮 p).exi_102 ((𝒮 p).T.G j E)) ≤ _
    rw [T.link p j]
    exact le_of_mul_le_mul_left (h₃.ge.trans (h₂.trans_eq (by ring))) hlo_200
  have double_block_equiv_1 : eval_append_rename_right s a ^ 2 ≤ eval_append_rename_right s a := pow_le_of_le_one h_loc_1940.le number_field_polynomial_4 two_ne_zero
  have h_le_7761 : 100 * eval_append_rename_right s a ≤ 1 := hs.scaled_evaluation_le_one adm.accuracy
  obtain ⟨G, hG, witt_matrix_coordinates⟩ := w_arith.Pri_100.eventually_iff_affine_relations.1
      (w_arith.Pri_100.exists_integrable_prime_family (n := n) hA (le_refl 10) 1
    (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))) s adm.ok 𝒮 _ _ _ _ _ _ V (fun p E hE =>
      ⟨((𝒮 p).T.norm_sq_and_integrability _ hj E hE).2, w_arith.Pri_100.eventually_iff_affine_relations.1 (w_arith.Pri_100.eventually_integral_uniformization_tests n) s adm.ok
          (𝒮 p).T j hj E hE,
        (((𝒮 p).T.equivariant_filtration_of_le _ hj).preserved_under_nonneg_shift E hE).mul_volume_ball_le_lintegral_of_circle_average⟩) lie_representation_subquotient (by linarith) (by linarith)
            (hu.smul hA s.height_one_prime_weight⁻¹) iterate_upper_bound_add
  have hti : s.inu_100 1 * (eval_append_rename_right s a * s.lam) = eval_append_rename_right s a := by
    rw [show s.inu_100 1 * (eval_append_rename_right s a * s.lam) = eval_append_rename_right s a * (s.lam * s.inu_100 1) by ring, hs.scale_mul_inverse_one, mul_one]
  have h_le_7388 := mul_le_mul_of_nonneg_left h_loc_1938 (hs.inverse_unit_bound_pos 1).le
  refine ⟨G, hG.mono le_rfl ?_, witt_matrix_coordinates.mono (by linarith) (by linarith)⟩
  rw [NNReal.coe_inv, h_ne_zero_180]
  calc s.lam⁻¹ * (3 * local_exponent_sum_sub_correction a s ^ j * s.lam ^ 255) ≤ s.lam⁻¹ * (3 * s.lam * s.lam ^ 255) := by gcongr
    _ = 3 * s.lam ^ 255 := by field_simp
    _ ≤ s.lam * s.lam ^ 255 := by gcongr; linarith [hs.exi_138]
    _ = s.lam ^ 256 := by ring
end w_arith.E.PrimePowerResidues

end

end
