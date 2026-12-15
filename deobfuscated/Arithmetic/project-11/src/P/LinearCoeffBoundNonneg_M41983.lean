import P.LocalComponentLifting_M78262
import P.ExistsBoundedAnnihilatorOfAeval_M42762
import P.FiniteCoordinateProjectionDependsOn_M61418
import P.DependsOnSinglePrimeIndex_M11481
import P.AlgebraicIndependentOfAdjoinEqTop_M78089

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open w_arith.Pri_100 (Ari_100 hom_200 weight_pairing_of_twisted_conjugacy eval_append_rename_right finsum_over_fiber_eq_base_add_ite)

private theorem ari_101 [K : Ari_100] {n a : ℕ} {s : Sc} [Pri_100.has_normalized_inverse_data (n : ℝ)] (h : BoundedAdjointLattice n a s)
    (abv_100 : hom_200 s ^ 6 ≤ exi_112 n a s ^ 3 * s.lam) :
    10 ^ 6 * ((n : ℝ) + 1) ≤ hom_200 s ∧ 0 < exi_112 n a s ∧ hom_200 s * exi_112 n a s ≤ 1 ∧ hom_200 s ^ 6 ≤ exi_112 n a s * s.lam ∧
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
    simpa using pow_le_pow_of_le_one (by positivity) hinv (show 1 ≤ (4 * a + 4) * (n + 1) + 1 by omega)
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

private theorem sqr_100 {t ε l τ ρ N : ℝ} (ht : 10 ^ 6 * (N + 1) ≤ t) (hN : 0 ≤ N) (he : 0 < ε)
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
  have hsq : t * ε ≤ √(t * ε) := (Real.le_sqrt (by positivity) (by positivity)).2 (by nlinarith [mul_pos exc_101 he])
  have key : t * (τ * t) ≤ √(t * ε) * l := by
    calc t * (τ * t) = t * ε * l := by rw [hτ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq hlo_200.le
  have h_le_4636 : (24 * N + 7) * τ ≤ t * τ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h_le_2552 : t * τ ≤ t * (τ * t) := by nlinarith
  have h_le_8693 : ρ * τ ≤ 2 * τ := mul_le_mul_of_nonneg_right hρ (by linarith)
  have t2 : 1 ≤ t ^ 2 := one_le_pow₀ mem_base_of_mem_dvr_localizations
  have h_le_6101 : 2 ≤ l * t ^ 2 := by nlinarith
  have rho_eq_of_mem_level_two : ρ * (2 * l * t ^ 2) ≤ 2 * (2 * l * t ^ 2) := mul_le_mul_of_nonneg_right hρ (by positivity)
  have h_le_6771 : 4 * t ^ 2 ≤ t ^ 6 := by
    have : 4 ≤ t ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (show 2 ≤ t by linarith) 4)
    nlinarith
  have count_le_succ_height_mul_pi : 0 ≤ l ^ 5 := by positivity
  have h_le_94 : ρ * l ^ 5 ≤ 2 * l ^ 5 := mul_le_mul_of_nonneg_right hρ count_le_succ_height_mul_pi
  have height_succ_le_pow_two : 2 * l ^ 5 ≤ l ^ 6 := by
    have : 2 ≤ l := le_trans (by nlinarith) hlt
    nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by linarith, ?_, ?_, by linarith, ?_, level_ne_one⟩
  · nlinarith [pow_le_pow_right₀ level_ne_one (show 5 ≤ 255 by norm_num), pow_le_pow_right₀ level_ne_one (show 138 ≤ 255 by norm_num)]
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

theorem finite_residue_of_prime_conditions (h_arg_5223 : residue_configuration_condition_1) (h_arg_8180 : finite_residue_condition) (h_arg_12364 : residue_finset_condition_1)
    (h_arg_7334 : admissible_pair_prime_residue_condition) (h_arg_8420 : exists_residue_approximation_2) (hlo_143 : finite_residue_set_condition) (h_arg_13609 : modular_approximation_step)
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
      fun V _ _ => ⟨0, (IsRat.exists_bounded_local_ideal_expansion hA).mono (by positivity) (by positivity), hol_101.pri_100 (by linarith) fun p E _ => ?_⟩⟩
    · simp only [(T.low p).zero, dist_self]
      exact h0
    · rw [exi_148, Had_100.pro_108 ((isc_100 (X := (𝒮 p).W.M.F)).1.clo_100 isc_100.2) (fun g => pri_109 g)]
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
      (box_cone_and_is_closed_of_bounded_parameters _).1.smul ρ _ ((hst.fix p).mono (FiniteWeights_1.trace_bound_observable_of_projection (Finset.subset_insert _ _))), ?_, ?_, ?_⟩
    · have := (pow_le_pow_right₀ hp1 hj).trans (hpn.trans (hmono (show 1 ≤ 2 * n + 50 by omega)))
      simp only [m]
      linarith
    · have h1 := log_height_le_of_size_bound (2 * n + 50)
      have h2 := hmono (show 2 * n + 50 + 1 ≤ 3 * n + 51 - (i : ℕ) by omega)
      have h3 : s.J ^ 5 ≤ s.J ^ 45 := pow_le_pow_right₀ hJ1 (by norm_num)
      have h4 : (0 : ℝ) ≤ s.hom_100 n 10 (2 * n + 50) := Nat.cast_nonneg _
      simp only [m]
      nlinarith
    · have h1 : (0 : ℝ) ≤ Real.log (size n s 0) := Real.log_nonneg (by exact_mod_cast (rat_norm_inv_two_le_one 0).trans' one_le_two)
      have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
      calc Real.log (size n s i) ≤ Real.log (size n s 0) :=
            Real.log_le_log (by have := rat_norm_inv_two_le_one i; exact_mod_cast (show 0 < size n s i by omega)) (hmono (Nat.sub_le _ _))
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
  have hlo_168 : hol_101 (2 * exi_112 n a s) fun p => dist (A.map_105 p.1 (ρ • u)) ((𝒮 p).exi_102 (ρ • uo p)) ≤ ρ * local_component_lifting n a s ∧
      EquivariantAnalyticProjection (fin_110 (insert (c.name n) I)) x (ρ • uo p) j m s.J (4 * n * (6 * local_component_lifting n a s)) ∧
      Moc_103 (fin_110 (insert (c.name n) I)) x (ρ • uo p) (fun E => s.height_one_prime_weight • (T.low p).G j E) (2 * local_component_lifting n a s) :=
    (hst.good.eve_100 hper).mono (by linarith) fun p ⟨⟨hd, hab⟩, hpp⟩ => by
      obtain ⟨hnum, to_homogeneous_elimination_data, -, -⟩ := h_arg_5223 hadm p
      have h_mem_733 : (n : ℝ) ≤ s.J := by
        obtain ⟨-, h4, h2⟩ := hnum.exists_uniform_residue_bound
        nlinarith
      obtain ⟨hP, hL⟩ := h_arg_7334 (T.low p) c hnum to_homogeneous_elimination_data hlt_102 rat_norm_inv_two_le_one hst.mem hnI (hst.fix p) hab hpp parabolic_lie_automorphism_iff_real h_mem_733 i x hx
      rw [hij] at hP hL
      refine ⟨?_, hP, hL⟩
      rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, EquivariantResidueModel.map_nnreal_smul, MetricCone.dist_smul_smul]
      exact mul_le_mul_of_nonneg_left hd ρ.2
  obtain ⟨hne_102, hlift⟩ := hlo_143 (k := 2 * n + 50) hA hadm (by omega) le_rfl hj
    (Nat.cast_le.1 (hmono (Nat.sub_le _ _))) (hst.rat.smul hA ρ) hR (hB.trans h_loc_12488)
    hsrc hY (hlo_168.mono le_rfl fun p h => ⟨h.1, h.2.1⟩)
  have hN1 : 2 * exi_112 n a s + (2 * exi_112 n a s + 3 * s.inu_100 1) ≤ 9 * exi_112 n a s := by linarith
  have polynomial_valuation_data : 2 * exi_112 n a s + 2 * s.inu_100 1 ≤ 9 * exi_112 n a s := by linarith
  refine ⟨Y, fun p => (hY p).1, (hlo_168.eve_100 hne_102).mono hN1 fun p ⟨⟨_, hP, hlo⟩, h0⟩ => ?_, fun V hV h_le_2148 => ?_⟩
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
