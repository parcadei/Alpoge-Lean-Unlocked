import P.AdmissibleScale_M54950

section

open Filter
open scoped NNReal
noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone
open w_arith.Pri_100 (Ari_100 hom_200 eval_append_rename_right)
open w_arith.E.PrimePowerResidues (residue_model_condition_1 BoundedAdjointLattice PairedFiltrationBreakpoints degree_height_condition)

namespace admissible_scale_prime_residue_criterion

variable [K : Ari_100] {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n : ℕ} {s : Sc} [Pri_100.has_normalized_inverse_data (n : ℝ)]
  [Pri_100.has_normalized_inverse_data ((10 : ℕ) : ℝ)] [Pri_100.has_normalized_inverse_data C]

theorem residue_model_lattice_estimate (num : PrimePowerResidues.residue_configuration_condition_1) (zero : PrimePowerResidues.residue_count_condition) (succ : PrimePowerResidues.degree_height_successor_step)
    (small : PrimePowerResidues.exists_rational_compatible_reduction_lift) (𝒮 : w_arith.Pri_100.Inv_100 A n 10 s) (hA : d.UniformBoxBounds C)
    (adm : BoundedAdjointLattice n 6 s)
    (h_arg_627 : ∀ p, residue_model_condition_1 (𝒮 p)) {j : ℕ} (hj : j ≤ n) (V : characteristic_locus → ℤ) (hV : EncodingSizeBounds s n 10 V)
    (sz : ∀ ω, |(V ω : ℝ)| ≤ s.hom_100 n 10 (ex n j)) :
    ∃ y, IsRat d y (hom_200 s + 1) (s.lam ^ 256) ∧
        w_arith.Pri_100.CompatibleReductionLift 𝒮 (eval_append_rename_right s 6) (eval_append_rename_right s 6) y (fun p => (𝒮 p).T.G j) V := by
  have pos := w_arith.Pri_100.eventually_iff_affine_relations.1 w_arith.Pri_100.eventually_scale_bounds s adm.ok
  have e : ((s.height_one_prime_weight : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith [pos.1, pos.2.1])
  have low : ∀ p, ∃ (D : CommonMeasureFamily (𝒮 p).W) (L : FiltrationBreakpoints D (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.height_one_prime_weight), ∀ j, (𝒮 p).T.G j =
      (L.G j).up n :=
    fun p => by rw [e]; exact h_arg_627 p
  choose D L link using low
  let T : PairedFiltrationBreakpoints 6 𝒮 := ⟨D, L, fun p => (exists_additive_lp_isometry (num adm p).2.2.1).some, link⟩
  have all : ∀ k j, k ≤ j → j ≤ n → degree_height_condition d T k j := fun k => by
    induction k with
    | zero => exact fun j _ hj => zero T hA adm j hj
    | succ k ih =>
      rintro (_ | j) hk hj
      · omega
      · exact succ T hA adm k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
  exact small T hA adm j hj (all j j le_rfl hj) V hV sz

end admissible_scale_prime_residue_criterion

theorem prime_residue_test : admissible_scale_prime_residue_criterion := by
  intro num zero succ small K A d C n s _ _ _ 𝒮 hA adm h_arg_627 j hj z hz hz'
  have facts := w_arith.Pri_100.eventually_iff_affine_relations.1 ((w_arith.Pri_100.eventually_siegel_family_estimate (n := n) hA (le_refl 10)).and
    ((w_arith.Pri_100.encoding_size_of_weight_bound n (C₀ := 10) (by omega)).and
        ((w_arith.Pri_100.eventually_pairing_and_power_bounds n (C₀ := 10) (by omega)).and
    ((w_arith.Pri_100.eventually_scale_multiple_le 1 6 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))
        (by have := adm.exponent; omega)).and
    (w_arith.Pri_100.eventually_pos_and_antitone.and (w_arith.Pri_100.eventually_le_scale 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))))))))
        s adm.ok
  obtain ⟨trace_bound_of_entry_bounds, lie_representation_subquotient, ⟨hΔ, -, hbase⟩, hti, ⟨pos, -⟩, blo_104⟩ := facts
  have hL := exp_satisfies_measure_bound (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.exists_valuation_adapted_coordinates n 10 := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := 10) blo_104])) (one_le_pow₀ blo_104)) hbase
  have size : Real.exp z ≤ s.hom_100 n 10 (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.FinitePlacePairing n 10) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.exists_valuation_adapted_coordinates n 10 : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.FinitePlacePairing, Real.exp_log (by linarith)]
      _ ≤ (s.exists_valuation_adapted_coordinates n 10 : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := admissible_scale_prime_residue_criterion.residue_model_lattice_estimate num zero succ small 𝒮 hA adm h_arg_627 hj _ (lie_representation_subquotient z _ hz hL)
    fun ω => (sized_mono_1 (by linarith) 0 ω).trans size
  exact trace_bound_of_entry_bounds 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.equivariant_filtration_of_le j hj).eqv, (𝒮 p).T.g_mono_of_inseparable_residue_comparison j hj⟩) hz hL hy hl
    (by linarith [pos 6]) (by linarith)

end w_arith.E.PrimeResidueEstimates

end

end

noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open w_arith.Pri_100 (Ari_100 hom_200 eval_append_rename_right finsum_over_fiber_eq_base_add_ite)

private theorem valuation_derivation_change_le {R x u e r : ℝ} (hx : 1 ≤ x) (hu : 0 ≤ u) (he : e ≤ u) (hr : r ≤ R - 1) :
    e + r * ((5 * x - 4) * u + 4 * u) ≤ (5 * (R * x) - 4) * u := by
  have h₁ : r * (5 * x * u) ≤ (R - 1) * (5 * x * u) :=
    mul_le_mul_of_nonneg_right hr (mul_nonneg (by linarith) hu)
  nlinarith [mul_nonneg (sub_nonneg.2 hx) hu]

private theorem prime_parameter_growth_bound {R x L r : ℝ} (hx : 1 ≤ x) (hL : 0 ≤ L) (hr : r ≤ R - 1) :
    L + r * ((2 * x - 1) * L + L) ≤ (2 * (R * x) - 1) * L := by
  have h₁ : r * (2 * x * L) ≤ (R - 1) * (2 * x * L) :=
    mul_le_mul_of_nonneg_right hr (mul_nonneg (by linarith) hL)
  nlinarith [mul_nonneg (sub_nonneg.2 hx) hL]

private theorem log_floor_exp_bound {J Δ : ℝ} (blo_104 : 1 ≤ J) (hΔ : 1 ≤ 30 * Δ) :
    2 * J ≤ 30 * Δ * (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := by
  have exh_100 : 0 ≤ Real.log J := Real.log_nonneg blo_104
  have hN : 2 * Real.log J + 2 ≤ ⌊2 * Real.log J + 3⌋₊ := by
    linarith [Nat.lt_floor_add_one (2 * Real.log J + 3)]
  have mat_110 : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have ten_101 : (1 : ℝ) ≤ (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := one_le_pow₀ (by norm_num)
  calc 2 * J ≤ Real.exp 1 * J := by gcongr; linarith [Real.exp_one_gt_d9]
    _ = Real.exp (Real.log J + 1) := by rw [Real.exp_add, Real.exp_log (by linarith)]; ring
    _ ≤ Real.exp (⌊2 * Real.log J + 3⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := by rw [Real.exp_nat_mul]; gcongr
    _ ≤ 30 * Δ * (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := le_mul_of_one_le_left (by positivity) hΔ

private theorem ari_101 [K : Ari_100] {n : ℕ} [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)]
    [w_arith.Pri_100.has_normalized_inverse_data ((10 : ℕ) : ℝ)]
    {s : Sc} (hs : Ari_100.AffineRelationSystem s) : 16 ≤ hom_200 s ∧ hom_200 s ≤ s.lam ∧ 20 ≤ s.FinitePlacePairing n 10 ∧ 0 ≤ finsum_over_fiber_eq_base_add_ite s ∧
      finsum_over_fiber_eq_base_add_ite s ≤ s.lam ∧ s.lam ^ 219 + finsum_over_fiber_eq_base_add_ite s * (n * (s.FinitePlacePairing n 10 + 1)) ≤ s.lam ^ 256 ∧
          (n : ℝ) ≤ s.lam ∧
      s.lam ^ 530 ≤ s.J := by
  have ht := w_arith.Pri_100.eventually_iff_affine_relations.1
      (w_arith.Pri_100.eval_threshold_atom 16 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))) s hs
  obtain ⟨height_pair_one, core_of_structural_hypotheses, -⟩ := w_arith.Pri_100.eventually_iff_affine_relations.1 w_arith.Pri_100.eventually_scale_bounds s hs
  obtain ⟨hΔ, h_loc_7545, -⟩ := w_arith.Pri_100.eventually_iff_affine_relations.1
      (w_arith.Pri_100.eventually_pairing_and_power_bounds n (C₀ := 10) (by norm_num)) s hs
  obtain ⟨σ₀, σ⟩ := w_arith.Pri_100.eventually_iff_affine_relations.1 w_arith.Pri_100.eventually_scaled_lower_bound s hs
  change 0 ≤ finsum_over_fiber_eq_base_add_ite s at σ₀
  change finsum_over_fiber_eq_base_add_ite s ≤ s.lam at σ
  have hn := w_arith.Pri_100.eventually_iff_affine_relations.1 (w_arith.Pri_100.aeval_bind_of_aeval_eq _ 1 (w_arith.Pri_100.dimension_cost_le_threshold n 10)
    (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))) s hs
  have hT := w_arith.Pri_100.succ_le_family_parameter n
  have hl : 2 ≤ s.lam := by linarith
  have h_loc_19408 : (n : ℝ) * (s.FinitePlacePairing n 10 + 1) ≤ s.lam := by
    refine le_trans ?_ hn
    push_cast at h_loc_7545 ⊢
    rw [pow_one]
    have h₀ : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith [mul_le_mul_of_nonneg_left h_loc_7545 h₀]
  have h₂ : s.lam ^ 2 ≤ s.lam ^ 219 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₃ : 2 * s.lam ^ 219 ≤ s.lam ^ 256 := by
    calc 2 * s.lam ^ 219 ≤ s.lam * s.lam ^ 219 := by gcongr
      _ = s.lam ^ 220 := by ring
      _ ≤ s.lam ^ 256 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨ht, core_of_structural_hypotheses, hΔ, σ₀, σ, ?_, by linarith [hs.1], hs.lambda_pow_le_scale K.exponent_lower_bound⟩
  have := mul_le_mul σ h_loc_19408 (by positivity) (by linarith)
  nlinarith [sq s.lam]

private theorem scale_linear_le_half_sq {J lam σ n i w h : ℝ} (hl : 2 ≤ lam) (blo_104 : lam ^ 530 ≤ J)
    (hσ : σ ≤ lam) (hn : n ≤ lam) (hi₀ : 0 ≤ i) (hi : i ≤ n) (hw₀ : 0 ≤ w) (hw : w ≤ 2 * J)
    (hh : h ≤ lam ^ 257) : σ * i * w + h ≤ J ^ 2 / 2 := by
  have homogeneous_pred : 4 * lam ^ 258 ≤ J := by
    calc 4 * lam ^ 258 ≤ lam ^ 272 * lam ^ 258 := by
          gcongr
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ lam ^ 2 := by gcongr
            _ ≤ lam ^ 272 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = lam ^ 530 := by ring
      _ ≤ J := blo_104
  have h₁ : σ * i * w ≤ lam * lam * (2 * J) := by
    gcongr
    linarith
  have h₂ : 2 * lam ^ 2 ≤ lam ^ 258 := by
    calc 2 * lam ^ 2 ≤ lam ^ 256 * lam ^ 2 := by
          gcongr
          exact (show (2 : ℝ) ≤ lam ^ 1 by simpa using hl).trans
              (pow_le_pow_right₀ (by linarith) (by norm_num))
      _ = lam ^ 258 := by ring
  have h₃ : lam ^ 257 ≤ lam ^ 258 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₄ : 0 ≤ lam ^ 258 := by positivity
  have hJ1 : 1 ≤ J := le_trans (by nlinarith) homogeneous_pred
  nlinarith [mul_le_mul_of_nonneg_left homogeneous_pred (show 0 ≤ J by linarith)]

theorem prime_residue_condition_valid_2 : residue_prime_bound_of_residue_conditions := by
  intro least homogeneous_span_bound_of_nullstellensatz K A d C n s _ _ _ 𝒮 hA adm hF hR
  have hs := adm.ok
  obtain ⟨ht, core_of_structural_hypotheses, hΔ, σ₀, σ, hσ, hnl, h_loc_1392⟩ := ari_101 (n := n) hs
  have wide : AdmissibleScale n s := ⟨adm.order, by have := adm.exponent; omega, hs⟩
  have hl : 2 ≤ s.lam := by linarith
  have blo_104 : 1 ≤ s.J := le_trans (one_le_pow₀ (by linarith)) h_loc_1392
  set L := s.lam ^ 256 with hL
  have h_lt_952 : 0 ≤ L := by positivity
  set R := 2 * Real.log s.J + 4
  have hR1 : 1 ≤ R := by linarith [Real.log_nonneg blo_104]
  set N := ⌊2 * Real.log s.J + 3⌋₊
  have h_loc_19003 : (N : ℝ) ≤ R - 1 := by
    have := Nat.floor_le (show 0 ≤ 2 * Real.log s.J + 3 by linarith [Real.log_nonneg blo_104])
    linarith
  set u := real_residue_estimate (hom_200 s) with hu
  set v := √(hom_200 s) with wed_100
  have h_le_755 : 4 ≤ v := Real.le_sqrt_of_sq_le (by linarith)
  have h_loc_23247 : v * v = hom_200 s := Real.mul_self_sqrt (by linarith)
  have height_cons_one_le_sum : 0 < v := by linarith
  have h_mem_1062 : 0 ≤ u := by
    rw [hu, real_residue_estimate, ← wed_100]
    exact div_nonneg (pow_nonneg (inv_nonneg.2 (by linarith)) _) height_cons_one_le_sum.le
  have h_loc_17921 : eval_append_rename_right s 5 = v * u := by
    rw [hu, real_residue_estimate, eval_append_rename_right, ← wed_100]
    field_simp
  have h_le_4114 : 2 * eval_append_rename_right s 6 ≤ u := by
    have abv_100 : eval_append_rename_right s 6 = eval_append_rename_right s 5 * (v⁻¹ * v⁻¹) := by
      rw [eval_append_rename_right, eval_append_rename_right, ← h_loc_23247]
      ring
    have h5 : u = eval_append_rename_right s 5 * v⁻¹ := by rw [h_loc_17921]; field_simp
    have hb : v⁻¹ ≤ 1 / 4 := by rw [← one_div]; gcongr
    have hb₀ : 0 ≤ v⁻¹ := by positivity
    have he₀ : 0 ≤ eval_append_rename_right s 5 := by rw [eval_append_rename_right]; positivity
    rw [abv_100, h5]
    nlinarith [mul_nonneg (mul_nonneg he₀ hb₀) (show 0 ≤ 1 - 2 * v⁻¹ by linarith)]
  have h_le_2195 : 0 ≤ eval_append_rename_right s 6 := by rw [eval_append_rename_right]; positivity
  have ten_101 : ∀ i ≤ n, 5 * R ^ i * u ≤ eval_append_rename_right s 5 := fun i hi => by
    rw [h_loc_17921]
    have h₁ : R ^ i ≤ R ^ n := pow_le_pow_right₀ hR1 hi
    have h₂ : 5 * R ^ n ≤ v := hR
    nlinarith [mul_le_mul_of_nonneg_right h₁ h_mem_1062]
  have h_le_2133 : ∀ i ≤ n, 2 * R ^ i * L ≤ s.lam ^ 257 := fun i hi => by
    have h₁ : R ^ i ≤ R ^ n := pow_le_pow_right₀ hR1 hi
    have h₂ : 5 * R ^ n ≤ v := hR
    have h₃ : v ≤ hom_200 s := by nlinarith
    have : 2 * R ^ i ≤ s.lam := by linarith
    calc 2 * R ^ i * L ≤ s.lam * L := by gcongr
      _ = s.lam ^ 257 := by rw [hL]; ring
  have mat_110 : ∀ (i w h : ℝ), 0 ≤ i → i ≤ n → 0 ≤ w → w ≤ 2 * s.J → h ≤ s.lam ^ 257 →
      finsum_over_fiber_eq_base_add_ite s * i * w + h ≤ s.J ^ 2 / 2 := fun i w h hi₀ hi hw₀ hw hh =>
    scale_linear_le_half_sq hl h_loc_1392 σ hnl hi₀ hi hw₀ hw hh
  have main : ∀ j ≤ n, ∀ z : ℝ, 10 * s.FinitePlacePairing n 10 ≤ z → z ≤ 2 * s.J →
      w_arith.Pri_100.siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.G j) z ((5 * R ^ j - 4) * u)
          (finsum_over_fiber_eq_base_add_ite s * j * z + (2 * R ^ j - 1) * L) := by
    intro j
    induction j with
    | zero =>
      intro _ z hz₁ hz₂
      have h0 := w_arith.Pri_100.eventually_iff_affine_relations.1
          (w_arith.Pri_100.modular_measure_estimate_zero (n := n) hA le_rfl 2 6) s hs 𝒮 z hz₁ hz₂
      refine w_arith.Pri_100.siegel_estimate_mono h0 (by simp; linarith) ?_
      simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul, zero_add]
      linarith [one_le_pow₀ (M₀ := ℝ) (n := 256) (by linarith : (1 : ℝ) ≤ s.lam)]
    | succ j ih =>
      intro hj z hz₁ hz₂
      have hx : 1 ≤ R ^ j := one_le_pow₀ hR1
      have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      let P : ℕ → ℝ → ℝ → Prop := fun r _ w => w_arith.Pri_100.siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) w
        (2 * eval_append_rename_right s 6 + r * ((5 * R ^ j - 4) * u + 4 * u))
        (finsum_over_fiber_eq_base_add_ite s * ((j : ℝ) + 1) * w + L + r * ((2 * R ^ j - 1) * L + L))
      have hE : ∀ r : ℕ, r ≤ N → 2 * eval_append_rename_right s 6 + r * ((5 * R ^ j - 4) * u + 4 * u) ≤
          (5 * R ^ (j + 1) - 4) * u :=
        fun r hr => by
          rw [pow_succ, mul_comm _ R]
          exact valuation_derivation_change_le hx h_mem_1062 (by linarith) ((Nat.cast_le.2 hr).trans h_loc_19003)
      have hH : ∀ r : ℕ, r ≤ N → L + r * ((2 * R ^ j - 1) * L + L) ≤ (2 * R ^ (j + 1) - 1) * L :=
        fun r hr => by
          rw [pow_succ, mul_comm _ R]
          exact prime_parameter_growth_bound hx h_lt_952 ((Nat.cast_le.2 hr).trans h_loc_19003)
      have base : ∀ (r : ℕ) (w : ℝ), 10 * s.FinitePlacePairing n 10 ≤ w → w ≤ 30 * s.FinitePlacePairing n 10 → P r 1 w :=
          fun r w h₁ h₂ => by
        refine w_arith.Pri_100.siegel_estimate_mono (least 𝒮 hA adm hF (j + 1) hj w (by linarith) h₂) ?_ ?_
        · have : 0 ≤ (r : ℝ) * ((5 * R ^ j - 4) * u + 4 * u) :=
            mul_nonneg r.cast_nonneg (by nlinarith)
          linarith
        · have : 0 ≤ (r : ℝ) * ((2 * R ^ j - 1) * L + L) := mul_nonneg r.cast_nonneg (by nlinarith)
          have : 0 ≤ finsum_over_fiber_eq_base_add_ite s * ((j : ℝ) + 1) * w := mul_nonneg (by positivity) (by linarith)
          linarith
      have step : ∀ r < N, ∀ (α w : ℝ), 30 * s.FinitePlacePairing n 10 ≤ w → w ≤ 2 * s.J → 1 - r * 0 ≤ α → α ≤ 1 →
          P r α (w / 2 + s.FinitePlacePairing n 10) → P (r + 1) (α - 0) w := fun r hr α w h₁ h₂ _ _ H => by
        obtain ⟨-, q₁, q₂⟩ := polynomial_point_condition.scale_index_log_bounds (show 0 ≤ w by linarith)
        have hr' : (r : ℝ) ≤ R - 1 := (Nat.cast_le.2 hr.le).trans h_loc_19003
        have H₂ := ih (by omega) (w - Real.log (nat_floor_exp_half w)) (by linarith) (by linarith)
        have e₁ := hE r hr.le
        have d₁ := hH r hr.le
        have p₁ := ten_101 (j + 1) hj
        have p₀ := ten_101 j (by omega)
        have g₁ := h_le_2133 (j + 1) hj
        have g₀ := h_le_2133 j (by omega)
        have i₀ : (5 * R ^ j - 4) * u = 5 * R ^ j * u - 4 * u := by ring
        have i₁ : (5 * R ^ (j + 1) - 4) * u = 5 * R ^ (j + 1) * u - 4 * u := by ring
        have i₂ : (2 * R ^ j - 1) * L = 2 * R ^ j * L - L := by ring
        have i₃ : (2 * R ^ (j + 1) - 1) * L = 2 * R ^ (j + 1) * L - L := by ring
        have hε₂ : (5 * R ^ j - 4) * u ≤ eval_append_rename_right s 5 := by linarith
        have h_le_6526 : finsum_over_fiber_eq_base_add_ite s * ((j : ℝ) + 1) * (w / 2 + s.FinitePlacePairing n 10) + L + r *
            ((2 * R ^ j - 1) * L + L) ≤
            s.J ^ 2 / 2 := by
          have := mat_110 ((j : ℝ) + 1) (w / 2 + s.FinitePlacePairing n 10) (L + r * ((2 * R ^ j - 1) * L + L))
              (by positivity) hj'
            (by linarith) (by linarith) (by linarith)
          linarith
        have h_loc_679 := mat_110 j (w - Real.log (nat_floor_exp_half w)) ((2 * R ^ j - 1) * L) j.cast_nonneg (by linarith)
            (by linarith)
          (by linarith) (by linarith)
        have D := homogeneous_span_bound_of_nullstellensatz (j := j) 𝒮 w (2 * eval_append_rename_right s 6 + r * ((5 * R ^ j - 4) * u + 4 * u))
            ((5 * R ^ j - 4) * u)
          (finsum_over_fiber_eq_base_add_ite s * ((j : ℝ) + 1) * (w / 2 + s.FinitePlacePairing n 10) + L + r * ((2 * R ^ j - 1) * L + L))
          (finsum_over_fiber_eq_base_add_ite s * j * (w - Real.log (nat_floor_exp_half w)) + (2 * R ^ j - 1) * L) hA wide hF (by omega) h₁ h₂
          (by linarith) hε₂ h_le_6526 h_loc_679 H H₂
        refine w_arith.Pri_100.siegel_estimate_mono D (le_of_eq (by push_cast; ring)) ?_
        have aev_102 := mul_le_mul_of_nonneg_left (polynomial_point_condition.halving_error_bound (Δ := s.FinitePlacePairing n 10) j.cast_nonneg hj'
          (by linarith) q₁ q₂) σ₀
        push_cast
        linear_combination aev_102 + hσ
      obtain ⟨α, -, -, HP⟩ := polynomial_point_condition.halving_induction (P := P) (Z := 2 * s.J) (h := 0) (N := N)
          (by linarith) le_rfl
        base step N le_rfl z hz₁ hz₂ (hz₂.trans (log_floor_exp_bound blo_104 (by linarith)))
      refine w_arith.Pri_100.siegel_estimate_mono HP (hE N le_rfl) ?_
      push_cast
      linarith [hH N le_rfl]
  exact main

end w_arith.E.PrimeResidueEstimates

end
