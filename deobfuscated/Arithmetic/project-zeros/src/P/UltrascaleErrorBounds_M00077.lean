module

public import P.PadicPointProximity_M70871
public import P.LocalComponentLifting_M51577
public import P.PrimeFamilyEstimate_M49943
public import P.RationalUltrascale_M24752
public import P.RationalScaleSumEstimate_M05123
public import P.UniformizationOfEncodingBounds_M64431
public import P.FiniteWeightedFiberBound_M01786
public import P.NonnegativeFamilyBoundZero_M16394
public import P.UniformizationCoord_M01095
public import P.EquivariantFamilyEstimate_M50305
public import P.SiegelUniformizationCoordinate_M48199

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PolynomialVariable

theorem residue_value_ne_base {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → characteristic_locus → ZMod (q α)} (hX : siegel_uniformization_1 fun o α => X α o) (P : Nat.Primes) (n : ℕ) {τ : ℝ}
    (hτ : τ ≤ 1) (hq : ∀ α, ((P : ℕ) : ℝ) ^ n ≤ τ * q α) :
    ∃ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), siegel_uniformization_1 (fun o α => E α o) ∧
      ∀ α, thi_100 (fun o => E α o ≠ derivation_residue_set ((P : ℕ) ^ n) (exists_uniform_adjoint_residual_bound (X α)) o) ≤ τ := by
  obtain ⟨base_point_ideal, hIX⟩ := hX.1
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := Nat.cast_pos.2 P.2.pos
  have parabolic_lie_automorphism_iff_real : ∀ α, (P : ℕ) ^ n ≤ q α := by
    intro α
    have tan_101 : (0 : ℝ) ≤ q α := Nat.cast_nonneg _
    have h1 : τ * q α ≤ q α := by nlinarith
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := (hq α).trans h1
    exact_mod_cast this
  obtain ⟨E, Q, h_le_784, -, hpr⟩ := com_125.uniformization_of_indep_local hX (Z := fun _ : characteristic_locus => ()) ⟨∅, fun _ _ _ => rfl⟩
    (indep_of_disjoint_supports hIX (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _)) parabolic_lie_automorphism_iff_real
  let e : ((α : σ) → ZMod ((P : ℕ) ^ n) × Fin (q α / (P : ℕ) ^ n)) ≃
      ((α : σ) → ZMod ((P : ℕ) ^ n)) × ((α : σ) → Fin (q α / (P : ℕ) ^ n)) :=
    { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
      invFun := fun r α => (r.1 α, r.2 α)
      left_inv := fun r => rfl
      right_inv := fun r => rfl }
  have hE : siegel_uniformization_1 (exi_114 (fun o α => E α o) (fun o α => Q α o)) := FiniteMeasureModels.siegel_uniformization_comp_equiv h_le_784 e
  refine ⟨E, FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hE, fun α => ?_⟩
  have hsub : {o | E α o ≠ derivation_residue_set ((P : ℕ) ^ n) (exists_uniform_adjoint_residual_bound (X α)) o} ⊆
      {o | exists_uniform_adjoint_residual_bound (X α) o ≠ exists_uniform_adjoint_residual_bound (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)} := by
    intro o ho heq
    apply ho
    simp only [derivation_residue_set]
    rw [heq]
    simp only [Ari_102.PrimeLocalAnalysis.exists_uniform_adjoint_residual_bound, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self,
      zero_mul, add_zero]
  have tan_101 : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos (q α))
  calc thi_100 (fun o => E α o ≠ derivation_residue_set ((P : ℕ) ^ n) (exists_uniform_adjoint_residual_bound (X α)) o)
      ≤ thi_100 (fun o => exists_uniform_adjoint_residual_bound (X α) o ≠ exists_uniform_adjoint_residual_bound (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)) :=
        measureReal_mono hsub
    _ ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := hpr α
    _ ≤ τ := by
      rw [div_le_iff₀ tan_101]
      push_cast
      exact hq α

theorem logarithmic_expression_le {N G e Λ : ℝ} (hN : 1 ≤ N) (h_loc_18399 : N ≤ G) (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1)
    (hΛ : (G / e) ^ 20 ≤ Λ) :
    8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / e)) / e ^ 3
      ≤ Λ := by
  set S := N * (G + 2) with hS
  have hS0 : 0 < S := by positivity
  have root_relations : 3 ≤ S := by nlinarith
  have hS2 : S ≤ 2 * G ^ 2 := by
    have h1 : N * (G + 2) ≤ G * (G + 2) := mul_le_mul_of_nonneg_right h_loc_18399 (by linarith)
    nlinarith
  have hx : 0 < 2 * S / e := by positivity
  have h_lt_325 : 0 ≤ Real.log (2 * S / e) := Real.log_nonneg (by rw [le_div_iff₀ he]; nlinarith)
  have hL : Real.log (2 * S / e) ≤ 4 * G ^ 2 / e := by
    have h1 : Real.log (2 * S / e) ≤ 2 * S / e := (Real.log_le_sub_one_of_pos hx).trans (by linarith)
    exact h1.trans (div_le_div_of_nonneg_right (by linarith) he.le)
  have size_le_theta_pow : N ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ (by linarith) h_loc_18399 3
  have hne_106 : 0 ≤ G := by linarith
  have real_log_identity : G ^ 2 ≤ G ^ 5 / e := by
    have h1 : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact h1.trans (le_div_self (by positivity) he he1)
  have hH : N * G + 2000 * N * S * Real.log (2 * S / e) ≤ 16001 * (G ^ 5 / e) := by
    have h1 : N * G ≤ G ^ 2 := by nlinarith
    have h2 : 2000 * N * S * Real.log (2 * S / e) ≤ 2000 * G * (2 * G ^ 2) * (4 * G ^ 2 / e) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h_loc_18399 (by norm_num)) hS2 hS0.le (by positivity)) hL h_lt_325
        (by positivity)
    have h3 : 2000 * G * (2 * G ^ 2) * (4 * G ^ 2 / e) = 16000 * (G ^ 5 / e) := by ring
    linarith
  have h_ne_zero_173 : 0 ≤ N * G + 2000 * N * S * Real.log (2 * S / e) := by positivity
  have hP : 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) ≤
      8 * (2 * G ^ 2) * G ^ 3 * (16001 * (G ^ 5 / e)) :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hS2 (by norm_num)) size_le_theta_pow (by positivity) (by positivity)) hH
      h_ne_zero_173 (by positivity)
  have h_le_7418 : (256016 : ℝ) ≤ G ^ 10 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hG 10)
  have h_le_8048 : e ^ 20 ≤ e ^ 4 := pow_le_pow_of_le_one he.le he1 (by norm_num)
  refine le_trans ?_ hΛ
  calc 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / e ^ 3
      ≤ 8 * (2 * G ^ 2) * G ^ 3 * (16001 * (G ^ 5 / e)) / e ^ 3 :=
        div_le_div_of_nonneg_right hP (by positivity)
    _ = 256016 * G ^ 10 / e ^ 4 := by field_simp; ring
    _ ≤ (G / e) ^ 20 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      calc 256016 * G ^ 10 * e ^ 20 ≤ 256016 * G ^ 10 * e ^ 4 :=
            mul_le_mul_of_nonneg_left h_le_8048 (by positivity)
        _ ≤ G ^ 10 * G ^ 10 * e ^ 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_le_7418 (by positivity)) (by positivity)
        _ = G ^ 20 * e ^ 4 := by ring

theorem ultrascale_error_bounds {S : ℝ} (hS : 100 ≤ S) (j k : ℕ) (hjk : j + 5 ≤ k) : 22 * S * S⁻¹ ^ k ≤ S⁻¹ ^ j := by
  have hS0 : 0 < S := by linarith
  have hu0 : 0 < S⁻¹ := inv_pos.2 hS0
  have hu : S⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hS
  obtain ⟨t, rfl⟩ : ∃ t, k = j + 4 + 1 + t := ⟨k - (j + 5), by omega⟩
  have h_ne_zero_275 : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
  have h4 : S⁻¹ ^ 4 ≤ 100⁻¹ ^ 4 := pow_le_pow_left₀ hu0.le hu 4
  have ht : S⁻¹ ^ t ≤ 1 := pow_le_one₀ hu0.le (hu.trans (by norm_num))
  have hj : 0 ≤ S⁻¹ ^ j := by positivity
  have e1 : 22 * S * S⁻¹ ^ (j + 4 + 1 + t) = 22 * (S * S⁻¹) * S⁻¹ ^ j * S⁻¹ ^ 4 * S⁻¹ ^ t := by ring
  rw [e1, h_ne_zero_275]
  have h_le_3210 : 22 * S⁻¹ ^ 4 ≤ 1 := by nlinarith
  calc 22 * 1 * S⁻¹ ^ j * S⁻¹ ^ 4 * S⁻¹ ^ t ≤ 22 * 1 * S⁻¹ ^ j * S⁻¹ ^ 4 * 1 := by gcongr
    _ = S⁻¹ ^ j * (22 * S⁻¹ ^ 4) := by ring
    _ ≤ S⁻¹ ^ j * 1 := mul_le_mul_of_nonneg_left h_le_3210 hj
    _ = S⁻¹ ^ j := mul_one _

end PolynomialVariable

theorem finite_residue_family_estimate_2 {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {S G : ℝ} (hreg : UltrafilterScale sc.ω S G) (hST : S ≤ sc.T)
    (h_lt_141 : sc.e ≤ S⁻¹ ^ 14) (h_le_5070 : sc.τ ≤ local_component_lifting S) {σ : Type} [Fintype σ]
    [DecidableEq σ] [Nonempty σ] {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : EncodingSizeBounds sc.ω S sc.n q)
    {a : σ → ℕ → ℝ → ℝ≥0} (ha : prime_family_estimate sc.ω S sc.n fun _ => a) (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α))
    {R D ε : ℝ} (hR : R ≤ S ^ 7) (hD : D ≤ G) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (h : w.uniform_pair_approximation J R D ε)
    {c₀ : ℝ≥0} (hc₀ : (c₀ : ℝ) = (Fintype.card σ : ℝ) ^ (-(1 / 2 : ℝ))) :
    w.BaseChangeCompatibility sc.ω S sc.n (fun _ α => c₀ • a α) q (c₀ * D) (ε + 1 / S) := by
  classical
  intro X hX
  have hS : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have h_le_7064 : (Fintype.card σ : ℝ) ≤ S := ha.2.1
  have hN1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have hep := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 := sc.linear_count_le_log_cube.trans (by rw [div_le_one (by linarith)]; linarith)
  have hτ1 : sc.τ ≤ 1 := sc.tau_eq_1.trans
    (pow_le_one₀ (div_nonneg hep.le (by linarith)) ((div_le_self hep.le (by linarith)).trans he1))
  have h_loc_17262 : sc.τ ≤ 4 * local_component_lifting S := by
    have : 0 ≤ com_125.local_component_lifting S := by unfold com_125.local_component_lifting; positivity
    linarith
  have h_loc_2770 : ∀ α, siegel_uniformization_1 (X α) := com_125.siegel_uniformization_coordinate_3 hX
  have h_le_5846 : (0 : ℝ) ≤ c₀ := c₀.2
  have h_loc_8933 : (c₀ : ℝ) ≤ 1 := by
    rw [hc₀]; exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have h_loc_4865 : (c₀ : ℝ) * Real.sqrt (Fintype.card σ) = 1 := by
    rw [hc₀, Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]; norm_num
  obtain ⟨y, hy, hyx⟩ := h X hX
  have hyr : IsRat w.d (c₀ • y) (c₀ * R) (c₀ * D) := hy.smul w.exists_bihomogeneous_coordinates c₀
  have hst : prime_family_estimate sc.ω S sc.n fun (_ : Nat.Primes) α => c₀ • a α := by
    refine ⟨fun P _ => ⟨fun α => (J α).concatenate_intervals.smul c₀, fun α m μ => ?_⟩, ha.2.1, ha.2.2⟩
    have h1 : ((a α m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast (J α).le_one m μ
    have h2 : (0 : ℝ) ≤ a α m μ := (a α m μ).2
    show ((c₀ * a α m μ : ℝ≥0) : ℝ) ≤ S
    push_cast
    nlinarith
  have ht := com_125.uniformization_of_encoding_bounds (by linarith) hst hq hX
  have hex : ∀ P : Nat.Primes, ∃ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), P ∈ sc.ω.S →
      siegel_uniformization_1 (fun o α => E α o) ∧ ∀ α, thi_100 (fun o => E α o ≠ derivation_residue_set ((P : ℕ) ^ sc.n) (exists_uniform_adjoint_residual_bound (X α)) o) ≤ sc.τ := by
    intro P
    by_cases hP : P ∈ sc.ω.S
    · have h_loc_19448 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
      have hq' : ∀ α, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ * q α := by
        intro α
        have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_19448 _
        have h2 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h1
        have h3 := (J α).hat
        linarith
      obtain ⟨E, number_field_polynomial_4, double_block_equiv_1⟩ := PolynomialVariable.residue_value_ne_base hX P sc.n hτ1 hq'
      exact ⟨E, fun _ => ⟨number_field_polynomial_4, double_block_equiv_1⟩⟩
    · exact ⟨fun _ _ => 0, fun h' => absurd h' hP⟩
  choose E hE using hex
  have h_loc_189 := (w.finite_weighted_fiber_bound Finset.univ (le_of_eq Finset.card_univ) Fintype.card_pos
    (fun α => (J α).Y (X α)) (fun _ => 1) sc.ω (fun α _ => (J α).mean _ (h_loc_2770 α))
    (fun α _ => (J α).approx _ (h_loc_2770 α)) (fun _ _ => le_rfl) (by linarith) (by linarith) hep he1 hep rfl
    (PolynomialVariable.logarithmic_expression_le hN1 (by linarith) (by linarith) hep he1 sc.bound_trans_eq)).2
  simp only [one_smul] at h_loc_189
  have h_loc_15201 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset (ω := sc.ω) Finset.univ (fun _ => sc.e)
    (fun α P => ∀ E' : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), modular_event_bound sc.τ E' (exists_uniform_adjoint_residual_bound (X α)) →
      dist (w.A.map_105 P ((J α).Y (X α))) (w.con_100 P sc.n (a α) E') ≤ sc.e)
    fun α _ => (J α).names (X α) (h_loc_2770 α)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h_loc_15201
  have hRS : (c₀ : ℝ) * R ≤ S ^ 7 := by
    rcases le_total 0 R with hlo_118 | hlo_118
    · calc (c₀ : ℝ) * R ≤ 1 * R := mul_le_mul_of_nonneg_right h_loc_8933 hlo_118
        _ = R := one_mul R
        _ ≤ S ^ 7 := hR
    · have h1 : (c₀ : ℝ) * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_le_5846 hlo_118
      have h2 : (0 : ℝ) ≤ S ^ 7 := by positivity
      linarith
  have h_loc_5346 : (Fintype.card σ + 1 : ℝ) * sc.e ≤ 22 * S * S⁻¹ ^ 14 :=
    mul_le_mul (by linarith) h_lt_141 hep.le (by positivity)
  have h_loc_8345 : (21 * Fintype.card σ + 1 : ℝ) * sc.e ≤ 22 * S * S⁻¹ ^ 14 :=
    mul_le_mul (by linarith) h_lt_141 hep.le (by positivity)
  have h_loc_13512 : (Fintype.card σ : ℝ) * sc.e + sc.e ≤ S⁻¹ ^ 9 := by
    have h1 := PolynomialVariable.ultrascale_error_bounds hS 9 14 (by norm_num)
    have e1 : (Fintype.card σ + 1 : ℝ) * sc.e = Fintype.card σ * sc.e + sc.e := by ring
    linarith
  have h_loc_18716 : 20 * (Fintype.card σ : ℝ) * sc.e + sc.e + Fintype.card σ * sc.e ≤ S⁻¹ ^ 2 := by
    have h1 := PolynomialVariable.ultrascale_error_bounds hS 2 14 (by norm_num)
    have e1 : (21 * Fintype.card σ + 1 : ℝ) * sc.e = 20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e := by
      ring
    linarith
  refine w.rational_scale_sum_estimate hreg ht hyr hRS E (fun P hP => ⟨(hE P hP).1, fun α => ((hE P hP).2 α).trans h_loc_17262⟩)
    (g := fun _ => ε) (fun _ => hε) (e := ε) (by linarith) (indexed_polynomial_family_parameter_condition.weighted_prime_sum_le (ω := sc.ω) fun _ _ => le_rfl) ?_
  refine indexed_polynomial_family_parameter_condition.hol_101.mono (ω := sc.ω) (indexed_polynomial_family_parameter_condition.hol_101.eve_100 (ω := sc.ω) h_loc_15201 h_loc_189) h_loc_13512 ?_
  rintro P hP ⟨hn, hm⟩
  have h_loc_5202 := hE P hP
  have h_loc_10509 := com_125.uniformization_coord h_loc_5202.1
  have hyx' : dist y (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (J α).Y (X α)) ≤ ε * Real.sqrt (Fintype.card σ) := hyx
  have hsum : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.A.map_105 P ((J α).Y (X α)))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (a α) (E P α)) ≤ Fintype.card σ * sc.e := by
    refine (dist_finset_sum_le_sum_dist_1 _ _ _).trans ?_
    calc ∑ α, dist (w.A.map_105 P ((J α).Y (X α))) (w.con_100 P sc.n (a α) (E P α)) ≤ ∑ _α : σ, sc.e :=
          Finset.sum_le_sum fun α _ => hn α (Finset.mem_univ _) (E P α) ⟨h_loc_10509 α, h_loc_5202.2 α⟩
      _ = Fintype.card σ * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hlo_102 : dist (w.A.map_105 P y) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (a α) (E P α)) ≤
      ε * Real.sqrt (Fintype.card σ) + (20 * Fintype.card σ * sc.e + sc.e) + Fintype.card σ * sc.e :=
    (dist_triangle4 _ (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (J α).Y (X α)))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.A.map_105 P ((J α).Y (X α))) _).trans
      (add_le_add (add_le_add ((Ari_102.PrimeLocalAnalysis.dist_map_to_residue_field_le P y _).trans hyx') hm) hsum)
  have height_bound_scaled_monomial : w.homogeneous_mem_span_of_degree_gt P sc.n (fun α => c₀ • a α) (E P) =
      c₀ • prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (a α) (E P α) := by
    unfold com_125.FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt
    rw [smul_finset_sum]
    congr 1
    funext α
    exact w.cone_smul_coeff P (J α).concatenate_intervals c₀ (h_loc_10509 α)
  show dist (w.A.map_105 P (c₀ • y)) (w.homogeneous_mem_span_of_degree_gt P sc.n (fun α => c₀ • a α) (E P)) ≤ ε + S⁻¹ ^ 2
  rw [Ari_102.DenseRationalPlaceSystem.map_to_residue_field_smul_2, height_bound_scaled_monomial, Ari_102.MetricCone.dist_smul_smul]
  have h_ne_zero_368 : 0 ≤ 20 * (Fintype.card σ : ℝ) * sc.e + sc.e + Fintype.card σ * sc.e := by positivity
  have h_loc_14553 : (c₀ : ℝ) * (20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e) ≤
      20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e := mul_le_of_le_one_left h_ne_zero_368 h_loc_8933
  calc (c₀ : ℝ) * dist (w.A.map_105 P y) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (a α) (E P α))
      ≤ c₀ * (ε * Real.sqrt (Fintype.card σ) + (20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e)) := by
        refine mul_le_mul_of_nonneg_left ?_ h_le_5846
        linarith
    _ = ε * (c₀ * Real.sqrt (Fintype.card σ)) +
          c₀ * (20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e) := by ring
    _ ≤ ε + S⁻¹ ^ 2 := by rw [h_loc_4865]; linarith

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
