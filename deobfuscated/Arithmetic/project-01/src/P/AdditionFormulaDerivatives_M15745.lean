import P.ExistsIntegralLiftOfInteger_M40516

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.F.AnalyticConcatenation

noncomputable section

open Filter Topology

def combine_elimination_data {ℓ : ℕ} (π h_arg_4792 : HomogeneousEliminationData ℓ) : HomogeneousEliminationData ℓ where
  r := π.r + h_arg_4792.r
  p := π.p + h_arg_4792.p
  lam := fun m => Fin.append (π.lam m) (h_arg_4792.lam m)
  c := fun m => Fin.append (π.c m) (h_arg_4792.c m)
  κ := Fin.append π.κ h_arg_4792.κ
  map_c_four_cube_ne_c_six_sq := fun m j => by
    induction j using Fin.addCases with
    | left i => simpa using π.map_c_four_cube_ne_c_six_sq m i
    | right i => simpa using h_arg_4792.map_c_four_cube_ne_c_six_sq m i
  tendsto_lambda_at_top := by
    rw [tendsto_pi_nhds]
    intro j
    induction j using Fin.addCases with
    | left i => simpa using (tendsto_pi_nhds.1 π.tendsto_lambda_at_top i)
    | right i => simpa using (tendsto_pi_nhds.1 h_arg_4792.tendsto_lambda_at_top i)

theorem combine_elimination_data_lam {ℓ : ℕ} (π h_arg_4792 : HomogeneousEliminationData ℓ) (m : ℕ) :
    (combine_elimination_data π h_arg_4792).lam m = Fin.append (π.lam m) (h_arg_4792.lam m) := rfl

theorem homogeneous_elimination_comparison {ℓ : ℕ} (π h_arg_4792 : HomogeneousEliminationData ℓ) (m : ℕ) (E : Fin ℓ → ℂ) :
    (combine_elimination_data π h_arg_4792).exists_fixed_tripotent_of_idempotent m E = Fin.append (π.exists_fixed_tripotent_of_idempotent m E) (h_arg_4792.exists_fixed_tripotent_of_idempotent m E) := by
  funext j
  induction j using Fin.addCases with
  | left i => simp [HomogeneousEliminationData.exists_fixed_tripotent_of_idempotent, combine_elimination_data]
  | right i => simp [HomogeneousEliminationData.exists_fixed_tripotent_of_idempotent, combine_elimination_data]

def combined_projection_left (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →ₗ[ℂ]
      ((Fin r1 → ℂ) × (Fin p1 → ℂ) × (Fin N → ℂ)) where
  toFun w := (fun i => w.1 (Fin.castAdd r2 i), fun j => w.2.1 (Fin.castAdd p2 j), w.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def combined_projection_right (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →ₗ[ℂ]
      ((Fin r2 → ℂ) × (Fin p2 → ℂ) × (Fin N → ℂ)) where
  toFun w := (fun i => w.1 (Fin.natAdd r1 i), fun j => w.2.1 (Fin.natAdd p1 j), w.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def block_projection_1 (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →L[ℂ]
      ((Fin r1 → ℂ) × (Fin p1 → ℂ) × (Fin N → ℂ)) :=
  ⟨combined_projection_left r1 r2 p1 p2 N, (combined_projection_left r1 r2 p1 p2 N).continuous_of_finiteDimensional⟩

def project_tail_blocks (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →L[ℂ]
      ((Fin r2 → ℂ) × (Fin p2 → ℂ) × (Fin N → ℂ)) :=
  ⟨combined_projection_right r1 r2 p1 p2 N, (combined_projection_right r1 r2 p1 p2 N).continuous_of_finiteDimensional⟩

theorem restrict_product_coordinates (r1 r2 p1 p2 N : ℕ) (w : (Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) :
    block_projection_1 r1 r2 p1 p2 N w =
      (fun i => w.1 (Fin.castAdd r2 i), fun j => w.2.1 (Fin.castAdd p2 j), w.2.2) := rfl

theorem right_blocks_apply (r1 r2 p1 p2 N : ℕ) (w : (Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) :
    project_tail_blocks r1 r2 p1 p2 N w =
      (fun i => w.1 (Fin.natAdd r1 i), fun j => w.2.1 (Fin.natAdd p1 j), w.2.2) := rfl

theorem left_projection_combined_argument {N ℓ : ℕ} (π h_arg_4792 : HomogeneousEliminationData ℓ) (m : ℕ) (y : X N ℓ) :
    block_projection_1 π.r h_arg_4792.r π.p h_arg_4792.p N ((combine_elimination_data π h_arg_4792).arg m y) = π.arg m y := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    exact Fin.append_left (π.lam m) (h_arg_4792.lam m) i
  · funext i
    show (combine_elimination_data π h_arg_4792).exists_fixed_tripotent_of_idempotent m y.2 (Fin.castAdd h_arg_4792.p i) = π.exists_fixed_tripotent_of_idempotent m y.2 i
    rw [homogeneous_elimination_comparison]
    exact Fin.append_left _ _ i

theorem right_projection_combined_argument {N ℓ : ℕ} (π h_arg_4792 : HomogeneousEliminationData ℓ) (m : ℕ) (y : X N ℓ) :
    project_tail_blocks π.r h_arg_4792.r π.p h_arg_4792.p N ((combine_elimination_data π h_arg_4792).arg m y) = h_arg_4792.arg m y := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    exact Fin.append_right (π.lam m) (h_arg_4792.lam m) i
  · funext i
    show (combine_elimination_data π h_arg_4792).exists_fixed_tripotent_of_idempotent m y.2 (Fin.natAdd π.p i) = h_arg_4792.exists_fixed_tripotent_of_idempotent m y.2 i
    rw [homogeneous_elimination_comparison]
    exact Fin.append_right _ _ i

theorem combined_elimination_range_sequence {N ℓ : ℕ} (T : ℕ → ℝ) (S : UltrafilterSpecialization N ℓ) (π h_arg_4792 : HomogeneousEliminationData ℓ) (h1 : SmallRangeSequence T π S)
    (h2 : SmallRangeSequence T h_arg_4792 S) : SmallRangeSequence T (combine_elimination_data π h_arg_4792) S := by
  intro C
  filter_upwards [h1 C, h2 C] with m hm1 par_101 x hx
  have a := hm1 x hx
  have b := par_101 x hx
  rw [homogeneous_elimination_comparison]
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans a)).2 fun j => ?_
  induction j using Fin.addCases with
  | left i => rw [Fin.append_left]; exact (norm_le_pi_norm _ i).trans a
  | right i => rw [Fin.append_right]; exact (norm_le_pi_norm _ i).trans b

theorem combined_elimination_chain_conditions {N ℓ s : ℕ} (T : ℕ → ℝ) (S : UltrafilterSpecialization N ℓ) (π h_arg_4792 : HomogeneousEliminationData ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (hT : LaurentChainConditions T S s π A P) (h_finite_2 : SmallRangeSequence T h_arg_4792 S) :
    LaurentChainConditions T S s (combine_elimination_data π h_arg_4792) A (fun j w => P j (block_projection_1 π.r h_arg_4792.r π.p h_arg_4792.p N w)) := by
  obtain ⟨hsN, hA, hP⟩ := hT
  refine ⟨hsN, combined_elimination_range_sequence T S π h_arg_4792 hA h_finite_2, fun j => ?_⟩
  obtain ⟨han, h_linIndep_45, hnd, hon⟩ := hP j
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : AnalyticAt ℂ (P j) (block_projection_1 π.r h_arg_4792.r π.p h_arg_4792.p N 0) := by rw [map_zero]; exact han
    exact h0.comp ((block_projection_1 π.r h_arg_4792.r π.p h_arg_4792.p N).analyticAt 0)
  · have ht : Tendsto (block_projection_1 π.r h_arg_4792.r π.p h_arg_4792.p N) (𝓝 0) (𝓝 0) := by
      simpa using (block_projection_1 π.r h_arg_4792.r π.p h_arg_4792.p N).continuous.tendsto 0
    refine (ht.eventually h_linIndep_45).mono fun w hw => ?_
    simp only [restrict_product_coordinates] at hw ⊢
    exact hw
  · intro h
    apply hnd
    refine h.mono fun u hu => ?_
    exact hu
  · refine hon.mono fun m hm x hx => ?_
    obtain ⟨h1, h2⟩ := hm x hx
    have h_loc_9650 := left_projection_combined_argument (N := N) π h_arg_4792 m x
    refine ⟨by beta_reduce; rw [h_loc_9650]; exact h1, ?_⟩
    have hd : DifferentiableAt ℂ (P j) (π.arg m x) := by
      by_contra h_loc_135
      exact h2 (by rw [fderiv_zero_of_not_differentiableAt h_loc_135]; rfl)
    have hg : HasFDerivAt (P j) (fderiv ℂ (P j) (π.arg m x))
        (block_projection_1 π.r h_arg_4792.r π.p h_arg_4792.p N ((combine_elimination_data π h_arg_4792).arg m x)) := h_loc_9650 ▸ hd.hasFDerivAt
    have hh := (hg.comp ((combine_elimination_data π h_arg_4792).arg m x) (block_projection_1 π.r h_arg_4792.r π.p h_arg_4792.p N).hasFDerivAt).fderiv
    intro h0
    apply h2
    have wed_100 := congrArg (fun L => L ((0, 0, A.symm (period_pairing_sequence N j)) : (combine_elimination_data π h_arg_4792).W N)) hh
    exact wed_100.symm.trans h0

theorem base_of_compatible_transform {N ℓ : ℕ} {T : ℕ → ℝ} {S S' : UltrafilterSpecialization N ℓ} (h : Base T S) (hs : presentation_transform_compatible S' S) :
    Base T S' := by
  obtain ⟨η, hη, h⟩ := h
  exact ⟨η, hη, power_series_condition_restrict h hs⟩

theorem laurent_chain_conditions_of_compatible {N ℓ s : ℕ} {T : ℕ → ℝ} {S S' : UltrafilterSpecialization N ℓ} {π : HomogeneousEliminationData ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    (h : LaurentChainConditions T S s π A P) (hs : presentation_transform_compatible S' S) : LaurentChainConditions T S' s π A P := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, fun C => power_series_condition_restrict (h2 C) hs,
    fun j => ⟨(h3 j).1, (h3 j).2.1, (h3 j).2.2.1, power_series_condition_restrict (h3 j).2.2.2 hs⟩⟩

theorem continuous_arg {N ℓ : ℕ} (π : HomogeneousEliminationData ℓ) (m : ℕ) :
    Continuous fun y : X N ℓ => π.arg m y := by
  have h_loc_6260 : Continuous fun E : Fin ℓ → ℂ => π.exists_fixed_tripotent_of_idempotent m E := by
    refine continuous_pi fun j => ?_
    simp only [HomogeneousEliminationData.exists_fixed_tripotent_of_idempotent, eval_product_coeff_relation]
    fun_prop
  exact continuous_const.prodMk ((h_loc_6260.comp continuous_snd).prodMk continuous_fst)

theorem specialization_of_eventually_local {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T IrreducibleChartCriterion atTop) (S : UltrafilterSpecialization N ℓ) (π : HomogeneousEliminationData ℓ)
    (Q : π.W N → Prop) (hB : Base T S) (hA : SmallRangeSequence T π S) (hQ : ∀ᶠ w in 𝓝 (0 : π.W N), Q w) :
    power_series_evaluation_condition S (fun m x => ∀ᶠ y in 𝓝 x, Q (π.arg m y)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  obtain ⟨η, hη, h_arg_3574⟩ := hB
  have h1 : ∀ᶠ m in IrreducibleChartCriterion, ‖π.lam m‖ < ε := by
    simpa [dist_zero_right] using Metric.tendsto_nhds.1 π.tendsto_lambda_at_top ε hε
  have h2 : ∀ᶠ m in IrreducibleChartCriterion, T m ^ (-η) < ε :=
    (tendsto_order.1 ((tendsto_rpow_neg_atTop hη).comp hT)).2 ε hε
  have h3 : ∀ᶠ m in IrreducibleChartCriterion, T m ^ (-(1 : ℝ)) < ε :=
    (tendsto_order.1 ((tendsto_rpow_neg_atTop one_pos).comp hT)).2 ε hε
  filter_upwards [h1, h2, h3, h_arg_3574, hA 1] with m hm1 par_101 thr_100 h_le_1907 h_loc_9908 x hx
  have hx0 : π.arg m x ∈ Metric.ball (0 : π.W N) ε := by
    rw [mem_ball_zero_iff]
    simp only [HomogeneousEliminationData.arg, Prod.norm_mk]
    exact max_lt hm1 (max_lt ((h_loc_9908 x hx).trans_lt thr_100) ((h_le_1907 x hx).trans_lt par_101))
  exact Filter.mem_of_superset ((continuous_arg π m).continuousAt.preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds hx0)) fun y hy => hball _ hy

theorem addition_formula_derivatives {Y : Type} [TopologicalSpace Y] (x : Y) (Z : Set Y) (d : ℕ) (g : Fin d → Y → ℂ)
    (F : Y → ℂ)
    (local_valuation_transfer_of_variable_family : ∀ᶠ y in 𝓝[Z] x, F y ^ d + ∑ i, g i y * F y ^ (i : ℕ) = 0)
    (hfr : ∃ᶠ y in 𝓝[Z] x, F y ≠ 0) (hF0 : F x = 0) (hFc : ContinuousAt F x)
    (mem_bot_of_is_algebraic : ∀ i, ContinuousAt (g i) x) :
    ∃ i : Fin d, g i x = 0 ∧ ∃ᶠ y in 𝓝 x, g i y ≠ 0 := by
  classical
  let G : ℕ → Y → ℂ := fun i y => if h : i < d then g ⟨i, h⟩ y else 1
  have h_loc_19712 : ∀ y, G d y = 1 := fun y => by simp [G]
  have hco_100 : ∀ i, ContinuousAt (G i) x := by
    intro i
    by_cases h : i < d
    · simpa [G, h] using mem_bot_of_is_algebraic ⟨i, h⟩
    · simpa [G, h] using (continuousAt_const : ContinuousAt (fun _ : Y => (1 : ℂ)) x)
  have hsum : ∀ y, F y ^ d + ∑ i, g i y * F y ^ (i : ℕ) =
      ∑ i ∈ Finset.range (d + 1), G i y * F y ^ i := by
    intro y
    rw [Finset.sum_range_succ, h_loc_19712, one_mul, add_comm]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [G, i.isLt]
  have h_loc_23386 : ¬ (G d =ᶠ[𝓝 x] fun _ => 0) := fun h => by
    have := h.self_of_nhds
    simp [h_loc_19712] at this
  have hex : ∃ i, ¬ (G i =ᶠ[𝓝 x] fun _ => 0) := ⟨d, h_loc_23386⟩
  obtain ⟨e, he, hlt⟩ : ∃ e, ¬ (G e =ᶠ[𝓝 x] fun _ => 0) ∧ ∀ i < e, G i =ᶠ[𝓝 x] fun _ => 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.1 (Nat.find_min hex hi)⟩
  have hed : e ≤ d := by
    by_contra h
    exact h_loc_23386 (hlt d (not_le.1 h))
  let H : Y → ℂ := fun y => ∑ k ∈ Finset.range (d + 1 - e), G (e + k) y * F y ^ k
  have h_exists_106 : ∃ᶠ y in 𝓝[Z] x, H y = 0 := by
    have hz : ∀ᶠ y in 𝓝[Z] x, ∀ i ∈ Finset.range e, G i y = 0 :=
      (Filter.eventually_all_finset _).2 fun i hi =>
        ((hlt i (Finset.mem_range.1 hi)).filter_mono nhdsWithin_le_nhds).mono fun y hy => hy
    refine hfr.mp ((local_valuation_transfer_of_variable_family.and hz).mono fun y h12 eva_108 => ?_)
    obtain ⟨h1, h2⟩ := h12
    rw [hsum] at h1
    have hsplit : d + 1 = e + (d + 1 - e) := by omega
    rw [hsplit, Finset.sum_range_add,
      Finset.sum_eq_zero (fun i hi => by rw [h2 i hi, zero_mul]), zero_add] at h1
    have h3 : F y ^ e * H y = 0 := by
      rw [← h1]
      simp only [H, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ eva_108)
  have h_loc_1738 : ContinuousAt H x := by
    show Tendsto (fun y => ∑ k ∈ Finset.range (d + 1 - e), G (e + k) y * F y ^ k) (𝓝 x)
      (𝓝 (∑ k ∈ Finset.range (d + 1 - e), G (e + k) x * F x ^ k))
    exact tendsto_finsetSum _ fun k _ => (hco_100 (e + k)).mul (hFc.pow k)
  have h_loc_17913 : H x = G e x := by
    have h4 : d + 1 - e = (d - e) + 1 := by omega
    simp only [H]
    rw [h4, Finset.sum_range_succ']
    simp [hF0]
  have h_loc_10555 : G e x = 0 := by
    by_contra eva_108
    have exi_115 : ∀ᶠ y in 𝓝 x, H y ≠ 0 := h_loc_1738.eventually_ne (by rw [h_loc_17913]; exact eva_108)
    obtain ⟨y, hy1, hy2⟩ := (h_exists_106.and_eventually (exi_115.filter_mono nhdsWithin_le_nhds)).exists
    exact hy2 hy1
  have h_lt_246 : e < d := by
    rcases lt_or_eq_of_le hed with h | h
    · exact h
    · exfalso
      rw [h, h_loc_19712] at h_loc_10555
      exact one_ne_zero h_loc_10555
  have hG : G e = g ⟨e, h_lt_246⟩ := by
    funext y
    simp [G, h_lt_246]
  refine ⟨⟨e, h_lt_246⟩, ?_, ?_⟩
  · rw [← hG]; exact h_loc_10555
  · rw [← hG]
    exact Filter.not_eventually.1 he

theorem exists_compatible_presentation_transform {α : Type} (T : ℕ → ℝ) (hT : Tendsto T IrreducibleChartCriterion atTop) (S : analytic_index_family α) (d : ℕ)
    (Q : ℕ → α → Fin d → Prop) (hS : ContainsSpecialLinear_1 T S) (hQ : power_series_evaluation_condition S (fun m x => ∃ i, Q m x i)) :
    ∃ i : Fin d, ∃ S' : analytic_index_family α, presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧ power_series_evaluation_condition S' (fun m x => Q m x i) := by
  classical
  obtain ⟨η, hη, h_le_6695⟩ := hS
  let finite_index_type_3 : Fin d → analytic_index_family α := fun i m => (S m).filter (fun x => Q m x i)
  have pol_110 : ∀ᶠ m in IrreducibleChartCriterion, 1 ≤ T m := hT.eventually_ge_atTop 1
  have h_loc_10579 : ∀ᶠ m in IrreducibleChartCriterion, (d : ℝ) ≤ T m ^ (η / 2) :=
    ((tendsto_rpow_atTop (by positivity : 0 < η / 2)).comp hT).eventually_ge_atTop _
  have hcov : ∀ᶠ m in IrreducibleChartCriterion, ∃ i, (S m).card ≤ d * (finite_index_type_3 i m).card := by
    filter_upwards [hQ, h_le_6695, pol_110] with m hm h_loc_5414 hm1
    have hpos : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
    have hcard : (0 : ℝ) < (S m).card := hpos.trans_le h_loc_5414
    have eva_108 : (S m).Nonempty := Finset.card_pos.1 (by exact_mod_cast hcard)
    obtain ⟨x, hx⟩ := eva_108
    obtain ⟨i0, -⟩ := hm x hx
    have hsub : S m ⊆ Finset.univ.biUnion (fun i => finite_index_type_3 i m) := by
      intro y hy
      obtain ⟨i, hi⟩ := hm y hy
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hy, hi⟩⟩
    have hle : (S m).card ≤ ∑ i, (finite_index_type_3 i m).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h_loc_10168 : ∑ _i : Fin d, (S m).card ≤ ∑ i : Fin d, d * (finite_index_type_3 i m).card := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
      exact Nat.mul_le_mul_left d hle
    obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le ⟨i0, Finset.mem_univ _⟩ h_loc_10168
    exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ : ∃ i, ∀ᶠ m in IrreducibleChartCriterion, (S m).card ≤ d * (finite_index_type_3 i m).card := by
    by_contra hcon
    have h_le_4739 : ∀ i, ¬ ∀ᶠ m in IrreducibleChartCriterion, (S m).card ≤ d * (finite_index_type_3 i m).card := fun i h => hcon ⟨i, h⟩
    have szp_100 : ∀ᶠ m in IrreducibleChartCriterion, ∀ i, ¬ ((S m).card ≤ d * (finite_index_type_3 i m).card) := by
      rw [Filter.eventually_all]
      intro i
      exact (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 (h_le_4739 i)
    obtain ⟨m, hm1, par_101⟩ := (hcov.and szp_100).exists
    obtain ⟨i, hi⟩ := hm1
    exact par_101 i hi
  refine ⟨i, finite_index_type_3 i, fun m => Finset.filter_subset _ _, ⟨η / 2, by positivity, ?_⟩,
    Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.1 hx).2⟩
  filter_upwards [hi, h_le_6695, pol_110, h_loc_10579] with m h1 h2 h3 h4
  have hpos : 0 < T m ^ (η / 2) := Real.rpow_pos_of_pos (by linarith) _
  have hsq : T m ^ η = T m ^ (η / 2) * T m ^ (η / 2) := by
    rw [← Real.rpow_add (by linarith)]
    congr 1
    ring
  have h_loc_21736 : ((S m).card : ℝ) ≤ d * (finite_index_type_3 i m).card := by exact_mod_cast h1
  have h5 : T m ^ (η / 2) * T m ^ (η / 2) ≤ T m ^ (η / 2) * (finite_index_type_3 i m).card :=
    calc T m ^ (η / 2) * T m ^ (η / 2) = T m ^ η := hsq.symm
      _ ≤ (S m).card := h2
      _ ≤ d * (finite_index_type_3 i m).card := h_loc_21736
      _ ≤ T m ^ (η / 2) * (finite_index_type_3 i m).card := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)
  exact le_of_mul_le_mul_left h5 hpos

theorem analytic_polynomial_extension_condition_1 : AnalyticFieldExtensions_1.F.analytic_polynomial_condition_8 := by
  intro h_arg_8925 h_arg_7362 h_arg_322 h_loc_3396 h_arg_13570 h_arg_7216 N ℓ s T hT S π A P f contains_special_linear_2 h_exists_155 h_loc_8193 hf h_mem_1067
  obtain ⟨h_arg_4792, h_loc_7092, h_finite_2, h_loc_7081, γ, hγ, h_loc_4793⟩ := hf
  have h_loc_7417 := combined_elimination_chain_conditions T S π h_arg_4792 A P h_loc_8193 h_finite_2
  have h_loc_13737 : SmallRangeSequence T (combine_elimination_data π h_arg_4792) S := h_loc_7417.2.1
  have h_analytic_55 : AnalyticAt ℂ (fun w : (combine_elimination_data π h_arg_4792).W N => h_loc_7092 (project_tail_blocks π.r h_arg_4792.r π.p h_arg_4792.p N w)) 0 := by
    have h0 : AnalyticAt ℂ h_loc_7092 (project_tail_blocks π.r h_arg_4792.r π.p h_arg_4792.p N 0) := by rw [map_zero]; exact h_loc_7081
    exact h0.comp ((project_tail_blocks π.r h_arg_4792.r π.p h_arg_4792.p N).analyticAt 0)
  obtain ⟨d, c, hc, local_valuation_transfer_of_variable_family⟩ := h_arg_322 _ _ _ _ A _
    ⟨h_loc_7417.1, fun j => ⟨(h_loc_7417.2.2 j).1, (h_loc_7417.2.2 j).2.1, (h_loc_7417.2.2 j).2.2.1⟩⟩ _ h_analytic_55
  have exists_ad_nilpotent_eigenvector_of_row_pairings : power_series_evaluation_condition S (fun m x => ∃ i : Fin d, c i ((combine_elimination_data π h_arg_4792).arg m x) = 0 ∧
      ∃ᶠ y in 𝓝 x, c i ((combine_elimination_data π h_arg_4792).arg m y) ≠ 0) := by
    have e1 := specialization_of_eventually_local T hT S (combine_elimination_data π h_arg_4792) _ h_exists_155 h_loc_13737 local_valuation_transfer_of_variable_family
    have e2 := specialization_of_eventually_local T hT S (combine_elimination_data π h_arg_4792)
      (fun w => (∀ i, AnalyticAt ℂ (c i) w) ∧
        AnalyticAt ℂ (fun w : (combine_elimination_data π h_arg_4792).W N => h_loc_7092 (project_tail_blocks π.r h_arg_4792.r π.p h_arg_4792.p N w)) w) h_exists_155 h_loc_13737
      ((Filter.eventually_all.2 fun i => (hc i).1.eventually_analyticAt).and
        h_analytic_55.eventually_analyticAt)
    filter_upwards [e1, e2, h_loc_4793, h_mem_1067] with m h1 h2 h3 h4 x hx
    obtain ⟨hfx, hfr⟩ := h4 x hx
    have hrep := h3 x hx
    obtain ⟨h_arg_11103, h_arg_1260⟩ := (h2 x hx).self_of_nhds
    have hca := (continuous_arg (N := N) (combine_elimination_data π h_arg_4792) m).continuousAt (x := x)
    refine addition_formula_derivatives x (integral_matrix_candidates π P m) d (fun i y => c i ((combine_elimination_data π h_arg_4792).arg m y))
      (fun y => h_loc_7092 (project_tail_blocks π.r h_arg_4792.r π.p h_arg_4792.p N ((combine_elimination_data π h_arg_4792).arg m y))) ?_ ?_ ?_ ?_ ?_
    · rw [eventually_nhdsWithin_iff]
      filter_upwards [h1 x hx] with y hy h_loc_17408
      have h_loc_9383 : ∀ j, P j (π.arg m y) = 0 := h_loc_17408
      exact hy fun j => by
        show P j (block_projection_1 π.r h_arg_4792.r π.p h_arg_4792.p N ((combine_elimination_data π h_arg_4792).arg m y)) = 0
        rw [left_projection_combined_argument]
        exact h_loc_9383 j
    · have h_loc_13598 : ∀ᶠ y in 𝓝[integral_matrix_candidates π P m] x,
          f m y = γ m * h_loc_7092 (project_tail_blocks π.r h_arg_4792.r π.p h_arg_4792.p N ((combine_elimination_data π h_arg_4792).arg m y)) :=
        (hrep.filter_mono nhdsWithin_le_nhds).mono fun y hy => by rw [hy, right_projection_combined_argument]
      exact hfr.mp (h_loc_13598.mono fun y hy eva_108 h0 => eva_108 (by rw [hy, h0, mul_zero]))
    · have h := hrep.eq_of_nhds
      rw [hfx] at h
      show h_loc_7092 (project_tail_blocks π.r h_arg_4792.r π.p h_arg_4792.p N ((combine_elimination_data π h_arg_4792).arg m x)) = 0
      rw [right_projection_combined_argument]
      exact (mul_eq_zero.1 h.symm).resolve_left (hγ m)
    · exact h_arg_1260.continuousAt.comp hca
    · exact fun i => (h_arg_11103 i).continuousAt.comp hca
  obtain ⟨i, S', hsub, h_loc_13464, h_loc_11025⟩ := exists_compatible_presentation_transform T hT S d _ contains_special_linear_2 exists_ad_nilpotent_eigenvector_of_row_pairings
  obtain ⟨S'', h_arg_3969, h_arg_6762, hres⟩ := h_loc_3396 h_arg_13570 N ℓ s T hT S' (combine_elimination_data π h_arg_4792) A _ (c i) h_loc_13464
    (base_of_compatible_transform h_exists_155 hsub) (laurent_chain_conditions_of_compatible h_loc_7417 hsub) (hc i).1 (hc i).2 h_loc_11025
  exact ⟨S'', fun m => (h_arg_3969 m).trans (hsub m), h_arg_6762, hres⟩

end

end AnalyticFieldExtensions_1.F.AnalyticConcatenation
