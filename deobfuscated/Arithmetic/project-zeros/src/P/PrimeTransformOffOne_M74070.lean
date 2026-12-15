module

public import P.ExistsPrimeMeasureThreshold_M92190
public import P.ObservableRelationTrans_M87535
public import P.FinitePointModificationZero_M91008
public import P.LocalTransformEqSelfOfSupport_M03691
public import P.NonnegativeFamilyBoundAdd_M59085

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeSupport_3

open com_125 com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

theorem prime_transform_off_one {p : ℕ} (hW : pri_102) {hi : ℝ} (hhi : hi < p) {γ : ℝ → ℝ≥0}
    (hγ : ∀ μ, γ μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) (μ : ℝ) (hμ : μ ≠ 1) : com_125.mat_100 p γ μ = γ μ := by
  unfold com_125.mat_100
  rw [hW.1 p]
  by_cases h : γ μ = 0
  · simp [Set.indicator_apply, h]
  · obtain ⟨h1, h2⟩ := hγ μ h
    exact Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) p from ⟨lt_of_le_of_ne h1 (Ne.symm hμ), by linarith⟩) γ

theorem weight_support_between_one_and_prime {p : ℕ} (hW : pri_102) {γ : ℝ → ℝ≥0} {μ : ℝ} (h : com_125.mat_100 p γ μ ≠ 0) :
    1 < μ ∧ μ < p := by
  unfold com_125.mat_100 at h
  rw [hW.1 p] at h
  exact (Set.mem_of_indicator_ne_zero h : μ ∈ Set.Ioo (1 : ℝ) p)

theorem ae_ne_one : ∀ᵐ μ : ℝ ∂volume, μ ≠ 1 := by
  simpa [ae_iff] using (measure_singleton (μ := (volume : Measure ℝ)) (1 : ℝ))

theorem pairing_eq_profile_comparison {p : ℕ} [Fact p.Prime] (hW : pri_102) {hi : ℝ} {n : ℕ} (hhi : n = 0 ∨ hi < p)
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) (hb : ∀ m μ, b m μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) :
    com_125.Cone.sum_100 p n a b = profile_comparison n a b := by
  rcases hhi with rfl | hhi
  · simp [com_125.Cone.sum_100, profile_comparison]
  unfold com_125.Cone.sum_100 profile_comparison
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold Ari_102.Pri_101.pri_101
  rw [integral_eq_div_of_support (fun μ hμ => ?_)]
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae ae_ne_one] with μ hμ
    rw [prime_transform_off_one hW hhi (ha m) μ hμ, prime_transform_off_one hW hhi (hb m) μ hμ]
  · have h1 : com_125.mat_100 p (a m) μ ≠ 0 := by
      intro h
      simp [h] at hμ
    exact weight_support_between_one_and_prime hW h1

theorem diagonal_eq_weight_integral {p : ℕ} [Fact p.Prime] (hW : pri_102) {hi : ℝ} {n : ℕ} (hhi : n = 0 ∨ hi < p)
    {a : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) :
    com_125.Cone.paired_integrals_eq_diagonal p n a = weight_family_integral n a := by
  rcases hhi with rfl | hhi
  · simp [com_125.Cone.paired_integrals_eq_diagonal, weight_family_integral]
  unfold com_125.Cone.paired_integrals_eq_diagonal weight_family_integral
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold Ari_102.Pri_101.prime_profile_value
  rw [integral_eq_div_of_support (fun μ hμ => ?_)]
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae ae_ne_one] with μ hμ
    rw [prime_transform_off_one hW hhi (ha m) μ hμ]
  · exact weight_support_between_one_and_prime hW (p := p) (γ := a m) (by exact_mod_cast hμ)

theorem constant_projection_nonnegative_family (n : ℕ) (r : ℝ≥0) : nonnegative_function_family_bound n (pri_103 n fun _ => r) := by
  refine ⟨fun m => ?_, ⟨r, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold pri_103; split_ifs
    · exact measurable_const
    · exact measurable_const
  · unfold pri_103; split_ifs
    · exact le_rfl
    · simp
  · unfold pri_103; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
  · unfold pri_103; simp [show ¬ m < n by omega]

theorem smul_projection_one (n : ℕ) (t : ℝ≥0) : (t • pri_103 n fun _ => (1 : ℝ≥0)) = pri_103 n fun _ => t := by
  funext j μ
  simp only [pri_103, Pi.smul_apply]
  split_ifs <;> simp

open Classical in
theorem period_ratio_estimate (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ]
    [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ) (st : σ → ℕ → ℝ → ℝ≥0)
    (hst : ∀ α, nonnegative_function_family_bound sc.n (st α)) (hle : ∀ α j μ, st α j μ ≤ 1) (mat_106 : scale_family_condition e st)
    (lo hi : ℝ) (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ) (hhi : hi ≤ 19 / 10 * lo) (hlh : lo ≤ hi)
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (h_loc_18522 : (σ' : ℝ) ≤ lo)
    (P : Nat.Primes) (h_le_1176 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime]
    (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n)) (hE : siegel_uniformization_1 fun o α => E α o)
    (N : Finset (OnePoint (ZMod (P : ℕ)))) (h_loc_20540 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F)
    (hz : ∀ v ∈ N, ∃ map_partial_sum : (w.core P).W'.M.F, admissible_parameter map_partial_sum ∧
      zc v = σ' • (prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
        (fun π => projective_residue_weight (w.sys P h_le_1176) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => sum_filtration_increments (w.sys P h_le_1176) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ map_partial_sum))
    (hzi : ∃ embed_doubled_index : (w.core P).W'.M.F, admissible_parameter embed_doubled_index ∧
      zc OnePoint.infty = hi.toNNReal • (prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
        (fun π => sum_filtration_increments (w.sys P h_le_1176) sc.n (pri_103 sc.n fun _ => 1) (E (e.lo π)))
        (fun i => sum_filtration_increments (w.sys P h_le_1176) sc.n (pri_103 sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ embed_doubled_index))
    (s : OnePoint (ZMod (P : ℕ))) (hs : s ∉ insert OnePoint.infty N)
    {AnalyticActionHypotheses : ℝ} (h_le_452 : ∀ v ∈ insert OnePoint.infty N, isi_100 (zc v) ≤ AnalyticActionHypotheses)
    (hp : 16 * (sc.n : ℝ) ^ 2 * (N.card + 2) * hi ≤ (P : ℕ))
    (h_loc_22801 : 8 * √(sc.n : ℝ) * ((N.card + 1) * AnalyticActionHypotheses) ≤ (P : ℕ)) :
    N.card * σ' * stage_measure_bound sc.n st + hi * aggregate_statistic e sc.n st - 2 * Fintype.card Pl ≤
      matrix_family_bilinear_form (real_place_factor (P : ℕ) (insert OnePoint.infty N) zc s)
        (prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
          (fun π => projective_residue_weight (w.sys P h_le_1176) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) s)
          (fun i => sum_filtration_increments (w.sys P h_le_1176) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i)))))) := by
  have h_le_1780 : 1 ≤ lo := le_trans (by exact_mod_cast hσ1) h_loc_18522
  have hle_130 : 0 ≤ lo := by linarith
  have hlt_200 : 0 ≤ hi := by linarith
  have h_loc_9612 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hle_130
  have h_loc_19977 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ hlt_200
  have h_loc_4962 : sc.n = 0 ∨ hi < ((P : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos sc.n with h | h
    · exact Or.inl h
    · right
      have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast h
      have hn2 : (1 : ℝ) ≤ (sc.n : ℝ) ^ 2 := by nlinarith
      have hc3 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
      have h5 : (16 : ℝ) * 1 * 5 * hi ≤ 16 * (sc.n : ℝ) ^ 2 * (N.card + 2) * hi := by
        gcongr
        linarith
      linarith
  have h_loc_11413 : ∀ α j μ, st α j μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi := fun α j μ h =>
    ⟨le_trans h_le_1780 (hsupp α j μ h).1, (hsupp α j μ h).2⟩
  have h_loc_10509 : ∀ α, siegel_uniformization_1 (E α) := fun α =>
    hE.comp (prime_condition_of_surjective (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ sc.n)) α) fun x => ⟨fun _ => x, rfl⟩)
  have hud : ∀ π, e.up π ≠ e.lo π := fun π h => by
    have h' := e.injective h
    simp at h'
  have h_loc_16582 : ∀ π, siegel_uniformization_1 (exi_114 (E (e.up π)) (E (e.lo π))) := fun π =>
    hE.comp (prime_condition_of_surjective ((Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ sc.n)) (e.up π)).prod
      (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ sc.n)) (e.lo π)))
      fun y => ⟨fun α => if α = e.up π then y.1 else y.2, by simp [(hud π).symm]⟩)
  let f : (σ → ZMod ((P : ℕ) ^ sc.n)) →
      (Pl → ZMod ((P : ℕ) ^ sc.n)) × (Pl → ZMod ((P : ℕ) ^ sc.n)) × (h_arg_11590 → ZMod ((P : ℕ) ^ sc.n)) :=
    fun x => (fun π => x (e.up π), fun π => x (e.lo π), fun i => x (e (Sum.inr i)))
  have hfb : Function.Bijective f := by
    constructor
    · intro x y hxy
      simp only [f, Prod.mk.injEq] at hxy
      obtain ⟨h1, h2, h3⟩ := hxy
      funext α
      obtain ⟨t, rfl⟩ := e.surjective α
      rcases t with ⟨π, i⟩ | j
      · fin_cases i
        · exact congrFun h1 π
        · exact congrFun h2 π
      · exact congrFun h3 j
    · rintro ⟨A, B, C⟩
      refine ⟨fun α => match e.symm α with
        | Sum.inl (π, i) => if i = 0 then A π else B π
        | Sum.inr j => C j, ?_⟩
      simp [f, endpoint_order_condition.up, endpoint_order_condition.lo]
  have specialize_rename_eq_aeval : siegel_uniformization_1 fun o =>
      ((fun π => E (e.up π) o), (fun π => E (e.lo π) o), (fun i => E (e (Sum.inr i)) o)) :=
    hE.comp (uniform_fibers_of_equiv (Equiv.ofBijective f hfb))
  have hz' : ∀ v ∈ N, ∃ map_partial_sum : (w.core P).W'.M.F, admissible_parameter map_partial_sum ∧
      zc v = prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
        (fun π => projective_residue_weight (w.sys P h_le_1176) sc.n (σ' • st (e.up π)) (σ' • st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => sum_filtration_increments (w.sys P h_le_1176) sc.n (σ' • st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ map_partial_sum := by
    intro v wed_100
    obtain ⟨map_partial_sum, ⟨I, hI⟩, bounded_specialize_integer_variables⟩ := hz v wed_100
    refine ⟨σ' • map_partial_sum, ⟨I, WeightFiltrationSplitting.bounded_and_zero_smul hI σ'⟩, ?_⟩
    rw [bounded_specialize_integer_variables, smul_metric_cone_box, Ari_102.PrimeLocalAnalysis.smul_finset_sum_character]
    congr 2
    funext x
    rcases x with π | i
    · exact (FixedPairDecomposition.projective_residue_weight_smul_1 (w.sys P h_le_1176) (hst _) (hst _) σ' (h_loc_16582 π) v).symm
    · exact (sum_filtration_increments_smul (w.sys P h_le_1176) (hst _) σ' (h_loc_10509 _)).symm
  have h_mem_85 : ∃ embed_doubled_index : (w.core P).W'.M.F, admissible_parameter embed_doubled_index ∧
      zc OnePoint.infty = prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
        (fun π => sum_filtration_increments (w.sys P h_le_1176) sc.n (pri_103 sc.n fun _ => hi.toNNReal) (E (e.lo π)))
        (fun i => sum_filtration_increments (w.sys P h_le_1176) sc.n (pri_103 sc.n fun _ => hi.toNNReal) (E (e (Sum.inr i))))) ⊞₂ embed_doubled_index := by
    obtain ⟨embed_doubled_index, ⟨I, hI⟩, bounded_specialize_integer_variables⟩ := hzi
    refine ⟨hi.toNNReal • embed_doubled_index, ⟨I, WeightFiltrationSplitting.bounded_and_zero_smul hI _⟩, ?_⟩
    rw [bounded_specialize_integer_variables, smul_metric_cone_box, Ari_102.PrimeLocalAnalysis.smul_finset_sum_character]
    congr 2
    funext x
    rcases x with π | i
    · simp only [Sum.elim_inl]
      rw [← sum_filtration_increments_smul (w.sys P h_le_1176) (constant_projection_nonnegative_family sc.n 1) _ (h_loc_10509 _), smul_projection_one]
    · simp only [Sum.elim_inr]
      rw [← sum_filtration_increments_smul (w.sys P h_le_1176) (constant_projection_nonnegative_family sc.n 1) _ (h_loc_10509 _), smul_projection_one]
  have h_loc_3445 : 8 * √(sc.n : ℝ) * isi_100 (real_place_factor (P : ℕ) (insert OnePoint.infty N) zc s) ≤ (P : ℕ) := by
    have h1 := PrimeResidues_8.real_place_factor_le_sum (insert OnePoint.infty N) zc s
    have h2 : ∑ v ∈ insert OnePoint.infty N, isi_100 (zc v) ≤ (N.card + 1) * AnalyticActionHypotheses := by
      have h := Finset.sum_le_card_nsmul (insert OnePoint.infty N) (fun v => isi_100 (zc v)) AnalyticActionHypotheses h_le_452
      rw [Finset.card_insert_of_notMem h_loc_20540, nsmul_eq_mul] at h
      exact_mod_cast h
    have h3 : 0 ≤ 8 * √(sc.n : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) h3).trans h_loc_22801
  have key := PrimeDistribution_6.weight_family_comparison (w.sys P h_le_1176) w.exists_int_of_linear_tests (n := sc.n) (a := fun π => st (e.up π))
    (c := fun π => st (e.lo π)) (d := fun i => st (e (Sum.inr i))) (fun π => hst _) (fun π => hst _)
    (fun i => hst _) (fun π m μ _ => ⟨(mat_106 π m μ).1, (mat_106 π m μ).2.1⟩) (fun π m μ => (mat_106 π m μ).2.2.1)
    (fun i m μ => hle _ m μ)
    (lo := lo.toNNReal) (hi := hi.toNNReal) (by rw [← NNReal.coe_le_coe, h_loc_9612]; simpa using h_le_1780)
    (Real.toNNReal_le_toNNReal hlh) (by rw [h_loc_9612, h_loc_19977]; exact hhi)
    (fun π m μ h => by rw [h_loc_9612, h_loc_19977]; exact hsupp _ m μ h)
    (fun i m μ h => by rw [h_loc_9612, h_loc_19977]; exact hsupp _ m μ h)
    (fun π => E (e.up π)) (fun π => E (e.lo π)) (fun i => E (e (Sum.inr i))) specialize_rename_eq_aeval N h_loc_20540 hk
    (σ := σ') (by rw [← NNReal.coe_le_coe, h_loc_9612]; exact h_loc_18522) (by rw [h_loc_19977]; exact hp) zc
    hz' h_mem_85 s hs h_loc_3445
  have hg : ∀ α, sum_100 (P : ℕ) sc.n (st α) (st α) = profile_comparison sc.n (st α) (st α) :=
    fun α => pairing_eq_profile_comparison w.exists_int_of_linear_tests h_loc_4962 (h_loc_11413 α) (h_loc_11413 α)
  have hm : ∀ α, com_125.Cone.paired_integrals_eq_diagonal (P : ℕ) sc.n (st α) = weight_family_integral sc.n (st α) :=
    fun α => diagonal_eq_weight_integral w.exists_int_of_linear_tests h_loc_4962 (h_loc_11413 α)
  have h_loc_3952 : ∑ π, prime_power_comparison (P : ℕ) sc.n (st (e.up π)) (st (e.lo π)) +
      ∑ i, sum_100 (P : ℕ) sc.n (st (e (Sum.inr i))) (st (e (Sum.inr i))) = stage_measure_bound sc.n st := by
    unfold stage_measure_bound prime_power_comparison
    simp only [hg]
    rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, endpoint_order_condition.up, endpoint_order_condition.lo]
  have h_loc_18941 : ∑ π, com_125.Cone.paired_integrals_eq_diagonal (P : ℕ) sc.n (st (e.lo π)) +
      ∑ i, com_125.Cone.paired_integrals_eq_diagonal (P : ℕ) sc.n (st (e (Sum.inr i))) = aggregate_statistic e sc.n st := by
    unfold aggregate_statistic
    simp only [hm]
  beta_reduce at key
  rw [h_loc_3952, h_loc_18941, h_loc_19977] at key
  exact key

end ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeSupport_3

