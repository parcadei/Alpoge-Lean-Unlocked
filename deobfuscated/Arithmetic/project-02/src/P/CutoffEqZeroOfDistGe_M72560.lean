import P.PrimeQuotientSubstitutionRelations_M50856

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
open Hyperbolic_1 (Space_1)

variable {X : Type} {n : ℕ}

private theorem is_covering_map_on_id [TopologicalSpace X] (s : Set X) : IsCoveringMapOn (id : X → X) s := by
  intro x _
  have : Subsingleton ((id : X → X) ⁻¹' {x}) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  let H : (id : X → X) ⁻¹' univ ≃ₜ ↥(univ : Set X) × ↥((id : X → X) ⁻¹' {x}) :=
    { toFun := fun y => (⟨y.1, mem_univ _⟩, ⟨x, rfl⟩)
      invFun := fun p => ⟨p.1.1, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, H, fun _ => rfl⟩

private theorem boundary_flags_id [TopologicalSpace X] (U : BoundaryClosedFlags X n) : U.Isc_100 id 1 :=
  ⟨is_covering_map_on_id _, fun x _ => by simp⟩

private def graded_piece_1 (c : Space_1 n) (r : ℝ) (ξ : Space_1 n) : ℝ := min 1 (max 0 (3 - 2 * dist ξ c / r))

private theorem continuous_cutoff_1 (c : Space_1 n) (r : ℝ) : Continuous (graded_piece_1 c r) := by
  unfold graded_piece_1; fun_prop

private theorem cutoff_nonneg (c : Space_1 n) (r : ℝ) (ξ : Space_1 n) : 0 ≤ graded_piece_1 c r ξ :=
  le_min zero_le_one (le_max_left _ _)

private theorem cutoff_le_one (c : Space_1 n) (r : ℝ) (ξ : Space_1 n) : graded_piece_1 c r ξ ≤ 1 := min_le_left _ _

private theorem cutoff_eq_one_of_dist_le {c ξ : Space_1 n} {r : ℝ} (hr : 0 < r) (h : dist ξ c ≤ r) : graded_piece_1 c r ξ = 1 := by
  have : 2 * dist ξ c / r ≤ 2 := by rw [div_le_iff₀ hr]; linarith
  exact min_eq_left (le_max_of_le_right (by linarith))

private theorem cutoff_eq_zero_of_dist_ge {c ξ : Space_1 n} {r : ℝ} (hr : 0 < r) (h : 3 / 2 * r ≤ dist ξ c) :
    graded_piece_1 c r ξ = 0 := by
  have : 3 ≤ 2 * dist ξ c / r := by rw [le_div_iff₀ hr]; linarith
  unfold graded_piece_1
  rw [max_eq_left (by linarith)]
  exact min_eq_right zero_le_one

open Classical in
private def PowerSeriesFrobeniusLift.frobenius_observable_weight (T : PowerSeriesFrobeniusLift X n) (F : X → ℝ) (x : X) : ℝ≥0∞ :=
  if x ∈ T.V.Ω ∧ T.ι (T.V.p x) = x then ENNReal.ofReal (graded_piece_1 T.c T.r (T.V.p x) * F x) else 0

variable [TopologicalSpace X]

private theorem PowerSeriesFrobeniusLift.continuous_on_frobenius_weight (analytic_family_specialization_1 : extend_family_off_zero_locus) (intermediate_field_condition_86 : meromorphic_differential_condition_1) {U : BoundaryClosedFlags X n}
    {T : PowerSeriesFrobeniusLift X n} (hT : T.FiniteLeftContinuousFiltration U) {F : X → ℝ} (hF : ContinuousOn F T.V.Ω) :
    ContinuousOn (T.frobenius_observable_weight F) T.V.Ω := by
  have h_loc_22205 := hT.1
  have hr : 0 < T.r := hT.2.1
  have h_exists_69 := hT.2.2
  have special_linear := analytic_family_specialization_1 n X T.V h_loc_22205.1
  have hpc : ContinuousOn T.V.p T.V.Ω := special_linear.1
  have hloc := special_linear.2.2.2.1
  have : T2Space T.V.Ω := (intermediate_field_condition_86 n X T.V h_loc_22205.1).1.1
  intro x hx
  have hpx : ContinuousWithinAt T.V.p T.V.Ω x := hpc x hx
  by_cases hb : T.V.p x ∈ ball T.c (2 * T.r)
  · have hdom : T.V.p x ∈ T.prime_quotient_substitution_relations := ⟨hb, h_loc_22205.1.2.1 x hx⟩
    by_cases hι : T.ι (T.V.p x) = x
    · have exi_115 : ∀ᶠ y in 𝓝[T.V.Ω] x, T.ι (T.V.p y) = y := by
        have := hloc T.prime_quotient_substitution_relations T.ι h_exists_69 (T.V.p x) hdom
        rwa [hι] at this
      have hcont : ContinuousWithinAt (fun y => ENNReal.ofReal (graded_piece_1 T.c T.r (T.V.p y) * F y)) T.V.Ω x :=
        ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
          (((continuous_cutoff_1 T.c T.r).continuousAt.comp_continuousWithinAt hpx).mul (hF x hx))
      refine hcont.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [exi_115, self_mem_nhdsWithin] with y hy h_mem_1621
        simp [PowerSeriesFrobeniusLift.frobenius_observable_weight, hy, h_mem_1621]
      · simp [PowerSeriesFrobeniusLift.frobenius_observable_weight, hι, hx]
    · have hx' : T.ι (T.V.p x) ∈ T.V.Ω := (h_exists_69.2.2 _ hdom).1
      have hdisj : Disjoint (𝓝[T.V.Ω] x) (𝓝[T.V.Ω] (T.ι (T.V.p x))) := by
        have eva_108 : (⟨x, hx⟩ : T.V.Ω) ≠ ⟨T.ι (T.V.p x), hx'⟩ := fun h => hι (congrArg Subtype.val h).symm
        have := (Filter.disjoint_map Subtype.val_injective).2 (disjoint_nhds_nhds.2 eva_108)
        rwa [map_nhds_subtype_val, map_nhds_subtype_val] at this
      have h_mem_394 : T.prime_quotient_substitution_relations ∈ 𝓝 (T.V.p x) := h_exists_69.1.mem_nhds hdom
      have htend : Tendsto (fun y => T.ι (T.V.p y)) (𝓝[T.V.Ω] x) (𝓝[T.V.Ω] (T.ι (T.V.p x))) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact ((h_exists_69.2.1.continuousAt h_mem_394).tendsto).comp hpx
        · filter_upwards [hpx h_mem_394] with y hy
          exact (h_exists_69.2.2 _ hy).1
      obtain ⟨A, hA, B, hB, hAB⟩ := Filter.disjoint_iff.1 hdisj
      have exi_115 : ∀ᶠ y in 𝓝[T.V.Ω] x, T.frobenius_observable_weight F y = 0 := by
        filter_upwards [hA, htend hB] with y hyA h_mem_824
        have eva_108 : T.ι (T.V.p y) ≠ y := fun h => hAB.ne_of_mem hyA h_mem_824 h.symm
        simp [PowerSeriesFrobeniusLift.frobenius_observable_weight, eva_108]
      have h0 : T.frobenius_observable_weight F x = 0 := by simp [PowerSeriesFrobeniusLift.frobenius_observable_weight, hι]
      exact continuousWithinAt_const.congr_of_eventuallyEq exi_115 h0
  · have hopen : IsOpen {ξ : Space_1 n | 3 / 2 * T.r < dist ξ T.c} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hmem : T.V.p x ∈ {ξ : Space_1 n | 3 / 2 * T.r < dist ξ T.c} := by
      simp only [mem_ball, not_lt] at hb
      show 3 / 2 * T.r < dist (T.V.p x) T.c
      linarith
    have exi_115 : ∀ᶠ y in 𝓝[T.V.Ω] x, T.frobenius_observable_weight F y = 0 := by
      filter_upwards [hpx (hopen.mem_nhds hmem)] with y hy
      simp [PowerSeriesFrobeniusLift.frobenius_observable_weight, cutoff_eq_zero_of_dist_ge hr (le_of_lt hy)]
    have h0 : T.frobenius_observable_weight F x = 0 := by simp [PowerSeriesFrobeniusLift.frobenius_observable_weight, cutoff_eq_zero_of_dist_ge hr (le_of_lt hmem)]
    exact continuousWithinAt_const.congr_of_eventuallyEq exi_115 h0

omit [TopologicalSpace X] in
private theorem PowerSeriesFrobeniusLift.lintegral_weight_le {T : PowerSeriesFrobeniusLift X n}
    (hΔ : ∀ x ∈ T.V.Ω, MvPolynomial.eval (T.V.p x) T.V.Δ ≠ 0) (hr : 0 < T.r) (F : X → ℝ) :
    T.V.paired_integrals_eq_diagonal (T.frobenius_observable_weight F) ≤ ∫⁻ ζ in T.prime_quotient_substitution_relations, ENNReal.ofReal (F (T.ι ζ)) := by
  refine le_trans (lintegral_mono fun ξ => ?_) (lintegral_indicator_le _ _)
  have key : ∀ x : T.V.exists_nearby_value_with_bounded_finset ξ, T.frobenius_observable_weight F x ≠ 0 →
      T.ι ξ = x.1 ∧ T.frobenius_observable_weight F x ≤ T.prime_quotient_substitution_relations.indicator (fun ζ => ENNReal.ofReal (F (T.ι ζ))) ξ := by
    intro x hx
    have h_mem_1366 : x.1 ∈ T.V.Ω := x.2.1
    have hpx : T.V.p x.1 = ξ := x.2.2
    unfold PowerSeriesFrobeniusLift.frobenius_observable_weight at hx ⊢
    split_ifs at hx ⊢ with hc
    · rw [hpx] at hc hx ⊢
      have h_loc_11894 : graded_piece_1 T.c T.r ξ ≠ 0 := fun h => hx (by rw [h, zero_mul, ENNReal.ofReal_zero])
      have hlt : dist ξ T.c < 3 / 2 * T.r := by
        by_contra h
        exact h_loc_11894 (cutoff_eq_zero_of_dist_ge hr (not_lt.1 h))
      have hdom : ξ ∈ T.prime_quotient_substitution_relations := ⟨mem_ball.2 (by linarith), hpx ▸ hΔ x.1 h_mem_1366⟩
      refine ⟨hc.2, ?_⟩
      rw [indicator_of_mem hdom, hc.2, ENNReal.ofReal_mul (cutoff_nonneg _ _ _)]
      exact mul_le_of_le_one_left bot_le (ENNReal.ofReal_le_one.2 (cutoff_le_one _ _ _))
    · exact absurd rfl hx
  by_cases h : ∃ x : T.V.exists_nearby_value_with_bounded_finset ξ, T.frobenius_observable_weight F x ≠ 0
  · obtain ⟨x₀, hx₀⟩ := h
    rw [tsum_eq_single x₀ fun x hx => by
      by_contra h'
      exact hx (Subtype.ext ((key x h').1.symm.trans (key x₀ hx₀).1))]
    exact (key x₀ hx₀).2
  · push Not at h
    simp [h]

private theorem PowerSeriesFrobeniusLift.paired_integrals_of_integrable (exists_bihomogeneous_coordinates : EquivariantRadialContraction) {U : BoundaryClosedFlags X n} {T : PowerSeriesFrobeniusLift X n} (hU : U.radial_contraction_and_connected)
    (hT : T.FiniteLeftContinuousFiltration U) {G : X → ℝ} (hG : ContinuousOn G U.Ω)
    (hfin : ∫⁻ ζ in T.prime_quotient_substitution_relations, ENNReal.ofReal (G (T.ι ζ) / ‖T.J (T.ι ζ)‖ ^ 2) < ⊤) :
    U.paired_integrals_eq_diagonal (T.frobenius_observable_weight G) < ⊤ := by
  have h_loc_22205 := hT.1
  have hVU : T.V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, h_mem_2487, -⟩ := h_loc_22205.2.2.1
    rw [h_mem_2487]
    exact fun x hx => hx.1
  have h_loc_16021 : ∀ x ∈ T.V.Ω, T.J x ≠ 0 := h_loc_22205.2.2.2.2.2.1
  have h_mem_999 : ContinuousOn T.J T.V.Ω := (exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X T.V h_loc_22205.1).2.2.2.2.2.1 T.J h_loc_22205.2.2.2.2.1.1
  have hF : ContinuousOn (fun x => G x / ‖T.J x‖ ^ 2) T.V.Ω :=
    (hG.mono hVU).div (h_mem_999.norm.pow 2) fun x hx => pow_ne_zero _ (norm_ne_zero_iff.2 (h_loc_16021 x hx))
  have hcont := T.continuous_on_frobenius_weight exists_bihomogeneous_coordinates.analytic_family_specialization_1 exists_bihomogeneous_coordinates.mass hT hF
  have key := ((exists_bihomogeneous_coordinates.change n X U T.V T.J hU h_loc_22205).2.2.2 X id 1 (boundary_flags_id U)).2.2.2.1 _ hcont
  have heq : (fun x => ‖T.J (id x)‖ₑ ^ 2 * T.frobenius_observable_weight (fun x => G x / ‖T.J x‖ ^ 2) x) = T.frobenius_observable_weight G := by
    funext x
    unfold PowerSeriesFrobeniusLift.frobenius_observable_weight
    split_ifs with h
    · have blo_104 := h_loc_16021 x h.1
      rw [id, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    · exact mul_zero _
  calc U.paired_integrals_eq_diagonal (T.frobenius_observable_weight G) = (U.pull id).paired_integrals_eq_diagonal _ := by rw [← heq]; rfl
    _ = T.V.paired_integrals_eq_diagonal (T.frobenius_observable_weight fun x => G x / ‖T.J x‖ ^ 2)    := key.symm
    _ ≤ _ := T.lintegral_weight_le (fun x hx => h_loc_22205.1.2.1 x           hx) hT.2.1 _
    _ < ⊤ := hfin

private theorem measurable_tsum_over_fiber (intermediate_field_condition_86 : meromorphic_differential_condition_1) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition)
    {g : X → ℝ≥0∞} {W : Set X} (hW : ∀ x ∈ W, W ∈ 𝓝[U.Ω] x) (hg : ContinuousOn g W)
    (h0 : ∀ x ∈ U.Ω, x ∉ W → g x = 0) : Measurable fun ξ => ∑' x : U.exists_nearby_value_with_bounded_finset ξ, g x := by
  classical
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, hμ⟩ := (intermediate_field_condition_86 n X U hU).1.2.2.2
  refine (hμ g ?_).1
  have hW' : IsOpen (Subtype.val ⁻¹' W : Set U.Ω) := isOpen_iff_mem_nhds.2 fun y hy => by
    have := hW y.1 hy
    rwa [← map_nhds_subtype_val] at this
  have : U.Ω.domRestrict g = (Subtype.val ⁻¹' W : Set U.Ω).piecewise (U.Ω.domRestrict g) 0 := by
    funext y
    by_cases hy : y.1 ∈ W
    · simp [Set.piecewise, hy]
    · simp [Set.piecewise, hy, h0 y.1 y.2 hy]
  rw [this]
  exact ContinuousOn.measurable_piecewise (hg.comp continuous_subtype_val.continuousOn fun y hy => hy)
    continuousOn_const hW'.measurableSet

theorem differentiability_measure_estimate : uniform_continuity_condition := by
  intro exists_bihomogeneous_coordinates common n N X _ U T G hU hcov hG hfin
  have h_mem_1067 := hcov.1
  have hfinite : ∀ γ, U.paired_integrals_eq_diagonal ((T γ).frobenius_observable_weight G) < ⊤ := fun γ =>
    (T γ).paired_integrals_of_integrable exists_bihomogeneous_coordinates hU (h_mem_1067 γ) hG (hfin γ)
  have h_mem_93 := common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (h_mem_1067 γ).1
  have hmeas : ∀ γ, Measurable fun ξ => ∑' x : U.exists_nearby_value_with_bounded_finset ξ, (T γ).frobenius_observable_weight G x := by
    intro γ
    have h_loc_22205 := (h_mem_1067 γ).1
    have hVU : (T γ).V.Ω ⊆ U.Ω := by
      obtain ⟨h, -, h_mem_2487, -⟩ := h_loc_22205.2.2.1
      rw [h_mem_2487]
      exact fun x hx => hx.1
    refine measurable_tsum_over_fiber exists_bihomogeneous_coordinates.mass hU.1 (h_mem_93.2.1 γ)
      ((T γ).continuous_on_frobenius_weight exists_bihomogeneous_coordinates.analytic_family_specialization_1 exists_bihomogeneous_coordinates.mass (h_mem_1067 γ) (hG.mono hVU)) fun x _ hx => ?_
    simp [PowerSeriesFrobeniusLift.frobenius_observable_weight, hx]
  have hae : ∀ᵐ ξ, ξ ∉ U.p '' {x ∈ U.Ω | ∃ γ, x ∉ (T γ).V.Ω} :=
    measure_eq_zero_iff_ae_notMem.1 h_mem_93.1
  calc U.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (G x))
      ≤ ∫⁻ ξ, ∑ γ, ∑' x : U.exists_nearby_value_with_bounded_finset ξ, (T γ).frobenius_observable_weight G x := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with ξ hξ
        rw [← Summable.tsum_finsetSum fun γ _ => ENNReal.summable]
        refine ENNReal.tsum_le_tsum fun x => ?_
        have hx : x.1 ∈ U.Ω := x.2.1
        have szp_100 : ∀ γ, x.1 ∈ (T γ).V.Ω := by
          intro γ
          by_contra h
          exact hξ ⟨x.1, ⟨hx, γ, h⟩, x.2.2⟩
        obtain ⟨γ, hball, hι⟩ := hcov.2 x.1 hx szp_100
        have hγ : (T γ).frobenius_observable_weight G x = ENNReal.ofReal (G x) := by
          simp only [PowerSeriesFrobeniusLift.frobenius_observable_weight, szp_100 γ, hι, and_self, ite_true]
          rw [cutoff_eq_one_of_dist_le (h_mem_1067 γ).2.1 (mem_ball.1 hball).le, one_mul]
        rw [← hγ]
        exact Finset.single_le_sum (f := fun γ => (T γ).frobenius_observable_weight G x) (fun _ _ => bot_le)
          (Finset.mem_univ γ)
    _ = ∑ γ, U.paired_integrals_eq_diagonal ((T γ).frobenius_observable_weight G) := lintegral_finsetSum _ fun γ _ => hmeas γ
    _ < ⊤ := ENNReal.sum_lt_top.2 fun γ _ => hfinite γ

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
