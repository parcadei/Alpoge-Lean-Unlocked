import Mathlib
import P.PolynomialAtlasHypotheses_M98368
import P.WeierstrassMarkedValueRelation_M70814

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.J.WeierstrassAnalysis

open Filter Topology

noncomputable section

theorem eventually_zero_of_derivative_system {h H k : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (hk : AnalyticAt ℂ k 0)
    (hd : deriv h =ᶠ[𝓝 0] H) (has_deriv_at_linear_mul_difference : deriv H =ᶠ[𝓝 0] fun z => k z * h z)
    (h0 : h 0 = 0) (H0 : H 0 = 0) : h =ᶠ[𝓝 0] 0 := by
  have hH : AnalyticAt ℂ H 0 := hh.deriv.congr hd
  have def_101 : analyticOrderAt H 0 + 1 = analyticOrderAt h 0 := by
    have := hh.analyticOrderAt_deriv_add_one
    simp only [h0, sub_zero] at this
    rwa [analyticOrderAt_congr hd] at this
  have ist_100 : analyticOrderAt (fun z => k z * h z) 0 + 1 = analyticOrderAt H 0 := by
    have := hH.analyticOrderAt_deriv_add_one
    simp only [H0, sub_zero] at this
    rwa [analyticOrderAt_congr has_deriv_at_linear_mul_difference] at this
  have matrix_criterion_of_valuation_reduction : analyticOrderAt (fun z => k z * h z) 0 = analyticOrderAt k 0 + analyticOrderAt h 0 :=
    analyticOrderAt_mul hk hh
  suffices ht : analyticOrderAt h 0 = ⊤ from
    (analyticOrderAt_eq_top.mp ht).mono fun z hz => by simpa using hz
  by_contra eva_108
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp eva_108
  rw [← hn] at def_101 matrix_criterion_of_valuation_reduction
  rw [matrix_criterion_of_valuation_reduction] at ist_100
  rw [← ist_100] at def_101
  have key : ∀ m : ℕ∞, m + (n : ℕ∞) + 1 + 1 ≠ (n : ℕ∞) := by
    intro m
    induction m using ENat.recTopCoe with
    | top => simp
    | coe j =>
      intro he
      have lie_bracket_eq_zero_of_ne : j + n + 1 + 1 = n := by exact_mod_cast he
      omega
  exact key _ def_101

theorem has_deriv_at_translate {f : ℂ → ℂ} {f' z a : ℂ} (hf : HasDerivAt f f' (z + a)) :
    HasDerivAt (fun w => f (w + a)) f' z := by
  have := hf.comp z ((hasDerivAt_id' z).add_const a)
  rw [mul_one] at this
  exact this

theorem aeval_support_polynomial_1 (L : PeriodPair) {a : ℂ} (ha : a ∉ L.lattice) :
    ∀ᶠ z in 𝓝 (0 : ℂ), z + a ∉ L.lattice := by
  have ht : Tendsto (fun z : ℂ => z + a) (𝓝 0) (𝓝 a) := by
    have := (continuous_add_const a).tendsto (0 : ℂ)
    rwa [zero_add] at this
  exact ht.eventually (L.isClosed_lattice.isOpen_compl.mem_nhds ha)

theorem weierstrass_uniqueness_of_initial_values (L L' : PeriodPair) (hg : L.g₂ = L'.g₂) {a a' : ℂ} (ha : a ∉ L.lattice)
    (ha' : a' ∉ L'.lattice) (hP : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L' a')
    (hD : PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L' a') :
    (fun z => PeriodPair.weierstrassP L (z + a) - PeriodPair.weierstrassP L' (z + a')) =ᶠ[𝓝 0] 0 := by
  have exi_115 := (aeval_support_polynomial_1 L ha).and (aeval_support_polynomial_1 L' ha')
  have h_analytic_19 : AnalyticAt ℂ (fun z => PeriodPair.weierstrassP L (z + a)) 0 :=
    (L.analyticOnNhd_weierstrassP a ha).comp_of_eq (f := fun z : ℂ => z + a) (by fun_prop) (by simp)
  have conjugate_projection_add : AnalyticAt ℂ (fun z => PeriodPair.weierstrassP L' (z + a')) 0 :=
    (L'.analyticOnNhd_weierstrassP a' ha').comp_of_eq (f := fun z : ℂ => z + a') (by fun_prop)
      (by simp)
  refine eventually_zero_of_derivative_system (H := fun z => PeriodPair.derivWeierstrassP L (z + a) -
      PeriodPair.derivWeierstrassP L' (z + a'))
    (k := fun z => 6 * (PeriodPair.weierstrassP L (z + a) + PeriodPair.weierstrassP L' (z + a')))
    (h_analytic_19.sub conjugate_projection_add) (analyticAt_const.mul (h_analytic_19.add conjugate_projection_add)) ?_ ?_ ?_ ?_
  · exact exi_115.mono fun z hz => ((has_deriv_at_translate (residue_matrix_condition_6.WeierstrassPolynomials_1.AnalyticWeierstrass.has_deriv_at_weierstrass_p_1 L hz.1)).sub
      (has_deriv_at_translate (residue_matrix_condition_6.WeierstrassPolynomials_1.AnalyticWeierstrass.has_deriv_at_weierstrass_p_1 L' hz.2))).deriv
  · refine exi_115.mono fun z hz => ?_
    refine ((has_deriv_at_translate (residue_matrix_condition_6.WeierstrassPolynomials_1.AnalyticWeierstrass.has_deriv_at_weierstrass_p_deriv L hz.1)).sub
      (has_deriv_at_translate (residue_matrix_condition_6.WeierstrassPolynomials_1.AnalyticWeierstrass.has_deriv_at_weierstrass_p_deriv L' hz.2))).deriv.trans ?_
    beta_reduce
    rw [hg]
    ring
  · simp [hP]
  · simp [hD]

theorem weierstrass_values_comparison (L L' : PeriodPair) (hg : L.g₂ = L'.g₂) {a a' : ℂ} (ha : a ∉ L.lattice)
    (ha' : a' ∉ L'.lattice) (hP : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L' a')
    (hD : PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L' a') :
    ∀ z, z + a ∉ L.lattice → z + a' ∉ L'.lattice →
      PeriodPair.weierstrassP L (z + a) = PeriodPair.weierstrassP L' (z + a') := by
  set O : Set ℂ := {z | z + a ∉ L.lattice ∧ z + a' ∉ L'.lattice} with h_arg_12537
  have h_loc_24491 : Oᶜ.Countable := by
    have hsub : Oᶜ ⊆ (fun w => w - a) '' (L.lattice : Set ℂ) ∪
        (fun w => w - a') '' (L'.lattice : Set ℂ) := by
      intro z hz
      simp only [h_arg_12537, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_not] at hz
      rcases hz with hz | hz
      · exact Or.inl ⟨z + a, hz, by ring⟩
      · exact Or.inr ⟨z + a', hz, by ring⟩
    exact (((residue_matrix_condition_6.WeierstrassPolynomials_1.AnalyticWeierstrass.period_lattice_countable_1 L).image _).union
      ((residue_matrix_condition_6.WeierstrassPolynomials_1.AnalyticWeierstrass.period_lattice_countable_1 L').image _)).mono hsub
  have hO : IsPreconnected O := residue_matrix_condition_6.WeierstrassPolynomials_1.AnalyticWeierstrass.is_preconnected_of_countable_compl h_loc_24491
  have han : AnalyticOnNhd ℂ
      (fun z => PeriodPair.weierstrassP L (z + a) - PeriodPair.weierstrassP L' (z + a')) O := by
    intro z hz
    exact ((L.analyticOnNhd_weierstrassP _ hz.1).comp_of_eq (f := fun w : ℂ => w + a)
      (by fun_prop) rfl).sub
      ((L'.analyticOnNhd_weierstrassP _ hz.2).comp_of_eq (f := fun w : ℂ => w + a') (by fun_prop) rfl)
  have h0 : (0 : ℂ) ∈ O := ⟨by simpa using ha, by simpa using ha'⟩
  have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hO h0
    (weierstrass_uniqueness_of_initial_values L L' hg ha ha' hP hD)
  intro z hz hz'
  have := heq ⟨hz, hz'⟩
  simpa [sub_eq_zero] using this

theorem sub_add_mem_lattice_of_weierstrass_eq (L L' : PeriodPair) (a a' : ℂ)
    (hF : ∀ z, z + a ∉ L.lattice → z + a' ∉ L'.lattice →
      PeriodPair.weierstrassP L (z + a) = PeriodPair.weierstrassP L' (z + a'))
    {l : ℂ} (hl : l ∈ L.lattice) : l - a + a' ∈ L'.lattice := by
  by_contra hc
  have hG : AnalyticAt ℂ (fun w => PeriodPair.weierstrassP L' (w + (l - a + a'))) 0 :=
    (L'.analyticOnNhd_weierstrassP _ hc).comp_of_eq (f := fun w : ℂ => w + (l - a + a'))
      (by fun_prop) (by simp)
  refine residue_matrix_condition_6.WeierstrassPolynomials_1.AnalyticWeierstrass.weierstrass_p_not_analytic_at_zero L hG ?_
  have e2 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w + (l - a + a') ∉ L'.lattice :=
    nhdsWithin_le_nhds (aeval_support_polynomial_1 L' hc)
  filter_upwards [residue_matrix_condition_6.WeierstrassPolynomials_1.AnalyticWeierstrass.eventually_not_mem_lattice L, e2] with w hw1 exists_norm_reduction
  have coordinate_height_bound_one : (w + l - a) + a ∉ L.lattice := by
    rw [show w + l - a + a = w + l by ring, residue_matrix_condition_6.WeierstrassPolynomials_1.AnalyticWeierstrass.add_mem_lattice_iff L hl]
    exact hw1
  have hz2 : (w + l - a) + a' ∉ L'.lattice := by
    rw [show w + l - a + a' = w + (l - a + a') by ring]
    exact exists_norm_reduction
  have := hF _ coordinate_height_bound_one hz2
  rw [show w + l - a + a = w + l by ring, residue_matrix_condition_6.WeierstrassPolynomials_1.AnalyticWeierstrass.weierstrass_p_add_period L w hl,
    show w + l - a + a' = w + (l - a + a') by ring] at this
  exact this

theorem lattice_le_of_weierstrass_relation (L L' : PeriodPair) (a a' : ℂ)
    (hF : ∀ z, z + a ∉ L.lattice → z + a' ∉ L'.lattice →
      PeriodPair.weierstrassP L (z + a) = PeriodPair.weierstrassP L' (z + a')) :
    L.lattice ≤ L'.lattice := by
  intro l hl
  have h1 := sub_add_mem_lattice_of_weierstrass_eq L L' a a' hF hl
  have h2 := sub_add_mem_lattice_of_weierstrass_eq L L' a a' hF (zero_mem L.lattice)
  have h3 := sub_mem h1 h2
  rwa [show l - a + a' - (0 - a + a') = l by ring] at h3

theorem weierstrass_analytic_differential_identity : EllipticFunctionArithmetic.P.period_lattice_eq_of_invariants_eq := by
  intro L L' h2 h3
  obtain ⟨a, ha⟩ :=
    residue_matrix_condition_6.WeierstrassPolynomials_1.AnalyticWeierstrass.exists_not_mem_countable_complex (residue_matrix_condition_6.WeierstrassPolynomials_1.AnalyticWeierstrass.period_lattice_countable_1 L)
  have hE : residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve L' 0 = residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve L 0 := by
    simp only [residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve, h2, h3]
  have hns : (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve L' 0).toAffine.Nonsingular (residue_matrix_condition_6.WeierstrassPolynomials_1.U.shifted_weierstrass_value L 0 a)
      (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_pair_function L a) := by
    rw [hE]
    exact residue_matrix_condition_6.WeierstrassPolynomials_1.AnalyticWeierstrass.weierstrass_period_relation L 0 ha
  obtain ⟨a', ha'⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.AnalyticWeierstrass.period_curve_pair_condition L' 0 (.some _ _ hns)
  have h_loc_11194 : a' ∉ L'.lattice := by
    intro hm
    rw [residue_matrix_condition_6.WeierstrassPolynomials_1.AnalyticWeierstrass.weierstrass_period_relation_zero L' 0 hm] at ha'
    exact WeierstrassCurve.Affine.Point.some_ne_zero hns ha'.symm
  rw [residue_matrix_condition_6.WeierstrassPolynomials_1.AnalyticWeierstrass.weierstrass_marked_value_relation L' 0 h_loc_11194] at ha'
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at ha'
  obtain ⟨hx, hy⟩ := ha'
  simp only [residue_matrix_condition_6.WeierstrassPolynomials_1.U.shifted_weierstrass_value, residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_pair_function] at hx hy
  have hP : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L' a' := by
    linear_combination -hx
  have hD : PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L' a' := by
    linear_combination -2 * hy
  have hF := weierstrass_values_comparison L L' h2 ha h_loc_11194 hP hD
  have hF' : ∀ z, z + a' ∉ L'.lattice → z + a ∉ L.lattice →
      PeriodPair.weierstrassP L' (z + a') = PeriodPair.weierstrassP L (z + a) :=
    fun z h1 h2 => (hF z h2 h1).symm
  exact le_antisymm (lattice_le_of_weierstrass_relation L L' a a' hF) (lattice_le_of_weierstrass_relation L' L a' a hF')

end

end EllipticFunctionArithmetic.J.WeierstrassAnalysis

namespace EllipticFunctionArithmetic.J

theorem elliptic_differential_identity : EllipticFunctionArithmetic.P.period_lattice_eq_of_invariants_eq := WeierstrassAnalysis.weierstrass_analytic_differential_identity

end EllipticFunctionArithmetic.J
