import P.WeightedFramePolynomials_M56032
import P.ExistsPowerSeriesRootLift_M76559
import P.ExistsNearbyEvalNeZero_M04752
import P.ExistsExtensionOfMinpolyRoot_M77686
import P.ExistsBoundedSeparatingInteger_M40572
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Topology.Algebra.MvPolynomial

open Filter Topology Polynomial

namespace w_arith.Hyperbolic_1.PolynomialIntegration_3

variable {k A : Type*} [Field k] [Algebra k ℂ] [CommRing A] [IsDomain A] [Algebra k A] {s : ℕ}
  [Algebra (MvPolynomial (Fin s) k) A] [IsScalarTower k (MvPolynomial (Fin s) k) A]

noncomputable abbrev eval_nested_mv_polynomial (y : Fin s → ℂ) : MvPolynomial (Fin s) k →+* ℂ :=
  (MvPolynomial.aeval y : MvPolynomial (Fin s) k →ₐ[k] ℂ).toRingHom

omit [Algebra k A] in
theorem continuous_eval_nested (p : MvPolynomial (Fin s) k) :
    Continuous fun y : Fin s → ℂ => eval_nested_mv_polynomial y p := by
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def]
  simp_rw [← MvPolynomial.eval_map]
  exact MvPolynomial.continuous_eval _

omit [IsDomain A] in
theorem eval_eq_nested_eval (z : A →ₐ[k] ℂ) :
    (z : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) =
      eval_nested_mv_polynomial (fun i => z (algebraMap (MvPolynomial (Fin s) k) A (MvPolynomial.X i))) := by
  refine MvPolynomial.ringHom_ext (fun t => ?_) (fun i => ?_)
  · simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply]
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, AlgHom.commutes]
    simp
  · simp

theorem integral_polynomial_extension_lemma {ι : Type*} [Finite ι] [IsDomain (MvPolynomial (Fin s) k)]
    [IsIntegrallyClosed (MvPolynomial (Fin s) k)] [Algebra.IsIntegral (MvPolynomial (Fin s) k) A]
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin s) k) A)) (z : A →ₐ[k] ℂ) (u : A)
    (hu : ∀ w : A →ₐ[k] ℂ, (w : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) =
      (z : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) → w u = z u → w = z)
    (h : A) (N : MvPolynomial (Fin s) k) (hN : N ≠ 0) (hlo_162 : h ∣ algebraMap _ A N)
    (a : ι → A) {ε : ℝ} (hε : 0 < ε) :
    ∃ z' : A →ₐ[k] ℂ, z' h ≠ 0 ∧ ∀ i, ‖z' (a i) - z (a i)‖ < ε := by
  classical
  set c : Fin s → ℂ := fun i => z (algebraMap (MvPolynomial (Fin s) k) A (MvPolynomial.X i)) with hc
  have bounded_integral_weighted_coeff := eval_eq_nested_eval (s := s) z
  have h_loc_3033 : IsIntegral (MvPolynomial (Fin s) k) u := Algebra.IsIntegral.isIntegral u
  set Q := minpoly (MvPolynomial (Fin s) k) u with hQ
  have h_monic_31 : Q.Monic := minpoly.monic h_loc_3033
  have one_sub_commutes_ad : (Q.map (eval_nested_mv_polynomial c)).eval (z u) = 0 := by
    have := Polynomial.hom_eval₂ Q (algebraMap (MvPolynomial (Fin s) k) A) (z : A →+* ℂ) u
    rw [bounded_integral_weighted_coeff] at this
    rw [eval_map, RingHom.coe_coe] at *
    rw [← this, ← aeval_def, minpoly.aeval, map_zero]
  have hF : Continuous fun y : Fin s → ℂ => (Q.map (eval_nested_mv_polynomial y)).eval (z u) := by
    simp only [eval_map, eval₂_eq_sum_range]
    exact continuous_finsetSum _ fun i _ => (continuous_eval_nested _).mul continuous_const
  have hN' : N.map (algebraMap k ℂ) ≠ 0 := fun h0 =>
    hN (MvPolynomial.map_injective _ (algebraMap k ℂ).injective (by simpa using h0))
  have exists_square_parameter_configuration : ∀ m : ℕ, ∃ y : Fin s → ℂ, ∃ r : ℂ, dist y c < 1 / (m + 1) ∧
      MvPolynomial.eval y (N.map (algebraMap k ℂ)) ≠ 0 ∧ (Q.map (eval_nested_mv_polynomial y)).IsRoot r ∧
        dist r (z u) < 1 / (m + 1) := by
    intro m
    have hδ : (0 : ℝ) < 1 / (m + 1) := by positivity
    have hU : {y | ‖(Q.map (eval_nested_mv_polynomial y)).eval (z u)‖ < (1 / (m + 1) : ℝ) ^ Q.natDegree} ∩
        Metric.ball c (1 / (m + 1)) ∈ 𝓝 c := by
      refine Filter.inter_mem ?_ (Metric.ball_mem_nhds c hδ)
      refine (isOpen_lt (continuous_norm.comp hF) continuous_const).mem_nhds ?_
      simp only [Set.mem_ofPred_eq, Function.comp_apply, one_sub_commutes_ad, norm_zero]
      positivity
    obtain ⟨y, ⟨hy1, hy2⟩, h_loc_18248⟩ := exists_nearby_eval_ne_zero hN' hU
    obtain ⟨r, hr1, rea_104⟩ := exists_power_series_root_lift (h_monic_31.map (eval_nested_mv_polynomial y)) (z u) hδ
      (by rwa [h_monic_31.natDegree_map])
    exact ⟨y, r, hy2, h_loc_18248, hr1, by rwa [dist_eq_norm]⟩
  choose y r hyc h_le_2894 hr h_loc_16199 using exists_square_parameter_configuration
  have hlift : ∀ m, ∃ w : A →ₐ[k] ℂ, (w : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) =
      eval_nested_mv_polynomial (y m) ∧ w u = r m := by
    intro m
    obtain ⟨ψ, hψ, h_integrable_36⟩ := exists_extension_of_minpoly_root hinj u (eval_nested_mv_polynomial (y m)) (r m) (hr m)
    refine ⟨{ ψ with commutes' := fun t => ?_ }, hψ, h_integrable_36⟩
    have := congrArg (fun f => f (algebraMap k (MvPolynomial (Fin s) k) t)) hψ
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin s) k) A, MvPolynomial.algebraMap_eq]
    simpa using this
  choose w hw hwu using hlift
  have hyT : Tendsto y atTop (𝓝 c) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero
    (fun _ => dist_nonneg) (fun m => (hyc m).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have h_mem_771 : Tendsto r atTop (𝓝 (z u)) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero
    (fun _ => dist_nonneg) (fun m => (h_loc_16199 m).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hlim : ∀ x : A, ∃ L, Tendsto (fun m => w m x) U (𝓝 L) := by
    intro x
    have hx : IsIntegral (MvPolynomial (Fin s) k) x := Algebra.IsIntegral.isIntegral x
    set P := minpoly (MvPolynomial (Fin s) k) x
    have h_loc_542 : P.Monic := minpoly.monic hx
    let b : (Fin s → ℂ) → ℝ := fun y => 1 + ∑ i ∈ Finset.range P.natDegree, ‖eval_nested_mv_polynomial y (P.coeff i)‖
    have hb : Continuous b :=
      continuous_const.add (continuous_finsetSum _ fun i _ => (continuous_eval_nested _).norm)
    have hbound : ∀ m, ‖w m x‖ ≤ b (y m) := by
      intro m
      have scaled_root_bound : (P.map (eval_nested_mv_polynomial (y m))).IsRoot (w m x) := by
        have := Polynomial.hom_eval₂ P (algebraMap (MvPolynomial (Fin s) k) A) (w m : A →+* ℂ) x
        rw [hw m, RingHom.coe_coe] at this
        rw [IsRoot, eval_map, ← this, ← aeval_def, minpoly.aeval, map_zero]
      have := norm_root_le_one_add_sum_2 (h_loc_542.map (eval_nested_mv_polynomial (y m))) scaled_root_bound
      simpa only [h_loc_542.natDegree_map, coeff_map] using this
    have exi_115 : ∀ᶠ m in (U : Filter ℕ), w m x ∈ Metric.closedBall (0 : ℂ) (b c + 1) := by
      have : ∀ᶠ m in atTop, b (y m) < b c + 1 :=
        ((hb.tendsto c).comp hyT).eventually (gt_mem_nhds (lt_add_one _))
      filter_upwards [hU this] with m hm
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hbound m).trans hm.le
    obtain ⟨L, -, hL⟩ := (isCompact_closedBall (0 : ℂ) (b c + 1)).ultrafilter_le_nhds'
      (U.map fun m => w m x) (Ultrafilter.mem_map.2 exi_115)
    exact ⟨L, hL⟩
  choose L hL using hlim
  have huniq : ∀ x v, Tendsto (fun m => w m x) U (𝓝 v) → L x = v :=
    fun x v wed_100 => tendsto_nhds_unique (hL x) wed_100
  let to_laurent_series : A →ₐ[k] ℂ :=
    { toFun := L
      map_one' := huniq 1 1 (by simp)
      map_mul' := fun x x' => huniq _ _ (by simpa using (hL x).mul (hL x'))
      map_zero' := huniq 0 0 (by simp)
      map_add' := fun x x' => huniq _ _ (by simpa using (hL x).add (hL x'))
      commutes' := fun t => huniq _ _ (by simp) }
  have hLc : (to_laurent_series : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) =
      (z : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) := by
    rw [eval_eq_nested_eval z, eval_eq_nested_eval to_laurent_series]
    refine congrArg eval_nested_mv_polynomial (funext fun i => huniq _ _ ?_)
    refine (((continuous_apply i).tendsto c).comp (hyT.mono_left hU)).congr fun m => ?_
    simpa using (congrArg (fun f => f (MvPolynomial.X i)) (hw m)).symm
  have h_loc_4062 : to_laurent_series u = z u := huniq u _ ((h_mem_771.mono_left hU).congr fun m => (hwu m).symm)
  have h_loc_23182 : to_laurent_series = z := hu to_laurent_series hLc h_loc_4062
  have hconv : ∀ i, Tendsto (fun m => w m (a i)) U (𝓝 (z (a i))) := fun i => by
    simpa only [show L (a i) = z (a i) from congrArg (fun f : A →ₐ[k] ℂ => f (a i)) h_loc_23182] using
      hL (a i)
  have exi_115 : ∀ᶠ m in (U : Filter ℕ), ∀ i, ‖w m (a i) - z (a i)‖ < ε :=
    Filter.eventually_all.2 fun i => by
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.1 (hconv i) ε hε
  obtain ⟨m, hm⟩ := exi_115.exists
  refine ⟨w m, fun h0 => h_le_2894 m ?_, hm⟩
  obtain ⟨g, hg⟩ := hlo_162
  have h1 := congrArg (fun f => f N) (hw m)
  simp only [RingHom.comp_apply, hg, map_mul, RingHom.coe_coe, h0, zero_mul] at h1
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
  simpa using h1.symm

end w_arith.Hyperbolic_1.PolynomialIntegration_3

namespace w_arith.Hyperbolic_1

open PolynomialIntegration_3 in
theorem field_normalization_criterion : bombieri_lang_uniformity := by
  intro k A ι _ _ _ _ _ _ _ h a z hh ε hε
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq fun t => (g.commutes t).symm
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have : CharZero k := charZero_of_inj_zero fun n hn => by
    simpa using congrArg (algebraMap k ℂ) hn
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨u, hu⟩ := exists_bounded_separating_integer k A z (finite_integral_extensions_of_map k (MvPolynomial (Fin s) k) A
    ((z : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A)))
  obtain ⟨N, hN, hlo_162⟩ :=
    exists_nonzero_scalar_multiple_of_integral hh (Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin s) k) h)
  exact integral_polynomial_extension_lemma hinj z u (fun w hw hwu => by_contra fun eva_108 => hu w hw eva_108 hwu) h N hN hlo_162 a hε

end w_arith.Hyperbolic_1
