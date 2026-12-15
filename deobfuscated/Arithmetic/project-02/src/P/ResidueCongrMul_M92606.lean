import P.Algebraic_M91589
import P.DifferentiableMvPolynomialEval_M19857
import P.ExistsChartDenominatorOutsidePrime_M59145

noncomputable section

open Metric Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate SeparatingFormFamily BoxMeasureSpace eval_nested_mv_polynomial eval_section_at_point complexify_polynomial)

variable {n : ℕ}

private theorem finite_integral_extensions_of_map (Z : SeparatingFormFamily n) (h_loc_13854 : Space_1 n) :
    {p : Space_1 n × ℂ | p.1 = h_loc_13854 ∧ eval_nested_mv_polynomial Z.eqn p = 0}.Finite := by
  refine ((Polynomial.finite_setOfPred_isRoot ((Z.monic.map (MvPolynomial.eval h_loc_13854)).ne_zero)).image
    fun s => (h_loc_13854, s)).subset ?_
  rintro ⟨ξ, s⟩ ⟨rfl, hs⟩
  refine ⟨s, ?_, rfl⟩
  simpa [Polynomial.IsRoot, Polynomial.eval_map, eval_nested_mv_polynomial] using hs

private theorem exists_continuous_local_inverse {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {g : E → X}
    (hg : Continuous g) (h : ∀ x : E, ∃ B : Set X, IsOpen B ∧ g x ∈ B ∧ ∃ σ : X → E, ContinuousOn σ B ∧
      (∀ y ∈ B, g (σ y) = y) ∧ ∀ᶠ x' in 𝓝 x, σ (g x') = x') : IsLocalHomeomorph g := by
  refine IsLocalHomeomorph.mk g fun x => ?_
  obtain ⟨B, hB, hxB, σ, h_cont_80, h_loc_12568, exi_115⟩ := h x
  obtain ⟨V, h_loc_1727, hV, hxV⟩ := mem_nhds_iff.1 exi_115
  let e : OpenPartialHomeomorph E X :=
    { toFun := g
      invFun := σ
      source := V ∩ g ⁻¹' B
      target := B ∩ σ ⁻¹' V
      map_source' := fun x' hx' => ⟨hx'.2, by
        show σ (g x') ∈ V
        rw [show σ (g x') = x' from h_loc_1727 hx'.1]; exact hx'.1⟩
      map_target' := fun y hy => ⟨hy.2, by
        show g (σ y) ∈ B
        rw [h_loc_12568 y hy.1]; exact hy.1⟩
      left_inv' := fun x' hx' => h_loc_1727 hx'.1
      right_inv' := fun y hy => h_loc_12568 y hy.1
      open_source := hV.inter (hB.preimage hg)
      open_target := h_cont_80.isOpen_inter_preimage hB hV
      continuousOn_toFun := hg.continuousOn
      continuousOn_invFun := h_cont_80.mono inter_subset_left }
  exact ⟨e, ⟨hxV, hxB⟩, fun _ _ => rfl⟩

private theorem is_covering_map_on_separable_roots (hS : BoxMeasureSpace) (Z : SeparatingFormFamily n) :
    IsCoveringMapOn (fun q : Z.homogeneous_system_of_integral_extension => q.1.1) {ξ | MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral ≠ 0} := by
  set S : Set (Space_1 n) := {ξ | MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral ≠ 0}
  have hSo : IsOpen S := isOpen_ne_fun (MvPolynomial.continuous_eval Z.scaled_ball_mean_le_integral) continuous_const
  have hcont : Continuous (eval_nested_mv_polynomial Z.eqn) := (Hyperbolic_1.PolynomialDifferentials_3.differentiable_polynomial_eval Z.eqn).continuous
  refine IsCoveringMapOn.of_isCoveringMap_subtype hSo (fun q => q.2.2) ?_
  set g : Z.homogeneous_system_of_integral_extension → S := fun q => ⟨q.1.1, q.2.2⟩
  have mem_bot_of_is_algebraic : Continuous g := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hclosed : IsClosedMap g := by
    refine (isProperMap_iff_isCompact_preimage.2 ⟨mem_bot_of_is_algebraic, fun K hK => ?_⟩).isClosedMap
    have hK' : IsCompact (Subtype.val '' K : Set (Space_1 n)) := hK.image continuous_subtype_val
    obtain ⟨ValuationPullbackBounds, DualDerivationBasis, h_loc_1261, scaled_root_bound⟩ := Hyperbolic_1.PolynomialDifferentials_3.exists_polynomial_growth_bound_for_roots Z.eqn Z.monic
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hK'.isBounded
    have himage : Subtype.val '' (g ⁻¹' K) = {p : Space_1 n × ℂ | p.1 ∈ Subtype.val '' K ∧ eval_nested_mv_polynomial Z.eqn p = 0} := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨⟨g q, hq, rfl⟩, q.2.1⟩
      · rintro ⟨⟨y, hy, hyp⟩, hp⟩
        have hmem : p ∈ Z.homogeneous_system_of_integral_extension := ⟨hp, by rw [← hyp]; exact y.2⟩
        refine ⟨⟨p, hmem⟩, ?_, rfl⟩
        have : g ⟨p, hmem⟩ = y := Subtype.ext hyp.symm
        show g ⟨p, hmem⟩ ∈ K
        rw [this]; exact hy
    rw [Subtype.isCompact_iff, himage]
    refine Metric.isCompact_of_isClosed_isBounded
      ((hK'.isClosed.preimage continuous_fst).inter (isClosed_eq hcont continuous_const)) ?_
    refine (hK'.isBounded.prod (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := ValuationPullbackBounds * (1 + M) ^ DualDerivationBasis))).subset ?_
    rintro p ⟨hp1, hp2⟩
    refine ⟨hp1, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (scaled_root_bound p.1 p.2 hp2).trans ?_
    have := hM p.1 hp1
    gcongr
  have hfin : ∀ y ∈ (univ : Set S), (g ⁻¹' {y}).Finite := by
    intro y _
    refine Set.Finite.of_finite_image ?_ Subtype.val_injective.injOn
    refine (finite_integral_extensions_of_map Z y.1).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨congrArg Subtype.val hq, q.2.1⟩
  have hloc : IsLocalHomeomorph g := by
    classical
    refine exists_continuous_local_inverse mem_bot_of_is_algebraic fun q => ?_
    obtain ⟨a, ha⟩ := ((hS n 0 0 Z Fin.elim0).2.2).exists
    obtain ⟨-, -, t, h_exists_69, even_theta_relations_of_arithmetic_data, -⟩ := ha q.1 q.2
    set r := Z.field_tower_derivation_property_of_uniformity a q.1.1
    have h_loc_16538 : 0 ≤ exists_bounded_radical_certificate q.1.1 := Finset.sum_nonneg fun _ _ => by positivity
    have hr0 : 0 < r := pow_pos (div_pos (norm_pos_iff.2 q.2.2) (pow_pos (by linarith) _)) _
    have huniq := (hS n 0 0 Z Fin.elim0).2.1 q.1 q.2 _ t h_exists_69 (mem_ball_self hr0) even_theta_relations_of_arithmetic_data
    let σ : S → Z.homogeneous_system_of_integral_extension := fun y => if h : y.1 ∈ ball q.1.1 r then ⟨(y.1, t y.1), h_exists_69.2.2 y.1 h⟩ else q
    refine ⟨Subtype.val ⁻¹' ball q.1.1 r, isOpen_ball.preimage continuous_subtype_val, mem_ball_self hr0, σ,
      ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have heq : (Subtype.val ⁻¹' ball q.1.1 r).domRestrict σ =
          fun y => ⟨(y.1.1, t y.1.1), h_exists_69.2.2 y.1.1 y.2⟩ := by
        funext y
        have hy : dist y.1.1 q.1.1 < r := y.2
        simp [σ, Set.domRestrict, hy]
      rw [heq]
      exact ((continuous_subtype_val.comp continuous_subtype_val).prodMk
        (h_exists_69.2.1.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun y => y.2)).subtype_mk _
    · intro y hy
      apply Subtype.ext
      have hy' : dist y.1 q.1.1 < r := hy
      simp [σ, g, hy']
    · rw [nhdsWithin_eq_map_subtype_coe q.2, Filter.eventually_map] at huniq
      filter_upwards [huniq, (isOpen_ball.preimage (continuous_fst.comp continuous_subtype_val)).mem_nhds
        (show q.1.1 ∈ ball q.1.1 r from mem_ball_self hr0)] with q' h1 h2
      apply Subtype.ext
      simp only [σ, g, show q'.1.1 ∈ ball q.1.1 r from h2, dite_true]
      exact Prod.ext rfl h1
  refine isCoveringMap_iff_isCoveringMapOn_univ.2
    (hclosed.isCoveringMapOn_of_isLocalHomeomorphOn hfin ?_)
  simpa using hloc.isLocalHomeomorphOn

private theorem differentiable_of_graph_relation (hS : BoxMeasureSpace) (Z : SeparatingFormFamily n) {O : Set (Space_1 n)} {τ : Space_1 n → ℂ}
    (hO : IsOpen O) (hτ : ContinuousOn τ O) (hmem : ∀ ζ ∈ O, (ζ, τ ζ) ∈ Z.homogeneous_system_of_integral_extension) : DifferentiableOn ℂ τ O := by
  intro h_loc_4676 h_loc_21639
  obtain ⟨-, hloc, exi_115⟩ := hS n 0 0 Z Fin.elim0
  obtain ⟨a, ha⟩ := exi_115.exists
  obtain ⟨-, -, t', ht', h_ne_zero_978, -⟩ := ha (h_loc_4676, τ h_loc_4676) (hmem h_loc_4676 h_loc_21639)
  have h_loc_16538 : 0 ≤ exists_bounded_radical_certificate h_loc_4676 := Finset.sum_nonneg fun _ _ => by positivity
  have hr : 0 < Z.field_tower_derivation_property_of_uniformity a h_loc_4676 :=
    pow_pos (div_pos (norm_pos_iff.2 (hmem h_loc_4676 h_loc_21639).2) (pow_pos (by linarith) _)) _
  have h_loc_12753 := hloc (h_loc_4676, τ h_loc_4676) (hmem h_loc_4676 h_loc_21639) _ t' ht' (mem_ball_self hr) h_ne_zero_978
  have htend : Tendsto (fun ζ => (ζ, τ ζ)) (𝓝 h_loc_4676) (𝓝[Z.homogeneous_system_of_integral_extension] (h_loc_4676, τ h_loc_4676)) :=
    tendsto_nhdsWithin_iff.2 ⟨continuousAt_id.prodMk (hτ.continuousAt (hO.mem_nhds h_loc_21639)),
      Filter.mem_of_superset (hO.mem_nhds h_loc_21639) fun ζ hζ => hmem ζ hζ⟩
  have heq : τ =ᶠ[𝓝 h_loc_4676] t' := (htend.eventually h_loc_12753).mono fun _ h => h.symm
  have hd : DifferentiableAt ℂ t' h_loc_4676 :=
    (ht'.2.1 h_loc_4676 (mem_ball_self hr)).differentiableAt (ball_mem_nhds _ hr)
  exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

private theorem norm_coord_le_one_add_bound (x : Space_1 n) (i : Fin n) : ‖x i‖ ≤ 1 + exists_bounded_radical_certificate x := by
  have h : ‖x i‖ ^ 2 ≤ exists_bounded_radical_certificate x := by
    unfold exists_bounded_radical_certificate
    exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  nlinarith [norm_nonneg (x i)]

private theorem norm_coordinate_le_one_add_bound (x : Space_1 n) : ‖x‖ ≤ 1 + exists_bounded_radical_certificate x :=
  (pi_norm_le_iff_of_nonneg (by unfold exists_bounded_radical_certificate; positivity)).2 fun i => norm_coord_le_one_add_bound x i

private theorem norm_eval_le_coeff_sum_mul_pow (D : MvPolynomial (Fin n) ℂ) (x : Space_1 n) :
    ‖MvPolynomial.eval x D‖ ≤ (∑ d ∈ D.support, ‖D.coeff d‖) * (1 + exists_bounded_radical_certificate x) ^ D.totalDegree := by
  have hm : 1 ≤ 1 + exists_bounded_radical_certificate x := by unfold exists_bounded_radical_certificate; linarith [show 0 ≤ ∑ i, ‖x i‖ ^ 2 by positivity]
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i ∈ d.support, ‖x i ^ d i‖ ≤ ∏ i ∈ d.support, (1 + exists_bounded_radical_certificate x) ^ d i := by
        refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_coord_le_one_add_bound x i) _
    _ = (1 + exists_bounded_radical_certificate x) ^ (d.sum fun _ e => e) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + exists_bounded_radical_certificate x) ^ D.totalDegree := pow_le_pow_right₀ hm (MvPolynomial.le_totalDegree hd)

private theorem nested_polynomial_norm_bound (Z : SeparatingFormFamily n) (S : Polynomial (MvPolynomial (Fin n) ℂ)) (e : ℕ) :
    ∃ (a : ℕ) (C : ℝ), ∀ p ∈ Z.homogeneous_system_of_integral_extension, ∀ v : ℂ, MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral ^ e * v = eval_nested_mv_polynomial S p →
      ‖MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral‖ ^ a * ‖v‖ ≤ C * (1 + exists_bounded_radical_certificate p.1) ^ (a * (Z.scaled_ball_mean_le_integral.totalDegree + 1)) := by
  obtain ⟨C₁, k, hC₁⟩ := Hyperbolic_1.DifferentialIntegration.polynomial_bound_of_box_measure.PolynomialDifferentiation_5.norm_eval_le_of_unit_polydisc S
  obtain ⟨C₂, D₂, hC₂, scaled_root_bound⟩ := Hyperbolic_1.PolynomialDifferentials_3.exists_polynomial_growth_bound_for_roots Z.eqn Z.monic
  set c := ∑ d ∈ Z.scaled_ball_mean_le_integral.support, ‖Z.scaled_ball_mean_le_integral.coeff d‖
  set T := Z.scaled_ball_mean_le_integral.totalDegree
  set N := k + k * D₂
  set B := max C₁ 0 * (1 + C₂) ^ k * 2 ^ N
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨e + N, c ^ N * B, fun p hp v wed_100 => ?_⟩
  set x := p.1
  set m := 1 + exists_bounded_radical_certificate x
  have hm : 1 ≤ m := by
    simp only [m, exists_bounded_radical_certificate]; linarith [show 0 ≤ ∑ i, ‖x i‖ ^ 2 by positivity]
  have coefficient_norm_4 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hL : 1 + ‖x‖ ≤ 2 * m := by linarith [norm_coordinate_le_one_add_bound x]
  have hs : ‖p.2‖ ≤ C₂ * (1 + ‖x‖) ^ D₂ := scaled_root_bound x p.2 hp.1
  have hs' : 1 + ‖p.2‖ ≤ (1 + C₂) * (1 + ‖x‖) ^ D₂ := by
    have : 1 ≤ (1 + ‖x‖) ^ D₂ := one_le_pow₀ coefficient_norm_4
    nlinarith
  have hSp : ‖eval_nested_mv_polynomial S p‖ ≤ B * m ^ N := by
    have h1 : ‖eval_nested_mv_polynomial S p‖ ≤ max C₁ 0 * (1 + ‖x‖) ^ k * (1 + ‖p.2‖) ^ k :=
      (hC₁ x p.2).trans (by gcongr; exact le_max_left _ _)
    calc ‖eval_nested_mv_polynomial S p‖ ≤ max C₁ 0 * (1 + ‖x‖) ^ k * ((1 + C₂) * (1 + ‖x‖) ^ D₂) ^ k := by
          refine h1.trans ?_
          gcongr
      _ = max C₁ 0 * (1 + C₂) ^ k * (1 + ‖x‖) ^ N := by
          simp only [N, mul_pow, ← pow_mul, pow_add, mul_comm D₂ k]; ring_nf
      _ ≤ max C₁ 0 * (1 + C₂) ^ k * (2 * m) ^ N := by gcongr
      _ = B * m ^ N := by simp only [B]; ring_nf
  have hB : 0 ≤ B := by positivity
  have hΔ : ‖MvPolynomial.eval x Z.scaled_ball_mean_le_integral‖ ≤ c * m ^ T := norm_eval_le_coeff_sum_mul_pow Z.scaled_ball_mean_le_integral x
  have hv' : ‖MvPolynomial.eval x Z.scaled_ball_mean_le_integral‖ ^ e * ‖v‖ = ‖eval_nested_mv_polynomial S p‖ := by
    rw [← norm_pow, ← norm_mul, wed_100]
  calc ‖MvPolynomial.eval x Z.scaled_ball_mean_le_integral‖ ^ (e + N) * ‖v‖
        = ‖MvPolynomial.eval x Z.scaled_ball_mean_le_integral‖ ^ N * (‖MvPolynomial.eval x Z.scaled_ball_mean_le_integral‖ ^ e * ‖v‖) := by ring_nf
    _ ≤ (c * m ^ T) ^ N * (B * m ^ N) := by
        rw [hv']
        gcongr
    _ = c ^ N * B * m ^ (T * N + N) := by ring_nf
    _ ≤ c ^ N * B * m ^ ((e + N) * (T + 1)) := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by nlinarith)) (by positivity)

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

private theorem residue_congr_mul {R : Subalgebra k K} (φ : TorusCoordinateRealization R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x * y) = φ.val x * φ.val y := by
  simp only [TorusCoordinateRealization.val, hx, hy, R.mul_mem hx hy, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨x, hx⟩ ⟨y, hy⟩

private theorem valuation_bound_of_curve_expansion {R : Subalgebra k K} (φ : TorusCoordinateRealization R) {x : K} (hx : x ∈ R) (m : ℕ) :
    φ.val (x ^ m) = φ.val x ^ m := by
  induction m with
  | zero =>
    simp only [TorusCoordinateRealization.val, pow_zero, R.one_mem, ↓reduceDIte]
    exact map_one (show R →ₐ[k] ℂ from φ)
  | succ m ih => rw [pow_succ, residue_congr_mul φ (R.pow_mem hx m) hx, ih, pow_succ]

theorem differentiability_estimate_2 : compatibility_condition_24 := by
  intro hS hP k K _ _ _ _ n ξ t Δ Z int_109
  obtain ⟨h_loc_6245, hrange, -, com_102, exists_mvpolynomial_of_bivariate⟩ := hP k K n ξ t Δ Z int_109
  have hdisc : Z.scaled_ball_mean_le_integral = MvPolynomial.map (algebraMap k ℂ) Δ := int_109.1
  have h_mem_1423 : ∀ φ : TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ), (φ.exi_110 ξ, φ.val t) ∈ Z.homogeneous_system_of_integral_extension := fun φ => hrange ▸ ⟨φ, rfl⟩
  have h_ne_zero_1093 : MvPolynomial.aeval ξ Δ ∈ localized_coordinate_algebra ξ t Δ := by
    simpa [eval_section_at_point] using (com_102 (Polynomial.C Δ)).1
  have hD : ∀ φ : TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ), φ.val (MvPolynomial.aeval ξ Δ) = MvPolynomial.eval (φ.exi_110 ξ) Z.scaled_ball_mean_le_integral := by
    intro φ
    have := (com_102 (Polynomial.C Δ)).2 φ
    simpa [eval_section_at_point, complexify_polynomial, eval_nested_mv_polynomial, hdisc] using this
  let H : TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ) ≃ₜ Z.homogeneous_system_of_integral_extension := h_loc_6245.toHomeomorph.trans (Homeomorph.setCongr hrange)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show MvPolynomial.map (algebraMap k ℂ) Δ ≠ 0
    rw [← hdisc]
    exact Z.period_discriminant_ne_zero
  · intro φ _
    show MvPolynomial.eval (φ.exi_110 ξ) (MvPolynomial.map (algebraMap k ℂ) Δ) ≠ 0
    rw [← hdisc]
    exact (h_mem_1423 φ).2
  · have h := (is_covering_map_on_separable_roots hS Z).comp_homeomorph ((Homeomorph.Set.univ _).trans H)
    rw [hdisc] at h
    exact h
  · intro h_loc_13854
    refine Set.Finite.of_finite_image (f := fun φ : TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ) => (φ.exi_110 ξ, φ.val t)) ?_
      (h_loc_6245.injective.injOn)
    refine (finite_integral_extensions_of_map Z h_loc_13854).subset ?_
    rintro _ ⟨φ, ⟨-, hφ⟩, rfl⟩
    exact ⟨hφ, (h_mem_1423 φ).1⟩
  · obtain ⟨p, hp⟩ := (hS n 0 0 Z Fin.elim0).1
    rw [← hrange] at hp
    obtain ⟨φ, -⟩ := hp
    exact ⟨φ⟩
  · intro s hs
    obtain ⟨m, S, hS'⟩ := (exists_mvpolynomial_of_bivariate s hs).exists
    have h_loc_302 : ∀ φ : TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ),
        MvPolynomial.eval (φ.exi_110 ξ) Z.scaled_ball_mean_le_integral ^ m * φ.val s = eval_nested_mv_polynomial (complexify_polynomial S) (φ.exi_110 ξ, φ.val t) := by
      intro φ
      rw [← (com_102 S).2 φ, hS', residue_congr_mul φ (Subalgebra.pow_mem _ h_ne_zero_1093 m) hs, valuation_bound_of_curve_expansion φ h_ne_zero_1093, hD]
    refine ⟨?_, ?_⟩
    · intro O σ hσ
      obtain ⟨hO, h_cont_80, h_mem_537⟩ := hσ
      have weierstrass_root_parameters : ∀ ζ ∈ O, (σ ζ).exi_110 ξ = ζ := fun ζ hζ => (h_mem_537 ζ hζ).2
      have hcont : Continuous fun φ : TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ) => φ.val t :=
        continuous_snd.comp h_loc_6245.continuous
      have hτ : DifferentiableOn ℂ (fun ζ => (σ ζ).val t) O := by
        refine differentiable_of_graph_relation hS Z hO (hcont.comp_continuousOn h_cont_80) fun ζ hζ => ?_
        simpa [weierstrass_root_parameters ζ hζ] using h_mem_1423 (σ ζ)
      intro ζ hζ
      have h_ne_zero_1105 : MvPolynomial.eval ζ Z.scaled_ball_mean_le_integral ≠ 0 := by simpa [weierstrass_root_parameters ζ hζ] using (h_mem_1423 (σ ζ)).2
      have h1 : DifferentiableAt ℂ (fun ζ' => eval_nested_mv_polynomial (complexify_polynomial S) (ζ', (σ ζ').val t)) ζ :=
        Hyperbolic_1.DifferentialIntegration.polynomial_bound_of_box_measure.PolynomialDifferentiation_5.differentiable_at_nested_eval (complexify_polynomial S)
          ((hτ ζ hζ).differentiableAt (hO.mem_nhds hζ))
      have h2 : DifferentiableAt ℂ (fun ζ' => MvPolynomial.eval ζ' Z.scaled_ball_mean_le_integral ^ m) ζ :=
        (Hyperbolic_1.DifferentialIntegration.polynomial_bound_of_box_measure.PolynomialDifferentiation_5.differentiable_mv_polynomial_eval Z.scaled_ball_mean_le_integral ζ).pow m
      have eva_108 : (fun ζ' => MvPolynomial.eval ζ' Z.scaled_ball_mean_le_integral ^ m) ζ ≠ 0 := pow_ne_zero m h_ne_zero_1105
      have hf : DifferentiableAt ℂ (fun ζ' => eval_nested_mv_polynomial (complexify_polynomial S) (ζ', (σ ζ').val t) *
          (MvPolynomial.eval ζ' Z.scaled_ball_mean_le_integral ^ m)⁻¹) ζ := h1.mul (h2.inv eva_108)
      refine (hf.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hO.mem_nhds hζ] with ζ' hζ'
      have h := h_loc_302 (σ ζ')
      rw [weierstrass_root_parameters ζ' hζ'] at h
      have h_loc_21985 : MvPolynomial.eval ζ' Z.scaled_ball_mean_le_integral ≠ 0 := by simpa [weierstrass_root_parameters ζ' hζ'] using (h_mem_1423 (σ ζ')).2
      simp only [Function.comp_apply]
      rw [← div_eq_mul_inv, eq_div_iff (pow_ne_zero m h_loc_21985), mul_comm, h]
    · obtain ⟨a, C, hC⟩ := nested_polynomial_norm_bound Z (complexify_polynomial S) m
      refine ⟨a, C, fun φ _ => ?_⟩
      have := hC _ (h_mem_1423 φ) (φ.val s) (h_loc_302 φ)
      rw [hdisc] at this
      exact this

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
