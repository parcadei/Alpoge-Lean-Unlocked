import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

namespace measure_condition_of_continuous_map

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

theorem continuous_complex_coordinate_function {m : ℕ} : Continuous fun z : Space_1 m => exists_bounded_radical_certificate z := by
  unfold exists_bounded_radical_certificate
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2

theorem continuous_auxiliary_coordinate {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {m : ℕ}
    (C : AuxiliaryPolynomialBounds Y m) (hp : Continuous C.p) : Continuous C.α := by
  show Continuous fun x => Real.log (1 + exists_bounded_radical_certificate (C.p x))
  refine Continuous.log (continuous_const.add (continuous_complex_coordinate_function.comp hp)) fun x => ?_
  have : 0 ≤ exists_bounded_radical_certificate (C.p x) := Finset.sum_nonneg fun i _ => by positivity
  linarith

theorem exists_scale_and_small_parameter {m : ℕ} (a : Space_1 (m + 1)) (B N Ω : Set (Space_1 (m + 1)))
    (hK : IsCompact (closure B)) (h_arg_13153 : closure B ⊆ Ω) (hN : IsOpen N)
    (house_zero_2 : ∀ z ∈ Ω, exists_monic_annihilator_of_commute a z = 0 → z ∈ N) (hcont : Continuous (exists_monic_annihilator_of_commute a)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ B ∩ {z | ‖exists_monic_annihilator_of_commute a z‖ < ε} ⊆ N := by
  have hK' : IsCompact (closure B \ N) := hK.diff hN
  rcases (closure B \ N).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, le_rfl, fun z hz => ?_⟩
    by_contra h_le_7404
    have hz' : z ∈ closure B \ N := ⟨subset_closure hz.1, h_le_7404⟩
    rw [h] at hz'
    exact hz'
  · obtain ⟨z0, h_loc_8439, stable_subspace_of_commuting_span⟩ := hK'.exists_isMinOn h hcont.norm.continuousOn
    have hpos : 0 < ‖exists_monic_annihilator_of_commute a z0‖ := by
      rw [norm_pos_iff]
      intro h0
      exact h_loc_8439.2 (house_zero_2 z0 (h_arg_13153 h_loc_8439.1) h0)
    refine ⟨min ‖exists_monic_annihilator_of_commute a z0‖ 1, lt_min hpos one_pos, min_le_right _ _, fun z hz => ?_⟩
    by_contra h_le_7404
    have hm : ‖exists_monic_annihilator_of_commute a z0‖ ≤ ‖exists_monic_annihilator_of_commute a z‖ :=
      isMinOn_iff.mp stable_subspace_of_commuting_span z ⟨subset_closure hz.1, h_le_7404⟩
    have hlt : ‖exists_monic_annihilator_of_commute a z‖ < ‖exists_monic_annihilator_of_commute a z0‖ := lt_of_lt_of_le hz.2 (min_le_left _ _)
    exact absurd hm (not_le.mpr hlt)

theorem three_mul_disk_area_le (ε : ℝ) :
    ENNReal.ofReal (Real.pi * ε ^ 2) * 3 ≤ ENNReal.ofReal (ε ^ 2) * 10 := by
  have h1 : ENNReal.ofReal (Real.pi * ε ^ 2 * 3) = ENNReal.ofReal (Real.pi * ε ^ 2) * 3 := by
    rw [ENNReal.ofReal_mul (p := Real.pi * ε ^ 2) (q := 3) (by positivity), ENNReal.ofReal_ofNat]
  have h2 : ENNReal.ofReal (ε ^ 2 * 10) = ENNReal.ofReal (ε ^ 2) * 10 := by
    rw [ENNReal.ofReal_mul (p := ε ^ 2) (q := 10) (by positivity), ENNReal.ofReal_ofNat]
  rw [← h1, ← h2]
  apply ENNReal.ofReal_le_ofReal
  have hπ : Real.pi < 10 / 3 := by
    have := Real.pi_lt_d2
    norm_num at this ⊢
    linarith
  nlinarith [hπ, sq_nonneg ε]

theorem prime_specialization_of_uniformizer : auxiliary_uniformity_condition := by
  intro exists_map_of_projective_relations theta_subobject _ exists_real_pair_transform_of_imaginary_part h_arg_3705
  obtain ⟨c, hc⟩ := h_arg_3705
  refine ⟨10 * c, ?_⟩
  intro n Y _ _ C a B φ f M hC hB hBc h_arg_13153 hφ hf hM
  have algebraic_coordinates_of_basis : C.LocalSectionAxioms := exists_map_of_projective_relations.germ (n + 1) Y C hC
  have h_subset_80 : B ⊆ C.base := subset_closure.trans h_arg_13153
  have hφc : ContinuousOn φ C.prime_quotient_substitution_relations := (algebraic_coordinates_of_basis.smooth ℝ φ hφ.1).1
  have h_loc_9247 : ContinuousOn (φ + C.α) C.prime_quotient_substitution_relations :=
    hφc.add (continuous_auxiliary_coordinate C hC.cont).continuousOn
  obtain ⟨N, g, h_loc_4955, h_loc_20061, h_arg_5931, hg, hgf, h_le_8060⟩ := exists_real_pair_transform_of_imaginary_part n Y C a (φ + C.α) f hC h_loc_9247 hf
  have hell : Continuous (exists_monic_annihilator_of_commute a) :=
    continuous_iff_continuousAt.2 fun z => ((theta_subobject n a).1 z).1.continuousAt
  obtain ⟨ε, hε, congruent_one_pow, h_loc_15685⟩ := exists_scale_and_small_parameter a B N C.base hBc h_arg_13153 h_loc_4955 h_arg_5931 hell
  set S := B ∩ {z | ‖exists_monic_annihilator_of_commute a z‖ < ε} with hS
  have hSo : IsOpen S := hB.1.inter (isOpen_lt hell.norm continuous_const)
  have h_subset_49 : S ⊆ C.base := h_loc_15685.trans h_loc_20061
  have hCB : (C.exists_algebraically_closed_lift B).Num_100 := algebraic_coordinates_of_basis.restrict B hB.1 h_subset_80
  have hCS : (C.exists_algebraically_closed_lift S).Num_100 := algebraic_coordinates_of_basis.restrict S hSo h_subset_49
  have h_le_1955 : (C.exists_algebraically_closed_lift N).Num_100 := algebraic_coordinates_of_basis.restrict N h_loc_4955 h_loc_20061
  have h_loc_4393 : (C.exists_algebraically_closed_lift N).LocalSectionAxioms := exists_map_of_projective_relations.germ (n + 1) Y (C.exists_algebraically_closed_lift N) h_le_1955
  have h_loc_2267 : (C.exists_algebraically_closed_lift S).FiberCountingMeasure := exists_map_of_projective_relations.mass (n + 1) Y (C.exists_algebraically_closed_lift S) hCS
  have mem_bot_of_is_algebraic : ContinuousOn g (C.exists_algebraically_closed_lift N).prime_quotient_substitution_relations :=
    (h_loc_4393.smooth ℂ g (h_loc_4393.integral_of_derivation_valuation_bounds g hg).1).1
  have hwc : ContinuousOn (wt g (φ + C.α)) (C.exists_algebraically_closed_lift S).prime_quotient_substitution_relations := by
    have hsub : (C.exists_algebraically_closed_lift S).prime_quotient_substitution_relations ⊆ (C.exists_algebraically_closed_lift N).prime_quotient_substitution_relations := fun x hx => h_loc_15685 hx
    have h_loc_2927 : (C.exists_algebraically_closed_lift S).prime_quotient_substitution_relations ⊆ C.prime_quotient_substitution_relations := fun x hx => h_subset_49 hx
    unfold wt
    exact ENNReal.continuous_ofReal.comp_continuousOn
      (((mem_bot_of_is_algebraic.mono hsub).norm.pow 2).mul (h_loc_9247.mono h_loc_2927).neg.rexp)
  have h_loc_18941 : ∫⁻ x in (C.exists_algebraically_closed_lift B).p ⁻¹' ((C.exists_algebraically_closed_lift B).base ∩ {z | ‖exists_monic_annihilator_of_commute a z‖ < ε}),
      wt g (φ + (C.exists_algebraically_closed_lift B).α) x ∂(C.exists_algebraically_closed_lift B).μ ≤
        ENNReal.ofReal (ε ^ 2) * ((10 * M : ℝ≥0) : ℝ≥0∞) := by
    have := hC.borel
    have h_loc_22687 : MeasurableSet (C.p ⁻¹' S) := (hSo.preimage hC.cont).measurableSet
    have hμ : ((C.exists_algebraically_closed_lift B).μ).restrict
        ((C.exists_algebraically_closed_lift B).p ⁻¹' ((C.exists_algebraically_closed_lift B).base ∩ {z | ‖exists_monic_annihilator_of_commute a z‖ < ε})) =
          (C.exists_algebraically_closed_lift S).μ := by
      show (C.μ.restrict (C.p ⁻¹' B)).restrict (C.p ⁻¹' S) = C.μ.restrict (C.p ⁻¹' S)
      rw [Measure.restrict_restrict h_loc_22687, inter_eq_left.2 (preimage_mono inter_subset_left)]
    rw [hμ]
    refine (h_loc_2267.fibre _ hwc).trans_le ?_
    calc ∫⁻ ξ in (C.exists_algebraically_closed_lift S).base, ∑' x : (C.exists_algebraically_closed_lift S).p ⁻¹' {ξ}, wt g (φ + C.α) x
        ≤ ∫⁻ ξ in S, 3 * ∑' x : C.p ⁻¹' {exists_map_of_aeval_eq_zero_iff a (Fin.tail ξ)}, wt f (φ + C.α) x :=
          setLIntegral_mono' hSo.measurableSet fun ξ hξ => h_le_8060 ξ (h_loc_15685 hξ)
      _ ≤ ∫⁻ ξ in {z | ‖exists_monic_annihilator_of_commute a z‖ < ε},
            3 * ∑' x : C.p ⁻¹' {exists_map_of_aeval_eq_zero_iff a (Fin.tail ξ)}, wt f (φ + C.α) x :=
          lintegral_mono_set inter_subset_right
      _ ≤ ENNReal.ofReal (Real.pi * ε ^ 2) *
            ∫⁻ η, 3 * ∑' x : C.p ⁻¹' {exists_map_of_aeval_eq_zero_iff a η}, wt f (φ + C.α) x :=
          (theta_subobject n a).2.2 (fun η => 3 * ∑' x : C.p ⁻¹' {exists_map_of_aeval_eq_zero_iff a η}, wt f (φ + C.α) x) ε
      _ = ENNReal.ofReal (Real.pi * ε ^ 2) * (3 * C.auxiliary_weight a (wt f (φ + C.α))) :=
          congrArg (fun t => ENNReal.ofReal (Real.pi * ε ^ 2) * t)
            (lintegral_const_mul' 3 _ (by norm_num))
      _ ≤ ENNReal.ofReal (Real.pi * ε ^ 2) * (3 * M) := by gcongr
      _ = ENNReal.ofReal (Real.pi * ε ^ 2) * 3 * M := by ring
      _ ≤ ENNReal.ofReal (ε ^ 2) * 10 * M := mul_le_mul_of_nonneg_right (three_mul_disk_area_le ε) zero_le
      _ = ENNReal.ofReal (ε ^ 2) * ((10 * M : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
  have h_ne_zero_686 : (C.exists_algebraically_closed_lift B).AnalyticPlurisubharmonicFunction φ :=
    ⟨fun x hx => hφ.1 x (h_subset_80 hx), fun x hx v => hφ.2 x (h_subset_80 hx) v⟩
  have h_le_396 : ((C.exists_algebraically_closed_lift B).exists_algebraically_closed_lift ((C.exists_algebraically_closed_lift B).base ∩ {z | ‖exists_monic_annihilator_of_commute a z‖ < ε})).DifferentiablePointGerm g :=
    fun x hx => hg x (h_loc_15685 hx)
  obtain ⟨F, hF, hFg, h_arg_5442⟩ :=
    hc n Y (C.exists_algebraically_closed_lift B) a φ g ε (10 * M) hCB hB h_ne_zero_686 hε congruent_one_pow h_le_396 h_loc_18941
  refine ⟨F, hF, fun x hxB hx0 => (hFg x hxB hx0).trans (hgf x (h_subset_80 hxB) hx0), ?_⟩
  calc ∫⁻ x in C.p ⁻¹' B, wt F (φ + 2 • C.α) x ∂C.μ
      = ∫⁻ x, wt F (φ + 2 • (C.exists_algebraically_closed_lift B).α) x ∂(C.exists_algebraically_closed_lift B).μ := rfl
    _ ≤ c * ENNReal.ofReal (1 + exists_bounded_radical_certificate a) * ((10 * M : ℝ≥0) : ℝ≥0∞) := h_arg_5442
    _ = ((10 * c : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (1 + exists_bounded_radical_certificate a) * M := by push_cast; ring

end measure_condition_of_continuous_map

theorem measure_condition_of_continuous_map : auxiliary_uniformity_condition := by
  exact _root_.w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis.measure_condition_of_continuous_map.prime_specialization_of_uniformizer

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
