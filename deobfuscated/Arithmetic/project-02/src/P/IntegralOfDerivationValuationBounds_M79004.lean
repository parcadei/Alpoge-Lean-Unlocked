import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

namespace differential_measure_comparison

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
open Hyperbolic_1 (Space_1)

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ}

def proj (a z : Space_1 (n + 1)) : Space_1 (n + 1) := exists_map_of_aeval_eq_zero_iff a (Fin.tail z)

def Bou_100 (C : AuxiliaryPolynomialBounds Y (n + 1)) (a : Space_1 (n + 1)) (x y : Y) : Prop :=
  ∃ O σ, C.evaluation_chart_condition O σ ∧ Convex ℝ O ∧ C.p x ∈ O ∧ proj a (C.p x) ∈ O ∧ σ (C.p x) = x ∧
    σ (proj a (C.p x)) = y

open Classical in
def exists_representatives_preserving_relations (C : AuxiliaryPolynomialBounds Y (n + 1)) (a : Space_1 (n + 1)) (x : Y) : Y :=
  if h : ∃ y, Bou_100 C a x y then h.choose else x

lemma evaluation_chart_inter_open {C : AuxiliaryPolynomialBounds Y (n + 1)} {O O' : Set (Space_1 (n + 1))} {σ : Space_1 (n + 1) → Y}
    (h : C.evaluation_chart_condition O σ) (h_loc_12522 : IsOpen O') : C.evaluation_chart_condition (O ∩ O') σ :=
  ⟨h.1.inter h_loc_12522, inter_subset_left.trans h.2.1, h.2.2.1.mono inter_subset_left,
    fun ξ hξ => h.2.2.2 ξ hξ.1⟩

lemma convex_projection_estimate {C : AuxiliaryPolynomialBounds Y (n + 1)} (hG : C.LocalSectionAxioms) (a : Space_1 (n + 1)) {x : Y}
    {O : Set (Space_1 (n + 1))} {σ : Space_1 (n + 1) → Y} (hs : C.evaluation_chart_condition O σ) (hc : Convex ℝ O)
    (h1 : C.p x ∈ O) (h2 : proj a (C.p x) ∈ O) (h3 : σ (C.p x) = x) :
    exists_representatives_preserving_relations C a x = σ (proj a (C.p x)) := by
  have hex : ∃ y, Bou_100 C a x y := ⟨_, O, σ, hs, hc, h1, h2, h3, rfl⟩
  obtain ⟨O', σ', hs', hc', h_loc_21736, h2', h_loc_24669, h_loc_2751⟩ := hex.choose_spec
  have hr : exists_representatives_preserving_relations C a x = hex.choose := by simp only [exists_representatives_preserving_relations, hex, ↓reduceDIte]
  rw [hr, ← h_loc_2751]
  have det_eq_weight_two_minor : C.evaluation_chart_condition (O' ∩ O) σ := by rw [inter_comm]; exact evaluation_chart_inter_open hs hs'.1
  have heq : EqOn σ' σ (O' ∩ O) :=
    hG.unique _ σ' σ (evaluation_chart_inter_open hs' hs.1) det_eq_weight_two_minor (hc'.inter hc).isPreconnected
      ⟨C.p x, ⟨h_loc_21736, h1⟩, h_loc_24669.trans h3.symm⟩
  exact heq ⟨h2', h2⟩

lemma projection_preserves_relations {C : AuxiliaryPolynomialBounds Y (n + 1)} (hG : C.LocalSectionAxioms) (a : Space_1 (n + 1))
    {O : Set (Space_1 (n + 1))} {σ : Space_1 (n + 1) → Y} (hs : C.evaluation_chart_condition O σ) (hc : Convex ℝ O)
    {ξ : Space_1 (n + 1)} (h1 : ξ ∈ O) (h2 : proj a ξ ∈ O) : exists_representatives_preserving_relations C a (σ ξ) = σ (proj a ξ) := by
  have hp : C.p (σ ξ) = ξ := hs.2.2.2 ξ h1
  have := convex_projection_estimate hG a hs hc (by rw [hp]; exact h1) (by rw [hp]; exact h2) (by rw [hp])
  rw [this, hp]

lemma continuous_proj_1 (hS : admissible_prime_weights) (a : Space_1 (n + 1)) : Continuous (proj a) :=
  (hS n a).2.1.continuous.comp
    (continuous_pi fun i => continuous_apply (Fin.succ i) : Continuous fun z : Space_1 (n + 1) =>
      Fin.tail z)

lemma differentiable_at_fin_tail (z : Space_1 (n + 1)) :
    DifferentiableAt ℂ (fun ξ : Space_1 (n + 1) => Fin.tail ξ) z :=
  differentiableAt_pi.2 fun i => differentiableAt_apply (Fin.succ i) z

def directional_level_set (C : AuxiliaryPolynomialBounds Y (n + 1)) (a : Space_1 (n + 1)) (φ : Y → ℝ) : Set (Space_1 (n + 1)) :=
  {z | ∃ ρ, ball (proj a z) ρ ⊆ C.base ∧ z ∈ ball (proj a z) ρ ∧
    ∀ x ∈ C.p ⁻¹' {z}, φ (exists_representatives_preserving_relations C a x) < φ x + 1}

lemma representative_eq_of_vanishing {C : AuxiliaryPolynomialBounds Y (n + 1)} (hC : C.Num_100) (hG : C.LocalSectionAxioms) (hS : admissible_prime_weights)
    (a : Space_1 (n + 1)) {x : Y} (hx : x ∈ C.prime_quotient_substitution_relations) (hl : exists_monic_annihilator_of_commute a (C.p x) = 0) : exists_representatives_preserving_relations C a x = x := by
  obtain ⟨z, hzx⟩ : ∃ z, C.p x = z := ⟨_, rfl⟩
  have hz : z ∈ C.base := hzx ▸ hx
  rw [hzx] at hl
  have hpz : proj a z = z := ((hS n a).1 z).2.2.1.1 hl
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hC.isOpen z hz
  obtain ⟨d, σ, commuting_matrix_polynomial_relation⟩ := hC.split (ball z ρ) isOpen_ball (convex_ball _ _) hb
  obtain ⟨i, -, hi⟩ := (commuting_matrix_polynomial_relation.2 z (mem_ball_self hρ)).surjOn (show x ∈ C.p ⁻¹' {z} from hzx)
  rw [← hi, projection_preserves_relations hG a (commuting_matrix_polynomial_relation.1 i) (convex_ball _ _) (mem_ball_self hρ)
    (by rw [hpz]; exact mem_ball_self hρ), hpz]

lemma mem_projection_domain_of_zero {C : AuxiliaryPolynomialBounds Y (n + 1)} (hC : C.Num_100) (hG : C.LocalSectionAxioms) (hS : admissible_prime_weights)
    (a : Space_1 (n + 1)) (φ : Y → ℝ) {z : Space_1 (n + 1)} (hz : z ∈ C.base) (hl : exists_monic_annihilator_of_commute a z = 0) :
    z ∈ directional_level_set C a φ := by
  have hpz : proj a z = z := ((hS n a).1 z).2.2.1.1 hl
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hC.isOpen z hz
  refine ⟨ρ, by rw [hpz]; exact hb, by rw [hpz]; exact mem_ball_self hρ, ?_⟩
  intro x hx
  have hx' : C.p x = z := hx
  have hxd : x ∈ C.prime_quotient_substitution_relations := by show C.p x ∈ C.base; rw [hx']; exact hz
  rw [representative_eq_of_vanishing hC hG hS a hxd (by rw [hx']; exact hl)]
  linarith

lemma is_open_projection_domain {C : AuxiliaryPolynomialBounds Y (n + 1)} (hC : C.Num_100) (hG : C.LocalSectionAxioms) (hS : admissible_prime_weights)
    (a : Space_1 (n + 1)) {φ : Y → ℝ} (hφ : ContinuousOn φ C.prime_quotient_substitution_relations) : IsOpen (directional_level_set C a φ) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨ρ, hsub, hz, hw⟩
  obtain ⟨d, σ, commuting_matrix_polynomial_relation⟩ := hC.split (ball (proj a z) ρ) isOpen_ball (convex_ball _ _) hsub
  have hpc := continuous_proj_1 hS a
  have h_loc_4461 : proj a z ∈ ball (proj a z) ρ := mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  have hd : ∀ᶠ ξ in 𝓝 z, dist ξ (proj a ξ) + dist (proj a ξ) (proj a z) < ρ := by
    have hcont : Continuous fun ξ => dist ξ (proj a ξ) + dist (proj a ξ) (proj a z) :=
      (continuous_id.dist hpc).add (hpc.dist continuous_const)
    have h0 : dist z (proj a z) + dist (proj a z) (proj a z) < ρ := by
      rw [dist_self, add_zero]; exact mem_ball.1 hz
    exact hcont.continuousAt.eventually_lt continuousAt_const h0
  have hwt : ∀ i, ∀ᶠ ξ in 𝓝 z, φ (σ i (proj a ξ)) < φ (σ i ξ) + 1 := by
    intro i
    have hs := commuting_matrix_polynomial_relation.1 i
    have h_mem_1318 : ContinuousOn (fun ξ => φ (σ i ξ)) (ball (proj a z) ρ) :=
      hφ.comp hs.2.2.1 (fun ξ hξ => by
        show C.p (σ i ξ) ∈ C.base
        rw [hs.2.2.2 ξ hξ]; exact hsub hξ)
    have c1 : ContinuousAt (fun ξ => φ (σ i ξ)) z := h_mem_1318.continuousAt (isOpen_ball.mem_nhds hz)
    have c2 : ContinuousAt (fun ξ => φ (σ i (proj a ξ))) z :=
      (h_mem_1318.continuousAt (isOpen_ball.mem_nhds h_loc_4461)).comp hpc.continuousAt
    have h0 : φ (σ i (proj a z)) < φ (σ i z) + 1 := by
      have := hw (σ i z) (show C.p (σ i z) = z from hs.2.2.2 z hz)
      rwa [projection_preserves_relations hG a hs (convex_ball _ _) hz h_loc_4461] at this
    exact c2.eventually_lt (c1.add continuousAt_const) h0
  filter_upwards [hd, Filter.eventually_all.2 hwt] with ξ hξ h_loc_24381
  have h_mem_1303 : ξ ∈ ball (proj a z) ρ :=
    mem_ball.2 (lt_of_le_of_lt (dist_triangle _ _ _) hξ)
  have h_mem_448 : proj a ξ ∈ ball (proj a z) ρ :=
    mem_ball.2 (by linarith [dist_nonneg (x := ξ) (y := proj a ξ)])
  refine ⟨ρ - dist (proj a ξ) (proj a z), ?_, ?_, ?_⟩
  · exact (ball_subset_ball' (by linarith)).trans hsub
  · rw [mem_ball]; linarith
  · intro x hx
    obtain ⟨i, -, rfl⟩ := (commuting_matrix_polynomial_relation.2 ξ h_mem_1303).surjOn hx
    rw [projection_preserves_relations hG a (commuting_matrix_polynomial_relation.1 i) (convex_ball _ _) h_mem_1303 h_mem_448]
    exact h_loc_24381 i

omit [MeasurableSpace Y] [TopologicalSpace Y] in
lemma finsupp_weight_bound {x y : Y} (φ : Y → ℝ) (f : Y → ℂ) (h : φ y < φ x + 1) :
    ENNReal.ofReal (‖f y‖ ^ 2 * Real.exp (-φ x)) ≤ 3 * wt f φ y := by
  unfold wt
  have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
  rw [h3, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have he1 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; norm_num at this; linarith
  have he : Real.exp (-φ x) ≤ 3 * Real.exp (-φ y) := by
    calc Real.exp (-φ x) ≤ Real.exp (1 + -φ y) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp 1 * Real.exp (-φ y) := Real.exp_add _ _
      _ ≤ 3 * Real.exp (-φ y) := mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le
  calc ‖f y‖ ^ 2 * Real.exp (-φ x) ≤ ‖f y‖ ^ 2 * (3 * Real.exp (-φ y)) :=
        mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = 3 * (‖f y‖ ^ 2 * Real.exp (-φ y)) := by ring

lemma integral_of_derivation_valuation_bounds {C : AuxiliaryPolynomialBounds Y (n + 1)} (hC : C.Num_100) (hG : C.LocalSectionAxioms) (hS : admissible_prime_weights) (a : Space_1 (n + 1))
    (φ : Y → ℝ) {f : Y → ℂ} (hf : C.auxiliary_function_condition a f) :
    (C.exists_algebraically_closed_lift (directional_level_set C a φ)).DifferentiablePointGerm fun x => f (exists_representatives_preserving_relations C a x) := by
  intro x hx
  change C.p x ∈ directional_level_set C a φ at hx
  change DifferentiableAt ℂ ((fun x => f (exists_representatives_preserving_relations C a x)) ∘ C.sec x) (C.p x)
  obtain ⟨z, hzx⟩ : ∃ z, C.p x = z := ⟨_, rfl⟩
  rw [hzx] at hx ⊢
  obtain ⟨ρ, hsub, hz, -⟩ := hx
  obtain ⟨d, σ, commuting_matrix_polynomial_relation⟩ := hC.split (ball (proj a z) ρ) isOpen_ball (convex_ball _ _) hsub
  have h_loc_4461 : proj a z ∈ ball (proj a z) ρ := mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  obtain ⟨i, -, hi⟩ := (commuting_matrix_polynomial_relation.2 z hz).surjOn (show x ∈ C.p ⁻¹' {z} from hzx)
  have hs := commuting_matrix_polynomial_relation.1 i
  have h_loc_2874 : C.sec x =ᶠ[𝓝 z] σ i := by rw [← hi]; exact (hG.analytic_family_specialization_1 _ _ hs).2 z hz
  have exi_115 : ((fun x => f (exists_representatives_preserving_relations C a x)) ∘ C.sec x) =ᶠ[𝓝 z]
      fun ξ => f (σ i (exists_map_of_aeval_eq_zero_iff a (Fin.tail ξ))) := by
    have hO : ∀ᶠ ξ in 𝓝 z, ξ ∈ ball (proj a z) ρ := isOpen_ball.mem_nhds hz
    have h_loc_12522 : ∀ᶠ ξ in 𝓝 z, proj a ξ ∈ ball (proj a z) ρ :=
      (continuous_proj_1 hS a).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds h_loc_4461)
    filter_upwards [h_loc_2874, hO, h_loc_12522] with ξ h1 h2 h3
    simp only [Function.comp_apply]
    rw [h1, projection_preserves_relations hG a hs (convex_ball _ _) h2 h3]
    rfl
  have hdiff : DifferentiableAt ℂ (fun ξ : Space_1 (n + 1) => f (σ i (exists_map_of_aeval_eq_zero_iff a (Fin.tail ξ)))) z := by
    have hF := hf _ _ hs
    have hopen : IsOpen (exists_map_of_aeval_eq_zero_iff a ⁻¹' ball (proj a z) ρ) :=
      isOpen_ball.preimage (hS n a).2.1.continuous
    have hmem : Fin.tail z ∈ exists_map_of_aeval_eq_zero_iff a ⁻¹' ball (proj a z) ρ := h_loc_4461
    exact (hF.differentiableAt (hopen.mem_nhds hmem)).comp z (differentiable_at_fin_tail z)
  exact hdiff.congr_of_eventuallyEq exi_115

lemma sums_1 {C : AuxiliaryPolynomialBounds Y (n + 1)} (hC : C.Num_100) (hG : C.LocalSectionAxioms) (a : Space_1 (n + 1))
    (φ : Y → ℝ) (f : Y → ℂ) {z : Space_1 (n + 1)} (h_le_7404 : z ∈ directional_level_set C a φ) :
    ∑' x : C.p ⁻¹' {z}, wt (fun x => f (exists_representatives_preserving_relations C a x)) φ x ≤
      3 * ∑' x : C.p ⁻¹' {exists_map_of_aeval_eq_zero_iff a (Fin.tail z)}, wt f φ x := by
  obtain ⟨ρ, hsub, hz, hw⟩ := h_le_7404
  obtain ⟨d, σ, commuting_matrix_polynomial_relation⟩ := hC.split (ball (proj a z) ρ) isOpen_ball (convex_ball _ _) hsub
  have h_loc_4461 : proj a z ∈ ball (proj a z) ρ := mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  have is_unit_of_matrix_base_change : ∀ x : C.p ⁻¹' {z}, exists_representatives_preserving_relations C a x.1 ∈ C.p ⁻¹' {exists_map_of_aeval_eq_zero_iff a (Fin.tail z)} := by
    rintro ⟨x, hx⟩
    obtain ⟨i, -, rfl⟩ := (commuting_matrix_polynomial_relation.2 z hz).surjOn hx
    rw [projection_preserves_relations hG a (commuting_matrix_polynomial_relation.1 i) (convex_ball _ _) hz h_loc_4461]
    exact (commuting_matrix_polynomial_relation.1 i).2.2.2 _ h_loc_4461
  let m : C.p ⁻¹' {z} → C.p ⁻¹' {exists_map_of_aeval_eq_zero_iff a (Fin.tail z)} := fun x => ⟨exists_representatives_preserving_relations C a x.1, is_unit_of_matrix_base_change x⟩
  have hinj : Function.Injective m := by
    rintro ⟨x, hx⟩ ⟨x', hx'⟩ h
    obtain ⟨i, -, rfl⟩ := (commuting_matrix_polynomial_relation.2 z hz).surjOn hx
    obtain ⟨j, -, rfl⟩ := (commuting_matrix_polynomial_relation.2 z hz).surjOn hx'
    have h' : σ i (proj a z) = σ j (proj a z) := by
      have := congrArg Subtype.val h
      simp only [m] at this
      rwa [projection_preserves_relations hG a (commuting_matrix_polynomial_relation.1 i) (convex_ball _ _) hz h_loc_4461,
        projection_preserves_relations hG a (commuting_matrix_polynomial_relation.1 j) (convex_ball _ _) hz h_loc_4461] at this
    have hij : i = j := (commuting_matrix_polynomial_relation.2 _ h_loc_4461).injOn (mem_univ _) (mem_univ _) h'
    subst hij; rfl
  calc ∑' x : C.p ⁻¹' {z}, wt (fun x => f (exists_representatives_preserving_relations C a x)) φ x
      ≤ ∑' x : C.p ⁻¹' {z}, 3 * wt f φ (m x) :=
        ENNReal.tsum_le_tsum fun x => finsupp_weight_bound φ f (hw x.1 x.2)
    _ = 3 * ∑' x : C.p ⁻¹' {z}, wt f φ (m x) := ENNReal.tsum_mul_left
    _ ≤ 3 * ∑' y : C.p ⁻¹' {exists_map_of_aeval_eq_zero_iff a (Fin.tail z)}, wt f φ y :=
        by gcongr; exact ENNReal.tsum_comp_le_tsum_of_injective hinj fun y => wt f φ y

end differential_measure_comparison

theorem differential_measure_comparison : differential_measure_of_analytic_matrix := by
  intro exists_map_of_projective_relations hS n Y _ _ C a φ f hC hφ hf
  have hG : C.LocalSectionAxioms := exists_map_of_projective_relations.germ (n + 1) Y C hC
  refine ⟨differential_measure_comparison.directional_level_set C a φ, fun x => f (differential_measure_comparison.exists_representatives_preserving_relations C a x),
    differential_measure_comparison.is_open_projection_domain hC hG hS a hφ, fun z hz => ?_,
    fun z hz hl => differential_measure_comparison.mem_projection_domain_of_zero hC hG hS a φ hz hl, differential_measure_comparison.integral_of_derivation_valuation_bounds hC hG hS a φ hf,
    fun x hx hl => ?_, fun z hz => differential_measure_comparison.sums_1 hC hG a φ f hz⟩
  · obtain ⟨ρ, hsub, hzb, -⟩ := hz
    exact hsub hzb
  · show f _ = f x
    rw [differential_measure_comparison.representative_eq_of_vanishing hC hG hS a hx hl]

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
