import P.ModelLiftingPrinciples_M50454

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Count_1

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace period_transformation_condition_holds

variable {n : ℕ}

def polynomial_expression_bound_map_of_monomials (a ξ : Space_1 (n + 1)) : ℂ := ξ 0 - (a 0 + ∑ i : Fin n, a i.succ * ξ i.succ)

def paired_compatibility_data : Space_1 (n + 1) := Pi.single 0 1

lemma generators_add_eq_box (a ξ : Space_1 (n + 1)) (t : ℂ) : polynomial_expression_bound_map_of_monomials a (ξ + t • paired_compatibility_data) = polynomial_expression_bound_map_of_monomials a ξ + t := by
  simp [polynomial_expression_bound_map_of_monomials, paired_compatibility_data, Fin.succ_ne_zero]
  ring

lemma norm_smul_unit_vector (t : ℂ) : ‖t • (paired_compatibility_data : Space_1 (n + 1))‖ = ‖t‖ := by
  rw [norm_smul, paired_compatibility_data, Pi.norm_single, norm_one, mul_one]

lemma differentiable_linear_fraction (a : Space_1 (n + 1)) : Differentiable ℂ (polynomial_expression_bound_map_of_monomials a) := by
  unfold polynomial_expression_bound_map_of_monomials
  fun_prop

lemma continuous_linear_fraction (a : Space_1 (n + 1)) : Continuous (polynomial_expression_bound_map_of_monomials a) := (differentiable_linear_fraction a).continuous

lemma algebraic_over_adjoin (a : Space_1 (n + 1)) {O : Set (Space_1 (n + 1))} (hO : IsOpen O) {ξ : Space_1 (n + 1)}
    (hξ : ξ ∈ O) : ξ ∈ closure {η ∈ O | polynomial_expression_bound_map_of_monomials a η ≠ 0} := by
  have ht : Tendsto (fun t : ℂ => ξ + t • (paired_compatibility_data : Space_1 (n + 1))) (𝓝[≠] 0) (𝓝 ξ) := by
    have hc : Continuous (fun t : ℂ => ξ + t • (paired_compatibility_data : Space_1 (n + 1))) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ξ + t • paired_compatibility_data ∈ O := ht.eventually (hO.mem_nhds hξ)
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ -polynomial_expression_bound_map_of_monomials a ξ := by
    by_cases h : polynomial_expression_bound_map_of_monomials a ξ = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [h] using ht
    · exact (eventually_ne_nhds (by intro h'; apply h; linear_combination h')).filter_mono
        nhdsWithin_le_nhds
  filter_upwards [h1, h2] with t h1 h2
  refine ⟨h1, ?_⟩
  rw [generators_add_eq_box]
  intro h
  exact h2 (by linear_combination h)

lemma eq_zero_of_continuous_off_hyperplane (a : Space_1 (n + 1)) {O : Set (Space_1 (n + 1))} (hO : IsOpen O)
    {G : Space_1 (n + 1) → ℂ} (hG : ContinuousOn G O) (h0 : ∀ η ∈ O, polynomial_expression_bound_map_of_monomials a η ≠ 0 → G η = 0)
    {ξ : Space_1 (n + 1)} (hξ : ξ ∈ O) : G ξ = 0 := by
  have hc : ContinuousWithinAt G {η ∈ O | polynomial_expression_bound_map_of_monomials a η ≠ 0} ξ := (hG ξ hξ).mono (sep_subset _ _)
  have hm := hc.mem_closure_image (algebraic_over_adjoin a hO hξ)
  have hsub : G '' {η ∈ O | polynomial_expression_bound_map_of_monomials a η ≠ 0} ⊆ {0} := by
    rintro _ ⟨η, ⟨h1, h2⟩, rfl⟩
    exact h0 η h1 h2
  simpa using closure_mono hsub hm

lemma exponential_growth_estimate_1 (a : Space_1 (n + 1)) {ξ : Space_1 (n + 1)} (hl : polynomial_expression_bound_map_of_monomials a ξ = 0) {ρ : ℝ}
    (hρ : 0 < ρ) : ∀ᶠ z in 𝓝 ξ, ‖polynomial_expression_bound_map_of_monomials a z‖ < ρ / 4 ∧ dist z ξ < ρ / 4 := by
  have ht := (continuous_linear_fraction a).tendsto ξ
  rw [hl] at ht
  have h1 : ∀ᶠ z in 𝓝 ξ, ‖polynomial_expression_bound_map_of_monomials a z‖ < ρ / 4 := by
    have := ht.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  exact h1.and (Metric.ball_mem_nhds ξ (by positivity))

lemma shifted_point_mem_ball (a z ξ : Space_1 (n + 1)) {ρ : ℝ} (h_loc_12021 : ‖polynomial_expression_bound_map_of_monomials a z‖ < ρ / 4) (h_lt_573 : dist z ξ < ρ / 4)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) (ρ / 2)) : z + (t - polynomial_expression_bound_map_of_monomials a z) • paired_compatibility_data ∈ ball ξ ρ := by
  rw [mem_ball, dist_eq_norm] at *
  rw [sub_zero] at ht
  calc ‖z + (t - polynomial_expression_bound_map_of_monomials a z) • paired_compatibility_data - ξ‖ = ‖(z - ξ) + (t - polynomial_expression_bound_map_of_monomials a z) • paired_compatibility_data‖ := by congr 1; abel
    _ ≤ ‖z - ξ‖ + ‖t - polynomial_expression_bound_map_of_monomials a z‖ := by rw [← norm_smul_unit_vector (n := n)]; exact norm_add_le          _ _
    _ ≤ ‖z - ξ‖ + (‖t‖ + ‖polynomial_expression_bound_map_of_monomials a z‖) := by gcongr; exact norm_sub_le _ _
    _ < ρ / 4 + (ρ / 2 + ρ / 4) := by gcongr
    _ = ρ := by ring

lemma linear_form_affine_shift (a z : Space_1 (n + 1)) (t : ℂ) : polynomial_expression_bound_map_of_monomials a (z + (t - polynomial_expression_bound_map_of_monomials a z) • paired_compatibility_data) = t := by
  rw [generators_add_eq_box]; ring

lemma differentiable_affine_line (a z : Space_1 (n + 1)) :
    Differentiable ℂ (fun t : ℂ => z + (t - polynomial_expression_bound_map_of_monomials a z) • (paired_compatibility_data : Space_1 (n + 1))) := by
  fun_prop

lemma galois_embedding_estimate (a : Space_1 (n + 1)) {O : Set (Space_1 (n + 1))} (hO : IsOpen O)
    {h : Space_1 (n + 1) → ℂ} (hd : DifferentiableOn ℂ h O) (hz : ∀ η ∈ O, polynomial_expression_bound_map_of_monomials a η = 0 → h η = 0)
    {ξ : Space_1 (n + 1)} (hξ : ξ ∈ O) :
    ∃ r > 0, ∃ M : ℝ, ∀ z ∈ ball ξ r ∩ {η ∈ O | polynomial_expression_bound_map_of_monomials a η ≠ 0}, ‖h z / polynomial_expression_bound_map_of_monomials a z‖ ≤ M := by
  have hc : ContinuousAt h ξ := hd.continuousOn.continuousAt (hO.mem_nhds hξ)
  by_cases hl : polynomial_expression_bound_map_of_monomials a ξ = 0
  · obtain ⟨R, hR, h_loc_7541⟩ := Metric.isOpen_iff.mp hO ξ hξ
    obtain ⟨R', hR', h_arg_8570⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
    set ρ := min R R' with h_loc_19799
    have hρ : 0 < ρ := lt_min hR hR'
    have hball : ∀ w ∈ ball ξ ρ, w ∈ O ∧ ‖h w‖ ≤ 1 := by
      intro w hw
      refine ⟨h_loc_7541 (ball_subset_ball (min_le_left _ _) hw), ?_⟩
      have := h_arg_8570 (lt_of_lt_of_le (mem_ball.mp hw) (min_le_right _ _))
      rw [dist_eq_norm, hz ξ hξ hl, sub_zero] at this
      exact this.le
    obtain ⟨r, hr, computability_principle_3⟩ := Metric.eventually_nhds_iff_ball.mp (exponential_growth_estimate_1 a hl hρ)
    refine ⟨r, hr, 1 / (ρ / 2), fun z hz' => ?_⟩
    obtain ⟨h_loc_12021, h_lt_573⟩ := computability_principle_3 z hz'.1
    set φ : ℂ → ℂ := fun t => h (z + (t - polynomial_expression_bound_map_of_monomials a z) • paired_compatibility_data) with hφ
    have hmem := fun t (ht : t ∈ ball (0 : ℂ) (ρ / 2)) => shifted_point_mem_ball a z ξ h_loc_12021 h_lt_573 ht
    have h_diff_31 : DifferentiableOn ℂ φ (ball 0 (ρ / 2)) :=
      (hd.mono (fun w hw => (hball w hw).1)).comp (differentiable_affine_line a z).differentiableOn hmem
    have h_le_170 : φ 0 = 0 := by
      apply hz _ (hball _ (hmem 0 (mem_ball_self (by positivity)))).1
      exact linear_form_affine_shift a z 0
    have hmaps : MapsTo φ (ball 0 (ρ / 2)) (closedBall (φ 0) 1) := by
      intro t ht
      rw [mem_closedBall, h_le_170, dist_zero_right]
      exact (hball _ (hmem t ht)).2
    have combine_arithmetic_bounds : polynomial_expression_bound_map_of_monomials a z ∈ ball (0 : ℂ) (ρ / 2) := by
      rw [mem_ball, dist_zero_right]; linarith
    have key := Complex.norm_dslope_le_div_of_mapsTo_ball h_diff_31 hmaps combine_arithmetic_bounds
    rw [dslope_of_ne _ hz'.2.2, slope_def_module, h_le_170, sub_zero, sub_zero] at key
    have h_loc_21117 : φ (polynomial_expression_bound_map_of_monomials a z) = h z := by simp [hφ]
    rw [h_loc_21117, smul_eq_mul, inv_mul_eq_div] at key
    exact key
  · have hq : ContinuousAt (fun η => h η / polynomial_expression_bound_map_of_monomials a η) ξ := hc.div (continuous_linear_fraction a).continuousAt hl
    have exi_115 : ∀ᶠ z in 𝓝 ξ, ‖h z / polynomial_expression_bound_map_of_monomials a z‖ < ‖h ξ / polynomial_expression_bound_map_of_monomials a ξ‖ + 1 :=
      hq.norm.eventually (gt_mem_nhds (by linarith))
    obtain ⟨r, hr, computability_principle_3⟩ := Metric.eventually_nhds_iff_ball.mp exi_115
    exact ⟨r, hr, _, fun z hz' => (computability_principle_3 z hz'.1).le⟩

lemma exists_holomorphic_factor_of_vanishing (h_loc_874 : meromorphic_extension_condition_2) (a : Space_1 (n + 1)) {O : Set (Space_1 (n + 1))} (hO : IsOpen O)
    {h : Space_1 (n + 1) → ℂ} (hd : DifferentiableOn ℂ h O) (hz : ∀ η ∈ O, polynomial_expression_bound_map_of_monomials a η = 0 → h η = 0) :
    ∃ G, DifferentiableOn ℂ G O ∧ ∀ η ∈ O, h η = polynomial_expression_bound_map_of_monomials a η * G η := by
  have hdi_100 : DifferentiableOn ℂ (fun η => h η / polynomial_expression_bound_map_of_monomials a η) {η ∈ O | polynomial_expression_bound_map_of_monomials a η ≠ 0} := by
    have : DifferentiableOn ℂ (fun η => h η * (polynomial_expression_bound_map_of_monomials a η)⁻¹) {η ∈ O | polynomial_expression_bound_map_of_monomials a η ≠ 0} :=
      (hd.mono (sep_subset _ _)).mul
        ((differentiable_linear_fraction a).differentiableOn.inv (fun η hη => hη.2))
    simpa only [div_eq_mul_inv] using this
  obtain ⟨G, hG, h_loc_10555⟩ := h_loc_874 (n + 1) O (polynomial_expression_bound_map_of_monomials a) (fun η => h η / polynomial_expression_bound_map_of_monomials a η) hO
    (differentiable_linear_fraction a).differentiableOn (fun ξ hξ => algebraic_over_adjoin a hO hξ) hdi_100 (by
      intro ξ hξ
      obtain ⟨r, hr, M, hM⟩ := galois_embedding_estimate a hO hd hz hξ
      refine ⟨r, hr, ?_⟩
      calc ∫⁻ z in ball ξ r ∩ {η ∈ O | polynomial_expression_bound_map_of_monomials a η ≠ 0}, ‖h z / polynomial_expression_bound_map_of_monomials a z‖ₑ ^ 2
          ≤ ∫⁻ _ in ball ξ r ∩ {η ∈ O | polynomial_expression_bound_map_of_monomials a η ≠ 0}, ENNReal.ofReal M ^ 2 := by
            apply setLIntegral_mono measurable_const
            intro z hz'
            gcongr
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hM z hz')
        _ < ⊤ := by
            rw [setLIntegral_const]
            exact ENNReal.mul_lt_top (by simp)
              (lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top))
  refine ⟨G, hG, fun η hη => ?_⟩
  have := eq_zero_of_continuous_off_hyperplane a hO (G := fun η => h η - polynomial_expression_bound_map_of_monomials a η * G η)
    (hd.continuousOn.sub ((continuous_linear_fraction a).continuousOn.mul hG.continuousOn))
    (fun η hη hl => by
      show h η - polynomial_expression_bound_map_of_monomials a η * G η = 0
      rw [h_loc_10555 ⟨hη, hl⟩]
      field_simp
      ring) hη
  exact sub_eq_zero.mp this

lemma vanishing_of_coordinate_factor (a : Space_1 (n + 1)) {O : Set (Space_1 (n + 1))} (hO : IsOpen O)
    {h : Space_1 (n + 1) → ℂ}
    (height_ratio_le : ∀ u : ℕ, ∃ G, DifferentiableOn ℂ G O ∧ ∀ η ∈ O, h η = polynomial_expression_bound_map_of_monomials a η ^ u * G η)
    {ξ : Space_1 (n + 1)} (hξ : ξ ∈ O) (hl : polynomial_expression_bound_map_of_monomials a ξ = 0) : ∀ᶠ η in 𝓝 ξ, h η = 0 := by
  obtain ⟨R, hR, h_loc_7541⟩ := Metric.isOpen_iff.mp hO ξ hξ
  have hd : DifferentiableOn ℂ h O := by
    obtain ⟨G, hG, h_loc_10555⟩ := height_ratio_le 0
    exact hG.congr (fun η hη => by simpa using h_loc_10555 η hη)
  filter_upwards [exponential_growth_estimate_1 a hl hR] with z ⟨h_loc_12021, h_lt_573⟩
  set φ : ℂ → ℂ := fun t => h (z + (t - polynomial_expression_bound_map_of_monomials a z) • paired_compatibility_data) with hφ
  have hmem := fun t (ht : t ∈ ball (0 : ℂ) (R / 2)) => h_loc_7541 (shifted_point_mem_ball a z ξ h_loc_12021 h_lt_573 ht)
  have hφa : AnalyticOnNhd ℂ φ (ball 0 (R / 2)) :=
    (hd.comp (differentiable_affine_line a z).differentiableOn hmem).analyticOnNhd isOpen_ball
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (R / 2) := mem_ball_self (by positivity)
  have htop : analyticOrderAt φ 0 = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.mpr (fun u => ?_)
    rw [natCast_le_analyticOrderAt (hφa 0 h0)]
    obtain ⟨G, hG, h_loc_10555⟩ := height_ratio_le u
    refine ⟨fun t => G (z + (t - polynomial_expression_bound_map_of_monomials a z) • paired_compatibility_data),
      (hG.comp (differentiable_affine_line a z).differentiableOn hmem).analyticOnNhd isOpen_ball 0 h0, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    simp only [hφ, sub_zero, smul_eq_mul]
    rw [h_loc_10555 _ (hmem t ht), linear_form_affine_shift]
  rw [analyticOrderAt_eq_top] at htop
  have house_zero_2 := hφa.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) (R / 2)).isPreconnected h0 htop
  have combine_arithmetic_bounds : polynomial_expression_bound_map_of_monomials a z ∈ ball (0 : ℂ) (R / 2) := by
    rw [mem_ball, dist_zero_right]; linarith
  have := house_zero_2 combine_arithmetic_bounds
  simpa [hφ] using this

lemma aeval_ternary_specialization {m : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    (F : Fin (n + 1) → MvPolynomial (Fin m) ℂ)
    (η : Space_1 m) : MvPolynomial.eval η (MvPolynomial.aeval F P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval η (F i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

lemma cone_condition_of_prime_windows {X : Type} (U : BoundaryClosedFlags X (n + 1)) (a : Space_1 (n + 1))
    (exists_bounded_automorphy_factor_1 : (U.slice a).Δ ≠ 0) : ∃ ξ : Space_1 (n + 1), polynomial_expression_bound_map_of_monomials a ξ = 0 ∧ MvPolynomial.eval ξ U.Δ ≠ 0 := by
  obtain ⟨η, hη⟩ : ∃ η : Space_1 n, MvPolynomial.eval η (U.slice a).Δ ≠ 0 := by
    by_contra szp_100
    push Not at szp_100
    exact exists_bounded_automorphy_factor_1 (MvPolynomial.funext (fun η => by simpa using szp_100 η))
  refine ⟨Fin.cons (a 0 + ∑ i : Fin n, a i.succ * η i) η, by simp [polynomial_expression_bound_map_of_monomials], ?_⟩
  convert hη using 1
  simp only [BoundaryClosedFlags.slice]
  rw [aeval_ternary_specialization]
  congr 2
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

end period_transformation_condition_holds

theorem period_transformation_condition_holds : period_transformation_condition_1 := by
  intro l n X _ U a f hU hf
  obtain ⟨hpc, hcard, -, hloc, h_loc_23680, -, -, hcomp⟩ := l.analytic_family_specialization_1 (n + 1) X U hU
  have complex_function_pairing : ∀ x, U.gram_form_eq_quadratic_of_sum a x = period_transformation_condition_holds.polynomial_expression_bound_map_of_monomials a (U.p x) := fun x => rfl
  have h_loc_20222 : ∀ x ∈ U.Ω, ∃ O σ, U.evaluation_chart_condition O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x := by
    intro x hx
    obtain ⟨O, σ, hs, h1, h2, -⟩ := (h_loc_23680 f).1 hf x hx
    exact ⟨O, σ, hs, h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hz x hx
    obtain ⟨O, σ, hs, h1, h2⟩ := h_loc_20222 x hx
    have := period_transformation_condition_holds.eq_zero_of_continuous_off_hyperplane a hs.1 (G := f ∘ σ) (hf O σ hs).continuousOn
      (fun η hη hl => by
        have h3 := hz (σ η) (hs.2.2 η hη).1
        rw [complex_function_pairing, (hs.2.2 η hη).2] at h3
        exact (mul_eq_zero.mp h3).resolve_left hl) h1
    simpa [h2] using this
  · intro exists_bounded_automorphy_factor_1
    have h_loc_12753 : ∀ O σ, U.evaluation_chart_condition O σ →
        ∃ G, DifferentiableOn ℂ G O ∧ ∀ η ∈ O, f (σ η) = period_transformation_condition_holds.polynomial_expression_bound_map_of_monomials a η * G η := by
      intro O σ hs
      refine period_transformation_condition_holds.exists_holomorphic_factor_of_vanishing l.differentiability_condition_13 a hs.1 (hf O σ hs) (fun η hη hl => ?_)
      refine exists_bounded_automorphy_factor_1 _ ⟨(hs.2.2 η hη).1, ?_⟩
      rw [(hs.2.2 η hη).2]
      exact sub_eq_zero.mp hl
    set S' : Set X := {y | y ∈ U.Ω ∧ U.gram_form_eq_quadratic_of_sum a y ≠ 0} with hS'
    have h_mem_2040 : S' ⊆ U.Ω := fun y hy => hy.1
    let g : X → ℂ := fun x => limUnder (𝓝[S'] x) (fun y => f y / U.gram_form_eq_quadratic_of_sum a y)
    have hg : ∀ O σ, U.evaluation_chart_condition O σ → ∀ G, DifferentiableOn ℂ G O →
        (∀ η ∈ O, f (σ η) = period_transformation_condition_holds.polynomial_expression_bound_map_of_monomials a η * G η) → ∀ ξ ∈ O, g (σ ξ) = G ξ := by
      intro O σ hs G hG h_loc_10555 ξ hξ
      have hx := hs.2.2 ξ hξ
      have : (𝓝[S'] (σ ξ)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot]
        have nonvanishing_on_closed_ball_of_frequently := period_transformation_condition_holds.algebraic_over_adjoin a hs.1 hξ
        have hc : ContinuousWithinAt σ {η ∈ O | period_transformation_condition_holds.polynomial_expression_bound_map_of_monomials a η ≠ 0} ξ :=
          (hs.2.1 ξ hξ).mono (sep_subset _ _)
        refine closure_mono ?_ (hc.mem_closure_image nonvanishing_on_closed_ball_of_frequently)
        rintro _ ⟨η, ⟨h1, h2⟩, rfl⟩
        exact ⟨(hs.2.2 η h1).1, by rw [complex_function_pairing, (hs.2.2 η h1).2]; exact h2⟩
      apply Filter.Tendsto.limUnder_eq
      have exists_ad_nilpotent_eigenvector_of_row_pairings : Tendsto U.p (𝓝[U.Ω] (σ ξ)) (𝓝 ξ) := by
        have := hpc (σ ξ) hx.1
        rw [ContinuousWithinAt, hx.2] at this
        exact this
      have h_loc_2815 : Tendsto (G ∘ U.p) (𝓝[U.Ω] (σ ξ)) (𝓝 (G ξ)) :=
        ((hG.continuousOn.continuousAt (hs.1.mem_nhds hξ)).tendsto).comp exists_ad_nilpotent_eigenvector_of_row_pairings
      refine (h_loc_2815.mono_left (nhdsWithin_mono _ h_mem_2040)).congr' ?_
      have h1 : ∀ᶠ y in 𝓝[U.Ω] (σ ξ), σ (U.p y) = y := hloc O σ hs ξ hξ
      have h2 : ∀ᶠ y in 𝓝[U.Ω] (σ ξ), U.p y ∈ O := exists_ad_nilpotent_eigenvector_of_row_pairings (hs.1.mem_nhds hξ)
      filter_upwards [nhdsWithin_mono _ h_mem_2040 h1, nhdsWithin_mono _ h_mem_2040 h2, self_mem_nhdsWithin]
        with y hy1 hy2 h_loc_18248
      have e := h_loc_10555 _ hy2
      rw [hy1] at e
      have eva_108 : U.gram_form_eq_quadratic_of_sum a y ≠ 0 := h_loc_18248.2
      rw [Function.comp_apply, eq_div_iff eva_108, e, complex_function_pairing]
      ring
    refine ⟨g, fun O σ hs => ?_, fun x hx => ?_⟩
    · obtain ⟨G, hG, h_loc_10555⟩ := h_loc_12753 O σ hs
      exact hG.congr (fun ξ hξ => hg O σ hs G hG h_loc_10555 ξ hξ)
    · obtain ⟨O, σ, hs, h1, h2⟩ := h_loc_20222 x hx
      obtain ⟨G, hG, h_loc_10555⟩ := h_loc_12753 O σ hs
      have e1 := h_loc_10555 _ h1
      have e2 := hg O σ hs G hG h_loc_10555 _ h1
      rw [h2] at e1 e2
      rw [e1, e2, complex_function_pairing]
  · intro exists_bounded_automorphy_factor_1 height_ratio_le x0 hx0
    by_contra eva_108
    set V : BoundaryClosedFlags X (n + 1) := ⟨connectedComponentIn U.Ω x0, U.p, U.Δ⟩ with h_arg_13208
    have hV : V.radial_contraction_and_connected := hcomp x0 hx0
    obtain ⟨-, h_le_7549, -, -, -, -, h_arg_9363, -⟩ := l.analytic_family_specialization_1 (n + 1) X V hV.1
    have h_loc_1727 : V.Ω ⊆ U.Ω := connectedComponentIn_subset _ _
    have h_mem_904 : x0 ∈ V.Ω := mem_connectedComponentIn hx0
    obtain ⟨ξ, h_le_3256, h_arg_4232⟩ := period_transformation_condition_holds.cone_condition_of_prime_windows U a exists_bounded_automorphy_factor_1
    have exists_weighted_homogeneous_monic_relation : V.finrank_adjoin_le_card_of_galois_labels ≠ 0 := by
      rw [← h_le_7549 (U.p x0) (hU.2.1 x0 hx0)]
      exact ((Set.ncard_pos (hV.1.2.2.2 _)).mpr ⟨x0, h_mem_904, Set.mem_singleton _⟩).ne'
    obtain ⟨y, hyV, hyp⟩ : (V.exists_nearby_value_with_bounded_finset ξ).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [h_le_7549 ξ h_arg_4232]; exact exists_weighted_homogeneous_monic_relation)
    have hyp' : U.p y = ξ := hyp
    obtain ⟨O, σ, hs, h1, h2⟩ := h_loc_20222 y (h_loc_1727 hyV)
    rw [hyp'] at h1 h2
    have h_loc_13384 : ∀ u : ℕ, ∃ G, DifferentiableOn ℂ G O ∧
        ∀ η ∈ O, (f ∘ σ) η = period_transformation_condition_holds.polynomial_expression_bound_map_of_monomials a η ^ u * G η := by
      intro u
      obtain ⟨g, hg, has_independent_restrictions⟩ := height_ratio_le u
      refine ⟨g ∘ σ, hg O σ hs, fun η hη => ?_⟩
      have := has_independent_restrictions _ (hs.2.2 η hη).1
      rw [complex_function_pairing, (hs.2.2 η hη).2] at this
      exact this
    have house_zero_2 := period_transformation_condition_holds.vanishing_of_coordinate_factor a hs.1 h_loc_13384 h1 h_le_3256
    obtain ⟨r, hr, computability_principle_3⟩ := Metric.eventually_nhds_iff_ball.mp (house_zero_2.and (hs.1.mem_nhds h1))
    have h_le_1695 : σ '' ball ξ r ⊆ V.Ω := by
      have hpre : IsPreconnected (σ '' ball ξ r) :=
        (convex_ball ξ r).isPreconnected.image σ (hs.2.1.mono (fun η hη => (computability_principle_3 η hη).2))
      have h_loc_5115 : σ '' ball ξ r ⊆ U.Ω := by
        rintro _ ⟨η, hη, rfl⟩
        exact (hs.2.2 η (computability_principle_3 η hη).2).1
      have := hpre.subset_connectedComponentIn ⟨ξ, mem_ball_self hr, h2⟩ h_loc_5115
      rwa [← connectedComponentIn_eq hyV] at this
    have hvol : 0 < volume (V.p '' {x ∈ V.Ω | f x = 0}) := by
      refine lt_of_lt_of_le (Metric.measure_ball_pos volume ξ hr) (measure_mono ?_)
      intro η hη
      exact ⟨σ η, ⟨h_le_1695 ⟨η, hη, rfl⟩, (computability_principle_3 η hη).1⟩, (hs.2.2 η (computability_principle_3 η hη).2).2⟩
    have h_loc_15032 : V.DifferentiablePointGerm f := fun O' σ' hs' => hf O' σ'
      ⟨hs'.1, hs'.2.1, fun η hη => ⟨h_loc_1727 (hs'.2.2 η hη).1, (hs'.2.2 η hη).2⟩⟩
    exact hvol.ne' (h_arg_9363 isPreconnected_connectedComponentIn f h_loc_15032 ⟨x0, h_mem_904, eva_108⟩).2

end w_arith.PolynomialLinearAlgebra_1.Count_1
