import P.ContainsSpecialLinear_M35730

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.Pol_100

open Set Filter Topology Metric
open Genus_1 (small projective_image_absolute_value_bound_condition)
open ConePolynomialSystem (row_100 localized_indicator_weight_sub_eq compatible_pair_matrix)
open Genus_1 (small projective_image_absolute_value_bound_condition)
open ConePolynomialSystem (row_100 localized_indicator_weight_sub_eq compatible_pair_matrix)

theorem matrix_orbit_condition_apply {B : Type} [TopologicalSpace B] {U : BoundaryClosedFlags B 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → B} {r : ℝ} (hE : U.boundary_chart_condition β e σ r)
    (i : Fin k) : U.matrix_orbit_condition (σ i) := by
  obtain ⟨hr, -, hσ, -⟩ := hE
  obtain ⟨he, -, hcont, hmem⟩ := hσ i
  have hopen : IsOpen (meromorphic_domain (e i) r) :=
    isOpen_ne.inter (isOpen_lt (continuous_norm.pow _) continuous_const)
  have exi_115 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ meromorphic_domain (e i) r := by
    have h0 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ (e i) < r :=
      ((continuous_norm.pow (e i)).continuousAt).eventually_lt continuousAt_const
        (by simpa [zero_pow he.ne'] using hr)
    filter_upwards [nhdsWithin_le_nhds h0, self_mem_nhdsWithin] with s hs hs'
    exact ⟨hs', hs⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [exi_115] with s hs
    exact ⟨hcont.continuousAt (hopen.mem_nhds hs), (hmem s hs).1⟩
  · intro j
    rw [Fin.fin_one_eq_zero j]
    have h_loc_23375 : MeromorphicAt (fun s => meromorphic_factor (β i) (e i) s) 0 := by
      cases hb : β i with
      | none =>
        simp only [meromorphic_factor, Option.elim]
        exact ((analyticAt_id.pow (e i)).meromorphicAt).inv
      | some b =>
        simp only [meromorphic_factor, Option.elim]
        exact (analyticAt_const.add (analyticAt_id.pow (e i))).meromorphicAt
    refine h_loc_23375.congr ?_
    filter_upwards [exi_115] with s hs
    exact ((hmem s hs).2).symm

theorem meromorphic_measure_estimate : analytic_coeff_growth_of_prime_estimates := by
  intro _ h_loc_17364 hAB g n S₀ X _ U M ψ hg hU orbit_height complex_function_pairing h_loc_3054 k β e σ r hE
  have h_exists_154 := matrix_orbit_condition_apply hE
  choose N E M' hM h_loc_11950 using fun i => h_loc_3054 (σ i) (h_exists_154 i)
  have h_loc_11985 : ∀ x, (M x).card_mul_error_le = S₀ := fun x => (complex_function_pairing x).1.1.2.2.2
  choose v height_cons_one_le_sum h_loc_576 c hc0 h_loc_3952 using fun i =>
    hAB g n (N i) (E i) (M ∘ σ i) (M' i) hg (hM i) (fun s => by
      refine ⟨?_, (complex_function_pairing (σ i s)).2⟩
      have h := (complex_function_pairing (σ i s)).1
      simp only [Function.comp_apply, h_loc_11985]
      exact h)
  choose H hH using fun x =>
    ((h_loc_17364.regularity_condition_1 g (M x).toFixedPairDecomposition (complex_function_pairing x).1.1.1 (complex_function_pairing x).2).1)
  have hwt : ∀ x, ((∑ a, localized_indicator_weight_sub_eq (M x).toFixedPairDecomposition a : ℕ) : ℝ) = ((∑ i ∈ S₀, i : ℕ) : ℝ) := by
    intro x
    rw [(h_loc_17364.structural_condition_14 g (M x).toFixedPairDecomposition (complex_function_pairing x).1.1.1).2.2.1.1]
    exact_mod_cast congrArg (fun G => ∑ i ∈ G, i) (h_loc_11985 x)
  obtain ⟨T, h, hT, h_loc_2794, hbasis⟩ := h_loc_17364.coordinate_frame_of_jacobian_ne_zero g X U (fun x => (M x).toFixedPairDecomposition) S₀ hg hU
    (fun x => ⟨(complex_function_pairing x).1.1.1, (complex_function_pairing x).1.1.2.2.1, h_loc_11985 x, (complex_function_pairing x).2⟩)
    (fun j w => orbit_height (Sum.inl (j, w)))
  have h_loc_2874 : ∀ (l : ℕ) t, ∃ ξ, U.DifferentiablePointGerm ξ ∧ (∀ x ∈ U.exists_nearby_value_with_bounded_finset t, ξ x = 1) ∧
      U.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * (H x).det.re ^ l /
        (1 + Hyperbolic_1.exists_bounded_radical_certificate (U.p x)) ^ 2)) < ⊤ :=
    fun l => h_loc_17364.analytic_derivative_condition_15 g l X (X × ℂ × ℂ) U T Prod.fst h H hT h_loc_2794
      (fun x hx => hbasis x hx (H x) (hH x))
  set b : Fin k → ℝ := fun i => (E i : ℝ) / N i with hb
  have hei_109 : ∀ i, ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      c * ‖s‖ ^ (2 * (((∑ i ∈ S₀, i : ℕ) : ℝ) * b i - v i)) ≤ (H (σ i s)).det.re := by
    intro i
    refine ⟨c i, hc0 i, ?_⟩
    filter_upwards [h_loc_3952 i] with s hs
    have := hs (H (σ i s)) (hH (σ i s))
    simpa [hwt, hb] using this
  have hP := h_loc_17364.positive X U k β e σ r (fun x => (H x).det.re)
    (fun i => ((∑ i ∈ S₀, i : ℕ) : ℝ) * b i - v i) hU hE hei_109 h_loc_2874
  refine ⟨b, v, ?_, fun i => ⟨height_cons_one_le_sum i, ?_, fun p => ?_⟩⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hP
    push_cast at hP ⊢
    linarith
  · have := h_loc_11950 i
    simpa [hb, neg_div] using this
  · simpa [hb] using h_loc_576 i p

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.Pol_100
