import P.LaurentSeriesSmulEqMul_M45309
import P.AevalPderivPolynomialAeval_M24923

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

theorem orbit_condition_of_boundary_chart {B : Type} [TopologicalSpace B] {U : BoundaryClosedFlags B 1} {k : ℕ}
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
  intro _ local_measure_eq h_loc_23519 hAB h_mem_2232 hPos h_arg_1585 g B _ U C G ψ k β e σ r hU hE hNF
  have h_exists_154 := orbit_condition_of_boundary_chart hE
  choose N E C' orbit_height h_loc_11950 using fun i => hNF.model (σ i) (h_exists_154 i)
  choose v height_cons_one_le_sum h_loc_16179 c hc0 h_loc_3952 using fun i =>
    hAB g (N i) (E i) (C ∘ σ i) (C' i) hNF.pos (orbit_height i) (fun s =>
      ⟨(hNF.fibre (σ i s)).1, (hNF.fibre (σ i s)).2.1, (hNF.fibre (σ i s)).2.2.1,
        ((hNF.fibre (σ i s)).2.2.2.1.trans (hNF.fibre (σ i 0)).2.2.2.1.symm),
        (hNF.fibre (σ i s)).2.2.2.2⟩)
  choose H hH using fun x => ((h_loc_23519 g (C x) (hNF.fibre x).1 (hNF.fibre x).2.2.2.2).1)
  have hwt : ∀ x, ((∑ a, localized_indicator_weight_sub_eq (C x) a : ℕ) : ℝ) = ((∑ i ∈ G, i : ℕ) : ℝ) := by
    intro x
    rw [(local_measure_eq g (C x) (hNF.fibre x).1).2.2.1.1, (hNF.fibre x).2.2.2.1]
  obtain ⟨T, h, hT, h_loc_2794, hbasis⟩ := h_arg_1585 g B U C G hNF.pos hU
    (fun x => ⟨(hNF.fibre x).1, (hNF.fibre x).2.2.1, (hNF.fibre x).2.2.2.1,
      (hNF.fibre x).2.2.2.2⟩) hNF.germ_control_of_bounded_norm
  have h_loc_2874 : ∀ (l : ℕ) t, ∃ ξ, U.DifferentiablePointGerm ξ ∧ (∀ x ∈ U.exists_nearby_value_with_bounded_finset t, ξ x = 1) ∧
      U.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * (H x).det.re ^ l / (1 + exists_bounded_radical_certificate (U.p x)) ^ 2)) < ⊤ :=
    fun l => h_mem_2232 g l B (B × ℂ × ℂ) U T Prod.fst h H hT h_loc_2794 (fun x hx => hbasis x hx (H x) (hH x))
  set b : Fin k → ℝ := fun i => (E i : ℝ) / N i with hb
  have hei_109 : ∀ i, ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      c * ‖s‖ ^ (2 * (((∑ i ∈ G, i : ℕ) : ℝ) * b i - v i)) ≤ (H (σ i s)).det.re := by
    intro i
    refine ⟨c i, hc0 i, ?_⟩
    filter_upwards [h_loc_3952 i] with s hs
    have := hs (H (σ i s)) (hH (σ i s))
    simpa [hwt, hb] using this
  have hP := hPos B U k β e σ r (fun x => (H x).det.re)
    (fun i => ((∑ i ∈ G, i : ℕ) : ℝ) * b i - v i) hU hE hei_109 h_loc_2874
  refine ⟨b, v, ?_, fun i => ⟨height_cons_one_le_sum i, ?_, fun j w => ?_⟩⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hP
    linarith
  · have := h_loc_11950 i
    simpa [hb, neg_div] using this
  · simpa [hb] using h_loc_16179 i j w

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
