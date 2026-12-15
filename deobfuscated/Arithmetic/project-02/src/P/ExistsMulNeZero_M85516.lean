import P.DetFderivQuotient_M28374
import P.ExistsIndependentMinor_M34340
import P.IntegralOfDerivationValuationBounds_M29902
import P.CoveringOfUltrafilterLifting_M98773

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.AnalyticCalculus
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n} {f : Fin n → X → ℂ} {g h : X → ℂ}

private theorem exists_mul_ne_zero (sh : extend_family_off_zero_locus) (hU : U.radial_contraction_and_connected) (hg : U.is_differentiable_function g) (hh : U.is_differentiable_function h)
    (g₀ : ∃ x ∈ U.Ω, g x ≠ 0) (h₀ : ∃ x ∈ U.Ω, h x ≠ 0) : ∃ x ∈ U.Ω, g x * h x ≠ 0 :=
  (exists_common_nonzero_point_1 sh hU hg.1 hh.1 g₀ h₀).imp fun _ hx => ⟨hx.1, mul_ne_zero hx.2.1 hx.2.2⟩

theorem exists_independent_differentiable_witness (hl : Hyperbolic_1.analytic_map_measure_condition) (sh : extend_family_off_zero_locus) (local_congruence_of_intertwining : meromorphic_differential_condition) (al : Algebraic_1)
    (pa : analytic_differentiation_condition_2) (hU : U.radial_contraction_and_connected) (hg : U.is_differentiable_function g) (g₀ : ∃ x ∈ U.Ω, g x ≠ 0) (hf : ∀ i, U.is_differentiable_function (f i))
    (hh : U.is_differentiable_function h) (hi : U.Indep f h) :
    ∃ V J, U.has_unit_multiplier V J ∧ (V.p = fun x i => f i x / h x) ∧ ∀ x ∈ V.Ω, g x ≠ 0 ∧ h x ≠ 0 := by
  obtain ⟨K, hK, dif_105⟩ := det_fderiv_quotient pa hU.1 hf hh
  obtain ⟨h_loc_21430, σ₀, h_ne_zero_819, h_loc_13854, h_loc_7967, hh₀, hd₀⟩ := exi_129 sh al hU hf hh hi
  have K₀ : ∃ x ∈ U.Ω, K x ≠ 0 :=
    ⟨σ₀ h_loc_13854, (h_ne_zero_819.2.2 _ h_loc_7967).1, fun e => hd₀ (by rw [dif_105 h_loc_21430 σ₀ h_ne_zero_819 h_loc_13854 h_loc_7967 hh₀, e, zero_mul])⟩
  have hH : U.is_differentiable_function fun x => h x * (g x * K x) := admissible_mul_discriminant hh (admissible_mul_discriminant hg hK)
  have H₀ : ∃ x ∈ U.Ω, h x * (g x * K x) ≠ 0 := exists_mul_ne_zero sh hU hh (admissible_mul_discriminant hg hK)
    ⟨σ₀ h_loc_13854, (h_ne_zero_819.2.2 _ h_loc_7967).1, hh₀⟩ (exists_mul_ne_zero sh hU hg hK g₀ K₀)
  obtain ⟨D, C, M, hD, hc⟩ := exists_nonzero_polynomial_growth_bound al hU hf hh hi hH H₀
  obtain ⟨N, G, hG, h_loc_10555⟩ := represents_fraction_eval_quotients hf hh D
  have G₀ : ∃ x ∈ U.Ω, G x ≠ 0 := by
    obtain ⟨x, hx, h₁, h₂⟩ := hi D hD
    exact ⟨x, hx, by rw [h_loc_10555 x hx h₁]; exact mul_ne_zero (pow_ne_zero _ h₁) h₂⟩
  let V : BoundaryClosedFlags X n := ⟨{x ∈ U.Ω | h x * (g x * K x) * G x ≠ 0}, fun x i => f i x / h x, D⟩
  have h_mem_2487 : V.Ω = {x ∈ U.Ω | h x * (g x * K x) ≠ 0 ∧ MvPolynomial.eval (V.p x) V.Δ ≠ 0} := by
    refine Set.ext fun x => and_congr_right fun hx => mul_ne_zero_iff.trans (and_congr_right fun h₁ => ?_)
    rw [h_loc_10555 x hx (left_ne_zero_of_mul h₁), mul_ne_zero_iff, and_iff_right (pow_ne_zero _ (left_ne_zero_of_mul h₁))]
  have h_le_7456 : ∀ x ∈ V.Ω, h x * (g x * K x) ≠ 0 := fun x hx => left_ne_zero_of_mul hx.2
  have hh' : ∀ x ∈ V.Ω, h x ≠ 0 := fun x hx => left_ne_zero_of_mul (h_le_7456 x hx)
  have hK' : ∀ x ∈ V.Ω, K x ≠ 0 := fun x hx => right_ne_zero_of_mul (right_ne_zero_of_mul (h_le_7456 x hx))
  have blo_104 : ∀ x ∈ V.Ω, K x * (h x)⁻¹ ^ (2 * n) ≠ 0 := fun x hx =>
    mul_ne_zero (hK' x hx) (pow_ne_zero _ (inv_ne_zero (hh' x hx)))
  have hs : V.Ω ⊆ U.Ω := fun x hx => hx.1
  have hE : OpenFlagRestriction U V :=
    { subset := hs
      mem_nhdsWithin := fun x hx => nonzero_set_mem_nhds_within sh hU.1 (admissible_mul_discriminant hH hG).1 hx.1 hx.2
      coordinate_differentiable_germ := fun i => differentiable_point_germ_congr_2 (differentiable_point_germ_mul_1 (differentiable_germ_transfer_1 hs (hf i).1) (differentiable_germ_inv (differentiable_germ_transfer_1 hs hh.1) hh'))
        fun x _ => (div_eq_mul_inv _ _).symm
      det_ne_zero := fun O σ hσ ξ hξ hx => (dif_105 O σ hσ ξ hξ (hh' _ hx)).trans_ne (blo_104 _ hx) }
  have hC : ∀ x ∈ V.Ω, valuation_subring_derivation_family_condition U (fun x => h x * (g x * K x)) V.Δ C M (V.p x) x := fun x hx =>
    hc x hx.1 (hh' x hx) (h_le_7456 x hx)
  have hcont : ∀ u, U.is_differentiable_function u → ContinuousOn u U.Ω := fun u hu => (sh n X U hU.1).2.2.2.2.2.1 u hu.1
  have hV : V.radial_contraction_condition := continuous_parametrization_off_discriminant sh hU.1 hH.1 hD h_mem_2487
    (fun x hx h₁ => continuousWithinAt_pi.2 fun i =>
      (hcont _ (hf i) x hx).div (hcont _ hh x hx) (left_ne_zero_of_mul h₁))
    (hE.local_homeomorph_on_larger_flag hl sh hU.1) hC
  have orbit_height : ∀ u, U.is_differentiable_function u → V.is_differentiable_function u := fun u hu => differentiable_on_subchart hs
    (fun x hx => hU.1.2.1 x hx.1)
    (fun j => differentiable_of_polynomial_growth (a := 1) (hE.differentiable_point_germ_of_restriction sh hU.1 j) fun x hx => by
      rw [pow_one]; exact (hC x hx).1 j)
    (differentiable_of_polynomial_growth (a := 1) (hE.integral_of_derivation_valuation_bounds sh hU.1 (differentiable_inv_discriminant hU.1.2.1).1) fun x hx => by
      rw [pow_one]; exact (hC x hx).2.1) hu (hE.integral_of_derivation_valuation_bounds sh hU.1 hu.1)
  refine ⟨V, fun x => K x * (h x)⁻¹ ^ (2 * n), ⟨hV, exists_mul_ne_zero sh hU hH hG H₀ G₀,
    ⟨_, admissible_mul_discriminant hH hG, rfl, fun i => ⟨fun x => f i x * (g x * K x * G x),
      admissible_mul_discriminant (hf i) (admissible_mul_discriminant (admissible_mul_discriminant hg hK) hG), fun x hx => ?_⟩⟩, orbit_height,
    admissible_mul_discriminant (orbit_height K hK) (differentiable_function_pow ((local_congruence_of_intertwining n X V hV).2.2.2.2.1 h (orbit_height h hh) hh') _), blo_104,
    fun O σ hσ ξ hξ hx => dif_105 O σ hσ ξ hξ (hh' _ hx)⟩, rfl,
    fun x hx => ⟨left_ne_zero_of_mul (right_ne_zero_of_mul (h_le_7456 x hx)), hh' x hx⟩⟩
  change f i x / h x * (h x * (g x * K x) * G x) = f i x * (g x * K x * G x)
  rw [mul_assoc (h x), ← mul_assoc, div_mul_cancel₀ _ (hh' x hx)]

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.AnalyticCalculus
