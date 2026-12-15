import P.FieldRangeLeOfRatiosGenerate_M89540
import P.AnalyticAtLinearApplyOfLocalSum_M66024

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.IntegralExtensionTheory.PolynomialEvaluation_6
open finite_scale_index MvPolynomial Filter Topology
open SiegelGeometry (HomogeneousEliminationData)
theorem analytic_condition_of_canonical_heights (local_congruence_of_intertwining : holds_after_finite_extension.uniform_valuative_condition) (affine_lie_morphism_of_torsion_fixed : finite_scale_index.Z.algebraic_dependence_condition_2) (lv : finite_scale_index.F.CanonicalHeights_1) : theta_chart_analyticity_condition := fun D M κ _ θ 𝒯 M0 lie_word_functional_list b c => by
  have q := c.bij.1
  refine ⟨fun v m => (q v m).2 ▸ AdjointGeneratingTriple.LocalAnalyticFunctions.ana_103 local_congruence_of_intertwining c b (q v m).1, fun v m q₀ r => ?_, fun v m v' m' r => ?_⟩
  · obtain ⟨S, Ψ, e, k⟩ := AdjointGeneratingTriple.LocalAnalyticFunctions.exi_104 local_congruence_of_intertwining affine_lie_morphism_of_torsion_fixed c M0 lie_word_functional_list b (q v m).1
    obtain ⟨a1, a2, a3, -, le_one_sub_inv_mul⟩ := k q₀ r
    rw [(q v m).2] at e
    refine ⟨Ψ, a2, ?_, ((continuousAt_fst (p := (v, q₀))).eventually e).mono fun z h ⟨s, s0, u⟩ => u ▸ (h s s0).2⟩
    filter_upwards [le_one_sub_inv_mul, a1.continuousAt.eventually_ne a3] with p h n ⟨y, mixed_anticommutator_eq_scaled_delta, s, _, u⟩
    exact ⟨_, n, h fun j P i o => by rw [u, power_series_lift_of_generators i, o _ (q y mixed_anticommutator_eq_scaled_delta).1, mul_zero]⟩
  obtain ⟨γ, g, e⟩ := (b.sep _ (q v m).1 _ (q v' m').1).1 r
  have a := ((lv D M).1 γ).1 g
  refine ⟨_, c.integral_of_derivation_valuation_bounds γ a.1, by rw [← e]; exact (q v' m').2, fun w u => ?_⟩
  have n : arithmeticAction_1 γ (c.pt w) ∈ D.X := a.1.2.subset ⟨_, (q w u).1, rfl⟩
  exact ⟨(c.bij.2 _ n).1, (b.sep _ (q w u).1 _ (q _ (c.bij.2 _ n).1).1).2 ⟨γ, g, (c.bij.2 _ n).2.1⟩⟩

end PolynomialMethods.IntegralExtensionTheory.PolynomialEvaluation_6
