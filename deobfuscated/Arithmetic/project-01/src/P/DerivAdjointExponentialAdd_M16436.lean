import P.IsIntegralOfPrimeLocalTests_M62199
import P.ContDiffAtComplexLinearApply_M76751

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace DifferentialMeasure
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ExteriorOperatorData n V) {f g : E n → V} {y : E n}
theorem deriv_adjoint_exponential_add (h : DifferentiableAt ℝ f y) (h' : DifferentiableAt ℝ g y) : G.deriv_adjoint_exponential (f + g) y = G.deriv_adjoint_exponential f y + G.deriv_adjoint_exponential g y := by
  have a : ∀ j, dependent_pair_germ_bound j (f + g) y = dependent_pair_germ_bound j f y + dependent_pair_germ_bound j g y ∧ exists_simple_lie_algebra_realization j (f + g) y = exists_simple_lie_algebra_realization j f y + exists_simple_lie_algebra_realization j g y := fun j => by
    simp only [dependent_pair_germ_bound, exists_simple_lie_algebra_realization, fderiv_add h h', ContinuousLinearMap.add_apply]
    constructor <;> module
  simp only [ExteriorOperatorData.deriv_adjoint_exponential, ExteriorOperatorData.transform_function_at, ExteriorOperatorData.extend_finsupp_equiv, (a _).1, (a _).2, map_add, Finset.sum_add_distrib]
  abel
theorem deriv_adjoint_exponential_smul (c : ℂ) (h : DifferentiableAt ℝ f y) : G.deriv_adjoint_exponential (c • f) y = c • G.deriv_adjoint_exponential f y := by
  have a : ∀ j, dependent_pair_germ_bound j (c • f) y = c • dependent_pair_germ_bound j f y ∧ exists_simple_lie_algebra_realization j (c • f) y = c • exists_simple_lie_algebra_realization j f y := fun j => by
    simp only [dependent_pair_germ_bound, exists_simple_lie_algebra_realization, fderiv_const_smul h c, ContinuousLinearMap.smul_apply]
    constructor <;> module
  simp only [ExteriorOperatorData.deriv_adjoint_exponential, ExteriorOperatorData.transform_function_at, ExteriorOperatorData.extend_finsupp_equiv, (a _).1, (a _).2, map_smul, smul_add, Finset.smul_sum]
end DifferentialMeasure

theorem exponent_growth_of_differential : DifferentialHypotheses → continuous_derivative_condition_1 → exponent_growth_condition := by
  intro K compact_chart_density_gluing n V _ _ _ G Z
  obtain ⟨μ, hμ⟩ := compact_chart_density_gluing n Z
  have := hμ.1
  have := hμ.2.1
  obtain ⟨-, r2, add_le_mul_add_div, -⟩ := K.D2 n V G Z
  obtain ⟨-, t2, -, integral_base_of_positive_level, -⟩ := K.number_field_extension_property n V G Z
  have sc : ∀ x : Z.M, is_regular_section (chartAt (E n) x) := fun x => ((K.D1 n Z).1 _ (Z.integral_of_derivation_valuation_bounds x)).1
  have cont_diff_at_smul_fderiv_apply : ∀ u : Z.M → V, locally_smooth_in_sections (G.rep u) ↔ ∀ x, ContDiffAt ℝ ∞ (G.rep u (chartAt (E n) x)) (chartAt (E n) x x) := fun u =>
    ⟨fun h x => ((add_le_mul_add_div u h).2 _ (sc x) _ (mem_chart_target _ x)).1, fun h => r2 u fun x => ⟨_, sc x, mem_chart_source _ x, h x⟩⟩
  have bounded_relation_complexity_of_section_coordinate : ∀ (u v : Z.M → V) c, G.rep (u + v) c = G.rep u c + G.rep v c := fun u v c => funext fun y => map_add (G.Γ (toP c y)) _ _
  have derivation_residue_set : ∀ (a : ℂ) (u : Z.M → V) c, G.rep (a • u) c = a • G.rep u c := fun a u c => funext fun y => map_smul (G.Γ (toP c y)) _ _
  let W : Submodule ℂ (Z.M → V) :=
    { carrier := {u | locally_smooth_in_sections (G.rep u)}
      add_mem' := fun {u v} p q => (cont_diff_at_smul_fderiv_apply _).2 fun x => by rw [bounded_relation_complexity_of_section_coordinate]; exact ((cont_diff_at_smul_fderiv_apply u).1 p x).add ((cont_diff_at_smul_fderiv_apply v).1 q x)
      zero_mem' := (cont_diff_at_smul_fderiv_apply _).2 fun x => contDiffAt_const.congr_of_eventuallyEq (.of_forall fun y => map_zero (G.Γ (toP _ y)))
      smul_mem' := fun a u p => (cont_diff_at_smul_fderiv_apply _).2 fun x => by rw [derivation_residue_set]; exact ((cont_diff_at_smul_fderiv_apply u).1 p x).const_smul a }
  have transfer_definable_iff_from_distinguished_model : ∀ (u : W) x, DifferentiableAt ℝ (G.rep u.1 (chartAt (E n) x)) (chartAt (E n) x x) := fun u x =>
    ((cont_diff_at_smul_fderiv_apply _).1 u.2 x).differentiableAt (by simp)
  let d : W →ₗ[ℂ] W :=
    { toFun := fun u => ⟨G.matrix_directional_derivative u.1, (add_le_mul_add_div _ u.2).1⟩
      map_add' := fun u v => Subtype.ext (funext fun x => (congrArg (G.deriv_adjoint_exponential · _) (bounded_relation_complexity_of_section_coordinate u.1 v.1 _)).trans (DifferentialMeasure.deriv_adjoint_exponential_add G (transfer_definable_iff_from_distinguished_model u x) (transfer_definable_iff_from_distinguished_model v x)))
      map_smul' := fun a u => Subtype.ext (funext fun x => (congrArg (G.deriv_adjoint_exponential · _) (derivation_residue_set a u.1 _)).trans (DifferentialMeasure.deriv_adjoint_exponential_smul G a (transfer_definable_iff_from_distinguished_model u x))) }
  have sg : ∀ u : Z.M → V, locally_smooth_in_sections (G.rep u) → locally_smooth_in_sections (G.rep fun x => G.σ (Z.g x) (u x)) := fun u p => (cont_diff_at_smul_fderiv_apply _).2 fun x =>
    (DifferentialMeasure.cont_diff_at_complex_linear_apply (((t2 _ (sc x) _ (mem_chart_target _ x)).1 _).1 (integral_base_of_positive_level (fun x => G.σ (Z.g x)) (by simp))) ((cont_diff_at_smul_fderiv_apply u).1 p x)).congr_of_eventuallyEq
      (eventually_of_mem (chart_target_mem_nhds _ x) fun y m => ((t2 _ (sc x) y m).1 fun x => G.σ (Z.g x)).2.1 u)
  have dt : ∀ x, ∃ r : ℝ, 0 < r ∧ (Z.g x).det = r := fun x =>
    ⟨_, (Complex.pos_iff.1 (Z.pos x).det_pos).1, Complex.ext rfl (Complex.pos_iff.1 (Z.pos x).det_pos).2.symm⟩
  obtain ⟨S, _, _, e, he⟩ := DifferentialMeasure.ex μ W (fun x u v => G.q u (G.σ (Z.g x) v) / (Z.g x).det) (fun x u u' v => by simp [add_div])
    (fun x c u v => by simp [mul_div_assoc]) (fun x u v => by
      obtain ⟨r, -, q⟩ := dt x
      rw [map_div₀, G.conj_apply_2, (K.bounded_integral_relation_of_rational n V G _ (Z.pos x)).2.1, q, Complex.conj_ofReal]) (fun x u u0 => by
      obtain ⟨r, tendsto_inv_pow_at_top_zero, q⟩ := dt x
      rw [q, Complex.div_ofReal_re]
      exact div_pos ((K.bounded_integral_relation_of_rational n V G _ (Z.pos x)).2.2.1 u u0) tendsto_inv_pow_at_top_zero) fun s p s' p' => ((K.NormContinuity_2 n V G Z).1 s _ p (sg s' p')).1
  exact ⟨{ μ := μ, compact_chart_density_gluing := hμ, S := S, ι := W.subtype ∘ₗ e.toLinearMap, inj := Subtype.val_injective.comp e.injective
           range := fun u => ⟨fun ⟨s, q⟩ => q ▸ (e s).2, fun p => ⟨e.symm ⟨u, p⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
           inner := he, d := e.symm.toLinearMap ∘ₗ d ∘ₗ e.toLinearMap
           d_eq := fun s => congrArg Subtype.val (e.apply_symm_apply (d (e s))) }⟩

end ProjectiveVarieties_1.centralizes_rational_vector
