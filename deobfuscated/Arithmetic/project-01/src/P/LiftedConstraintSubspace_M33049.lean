import P.NumberFieldCoordinateConditions_M69038
import P.MapPowAndAevalOfMapMulRight_M81997

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.DifferentialGenerators
open GT ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Submodule Set

theorem lifted_constraint_subspace (algebraic_descent_of_valuation_tests : UniformBounds_1.valuation_extension_hypothesis_7) (exi_138 : UniformBounds_1.eventual_linear_change_height_criterion) : UniformBounds_1.intermediate_field_valuation_extension_condition_2 := by
  classical
  intro Ω R _ _ _ _ fg κ _ _ y D exists_valuation_comparison_family gt
  obtain ⟨Z₀, int_109⟩ := id fg
  obtain ⟨m, m0, g, symmetric_shear_conjugation, hg⟩ := (exi_138 Ω R fg κ y D exists_valuation_comparison_family Z₀ Subtype.val).1 gt
  have reg : ∀ j : Option Z₀, PairedRepresentationBounds D m (fun _ => 1) (g * j.elim 1 Subtype.val) := by
    intro j O d
    obtain ⟨u, k, l⟩ := hg O d
    refine ⟨u, k, ?_⟩
    have a : O.valuation (j.elim 1 Subtype.val) ≤ ht (Subtype.val : Z₀ → R) O := by
      rcases j with _ | j
      · exact (map_one O.valuation).trans_le (le_max_left _ _)
      · exact (Finset.le_sup (f := fun i : Z₀ => O.valuation i.1) (Finset.mem_univ j)).trans (le_max_right _ _)
    have b : ht (Subtype.val : Z₀ → R) O ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
    rw [map_mul]
    exact (mul_le_mul' l a).trans_eq ((mul_right_comm _ _ _).trans (congrArg (· * O.valuation (eval_complexity_bound D u) ^ m) (inv_mul_cancel₀ b)))
  obtain ⟨M, x, θ, e, N, h1, h2, h3, h4, h5⟩ := exists_quartic_duplication_matrix (eval_complexity_bound D) (q := Fintype.card κ + 1) m0 (fun _ x => directional_polynomial_function_condition Ω (D ·) x) (fun M x t u t0 r => by
    choose J blo_104 using r
    exact subset_span ⟨J, (congrArg (exists_auxiliary_polynomial_degree_bound (D ·)) (funext blo_104)).trans (det_scaled_derivations D t0 u)⟩) y int_109 symmetric_shear_conjugation fun j O o => algebraic_descent_of_valuation_tests Ω R fg κ y D exists_valuation_comparison_family m m0 _ (reg j) O o
  exact ⟨M, x, θ, e, N, h1, h2, h3, h4, h5⟩
end UniformBounds_1.DifferentialGenerators
