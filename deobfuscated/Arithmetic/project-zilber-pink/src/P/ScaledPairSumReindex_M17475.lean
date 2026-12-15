module
public import P.TransferPairSumEqCardSmul_M37220
import P.PairCostLeOfMinimal_M22351

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section
open scoped NNReal
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.Pri_101
open _root_.Ari_102
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {D : CommonMeasureFamily W} {η l η' l' : ℝ} {G : ReductionCompatible W j}

private theorem scaled_pair_sum_reindex_1 {q y : ReductionCompatible W (j + 1)} (hq : Eqv q) (hy : Eqv y)
    {E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1))} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (σ : residue_coordinate_space) :
    scaled_pair_sum q y (prime_power_lift_condition_reindex σ E₁) (prime_power_lift_condition_reindex σ E₂) = fun s => σ • scaled_pair_sum q y E₁ E₂ s := by
  funext s
  rw [eq_comm, scaled_pair_sum, smul_box_add, hq σ _ (uniformization_projective_transform hE s).1.exists_level_three_translate, hy σ _ (uniformization_projective_transform hE s).1.snd]
  cases s <;> rfl

theorem lift_of_reduction [W.IsDense] (O : PrimeLinearModel D η l G) (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l)
    (hG : Num_100 D η l j G) (h' : PrimeLocalAnalysis.HomogeneousEliminationData p η' l') {S : Set ℝ} (hS : MeasurableSet S)
    (hA : exists_group_factorization η' l' ⊆ S) {x : ReductionCompatible W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) :
    ∃ q, O.Lift (RationalSymplecticTransport η' l') (exists_bounded_degree_map η' l') q ∧ ∀ E₁ E₂, siegel_uniformization_1 (exi_114 E₁ E₂) →
      mat_100 W (exists_aeval_compatible_specialization η' l')
              (real_place_factor p (projective_residues p) (scaled_pair_sum x (fun E => l'.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        scaled_pair_sum q (fun E => RationalSymplecticTransport η' l' • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨g, hg⟩ := PrimeIndexedMeasures.algebraic_dependence_over_adjoin (j := j) h
  obtain ⟨h_arg_3299, h_arg_7021, hb⟩ := PrimeIndexedMeasures.exists_fundamental_interval_bounds h'
  have hu := IndependentPrimeMeasures.has_100 h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := IndependentPrimeMeasures.exists_ultralimit_functional h hG h' hb hS hA hu
  have hq := hΦ.lift h hG h' hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have pl := PrimeIndexedMeasures.uniformization_reindex_1 g zero_ne_one
  obtain ⟨σ, rfl, rfl⟩ := pl.weight_three_modular_form_comparison hE
  rw [scaled_pair_sum_reindex_1 hx.equivariant_filtration_assignment_of_approx.eqv (PrimeLinearModel.lift_smul_up h hG O _).equivariant_filtration_assignment_of_approx.eqv pl, ← smul_real_place_factor,
    scaled_pair_sum_reindex_1 hq.equivariant_filtration_assignment_of_approx.eqv (PrimeLinearModel.lift_smul_up h hG O _).equivariant_filtration_assignment_of_approx.eqv pl,
    ← smul_local_average σ (hu.fix.parameter_condition_of_local PrimeIndexedMeasures.uniform_observable_of_uniform_pair.exists_level_three_translate.1), hΦ.cut (hΦ.exists_base_coordinates_of_galois_stable_line h hG)]
  beta_reduce; congr 1
  rw [← hq.lift_projective_direction h hG pl (PrimeIndexedMeasures.prime_power_matrix p j) (PrimeIndexedMeasures.prime_power_matrix_is_unit h) ((6 : ZMod p) : OnePoint _)
    (by simp only [PrimeIndexedMeasures.prime_power_matrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val', PrimeIndexedMeasures.digit_zero_one, mul_one]
        exact PrimeIndexedMeasures.reduce_lift_eq 6)]
  simp only [PrimeMeasureIndependence.two_generator_linear_combination, PrimeIndexedMeasures.prime_power_matrix, Matrix.of_apply, Matrix.cons_val', one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    ← hg.even_form_six_identity, ← hg.even_form_two_identity]
  have pow_100 : transport_along_observable (PrimeIndexedMeasures.prime_power_residue_family p j 0) (filtration_level_condition_bounded_filtration_map (PrimeIndexedMeasures.prime_power_residue_family p j 0) Φ) (PrimeIndexedMeasures.prime_power_residue_family p j 0) = filtration_level_condition_bounded_filtration_map _ Φ :=
    (equivariant_extension_spec (PrimeMeasureIndependence.lie_equations_uniformization 0) (closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters _).1 (box_cone_and_is_closed_of_bounded_parameters _).2 Φ).1).2
  rw [pow_100, binary_sum_comm]
  exact hΦ.split h hG

end Ari_102.CompatibleLevelOperators.Ari_102.Pri_101
