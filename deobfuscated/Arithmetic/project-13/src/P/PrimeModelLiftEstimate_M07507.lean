import P.TransferPairSumEqCardSmul_M69044
import P.PairCostLeOfMinimal_M66969

section
open scoped NNReal
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {D : CommonMeasureFamily W} {η l η' l' : ℝ} {G : ReductionCompatible W j}
  [W.IsDense]

theorem prime_model_lift_estimate (O : PrimeLinearModel D η l G) (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
    (h' : PrimeLocalAnalysis.HomogeneousEliminationData p η' l') {S : Set ℝ}
    (hS : MeasurableSet S) {x : ReductionCompatible W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) :
    ∃ q, O.Lift (RationalSymplecticTransport η' l') (S.indicator (exists_bounded_degree_map η' l')) q ∧ ∀ E₁ E₂, siegel_uniformization_1 (exi_114 E₁ E₂) →
      mat_100 W (exists_aeval_compatible_specialization η' l') (real_place_factor p (projective_residues p) (scaled_pair_sum x (fun E => l'.toNNReal • G.up (j + 1) E) E₁ E₂)
              (6 : ZMod p)) =
        scaled_pair_sum q (fun E => RationalSymplecticTransport η' l' • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨h_arg_3299, h_arg_7021, hb⟩ := PrimeLocalAnalysis.PrimeIndexedMeasures.exists_fundamental_interval_bounds h'
  obtain ⟨g, hg⟩ := PrimeLocalAnalysis.PrimeIndexedMeasures.algebraic_dependence_over_adjoin (j := j) h
  let K : CutOutInWeight_1.MeasurableRealSet := ⟨S, hS⟩
  have hu := Pri_101.IndependentPrimeMeasures.has_100 h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := CutOutInWeight_1.exists_ultralimit_functional (K := K) h hG h' hb hu
  have hq := hΦ.lift h hG h' hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have h_loc_16118 := PrimeLocalAnalysis.PrimeIndexedMeasures.uniformization_reindex_1 g zero_ne_one
  have base := hq.lift_projective_direction h hG h_loc_16118 _ (PrimeLocalAnalysis.PrimeIndexedMeasures.prime_power_matrix_is_unit h) (6 : ZMod p)
    ((PrimeLocalAnalysis.PrimeIndexedMeasures.reduce_lift_eq 6).trans
        ((mul_one _).symm.trans (congrArg _ PrimeLocalAnalysis.PrimeIndexedMeasures.digit_zero_one.symm)))
  have fix : bou_100 (PrimeLocalAnalysis.PrimeIndexedMeasures.prime_power_residue_family p j 0) (filtration_level_condition_bounded_filtration_map (PrimeLocalAnalysis.PrimeIndexedMeasures.prime_power_residue_family p j 0) Φ) :=
      (closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters _).1 (box_cone_and_is_closed_of_bounded_parameters _).2 Φ).1
  rw [hg.linear_map_of_spanning_kernel, hg.eval_even_forms_eq_residue_family, (equivariant_extension_spec (PrimeLocalAnalysis.PrimeIndexedMeasures.prime_power_residues_general_position 0).eventually_norm_sub_fderiv_le_second_variable fix).2, binary_sum_comm,
      ← hΦ.split h hG] at base
  obtain ⟨σ, hσ⟩ := PrimeLocalAnalysis.PrimeIndexedMeasures.exists_disjoint_reindexing h_loc_16118 hE
  obtain rfl : prime_power_lift_condition_reindex σ (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) = E₁ := funext fun ω => congrArg Prod.fst (congrFun hσ ω)
  obtain rfl : prime_power_lift_condition_reindex σ (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) = E₂ := funext fun ω => congrArg Prod.snd (congrFun hσ ω)
  have move : ∀ {x : ReductionCompatible W (j + 1)} (c : ℝ≥0), Eqv x → ∀ s : OnePoint (ZMod p),
      σ • scaled_pair_sum x (fun E => c • G.up (j + 1) E) (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) s =
        scaled_pair_sum x (fun E => c • G.up (j + 1) E) (prime_power_lift_condition_reindex σ (even_coordinate_form (exists_fraction_of_adjoin_eq g 0))) (prime_power_lift_condition_reindex σ (even_coordinate_form (exists_fraction_of_adjoin_eq g 1))) s :=
                fun c hx s => by
    obtain ⟨u, u', -⟩ := uniform_pair_iff.1 (uniformization_projective_transform h_loc_16118 s).1
    rw [scaled_pair_sum, smul_box_add, hx σ _ u, (PrimeLocalAnalysis.PrimeIndexedMeasures.equivariant_filtration_smul_1
        (PrimeLocalAnalysis.PrimeIndexedMeasures.equivariant_filtration_up_succ h hG) c).eqv σ _ u']
    cases s <;> rfl
  rw [← move _ hq.equivariant_filtration_assignment_of_approx.eqv, ← (hΦ.cut (hΦ.exists_base_coordinates_of_galois_stable_line h hG)).trans base,
    smul_local_average σ (hu.fix.parameter_condition_of_local (PrimeLocalAnalysis.PrimeIndexedMeasures.general_position_of_ne_1 zero_ne_one).eventually_norm_sub_fderiv_le_second_variable.1), smul_real_place_factor]
  simp only [move _ hx.equivariant_filtration_assignment_of_approx.eqv]

end w_arith.E.PrimePowerResidues
