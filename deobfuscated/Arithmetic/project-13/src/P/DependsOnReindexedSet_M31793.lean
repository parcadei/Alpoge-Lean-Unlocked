import P.ResidueLiftingOfMeasureAndPrimeResidue_M64945
import P.ArithmeticAction_M35644
import P.Closed_M69452
import P.FramePredicateRename_M01681
import P.DistNormalizeLeOfZero_M88122
import P.UniformCriterionIffCongruent_M12953

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.IntegralZeroSetBounds.InseparableResidueComparison.uniform_number_field_property_2
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Had_100 w_arith.E.SubmoduleLimitModel w_arith.E.IntegralZeroSetBounds

section Copy
variable {K : Type} [Field K]

def finite_support_condition (A : NormalizedMeasureAction K) (I : Finset prime_measure_index) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel A.F I) ι S

theorem finite_support_condition.mono {A : NormalizedMeasureAction K} {I J : Finset prime_measure_index} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : finite_support_condition A I S) (le : I ⊆ J) : finite_support_condition A J S :=
  int_102.GeneratedSublattice.mono (𝒰 := configuration_subspaces configuration_space.EventualResidueModel A.F I) (𝒱 := configuration_subspaces configuration_space.EventualResidueModel A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.finite_left_continuous_filtration_mono le, e⟩) h

theorem eventual_residue_model_subspaces {A : NormalizedMeasureAction K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.GeneratedSublattice S) :
    ∃ I, finite_support_condition A I S := by
  have both : ∀ {ι : Type} [Fintype ι] {S T : A.M.Sub ι}, (∃ I, finite_support_condition A I S) →
      (∃ I, finite_support_condition A I T) →
      ∃ I, finite_support_condition A I S ∧ finite_support_condition A I T := fun ⟨I, a⟩ ⟨J, b⟩ =>
    ⟨I ∪ J, a.mono Finset.subset_union_left, b.mono Finset.subset_union_right⟩
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b => exact (both a b).imp fun _ c => .inf c.1 c.2
  | sup _ _ a b => exact (both a b).imp fun _ c => .sup c.1 c.2
  | map t _ a => exact a.imp fun _ a => .map t a
  | comap t _ a => exact a.imp fun _ a => .comap t a

theorem exists_permutation_filtrations (A : NormalizedMeasureAction K) (prod : configuration_measure_condition_1 configuration_space.EventualResidueModel A.F) {y : A.M.F}
    (fin : (Set.range y.step).Finite) (differential_membership_iff : ∀ a, A.GeneratedSublattice (y.step a)) (mean : y.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (N : Finset prime_measure_index) :
    ∃ (g : Ari_102.configuration_permutation_subgroup prime_measure_index) (I I' : Finset prime_measure_index), N ⊆ I ∧ Disjoint I I' ∧ (exists_integral_tuple_of_valuation_bound I).move g.1 = exists_integral_tuple_of_valuation_bound I' ∧
      dist y (A.aeval_preserves_congruence g y) ^ 2 = 2 * MetricCone.isi_100 y ^ 2 := by
  choose! J blo_104 using fun (S : A.M.Sub Unit) (hS : A.GeneratedSublattice S) => eventual_residue_model_subspaces hS
  obtain ⟨I', g, hd, -, h_arg_11133, h_ne_zero_723⟩ := FiniteRenaming.move_exceptional_integer_1 (fin.toFinset.biUnion J ∪ N)
  have on : ∀ a, finite_support_condition A (fin.toFinset.biUnion J ∪ N) (y.step a) := fun a =>
    (blo_104 _ (differential_membership_iff a)).mono ((Finset.subset_biUnion_of_mem J (fin.mem_toFinset.2 ⟨a, rfl⟩)).trans
      Finset.subset_union_left)
  have finset_condition_4 : ∀ a, finite_support_condition A I' ((A.aeval_preserves_congruence g y).step a) := fun a =>
    (A.act.hom g).exists_eventual_affine_exponent (𝒰 := configuration_subspaces configuration_space.EventualResidueModel A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
      .gen ⟨_, b, hx.move g.2, hI.move h_arg_11133 h_ne_zero_723, e ▸ A.map_step_move g x b hx⟩) (on a)
  have zero : ∀ I a, finite_support_condition A I ((0 : A.M.F).step a) := fun I a => by
    rw [Mri_100.zero_step]
    split_ifs
    exacts [int_102.GeneratedSublattice.top _, int_102.GeneratedSublattice.bot _]
  have nonproportional_of_distinct_unit_residues := Fin_101.Indep.dist_orthogonal_sum_sq (prod.alg_100 hd) (int_102.generated_sublattice_closed _) (int_102.generated_sublattice_closed _) A.mass on
      (zero _)
    (zero _) finset_condition_4 (mean.trans Mri_100.projection_eq_zero_of_galois.symm)
  rw [box_zero_eq_top, zero_box_add_1, dist_comm 0, ← MetricCone.isi_100, ← MetricCone.isi_100, ← pairing_self_eq_norm_sq (A.aeval_preserves_congruence g y), A.pairing_permutation_invariant,
      pairing_self_eq_norm_sq] at nonproportional_of_distinct_unit_residues
  exact ⟨g, _, I', Finset.subset_union_right, hd, h_arg_11133, nonproportional_of_distinct_unit_residues.trans (two_mul _).symm⟩

end Copy

theorem depends_on_reindexed_set {Γ : Type} {g : configuration_permutation_subgroup} {I I' N : Finset prime_measure_index} (hN : N ⊆ I)
    (mv : (exists_integral_tuple_of_valuation_bound I).move g.1 = exists_integral_tuple_of_valuation_bound I') (E : characteristic_locus → Γ) (hE : DependsOn E (N : Set prime_measure_index)) :
    DependsOn (prime_power_lift_condition_reindex g E) (I' : Set prime_measure_index) := by
  intro ω ω' e
  have h1 : (exists_integral_tuple_of_valuation_bound I') ω ω' := coefficient_order_condition.invariant_pair_approximation_iff.2 fun n hn => e n hn
  rw [← mv] at h1
  have h2 := coefficient_order_condition.invariant_pair_approximation_iff.1 (coefficient_order_condition.move_iff_1.1 h1)
  exact hE fun n hn => h2 n (hN hn)

theorem residue_estimate_condition_holds : residue_estimate_condition_1 := by
  intro A y hy N
  have hm : Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.mass
  have arithmetic_matrix_domain_of_action : (Set.range y.exists_maximal_ideal_of_valuation.step).Finite :=
    hy.1.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a - -y.mul_volume_ball_le_lintegral_of_circle_average, rfl⟩)
  have words' : ∀ a, A.toNormalizedMeasureAction.GeneratedSublattice (y.exists_maximal_ideal_of_valuation.step a) := fun a => hy.2 (a - -y.mul_volume_ball_le_lintegral_of_circle_average)
  obtain ⟨g, I, I', hN, hd, mv, nonproportional_of_distinct_unit_residues⟩ :=
    exists_permutation_filtrations A.toNormalizedMeasureAction A.prod arithmetic_matrix_domain_of_action words' (Mri_100.filtration_invariant_eq_zero hm y) N
  refine ⟨g, I', hd.mono_left hN, ?_, fun E hE => depends_on_reindexed_set hN mv E hE⟩
  have action_preserves_valuation_ideal : (A.aeval_preserves_congruence g y).exists_maximal_ideal_of_valuation = A.aeval_preserves_congruence g y.exists_maximal_ideal_of_valuation := by
    show (A.aeval_preserves_congruence g y).represents_ultralimit_scalar_action (-(A.aeval_preserves_congruence g y).mul_volume_ball_le_lintegral_of_circle_average) = A.aeval_preserves_congruence g (y.represents_ultralimit_scalar_action (-y.mul_volume_ball_le_lintegral_of_circle_average))
    rw [A.toNormalizedMeasureAction.projection_coloring_invariant, A.toNormalizedMeasureAction.permutation_scalar_action]
  show dist y (A.aeval_preserves_congruence g y) ^ 2 = 2 * isi_100 y.exists_maximal_ideal_of_valuation ^ 2
  rw [Mri_100.dist_sq_eq_base_add_coord_sq hm, action_preserves_valuation_ideal, A.toNormalizedMeasureAction.projection_coloring_invariant, sub_self, zero_pow two_ne_zero, add_zero]
  exact nonproportional_of_distinct_unit_residues

theorem fintype_combinatorial_property : residue_estimate_of_measure_and_prime_residue := fun _ _ => residue_estimate_condition_holds

end w_arith.E.IntegralZeroSetBounds.InseparableResidueComparison.uniform_number_field_property_2
