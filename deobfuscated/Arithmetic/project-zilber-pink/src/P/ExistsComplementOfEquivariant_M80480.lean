module
public import P.NumberFieldCoordinateConditions_M37555
import P.EventuallyNormSubFderivLeSecondVariabl_M36795
import P.ObservableRelationPrimePowerZeroOne_M31879
import P.FinsetSumCharacterCongr_M50030
import P.SiegelUniformizationCompEquiv_M60858
import P.BoundedAndZeroSmul_M44795

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section
open scoped NNReal
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeResidues
open _root_.Ari_102
open MetricCone PrimeLocalAnalysis

section DisjointPrimeBlocks
variable {Γ Δ : Type}

private theorem indep_finite_coordinates {Z : characteristic_locus → Γ} {matrix_pair_compatible_1 : ℕ → characteristic_locus → Δ} {g : ℕ → residue_coordinate_space} (h : ResidueStabilizerSequence Z matrix_pair_compatible_1 g)
    (N : ℕ) : Indep (fun ω (l : Fin (N + 1)) => matrix_pair_compatible_1 l ω) Z := by
  induction N with
  | zero =>
    refine (FiniteWeights_9.joint_independence_left (h.ind 0)).mono (fun _ _ e => funext fun l => ?_) fun _ _ e => e
    rw [Fin.fin_one_eq_zero l]
    exact e
  | succ N ih =>
    refine ((h.ind (N + 1)).indep_pair_reassoc ih.symm).2.symm.mono (fun _ _ e => funext fun l => ?_)
      fun _ _ e => e
    refine Fin.lastCases ?_ (fun l => ?_) l
    exacts [congrArg Prod.fst e, congrFun (congrArg Prod.snd e) l]

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense] [Fintype Δ]

theorem parameter_corner_bound {Z : characteristic_locus → Γ} {e : characteristic_locus → Δ} (he : siegel_uniformization_1 e) (ind : Indep e Z) {Ξ x a b : W.M.F}
    (h_loc_23822 : bou_100 Z Ξ) (hx : bou_100 (exi_114 Z e) x) (hN : mem_polar_cone_1 a) (ha : bou_100 e a) (hb : bou_100 Z b)
    (mab_100 : SquareCornerBounds Ξ x (a ⊞₂ b))
    (adj_100 : ∀ {Θ : Type} (V : characteristic_locus → Θ), Indep V Z →
      ∃ h_arg_3910, Mri_100.compatible_ring_filtrations Ξ h_arg_3910 ∧ Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 b ∧ ∀ y, bou_100 V y → Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 y) :
    isi_100 (filtration_level_condition_bounded_filtration_map Z x) ≤ isi_100 b := by
  obtain ⟨matrix_pair_compatible_1, g, rfl, h⟩ := WeightFiltrationSplitting.exists_residue_stabilizer_sequence he ind
  have ly := (orbit_average_sq_dist_le h (WeightFiltrationSplitting.exists_uniform_witt_bound_1 (ha.mono (FiniteWeights_9.coordinate_pair_relation Z _))
    (hb.mono (FiniteWeights_9.observable_relation_prime_power_zero_one _ (matrix_pair_compatible_1 0))))).2
  rw [filtration_add_independent ind (fun _ _ e => e) hN ha hb, WeightFiltrationSplitting.filtration_map_eq_self hb] at ly
  have bound := FiniteAverages.exists_uniform_filtration_bound (Ξ := Ξ) (orbit_average_sq_dist_le h hx).2 ly fun N => by
    obtain ⟨h_arg_3910, o, analytic_growth_bound_of_local_estimates, eventually_residue_span_bound⟩ := adj_100 _ (indep_finite_coordinates h N)
    refine ⟨Ξ, h_arg_3910, o, fun i hi => ⟨?_, ?_⟩, le_rfl⟩
    · rw [smul_box_add, hb _ (h.keep i)]
      refine (PrimeIndexedMeasures.box_cone_of_compatible_pair o).box _ (eventually_residue_span_bound _ ?_) _ analytic_growth_bound_of_local_estimates
      have group_action_of_lie_data : bou_100 (matrix_pair_compatible_1 i) (g i • a) := by simpa only [h.move] using ha.smul (g i)
      exact group_action_of_lie_data.mono fun ω ω' e => congrFun e ⟨i, Nat.lt_succ_of_le hi⟩
    · rw [SquareCornerBounds, ← h_loc_23822 _ (h.keep i), FiniteAverages.weighted_pairing_invariant]
      exact mab_100
  nlinarith [matrix_norm_nonneg (filtration_level_condition_bounded_filtration_map Z x), matrix_norm_nonneg b, sq_nonneg (weighted_pairing Ξ (filtration_level_condition_bounded_filtration_map Z x) b)]

end DisjointPrimeBlocks

section Top
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} {j : ℕ} {L : characteristic_locus → ZMod (p ^ (j + 1))}

private theorem residue_digit_split_injective :
    Function.Injective fun x : ZMod (p ^ (j + 1)) => (admissible_ray_of_local_bounds p j x, dist_le_of_rare_residue_error p j x) := fun x y e =>
  PrimeAverages.eq_of_digits_eq_2 fun i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact (PrimeAverages.reduction_eq_iff_digits_eq j.le_succ).1 (congrArg Prod.snd e) i hi
    · exact congrArg Prod.fst e

private theorem residue_digit_split_bijective :
    Function.Bijective fun x : ZMod (p ^ (j + 1)) => (admissible_ray_of_local_bounds p j x, dist_le_of_rare_residue_error p j x) :=
  (Fintype.bijective_iff_injective_and_card _).2
    ⟨residue_digit_split_injective, by simp only [Fintype.card_prod, ZMod.card, pow_succ, mul_comm]⟩

theorem indep_ray_residue_error (hL : siegel_uniformization_1 L) : Indep (admissible_ray_of_local_bounds p j ∘ L) (dist_le_of_rare_residue_error p j ∘ L) :=
  FiniteAverages.indep_of_joint_uniformization (PrimeAverages.uniform_comp_bijective hL residue_digit_split_bijective)

theorem observable_trace_bound_1 (L : characteristic_locus → ZMod (p ^ (j + 1))) :
    observable_relation L (exi_114 (dist_le_of_rare_residue_error p j ∘ L) (admissible_ray_of_local_bounds p j ∘ L)) :=
  fun _ _ e => residue_digit_split_injective (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))

theorem bounded_residue_error (hL : siegel_uniformization_1 L) : bou_100 (dist_le_of_rare_residue_error p j ∘ L) (invariant_form_matrix W (j + 1) L) :=
  (box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun i hi => (bounded_parameter_set_of_loc (hL.1.comp _)).mono fun _ _ e => by
    have hi := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    simpa only [Function.comp, residue_residue hi j.le_succ] using congrArg (dist_le_of_rare_residue_error p i) e

variable [W.IsDense] {γ : ℕ → ℝ → ℝ≥0}

theorem residue_profile_pair (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (hL : siegel_uniformization_1 L) :
    residue_profile_mem D (j + 1) γ L = D.indicator_transform_at_six (γ j) (admissible_ray_of_local_bounds p j ∘ L) ⊞₂ residue_profile_mem D j γ (dist_le_of_rare_residue_error p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (PrimeAverages.siegel_uniformization_digits hL)
  unfold residue_profile_mem
  rw [PrimeAverages.character_sum_range_succ flat fun i hi => mem (γ i) ⟨i, hi⟩ (hγ i), binary_sum_comm]
  refine congrArg _ (PrimeIndexedMeasures.finset_sum_character_congr_1 fun i hi => congrArg _ (funext fun ω => ?_))
  exact (ray_truncate_of_lt (Finset.mem_range.1 hi) j.le_succ _).symm

theorem exists_complement_of_equivariant (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (hL : siegel_uniformization_1 L) {Θ : Type} (V : characteristic_locus → Θ)
    (hV : Indep V (dist_le_of_rare_residue_error p j ∘ L)) : ∃ h_arg_3910, Mri_100.compatible_ring_filtrations (invariant_form_matrix W (j + 1) L) h_arg_3910 ∧
      Mri_100.weighted_witt_matrix_condition (invariant_form_matrix W (j + 1) L) h_arg_3910 (residue_profile_mem D j γ (dist_le_of_rare_residue_error p j ∘ L)) ∧
      ∀ y, bou_100 V y → Mri_100.weighted_witt_matrix_condition (invariant_form_matrix W (j + 1) L) h_arg_3910 y := by
  obtain ⟨I, hI⟩ := hV.1.exi_114 hV.2.1
  obtain ⟨d, J, hIJ, hd, dep⟩ := WeightFiltrationSplitting.exists_disjoint_uniformization_support (ZMod p) I
  have h_loc_5466 := indep_of_disjoint_supports dep hI hIJ.symm
  let f := (Equiv.ofBijective _ (residue_digit_split_bijective (p := p) (j := j))).symm
  let L' := fun ω => f (d ω, dist_le_of_rare_residue_error p j (L ω))
  have low : dist_le_of_rare_residue_error p j ∘ L' = dist_le_of_rare_residue_error p j ∘ L := funext fun ω => congrArg Prod.snd (f.symm_apply_apply _)
  have hL' : siegel_uniformization_1 L' := FiniteAverages.siegel_uniformization_comp_equiv
    (uniform_pair_iff.2 ⟨hd, hL.comp (residue_map_of_le j.le_succ), FiniteWeights_9.indep_right_of_joint h_loc_5466⟩) f
  have h_loc_10719 : Indep L' V :=
    ((h_loc_5466.indep_pair_reassoc hV).2.mono (FiniteWeights_9.random_variable_relation_refl V) (FiniteWeights_9.observable_relation_comp_1 f _)).symm
  obtain ⟨B, hB, off⟩ := hL'.periodic_relation_of_coefficients h_loc_10719
  obtain ⟨o, -, -, h_loc_20169, h_arg_7528⟩ := compatible_pair_and_cone_bounds (D := D) hL' hB
  have hermitian_pairing_eq_twice_norm_sq : invariant_form_matrix W (j + 1) L' = invariant_form_matrix W (j + 1) L := by
    rw [(invariant_form_succ (W := W) hL').2, (invariant_form_succ (W := W) hL).2, low]
  rw [← hermitian_pairing_eq_twice_norm_sq, ← low]
  refine ⟨_, o, ?_, fun y hy => h_arg_7528 y (hy.exists_common_exceptional_integer off)⟩
  rw [show residue_profile_mem D j γ (dist_le_of_rare_residue_error p j ∘ L') = _ from residue_profile_up j.le_succ hγ hL']
  exact h_loc_20169 _ fun i => by split_ifs; exacts [hγ i, measurable_bounded_on_fundamental_interval.const 0]

theorem filtered_weight_le_residue_profile_weight (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (hL : siegel_uniformization_1 L) {x : W.M.F} (hx : bou_100 L x)
    (mab_100 : SquareCornerBounds (invariant_form_matrix W (j + 1) L) x (residue_profile_mem D (j + 1) γ L)) :
    isi_100 (filtration_level_condition_bounded_filtration_map (dist_le_of_rare_residue_error p j ∘ L) x) ≤ isi_100 (residue_profile_mem D j γ (dist_le_of_rare_residue_error p j ∘ L)) := by
  have he : siegel_uniformization_1 (admissible_ray_of_local_bounds p j ∘ L) := PrimeAverages.uniformization_reduce hL j.lt_succ_self
  obtain ⟨𝒦, -, mem, preserved_under_nonneg_shift, -⟩ := D.flat (PrimeAverages.siegel_uniformization_digits hL)
  rw [residue_profile_pair hγ hL] at mab_100
  exact parameter_corner_bound he (indep_ray_residue_error hL) (bounded_residue_error hL) (hx.mono (observable_trace_bound_1 L))
    (preserved_under_nonneg_shift _ (mem (γ j) ⟨j, j.lt_succ_self⟩ (hγ j))).1 ((D.eqv _ (hγ j)).exists_base_coordinates_of_galois_stable_line he)
    ((residue_profile_equivariant hγ).eqv.exists_base_coordinates_of_galois_stable_line (hL.comp (residue_map_of_le j.le_succ))) mab_100
    fun V hV => exists_complement_of_equivariant hγ hL V hV

end Top

end Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeResidues
