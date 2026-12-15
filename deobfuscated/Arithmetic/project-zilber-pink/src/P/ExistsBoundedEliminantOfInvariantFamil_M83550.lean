module

public import P.Core_M67837
public import P.DistTranslateScaledSum_M24241
public import P.ExistsCommonExceptionalInteger_M61145

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.IntegrablePrimeWeights
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j}

theorem sum_pair_eq_binary_sum {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (u : ℕ → X) :
    prime_power_fiber_scaling_finset_sum ({0, 1} : Finset ℕ) u = u 0 ⊞₂ u 1 := by
  rw [show prime_power_fiber_scaling_finset_sum ({0, 1} : Finset ℕ) u =
      prime_power_fiber_scaling_finset_sum {0, 1} fun i => if i ∈ ({0, 1} : Finset ℕ) then u i else 0 by
    unfold prime_power_fiber_scaling_finset_sum; congr 1; exact List.map_congr_left fun i hi => by simp [Finset.mem_toList.1 hi],
    PrimeMeasureIndependence.sum_character_eq_pair (by decide) subset_rfl fun i hi => by simp [hi]]
  simp

abbrev single_scale_weight (ϱ : ℝ≥0) : ℕ →₀ ℝ := Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ)

abbrev det_linear_evaluations_eq_det_mul_det (g : fib_100 p j) (s : OnePoint (ZMod p)) : finite_coordinate_space p := projective_linear_combination_1 p (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0)) (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 1)) s

abbrev fiber_difference_values (q y : ReductionCompatible W (j + 1)) (g : fib_100 p j) : OnePoint (ZMod p) → W.M.F :=
  scaled_pair_sum q y (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1))

theorem coordinate_derivative_ne_zero_1 (g : fib_100 p j) (s) : det_linear_evaluations_eq_det_mul_det g s ≠ 0 := projective_linear_combination_ne_zero (linear_independent_reduced_pair g) s

theorem fiber_weight_condition_1.mem_fiber_of_mem_restriction {g : fib_100 p j} {β} {u : W.M.F} (hu : fiber_weight_condition_1 G g β u) : u ∈ local_model_submodule_2 G g :=
  Ari_102.PrimeLocalAnalysis.fiber_weight_condition_1.pow_mul_mem_of_span_mul_le hu

variable [W.IsDense] (O : PrimeLinearModel D η l G) (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)

abbrev V' (g : fib_100 p j) : O.T.N.F := O.G' (exists_fraction_of_adjoin_eq g 0) ⊞₂ O.G' (exists_fraction_of_adjoin_eq g 1)

abbrev reindexed_fiber_set (g : fib_100 p j) : O.T.N.F → Prop :=
  FiniteScaleHypotheses (O.G' (exists_fraction_of_adjoin_eq g 0)) (O.fiber_coordinate g 0) (O.G' (exists_fraction_of_adjoin_eq g 1)) (O.fiber_coordinate g 1)

include h hG

theorem up_succ_equiv : Eqv (G.up (j + 1)) := (Num_100.lifted_filtration_properties h hG (n := j + 1) (Nat.le_succ j)).1.eqv

theorem exists_rescaled_parameter_bounds (g : fib_100 p j) : LieFactorIsomorphism (O.G' (exists_fraction_of_adjoin_eq g 0)) (O.fiber_coordinate g 0) (O.G' (exists_fraction_of_adjoin_eq g 1)) (O.fiber_coordinate g 1) :=
  ⟨O.compatible_pair_of_fiber h hG g 0, O.compatible_pair_of_fiber h hG g 1,
    (O.compatible_pair_of_fiber h hG g 0).weighted_condition_iff_elimination.1 ((O.fiber_compatibility_and_weight h hG g 0).2 _ (uniform_criterion_even_embedding (up_succ_equiv h hG) g)).1⟩

theorem residue_image_mem_fiber (g : fib_100 p j) {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) {d : finite_coordinate_space p} (hd : d ≠ 0) :
    reindexed_fiber_set O g (O.Z.F γ d) :=
  ⟨(O.compatible_pair_of_fiber h hG g 0).weighted_condition_iff_elimination.1 (O.weighted_matrix_condition_and_pairing_zero h hG hγ g 0 hd).1,
    (O.compatible_pair_of_fiber h hG g 1).weighted_condition_iff_elimination.1 (O.weighted_matrix_condition_and_pairing_zero h hG hγ g 1 hd).1⟩

theorem weighted_and_vanishing_of_polar {y : W.M.F} (hy : prime_level_condition_1 p j y) : reindexed_fiber_set O 1 (O.transfer_invariant_valuation_predicate y) :=
  ⟨(O.compatible_pair_of_fiber h hG 1 0).weighted_condition_iff_elimination.1 ((O.fiber_compatibility_and_weight h hG 1 0).2 y (prime_level_condition_1.exists_common_exceptional_integer hy 0)).1,
    (O.compatible_pair_of_fiber h hG 1 1).weighted_condition_iff_elimination.1 ((O.fiber_compatibility_and_weight h hG 1 1).2 y (prime_level_condition_1.exists_common_exceptional_integer hy 1)).1⟩

theorem lift_smul_up (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := O.lift_smul_up h hG ϱ

theorem orbit_norm_sq (g : fib_100 p j) : isi_100 (V' O g) ^ 2 = 2 * (j * det_scaled_evaluations_eq_smul η) := by
  rw [V', MetricCone.norm_add_sq_1, ← MetricCone.pairing_self_eq_norm_sq, ← MetricCone.pairing_self_eq_norm_sq, O.invariant_coordinate_pairing h hG g 0, O.invariant_coordinate_pairing h hG g 1]
  change _ + 2 * matrix_family_bilinear_form (O.G' (exists_fraction_of_adjoin_eq g 0)) (O.transfer_invariant_valuation_predicate _) = _
  rw [((O.fiber_compatibility_and_weight h hG g 0).2 _ (uniform_criterion_even_embedding (up_succ_equiv h hG) g)).2]
  ring

variable {O} {ϱ : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : ReductionCompatible W (j + 1)}

abbrev exists_bounded_eliminant_of_invariant_family (O : PrimeLinearModel D η l G) (γ : ℝ → ℝ≥0) (g : fib_100 p j) (C : Finset (OnePoint (ZMod p))) :
    OnePoint (ZMod p) → O.T.N.F := real_place_factor p C fun v => O.Z.F γ (det_linear_evaluations_eq_det_mul_det g v)

theorem eliminant_mem_reindexed_fiber (hγ : measurable_bounded_on_fundamental_interval p γ) (g : fib_100 p j) (C) (s) : reindexed_fiber_set O g (exists_bounded_eliminant_of_invariant_family O γ g C s) :=
  (exists_rescaled_parameter_bounds O h hG g).real_factor_scale_bounds (fun v _ => residue_image_mem_fiber O h hG g hγ (coordinate_derivative_ne_zero_1 g v)) s

private theorem norm_sq_smul_decomposition (g : fib_100 p j) {x : O.T.N.F} (hx : reindexed_fiber_set O g x)
    (hi : ∀ i, matrix_family_bilinear_form x (O.G' (exists_fraction_of_adjoin_eq g i)) = 0) (c : ℝ≥0) :
    isi_100 (x ⊞₂ c • V' O g) ^ 2 = 2 * c ^ 2 * (j * det_scaled_evaluations_eq_smul η) + isi_100 x ^ 2 := by
  rw [MetricCone.norm_add_sq_1, gauss_valuation_smul, mul_pow, orbit_norm_sq O h hG g, matrix_family_bilinear_form_smul_right,
    (exists_rescaled_parameter_bounds O h hG g).shadow_frame_of_admissible_sequence hx.1, hi 0, hi 1]
  ring

variable (hq : O.Lift ϱ γ q)
include hq

private theorem coordinate_derivative_orthogonal (g : fib_100 p j) (i : ℕ) (s) : matrix_family_bilinear_form (O.Z.F γ (det_linear_evaluations_eq_det_mul_det g s)) (O.G' (exists_fraction_of_adjoin_eq g i)) = 0 := by
  have k := O.weighted_matrix_condition_and_pairing_zero h hG hq.frame_vanishing_and_independence g i (coordinate_derivative_ne_zero_1 g s)
  have e : matrix_family_bilinear_form _ (O.G' (exists_fraction_of_adjoin_eq g i)) + matrix_family_bilinear_form _ (O.fiber_coordinate g i) = 0 := (O.compatible_pair_of_fiber h hG g i).weighted_condition_iff_elimination.1 k.1
  rw [matrix_family_pairing_comm _ (O.fiber_coordinate g i), k.2] at e; linarith

theorem fiber_difference_lift_formula (hq' : O.Lift ϱ γ' q') (g : fib_100 p j) (s) :
    fiber_weight_condition_1 G g (single_scale_weight ϱ) (fiber_difference_values q q' g s) ∧
    O.transfer_invariant_valuation_predicate (fiber_difference_values q q' g s) = O.Z.F γ (det_linear_evaluations_eq_det_mul_det g s) ⊞₂ O.Z.F γ' (det_linear_evaluations_eq_det_mul_det g (exists_conjugate_correspondence s)) ⊞₂ ϱ • V' O g := by
  obtain ⟨g', hg'⟩ := comparison_generators_eq g s
  have outside_exceptional_primes : fiber_difference_values q q' g s = q (even_coordinate_form (exists_fraction_of_adjoin_eq g' 0)) ⊞₂ q' (even_coordinate_form (exists_fraction_of_adjoin_eq g' 1)) := by
    simp only [fiber_difference_values, scaled_pair_sum, hg'.line, hg'.even_form_second_eq]
  have hd₀ : reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g' 0) ≠ 0 := hg'.reduce_first_eq ▸ coordinate_derivative_ne_zero_1 g s
  have hd₁ : reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g' 1) ≠ 0 := hg'.reduce_second_eq ▸ coordinate_derivative_ne_zero_1 g (exists_conjugate_correspondence s)
  have h_mem_1062 := hq.lift_single_coordinate_1 h hG g' 0
  have hu₁ := hq'.lift_single_coordinate_1 h hG g' 1
  have hw : ∀ i, single_scale_weight ϱ i = if i ∈ ({0, 1} : Finset ℕ) then (ϱ : ℝ) else 0 := fun i => by
    rcases i with _ | _ | i <;> simp
  refine ⟨outside_exceptional_primes ▸ Ari_102.PrimeLocalAnalysis.fiber_weight_condition_1.congr h hG (Ari_102.PrimeLocalAnalysis.fiber_weight_condition_1.box h hG h_mem_1062 hu₁)
    (fiber_weight_of_span_eq h hG g' g {0, 1} {0, 1} hg'.span ϱ _ _ hw hw), ?_⟩
  rw [outside_exceptional_primes, O.transfer_add_1 h hG h_mem_1062.pow_mul_mem_of_span_mul_le hu₁.pow_mul_mem_of_span_mul_le, hq.transfer_even_coordinate_form h hG hd₀, hq'.transfer_even_coordinate_form h hG hd₁,
    (exists_rescaled_parameter_bounds O h hG g').cone_sum_compatibility (residue_image_mem_fiber O h hG g' hq.frame_vanishing_and_independence hd₀) (residue_image_mem_fiber O h hG g' hq'.frame_vanishing_and_independence hd₁),
    hg'.reduce_first_eq, hg'.reduce_second_eq]
  congr 2
  simp only [V']
  rw [← O.transfer_add_1 h hG (PrimeLinearModel.single_weight_up h hG g' 0).pow_mul_mem_of_span_mul_le (PrimeLinearModel.single_weight_up h hG g' 1).pow_mul_mem_of_span_mul_le,
    ← O.transfer_add_1 h hG (PrimeLinearModel.single_weight_up h hG g 0).pow_mul_mem_of_span_mul_le (PrimeLinearModel.single_weight_up h hG g 1).pow_mul_mem_of_span_mul_le,
    hg'.line, hg'.even_form_second_eq]
  have key := Le.local_data_add_nsmul (up_succ_equiv h hG) (up_succ_equiv h hG)
    (Num_100.lifted_filtration_properties h hG (n := j + 1) (Nat.le_succ j)).2.1
  induction s using OnePoint.rec with
  | infty => simp only [projective_linear_combination, projective_cases]; rw [binary_sum_comm]
  | coe s =>
    simp only [projective_linear_combination, projective_cases]
    simpa only [nsmul_eq_mul] using congrArg O.transfer_invariant_valuation_predicate (key s.val (uniformization_even_coordinate_pair g))

theorem lift_fiber_transfer_formula (g : fib_100 p j) (s) :
    fiber_weight_condition_1 G g (single_scale_weight ϱ) (fiber_difference_values q (fun E => ϱ • G.up (j + 1) E) g s) ∧
    O.transfer_invariant_valuation_predicate (fiber_difference_values q (fun E => ϱ • G.up (j + 1) E) g s) = O.Z.F γ (det_linear_evaluations_eq_det_mul_det g s) ⊞₂ ϱ • V' O g := by
  have key := fiber_difference_lift_formula h hG hq (O.lift_smul_up h hG ϱ) g s
  rwa [map_eq_zero_of_condition O.Z (coordinate_derivative_ne_zero_1 g _), box_zero_eq_top] at key

theorem fibre_difference_transfer (g : fib_100 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    real_place_factor p C (fiber_difference_values q (fun E => ϱ • G.up (j + 1) E) g) s ∈ local_model_submodule_2 G g ∧
    O.transfer_invariant_valuation_predicate (real_place_factor p C (fiber_difference_values q (fun E => ϱ • G.up (j + 1) E) g) s) =
      exists_bounded_eliminant_of_invariant_family O γ g C s ⊞₂ ((C.card : ℝ≥0) * ϱ) • V' O g := by
  have mem := fun v (_ : v ∈ C) => (lift_fiber_transfer_formula h hG hq g v).1
  refine ⟨(Ari_102.PrimeLocalAnalysis.fiber_weight_condition_1.exi_113 h hG C mem s).pow_mul_mem_of_span_mul_le, ?_⟩
  show O.T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (real_place_factor p C _ s) = _
  rw [transfer_pair_sum_eq_card_smul h hG O.T C mem s, real_place_factor_congr_1 C s (fun v _ => (lift_fiber_transfer_formula h hG hq g v).2)]
  exact (exists_rescaled_parameter_bounds O h hG g).real_place_factor_translate_2 (fun v _ => residue_image_mem_fiber O h hG g hq.frame_vanishing_and_independence (coordinate_derivative_ne_zero_1 g v)) _ s

theorem split (C : Finset (OnePoint (ZMod p))) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, prime_level_condition_1 p j (y v)) (s) :
    real_place_factor p C (fun v => fiber_difference_values q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) s =
      real_place_factor p C (fiber_difference_values q (fun E => ϱ • G.up (j + 1) E) 1) s ⊞₂ real_place_factor p C y s := by
  have T := exists_rescaled_parameter_bounds O h hG 1
  have fintype_matrix_fiber := fun v => residue_image_mem_fiber O h hG 1 hq.frame_vanishing_and_independence (coordinate_derivative_ne_zero_1 (1 : fib_100 p j) v)
  have eventually_residue_span_bound := fun v wed_100 => weighted_and_vanishing_of_polar O h hG (hy v wed_100)
  have homogeneous_relation_matrix := fun v (_ : v ∈ C) => (lift_fiber_transfer_formula h hG hq 1 v).1
  have my := fun v wed_100 => fiber_weight_zero h hG 1 (hy v wed_100)
  have h_loc_12730 := fun v wed_100 => fiber_weight_condition_1.box h hG (homogeneous_relation_matrix v wed_100) (my v wed_100)
  have e : ∀ v ∈ C, O.transfer_invariant_valuation_predicate (fiber_difference_values q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) =
      (O.Z.F γ (det_linear_evaluations_eq_det_mul_det 1 v) ⊞₂ O.transfer_invariant_valuation_predicate (y v)) ⊞₂ ϱ • V' O 1 := fun v wed_100 => by
    rw [O.transfer_add_1 h hG (homogeneous_relation_matrix v wed_100).pow_mul_mem_of_span_mul_le (my v wed_100).pow_mul_mem_of_span_mul_le, (lift_fiber_transfer_formula h hG hq 1 v).2,
      binary_sum_comm _ (O.transfer_invariant_valuation_predicate (y v)), ← T.indep_pair_reassoc (eventually_residue_span_bound v wed_100) (fintype_matrix_fiber v), binary_sum_comm (O.transfer_invariant_valuation_predicate (y v))]
  have fx := fiber_weight_condition_1.exi_113 h hG C homogeneous_relation_matrix s
  have exists_map_of_commuting_action := fiber_weight_condition_1.exi_113 h hG C my s
  refine O.valuation_transfer_injective h hG (fiber_weight_condition_1.exi_113 h hG C h_loc_12730 s).pow_mul_mem_of_span_mul_le (fiber_weight_condition_1.box h hG fx exists_map_of_commuting_action).pow_mul_mem_of_span_mul_le ?_
  rw [O.transfer_add_1 h hG fx.pow_mul_mem_of_span_mul_le exists_map_of_commuting_action.pow_mul_mem_of_span_mul_le, (fibre_difference_transfer h hG hq 1 C s).2]
  change O.T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit _ = _ ⊞₂ O.T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit _
  rw [transfer_pair_sum_eq_card_smul h hG O.T C h_loc_12730 s, transfer_pair_sum_eq_card_smul h hG O.T C my s, real_place_factor_congr_1 C s e]
  show _ = _ ⊞₂ real_place_factor p C (fun v => O.transfer_invariant_valuation_predicate (y v)) s
  rw [T.real_place_factor_translate_2 (z := fun v => O.Z.F γ (det_linear_evaluations_eq_det_mul_det 1 v) ⊞₂ O.transfer_invariant_valuation_predicate (y v))
      (fun v wed_100 => T.finite_scale_add (fintype_matrix_fiber v) (eventually_residue_span_bound v wed_100)),
    (O.Z.bounded_parameter_restriction (linear_independent_reduced_pair 1) hq.frame_vanishing_and_independence C _ (fun v wed_100 => O.transfer_independence h hG (hy v wed_100)) s).1]
  exact ((congrArg (· ⊞₂ _) (binary_sum_comm _ _)).trans
    (T.indep_pair_reassoc (T.real_factor_scale_bounds eventually_residue_span_bound s) (eliminant_mem_reindexed_fiber h hG hq.frame_vanishing_and_independence 1 C s) _)).trans (binary_sum_comm _ _)

theorem squared_norm_gluing_identity (g : fib_100 p j) (s) :
    isi_100 (fiber_difference_values q (fun E => ϱ • G.up (j + 1) E) g s) ^ 2 =
      2 * ϱ ^ 2 * (j * det_scaled_evaluations_eq_smul η) + isi_100 (O.Z.F γ (det_linear_evaluations_eq_det_mul_det g s)) ^ 2 := by
  rw [← O.transfer_preserves_size, (lift_fiber_transfer_formula h hG hq g s).2]
  exact norm_sq_smul_decomposition h hG g (residue_image_mem_fiber O h hG g hq.frame_vanishing_and_independence (coordinate_derivative_ne_zero_1 g s))
    (coordinate_derivative_orthogonal h hG hq g · s) ϱ

theorem real_place_factor_sq (g : fib_100 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    isi_100 (real_place_factor p C (fiber_difference_values q (fun E => ϱ • G.up (j + 1) E) g) s) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * det_scaled_evaluations_eq_smul η) + isi_100 (exists_bounded_eliminant_of_invariant_family O γ g C s) ^ 2 := by
  rw [← O.transfer_preserves_size, (fibre_difference_transfer h hG hq g C s).2, norm_sq_smul_decomposition h hG g (eliminant_mem_reindexed_fiber h hG hq.frame_vanishing_and_independence g C s) fun i =>
    real_place_form_eq_zero (O.compatible_pair_of_fiber h hG g i) (fun v _ =>
      ⟨coordinate_derivative_orthogonal h hG hq g i v, (matrix_family_pairing_comm _ _).trans (O.weighted_matrix_condition_and_pairing_zero h hG hq.frame_vanishing_and_independence g i (coordinate_derivative_ne_zero_1 g v)).2⟩) s]
  push_cast; ring

theorem fiber_difference_dist_eq (g : fib_100 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    dist (real_place_factor p C (fiber_difference_values q (fun E => ϱ • G.up (j + 1) E) g) s)
      ((C.card : ℝ≥0) • fiber_difference_values q (fun E => ϱ • G.up (j + 1) E) g s) =
      dist (exists_bounded_eliminant_of_invariant_family O γ g C s) (O.Z.F ((C.card : ℝ≥0) • γ) (det_linear_evaluations_eq_det_mul_det g s)) := by
  rw [← O.orthogonal_distance_preservation h hG (fibre_difference_transfer h hG hq g C s).1
      ((fiber_closed_box_cone h hG g).1.smul _ _ (lift_fiber_transfer_formula h hG hq g s).1.pow_mul_mem_of_span_mul_le), (fibre_difference_transfer h hG hq g C s).2,
    O.map_nnreal_smul_1, (lift_fiber_transfer_formula h hG hq g s).2, smul_metric_cone_box (C.card : ℝ≥0), smul_smul,
    ← O.Z.map_smul_of_ne_zero hq.frame_vanishing_and_independence _ (coordinate_derivative_ne_zero_1 g s)]
  exact (exists_rescaled_parameter_bounds O h hG g).dist_translate_scaled_sum ((exists_rescaled_parameter_bounds O h hG g).real_factor_scale_bounds (fun v _ =>
    residue_image_mem_fiber O h hG g hq.frame_vanishing_and_independence (coordinate_derivative_ne_zero_1 g v)) s)
    (residue_image_mem_fiber O h hG g (hq.smul h hG (C.card : ℝ≥0)).frame_vanishing_and_independence (coordinate_derivative_ne_zero_1 g s)) _

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.IntegrablePrimeWeights
