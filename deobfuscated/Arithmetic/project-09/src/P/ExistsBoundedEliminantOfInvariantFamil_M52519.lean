module

public import P.Core_M45358
public import P.DistTranslateScaledSum_M08575
public import P.ExistsCommonExceptionalInteger_M94000

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.IntegrablePrimeWeights
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j}

theorem sum_pair_eq_binary_sum {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (u : ℕ → X) :
    prime_power_fiber_scaling_finset_sum ({0, 1} : Finset ℕ) u = u 0 ⊞₂ u 1 := by
  have perm := Finset.toList_insert (a := 0) (s := ({1} : Finset ℕ)) (by simp)
  rw [Finset.toList_singleton] at perm
  rcases List.perm_pair.1 perm with e | e <;> simp [prime_power_fiber_scaling_finset_sum, e, binary_sum_comm]
abbrev single_scale_weight (ϱ : ℝ≥0) : ℕ →₀ ℝ := Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ)
private theorem two_term_radius_apply (ϱ : ℝ≥0) (i : ℕ) : single_scale_weight ϱ i = if i ∈ ({0, 1} : Finset ℕ) then (ϱ : ℝ) else 0 := by
  rcases i with _ | _ | i <;> simp
abbrev det_linear_evaluations_eq_det_mul_det (g : fib_100 p j) (s : OnePoint (ZMod p)) : finite_coordinate_space p := projective_linear_combination_1 p (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0)) (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 1)) s
abbrev fiber_difference_values (q y : ReductionCompatible W (j + 1)) (g : fib_100 p j) : OnePoint (ZMod p) → W.M.F := scaled_pair_sum q y (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1))
theorem coordinate_derivative_ne_zero_1 (g : fib_100 p j) (s) : det_linear_evaluations_eq_det_mul_det g s ≠ 0 := projective_linear_combination_ne_zero (linear_independent_reduced_pair g) s
theorem fiber_weight_condition_1.mem_fiber_of_mem_restriction {g : fib_100 p j} {β} {u : W.M.F} (hu : fiber_weight_condition_1 G g β u) : u ∈ local_model_submodule_2 G g := subset_closure ⟨β, hu⟩

variable [W.IsDense] (O : PrimeLinearModel D η l G) (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
abbrev V' (g : fib_100 p j) : O.T.N.F := O.G' (exists_fraction_of_adjoin_eq g 0) ⊞₂ O.G' (exists_fraction_of_adjoin_eq g 1)
abbrev reindexed_fiber_set (g : fib_100 p j) : O.T.N.F → Prop := FiniteScaleHypotheses (O.G' (exists_fraction_of_adjoin_eq g 0)) (O.fiber_coordinate g 0) (O.G' (exists_fraction_of_adjoin_eq g 1)) (O.fiber_coordinate g 1)
include h hG
theorem up_succ_equiv : Eqv (G.up (j + 1)) := (hG.lifted_filtration_properties h j.le_succ).1.eqv
theorem exists_rescaled_parameter_bounds (g : fib_100 p j) : LieFactorIsomorphism (O.G' (exists_fraction_of_adjoin_eq g 0)) (O.fiber_coordinate g 0) (O.G' (exists_fraction_of_adjoin_eq g 1)) (O.fiber_coordinate g 1) :=
  ⟨(O.fiber_compatibility_and_weight h hG g 0).1, (O.fiber_compatibility_and_weight h hG g 1).1,
    ((O.fiber_compatibility_and_weight h hG g 0).1.filtration_split_iff _).1 ((O.fiber_compatibility_and_weight h hG g 0).2 _ (uniform_criterion_even_embedding (up_succ_equiv h hG) g)).1⟩
theorem residue_image_mem_fiber (g : fib_100 p j) {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) {d : finite_coordinate_space p} (hd : d ≠ 0) : reindexed_fiber_set O g (O.Z.F γ d) :=
  ⟨((O.fiber_compatibility_and_weight h hG g 0).1.filtration_split_iff _).1 (O.weighted_matrix_condition_and_pairing_zero h hG hγ g 0 hd).1,
    ((O.fiber_compatibility_and_weight h hG g 1).1.filtration_split_iff _).1 (O.weighted_matrix_condition_and_pairing_zero h hG hγ g 1 hd).1⟩
theorem weighted_and_vanishing_of_polar {y : W.M.F} (hy : prime_level_condition_1 p j y) : reindexed_fiber_set O 1 (O.transfer_invariant_valuation_predicate y) :=
  ⟨((O.fiber_compatibility_and_weight h hG 1 0).1.filtration_split_iff _).1 ((O.fiber_compatibility_and_weight h hG 1 0).2 _ (prime_level_condition_1.exists_common_exceptional_integer hy 0)).1,
    ((O.fiber_compatibility_and_weight h hG 1 1).1.filtration_split_iff _).1 ((O.fiber_compatibility_and_weight h hG 1 1).2 _ (prime_level_condition_1.exists_common_exceptional_integer hy 1)).1⟩
theorem lift_smul_up (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.exists_successor_lift h hG).smul h hG ϱ
private theorem valuation_eq_transfer_on_pair (g : fib_100 p j) : V' O g = O.transfer_invariant_valuation_predicate (fiber_reduction_term G g {0, 1}) := by
  rw [fiber_reduction_term, sum_pair_eq_binary_sum]
  exact (fiber_map_dist_and_add h hG O.T (fiber_weight_condition_1.mem_fiber_of_mem_restriction ((O.exists_successor_lift h hG).lift_single_coordinate_1 h hG g 0))
    (fiber_weight_condition_1.mem_fiber_of_mem_restriction ((O.exists_successor_lift h hG).lift_single_coordinate_1 h hG g 1))).2.1.symm
theorem orbit_norm_sq (g : fib_100 p j) : isi_100 (V' O g) ^ 2 = 2 * (j * det_scaled_evaluations_eq_smul η) := by
  have one : ∀ i, isi_100 (O.G' (exists_fraction_of_adjoin_eq g i)) ^ 2 = j * det_scaled_evaluations_eq_smul η := fun i => by
    have mem := fiber_weight_condition_1.mem_fiber_of_mem_restriction ((O.exists_successor_lift h hG).lift_single_coordinate_1 h hG g i)
    rw [← pairing_self_eq_norm_sq, (fiber_map_dist_and_add h hG O.T mem mem).2.2, (O.exists_successor_lift h hG).up_pairing_eq _ (siegel_uniformization_even g i), NNReal.coe_one, one_mul]
  rw [norm_add_sq_1, one, one, ((O.fiber_compatibility_and_weight h hG g 0).2 _ (uniform_criterion_even_embedding (up_succ_equiv h hG) g)).2]
  ring

variable {O} {ϱ : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : ReductionCompatible W (j + 1)}
theorem fiber_difference_lift_formula (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (g : fib_100 p j) (s) : fiber_weight_condition_1 G g (single_scale_weight ϱ) (fiber_difference_values q q' g s) ∧
    O.transfer_invariant_valuation_predicate (fiber_difference_values q q' g s) = O.Z.F γ (det_linear_evaluations_eq_det_mul_det g s) ⊞₂ O.Z.F γ' (det_linear_evaluations_eq_det_mul_det g (exists_conjugate_correspondence s)) ⊞₂ ϱ • V' O g := by
  obtain ⟨g', f⟩ := comparison_generators_eq g s
  have m := hq.lift_single_coordinate_1 h hG g' 0
  have m' := hq'.lift_single_coordinate_1 h hG g' 1
  have ind := linear_independent_reduced_pair g'
  rw [fiber_difference_values, scaled_pair_sum, ← f.line, ← f.even_form_second_eq]
  refine ⟨(m.box h hG m').congr h hG (fiber_weight_of_span_eq h hG g' g _ _ f.span ϱ _ _ (two_term_radius_apply ϱ) (two_term_radius_apply ϱ)), ?_⟩
  rw [PrimeLinearModel.transfer_invariant_valuation_predicate, (fiber_map_dist_and_add h hG O.T (fiber_weight_condition_1.mem_fiber_of_mem_restriction m) (fiber_weight_condition_1.mem_fiber_of_mem_restriction m')).2.1]
  refine (congrArg₂ _ (hq.transfer_even_coordinate_form h hG (ind.ne_zero 0)) (hq'.transfer_even_coordinate_form h hG (ind.ne_zero 1))).trans ?_
  refine ((exists_rescaled_parameter_bounds O h hG g').cone_sum_compatibility (residue_image_mem_fiber O h hG g' hq.frame_vanishing_and_independence (ind.ne_zero 0))
    (residue_image_mem_fiber O h hG g' hq'.frame_vanishing_and_independence (ind.ne_zero 1)) ϱ).trans ?_
  rw [valuation_eq_transfer_on_pair O h hG, ← fiber_reduction_congr h hG g' g _ _ f.span, ← valuation_eq_transfer_on_pair O h hG, det_linear_evaluations_eq_det_mul_det, det_linear_evaluations_eq_det_mul_det, ← f.reduce_first_eq, ← f.reduce_second_eq]
  rfl
theorem lift_fiber_transfer_formula (hq : O.Lift ϱ γ q) (g : fib_100 p j) (s) :
    fiber_weight_condition_1 G g (single_scale_weight ϱ) (fiber_difference_values q (fun E => ϱ • G.up (j + 1) E) g s) ∧
    O.transfer_invariant_valuation_predicate (fiber_difference_values q (fun E => ϱ • G.up (j + 1) E) g s) = O.Z.F γ (det_linear_evaluations_eq_det_mul_det g s) ⊞₂ ϱ • V' O g := by
  simpa only [map_eq_zero_of_condition _ (coordinate_derivative_ne_zero_1 g _), box_zero_eq_top] using fiber_difference_lift_formula h hG hq (lift_smul_up O h hG ϱ) g s
abbrev exists_bounded_eliminant_of_invariant_family (O : PrimeLinearModel D η l G) (γ : ℝ → ℝ≥0) (g : fib_100 p j) (C : Finset (OnePoint (ZMod p))) :
    OnePoint (ZMod p) → O.T.N.F := real_place_factor p C fun v => O.Z.F γ (det_linear_evaluations_eq_det_mul_det g v)
theorem eliminant_mem_reindexed_fiber (hγ : measurable_bounded_on_fundamental_interval p γ) (g : fib_100 p j) (C) (s) : reindexed_fiber_set O g (exists_bounded_eliminant_of_invariant_family O γ g C s) :=
  (exists_rescaled_parameter_bounds O h hG g).real_factor_scale_bounds (fun v _ => residue_image_mem_fiber O h hG g hγ (coordinate_derivative_ne_zero_1 g v)) s
theorem fibre_difference_transfer (hq : O.Lift ϱ γ q) (g : fib_100 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    real_place_factor p C (fiber_difference_values q (fun E => ϱ • G.up (j + 1) E) g) s ∈ local_model_submodule_2 G g ∧
    O.transfer_invariant_valuation_predicate (real_place_factor p C (fiber_difference_values q (fun E => ϱ • G.up (j + 1) E) g) s) =
      exists_bounded_eliminant_of_invariant_family O γ g C s ⊞₂ ((C.card : ℝ≥0) * ϱ) • V' O g := by
  have mem := fun v (_ : v ∈ C) => (lift_fiber_transfer_formula h hG hq g v).1
  refine ⟨fiber_weight_condition_1.mem_fiber_of_mem_restriction (fiber_weight_condition_1.exi_113 h hG C mem s), (transfer_pair_sum_eq_card_smul h hG O.T C mem s).trans ?_⟩
  rw [real_place_factor_congr_1 C s fun v _ => (lift_fiber_transfer_formula h hG hq g v).2]
  exact (exists_rescaled_parameter_bounds O h hG g).real_place_factor_translate_2 (fun v _ => residue_image_mem_fiber O h hG g hq.frame_vanishing_and_independence (coordinate_derivative_ne_zero_1 g v)) ϱ s
theorem split (hq : O.Lift ϱ γ q) (C : Finset (OnePoint (ZMod p))) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, prime_level_condition_1 p j (y v)) (s) :
    real_place_factor p C (fun v => fiber_difference_values q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) s =
      real_place_factor p C (fiber_difference_values q (fun E => ϱ • G.up (j + 1) E) 1) s ⊞₂ real_place_factor p C y s := by
  have T := exists_rescaled_parameter_bounds O h hG 1
  have homogeneous_relation_matrix := fun v => (lift_fiber_transfer_formula h hG hq 1 v).1
  have my := fun v wed_100 => fiber_weight_zero h hG 1 (hy v wed_100)
  have h_loc_12730 := fun v wed_100 => (homogeneous_relation_matrix v).box h hG (my v wed_100)
  have fintype_matrix_fiber := fun v => residue_image_mem_fiber O h hG 1 hq.frame_vanishing_and_independence (coordinate_derivative_ne_zero_1 (1 : fib_100 p j) v)
  have eventually_residue_span_bound := fun v wed_100 => weighted_and_vanishing_of_polar O h hG (hy v wed_100)
  obtain ⟨mem, has_100⟩ := fibre_difference_transfer h hG hq 1 C s
  have mem' := fiber_weight_condition_1.mem_fiber_of_mem_restriction (fiber_weight_condition_1.exi_113 h hG C my s)
  have label : ∀ v ∈ C, O.transfer_invariant_valuation_predicate (fiber_difference_values q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) =
      O.Z.F γ (det_linear_evaluations_eq_det_mul_det (1 : fib_100 p j) v) ⊞₂ O.transfer_invariant_valuation_predicate (y v) ⊞₂ ϱ • V' O 1 := fun v wed_100 => by
    rw [PrimeLinearModel.transfer_invariant_valuation_predicate, (fiber_map_dist_and_add h hG O.T (fiber_weight_condition_1.mem_fiber_of_mem_restriction (homogeneous_relation_matrix v)) (fiber_weight_condition_1.mem_fiber_of_mem_restriction (my v wed_100))).2.1, binary_sum_comm,
      binary_sum_comm (O.Z.F γ _), T.indep_pair_reassoc (eventually_residue_span_bound v wed_100) (fintype_matrix_fiber v)]
    exact congrArg _ (lift_fiber_transfer_formula h hG hq 1 v).2
  refine dist_eq_zero.1 ((fiber_map_dist_and_add h hG O.T (fiber_weight_condition_1.mem_fiber_of_mem_restriction (fiber_weight_condition_1.exi_113 h hG C h_loc_12730 s))
    ((fiber_closed_box_cone h hG 1).1.box _ mem _ mem')).1.symm.trans (dist_eq_zero.2 ?_))
  rw [transfer_pair_sum_eq_card_smul h hG O.T C h_loc_12730 s, real_place_factor_congr_1 C s label, T.real_place_factor_translate_2 (fun v wed_100 => T.finite_scale_add (fintype_matrix_fiber v) (eventually_residue_span_bound v wed_100)),
    (O.Z.bounded_parameter_restriction (linear_independent_reduced_pair 1) hq.frame_vanishing_and_independence C _ (fun v wed_100 => O.transfer_independence h hG (hy v wed_100)) s).1,
    (fiber_map_dist_and_add h hG O.T mem mem').2.1, transfer_pair_sum_eq_card_smul h hG O.T C my s, binary_sum_comm (O.T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (real_place_factor p C _ s)),
    binary_sum_comm (real_place_factor p C _ s),
    T.indep_pair_reassoc (T.real_factor_scale_bounds eventually_residue_span_bound s) (eliminant_mem_reindexed_fiber h hG hq.frame_vanishing_and_independence 1 C s)]
  exact congrArg _ has_100.symm
private theorem pairing_zero_of_generator_pairings {g : fib_100 p j} {u : W.M.F} (mem : u ∈ local_model_submodule_2 G g) {x : O.T.N.F} {c : ℝ≥0}
    (e : O.transfer_invariant_valuation_predicate u = x ⊞₂ c • V' O g) (hx : reindexed_fiber_set O g x) (ske_100 : ∀ i, reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g i) ≠ 0 → matrix_family_bilinear_form x (O.G' (exists_fraction_of_adjoin_eq g i)) = 0) :
    isi_100 u ^ 2 = 2 * c ^ 2 * (j * det_scaled_evaluations_eq_smul η) + isi_100 x ^ 2 := by
  rw [← pairing_self_eq_norm_sq, ← (fiber_map_dist_and_add h hG O.T mem mem).2.2, pairing_self_eq_norm_sq, ← PrimeLinearModel.transfer_invariant_valuation_predicate, e, norm_add_sq_1, matrix_family_bilinear_form_smul_right,
    (exists_rescaled_parameter_bounds O h hG g).shadow_frame_of_admissible_sequence hx.1, ske_100 0 ((linear_independent_reduced_pair g).ne_zero 0), ske_100 1 ((linear_independent_reduced_pair g).ne_zero 1), gauss_valuation_smul, mul_pow,
    orbit_norm_sq O h hG]
  ring
private theorem pairing_zero_of_nonzero_reduction (hγ : measurable_bounded_on_fundamental_interval p γ) {d : finite_coordinate_space p} (hd : d ≠ 0) {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) :
    matrix_family_bilinear_form (O.Z.F γ d) (O.G' a) = 0 := (matrix_family_pairing_comm _ _).trans (((O.image_condition_of_nonzero_reduction h hG ha).frame_vanishing_and_independence hγ).1 _ hd)
theorem squared_norm_gluing_identity (hq : O.Lift ϱ γ q) (g : fib_100 p j) (s) :
    isi_100 (fiber_difference_values q (fun E => ϱ • G.up (j + 1) E) g s) ^ 2 = 2 * ϱ ^ 2 * (j * det_scaled_evaluations_eq_smul η) + isi_100 (O.Z.F γ (det_linear_evaluations_eq_det_mul_det g s)) ^ 2 :=
  pairing_zero_of_generator_pairings h hG (fiber_weight_condition_1.mem_fiber_of_mem_restriction (lift_fiber_transfer_formula h hG hq g s).1) (lift_fiber_transfer_formula h hG hq g s).2
    (residue_image_mem_fiber O h hG g hq.frame_vanishing_and_independence (coordinate_derivative_ne_zero_1 g s)) fun _ => pairing_zero_of_nonzero_reduction h hG hq.frame_vanishing_and_independence (coordinate_derivative_ne_zero_1 g s)
theorem real_place_factor_sq (hq : O.Lift ϱ γ q) (g : fib_100 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    isi_100 (real_place_factor p C (fiber_difference_values q (fun E => ϱ • G.up (j + 1) E) g) s) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * det_scaled_evaluations_eq_smul η) + isi_100 (exists_bounded_eliminant_of_invariant_family O γ g C s) ^ 2 := by
  obtain ⟨mem, has_100⟩ := fibre_difference_transfer h hG hq g C s
  exact_mod_cast pairing_zero_of_generator_pairings h hG mem has_100 (eliminant_mem_reindexed_fiber h hG hq.frame_vanishing_and_independence g C s) fun i hi =>
    real_place_form_eq_zero (O.fiber_compatibility_and_weight h hG g i).1 (fun v _ => ⟨pairing_zero_of_nonzero_reduction h hG hq.frame_vanishing_and_independence (coordinate_derivative_ne_zero_1 g v) hi,
      (matrix_family_pairing_comm _ _).trans (O.weighted_matrix_condition_and_pairing_zero h hG hq.frame_vanishing_and_independence g i (coordinate_derivative_ne_zero_1 g v)).2⟩) s
theorem fiber_difference_dist_eq (hq : O.Lift ϱ γ q) (g : fib_100 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    dist (real_place_factor p C (fiber_difference_values q (fun E => ϱ • G.up (j + 1) E) g) s)
      ((C.card : ℝ≥0) • fiber_difference_values q (fun E => ϱ • G.up (j + 1) E) g s) =
      dist (exists_bounded_eliminant_of_invariant_family O γ g C s) (O.Z.F ((C.card : ℝ≥0) • γ) (det_linear_evaluations_eq_det_mul_det g s)) := by
  obtain ⟨mem, has_100⟩ := fibre_difference_transfer h hG hq g C s
  obtain ⟨mem', label⟩ := lift_fiber_transfer_formula h hG hq g s
  rw [← (fiber_map_dist_and_add h hG O.T mem (fiber_weight_condition_1.mem_fiber_of_mem_restriction (mem'.smul h hG _))).1, O.T.map_nnreal_smul_1, ← PrimeLinearModel.transfer_invariant_valuation_predicate, ← PrimeLinearModel.transfer_invariant_valuation_predicate, has_100, label,
    smul_metric_cone_box _ (O.Z.F γ _), smul_smul, ← O.Z.map_smul_of_ne_zero hq.frame_vanishing_and_independence _ (coordinate_derivative_ne_zero_1 g s)]
  exact (exists_rescaled_parameter_bounds O h hG g).dist_translate_scaled_sum (eliminant_mem_reindexed_fiber h hG hq.frame_vanishing_and_independence g C s)
    (residue_image_mem_fiber O h hG g (hq.frame_vanishing_and_independence.smul _) (coordinate_derivative_ne_zero_1 g s)) _

end Ari_102.PrimeLocalAnalysis.IntegrablePrimeWeights
