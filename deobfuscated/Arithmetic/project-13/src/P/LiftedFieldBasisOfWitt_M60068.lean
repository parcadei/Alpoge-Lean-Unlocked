import P.WeightedMatrixConditionDirectSum_M50401
import P.ReindexMul_M78471
import P.ExistsSurjectiveResidueMap_M01397
import P.ExistsTranslateDistSq_M62620
import P.LiftedFieldBasisOne_M54571

section

open scoped NNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace has_bounded_residue_weight
open PrimeLocalAnalysis

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ}
  {lam : ℝ≥0}

omit [NeZero p] in
theorem linearized_chart_weight_bound (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) :
    mem_polar_cone_1 (S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m))) ∧
      supported_on_variables {signed_matrix_term p m ι l} (S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m))) := by
  have e : map_aeval_eq_zero_of_ker_le (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m) = Pri_101.homogeneous_gluing_base_change (lie_preservation_equations l) (m + 1) := by simp [map_aeval_eq_zero_of_ker_le, Pri_101.homogeneous_gluing_base_change]
  have equivariant_filtration_assignment_of_approx := S.equivariant_filtration_of_le ok.pf (le_refl (m + 1))
  rw [e, S.submodule_constructions_eq_of_fg (homogeneous_base_change_fg _ _), S.gluing_component_eq_comparison ok.pf weighted_integer_admissible le_rfl]
  exact ⟨equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _ lie_equations_uniformization,
    (equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line (lie_equations_uniformization (ι := ι) (l := l))).supported_on_of_depends_on
        (depends_on_of_index_mem (Finset.mem_singleton_self _))⟩

theorem signed_term_mem_block_witt_lift (hU : IsOpen U) (hI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (m : ℕ) (ι : ℕ ↪ ℕ)
    (l : ℕ) : mem_polar_cone_1 (S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p m) l)) ∧
      supported_on_variables {signed_matrix_term p m ι l} (S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p m) l)) :=
  ⟨(S.witt_lift_supported_on_prime_indices ok (.inr (hyp_satisfies_condition 1 l))).1, (prime_congruence p W D S U lam m ι l hU hI ok).2⟩

omit [NeZero p] in
theorem weighted_matrix_condition_of_descent {I I' : Finset prime_measure_index} (hd : Disjoint I I') (N : Sig_100 W.M)
    (hu : supported_on_variables I N.up)
    (hd' : supported_on_variables I N.exi_145) {z : W.M.F} (hz : mem_polar_cone_1 z) (on : supported_on_variables I' z) :
        Mri_100.weighted_witt_matrix_condition N.up N.exi_145 z := by
  rw [N.adj_100.filtration_split_iff, bilinear_eq_zero_of_disjoint_support hd.symm hz on hu, bilinear_eq_zero_of_disjoint_support hd.symm hz on hd', add_zero]

end has_bounded_residue_weight

open PrimeLocalAnalysis has_bounded_residue_weight in
theorem bounded_residue_weight : has_bounded_residue_weight := by
  intro p _ _ W _ D S U lam m hU hI ok o _ ι N N' hu hd hu' hd'
  have ne : Disjoint ({signed_matrix_term p m ι 1} : Finset prime_measure_index) {signed_matrix_term p o ι 0} := by
    refine Finset.disjoint_singleton.2 fun e => ?_
    have := ι.injective (congrArg Prod.snd e)
    exact one_ne_zero this
  have bu := linearized_chart_weight_bound S ok m ι 1
  have norm_sq_mul_pow_le_sum_of_squares := signed_term_mem_block_witt_lift S hU hI ok m ι 1
  have h_loc_6137 := linearized_chart_weight_bound S ok o ι 0
  have exists_uniform_period_bound_1 := signed_term_mem_block_witt_lift S hU hI ok o ι 0
  rw [← hu, ← hd] at *
  rw [← hu', ← hd'] at *
  refine ⟨fun b => ?_, fun i j => ?_⟩
  · cases b
    exacts [N'.adj_100, N.adj_100]
  · cases i <;> cases j <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨N'.adj_100.weighted_matrix_condition_self, N'.adj_100.weighted_matrix_self⟩
    · exact ⟨weighted_matrix_condition_of_descent ne.symm N' h_loc_6137.2 exists_uniform_period_bound_1.2 bu.1 bu.2,
          weighted_matrix_condition_of_descent ne.symm N' h_loc_6137.2 exists_uniform_period_bound_1.2 norm_sq_mul_pow_le_sum_of_squares.1 norm_sq_mul_pow_le_sum_of_squares.2⟩
    · exact ⟨weighted_matrix_condition_of_descent ne N bu.2 norm_sq_mul_pow_le_sum_of_squares.2 h_loc_6137.1 h_loc_6137.2,
          weighted_matrix_condition_of_descent ne N bu.2 norm_sq_mul_pow_le_sum_of_squares.2 exists_uniform_period_bound_1.1 exists_uniform_period_bound_1.2⟩
    · exact ⟨N.adj_100.weighted_matrix_condition_self, N.adj_100.weighted_matrix_self⟩

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

open PrimeLocalAnalysis PrimeMass_5 PrimeMeasureTheory_1 in
theorem modular_submodule_property : residue_scale_condition := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c coordinate_coefficient_family N N' _ h_loc_10644 hunif h_le_634 h_loc_1758 h_le_3876 h_arg_7687
  have hγ := ok.pf
  have hγ' : InseparableResidueComparison p (lam • nonnegative_profile p - recursive_weight_bound U) := (inseparable_residue_comparison.smul lam).fg_adjoin_and_is_transcendence_basis hγ.1.1
  have hj : o + 1 ≤ m + 1 := ho
  set V := exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)
  set E := exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)
  set I₀ := embedded_prime_indices (p ^ (o + 1)) ι {0}
  set I₁ := embedded_prime_indices (p ^ (m + 1)) ι {1}
  have hd : Disjoint I₀ I₁ := by
    rw [Finset.disjoint_left]
    intro a h₁ h₂
    simp only [I₀, I₁, Finset.image_singleton, Finset.mem_singleton] at h₁ h₂
    rw [h₁, sum_sq_norm_inner_matrix_mul_vec_eq, sum_sq_norm_inner_matrix_mul_vec_eq] at h₂
    exact absurd (ι.injective (Prod.ext_iff.1 h₂).2) (by decide)
  have double_variable_polynomial : DependsOn V (I₀ : Set prime_measure_index) := depends_on_reindexed_support ι Finsupp.support_single_subset
  have deriv_adjoint_exponential : DependsOn E (I₁ : Set prime_measure_index) := depends_on_reindexed_support ι Finsupp.support_single_subset
  have hV : siegel_uniformization_1 V := lie_equations_uniformization 0
  have hE : siegel_uniformization_1 E := lie_equations_uniformization 1
  have h_loc_4249 : Indep V E := indep_of_disjoint_supports double_variable_polynomial deriv_adjoint_exponential hd
  have rescale_invariant_form : N'.up = S.G (recursive_weight_bound U) (o + 1) (o + 1) V := by
    rw [h_le_3876, S.submodule_constructions_eq_of_fg (Submodule.fg_span_singleton _), ← gluing_at_succ,
      S.gluing_component_eq_comparison hγ (show matrix_absolute_value_condition_1 (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o) from local_fraction_spec 1 0) le_rfl]
  have exponent_inclusion : N.up = S.G (recursive_weight_bound U) (m + 1) (m + 1) E := by
    rw [h_le_634, S.submodule_constructions_eq_of_fg (Submodule.fg_span_singleton _), ← gluing_at_succ,
      S.gluing_component_eq_comparison hγ (show matrix_absolute_value_condition_1 (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) from local_fraction_spec 1 1) le_rfl]
  have h_loc_17879 : N'.exi_145 = S.co (recursive_weight_bound U) lam (o + 1) V ⊞₂ lam • finite_coordinate_element W I₀ :=
    h_arg_7687.trans (prime_congruence p W Dg S U lam o ι 0 hU hI ok).1
  have h_loc_19111 : N.exi_145 = S.co (recursive_weight_bound U) lam (m + 1) E ⊞₂ lam • finite_coordinate_element W I₁ :=
    h_loc_1758.trans (prime_congruence p W Dg S U lam m ι 1 hU hI ok).1
  have is_adic_complete_span_singleton := rat_linear_map_mem_lie_subalgebra S hγ hV lam
  have block_matrix_complexity_bound := rat_linear_map_mem_lie_subalgebra S hγ hE lam
  have h_loc_19474 := cone_of_inseparable_residue_comparison S hγ hV
  have pow_mul_pow_mem := cone_of_inseparable_residue_comparison S hγ hE
  have exi_145 : N'.exi_145 ⊞₂ N.exi_145 =
      (S.co (recursive_weight_bound U) lam (o + 1) V ⊞₂ S.co (recursive_weight_bound U) lam (m + 1) E) ⊞₂ lam • finite_coordinate_element W (I₀ ∪ I₁) := by
    rw [h_loc_17879, h_loc_19111, FiniteWeights_1.finite_coordinate_affine_identity hd (is_adic_complete_span_singleton.2.supported_on_of_depends_on double_variable_polynomial) (block_matrix_complexity_bound.2.supported_on_of_depends_on deriv_adjoint_exponential)]
  have top : (S.G (recursive_weight_bound U) (o + 1) (o + 1) V ⊞₂ S.G (recursive_weight_bound U) (m + 1) (m + 1) E) ⊞₂
      (S.co (recursive_weight_bound U) lam (o + 1) V ⊞₂ S.co (recursive_weight_bound U) lam (m + 1) E) = lam • witt_lift_matrix_condition W (fin_110 (I₀ ∪ I₁)) := by
    have h_loc_16108 := admissible_polar_pair S hγ ok.le hV
    rw [(polar_cone_of_indep h_loc_4249 h_loc_19474.1 is_adic_complete_span_singleton.1 h_loc_16108.box h_loc_19474.2 is_adic_complete_span_singleton.2 pow_mul_pow_mem.2 block_matrix_complexity_bound.2).2.2, S.add_complement_eq_smul hγ ok.le hV,
      S.add_complement_eq_smul hγ ok.le hE, ← smul_metric_cone_box, prime_power_projection_condition, prime_power_projection_condition, ← valuation_projection_union hd]
  have h_loc_11651 : siegel_uniformization_1 (exi_114 coordinate_coefficient_family E) := by
    have e : binary_residue_family coordinate_coefficient_family E 0 false = coordinate_coefficient_family := funext fun ω => by simp [binary_residue_family]
    have := PrimeMeasureTheory_1.uniformization_pair_of_ne hunif (a := false) (b := true) (by decide)
    rwa [e] at this
  set κ : ZMod (p ^ (m + 1)) := (p : ZMod (p ^ (m + 1))) ^ c
  set Y : characteristic_locus → ZMod (p ^ (m + 1)) := fun ω => coordinate_coefficient_family ω + κ * E ω
  set h_loc_13334 : characteristic_locus → ZMod (p ^ (o + 1)) := fun ω => dist_le_of_rare_residue_error p (o + 1) (Y ω)
  have hYE : siegel_uniformization_1 (exi_114 Y E) := PrimeResidueMeasures.uniformization_shear_1 h_loc_11651 κ
  have hY : siegel_uniformization_1 Y := (uniform_pair_iff.1 hYE).1
  have h_loc_9511 : siegel_uniformization_1 h_loc_13334 := weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power hj hY
  have split : ∀ ω, h_loc_13334 ω = V ω + dist_le_of_rare_residue_error p (o + 1) κ * dist_le_of_rare_residue_error p (o + 1) (E ω) := fun ω => by
    simp only [h_loc_13334, Y]
    rw [residue_reduction_add hj, reduce_prime_pow_mul hj, ← congrFun h_loc_10644 ω]
  have h_loc_7472 : Indep h_loc_13334 E :=
    (uniform_pair_iff.1 hYE).2.2.mono (fun ω ω' e => congrArg (dist_le_of_rare_residue_error p (o + 1)) e) fun _ _ e => e
  have h_loc_616 : S.G (recursive_weight_bound U) (o + 1) (o + 1) h_loc_13334 = S.G (recursive_weight_bound U) (m + 1) (o + 1) Y := by
    rw [S.diagonal_eq_partition]
    rfl
  have low : ∀ γ, S.G γ (m + 1) (o + 1) coordinate_coefficient_family = S.G γ (o + 1) (o + 1) V := fun γ => by
    rw [← S.filtration_up_trans le_rfl hj]
    exact congrArg _ h_loc_10644
  have finite_polynomial_system_estimate : ∀ γ, InseparableResidueComparison p γ → S.G γ (o + 1) (o + 1) V ⊞₂ S.G γ (m + 1) (m + 1) E =
      S.G γ (m + 1) (o + 1) Y ⊞₂ S.G γ (m + 1) (m + 1) E := fun γ h_loc_18427 => by
    have sh := S.prime_power_mul_circuit h_loc_18427 hj le_rfl (by omega : o + 1 ≤ m + 1 + c) 1 coordinate_coefficient_family E h_loc_11651
    simp only [mul_one] at sh
    rw [← low γ]
    exact sh.symm
  have h_loc_24138 : ∀ n (Z : characteristic_locus → ZMod (p ^ n)),
      S.co (recursive_weight_bound U) lam n Z = S.G (lam • nonnegative_profile p - recursive_weight_bound U) n n Z ⊞₂ lam • com_108 Dg n Z := fun n Z => by
    rw [S.diagonal_eq_partition]
    rfl
  have h_loc_23216 : mem_polar_cone_1 (lam • com_108 Dg (o + 1) V) ∧ bou_100 V (lam • com_108 Dg (o + 1) V) :=
    ⟨((DerivationEmbeddingInvariance.equivariant_filtration_comap (D := Dg) _).preserved_under_nonneg_shift _ hV).smul lam,
        (box_cone_and_is_closed_of_bounded_parameters _).1.smul lam _ ((DerivationEmbeddingInvariance.equivariant_filtration_comap (D := Dg) _).eqv.exists_base_coordinates_of_galois_stable_line hV)⟩
  have coordinate_matrix_linear_map_2 : mem_polar_cone_1 (lam • com_108 Dg (m + 1) E) ∧ bou_100 E (lam • com_108 Dg (m + 1) E) :=
    ⟨((DerivationEmbeddingInvariance.equivariant_filtration_comap (D := Dg) _).preserved_under_nonneg_shift _ hE).smul lam,
        (box_cone_and_is_closed_of_bounded_parameters _).1.smul lam _ ((DerivationEmbeddingInvariance.equivariant_filtration_comap (D := Dg) _).eqv.exists_base_coordinates_of_galois_stable_line hE)⟩
  have h_loc_1380 := cone_of_inseparable_residue_comparison S hγ' hV
  have h_loc_5063 := cone_of_inseparable_residue_comparison S hγ' hE
  have filtration_estimate_of_indep : S.co (recursive_weight_bound U) lam (o + 1) V ⊞₂ S.co (recursive_weight_bound U) lam (m + 1) E =
      (S.G (lam • nonnegative_profile p - recursive_weight_bound U) (o + 1) (o + 1) V ⊞₂ S.G (lam • nonnegative_profile p - recursive_weight_bound U) (m + 1)
          (m + 1) E) ⊞₂
        (lam • com_108 Dg (o + 1) V ⊞₂ lam • com_108 Dg (m + 1) E) := by
    rw [h_loc_24138, h_loc_24138, (polar_cone_of_indep h_loc_4249 h_loc_1380.1 h_loc_23216.1 (h_loc_24138 _ V ▸ is_adic_complete_span_singleton.1) h_loc_1380.2 h_loc_23216.2 h_loc_5063.2 coordinate_matrix_linear_map_2.2).2.2]
  have h_loc_20136 : (I₀ : Set prime_measure_index) ⊆ (I₀ ∪ I₁ : Finset prime_measure_index) :=
      Finset.coe_subset.2 Finset.subset_union_left
  have h_loc_15906 : (I₁ : Set prime_measure_index) ⊆ (I₀ ∪ I₁ : Finset prime_measure_index) :=
      Finset.coe_subset.2 Finset.subset_union_right
  have hx : supported_on_variables (I₀ ∪ I₁) (S.G (recursive_weight_bound U) (o + 1) (o + 1) V ⊞₂ S.G (recursive_weight_bound U) (m + 1) (m + 1) E) :=
    (supported_box_cone_and_closed _).1.box _ (h_loc_19474.2.supported_on_of_depends_on (double_variable_polynomial.mono h_loc_20136)) _ (pow_mul_pow_mem.2.supported_on_of_depends_on (deriv_adjoint_exponential.mono h_loc_15906))
  have hxc : mem_polar_cone_1 (S.co (recursive_weight_bound U) lam (o + 1) V ⊞₂ S.co (recursive_weight_bound U) lam (m + 1) E) ∧
      supported_on_variables (I₀ ∪ I₁) (S.co (recursive_weight_bound U) lam (o + 1) V ⊞₂ S.co (recursive_weight_bound U) lam (m + 1) E) :=
    ⟨PrimeWeights.sum_mem_polar_cone_1 (S.equivariant_filtration_co hγ lam (o + 1)) (S.equivariant_filtration_co hγ lam (m + 1))
        (uniform_pair_iff.2 ⟨hV, hE, h_loc_4249⟩),
      (supported_box_cone_and_closed _).1.box _ (is_adic_complete_span_singleton.2.supported_on_of_depends_on (double_variable_polynomial.mono h_loc_20136)) _ (block_matrix_complexity_bound.2.supported_on_of_depends_on (deriv_adjoint_exponential.mono h_loc_15906))⟩
  obtain ⟨-, -, -, the_104⟩ := polar_cone_membership_pair (B := FilteredNilpotentGenerators.extract_weighted_indices (I₀ ∪ I₁)) ⟨hxc.1, evaluation_iff_supported_on_variables.2 hxc.2⟩
      (evaluation_iff_supported_on_variables.2 hx)
    (by rw [top_eq_projection_matrix]; exact top)
  rw [rescale_invariant_form, exponent_inclusion, exi_145, ← extracted_element_eq_coordinate]
  have h_loc_7955 := (cone_of_inseparable_residue_comparison S hγ h_loc_9511).2
  refine the_104 _ (evaluation_iff_supported_on_variables.2 (h_loc_7955.supported_on_of_depends_on fun ω ω' h => ?_)) ?_
  · rw [split, split, double_variable_polynomial fun n hn => h n (h_loc_20136 hn), deriv_adjoint_exponential fun n hn => h n (h_loc_15906 hn)]
  have mass : MetricCone.matrix_family_bilinear_form (S.G (recursive_weight_bound U) (o + 1) (o + 1) h_loc_13334) (witt_lift_matrix_condition W (fin_110 (I₀ ∪ I₁))) =
      ((o + 1 : ℕ) : ℝ) * prime_profile_value p (recursive_weight_bound U) := by
    have polynomial_eval_at_point : witt_lift_matrix_condition W V = witt_lift_matrix_condition W (fin_110 I₀) := prime_power_projection_condition 0
    have odd_box_size_mul_square : witt_lift_matrix_condition W E = witt_lift_matrix_condition W (fin_110 I₁) := prime_power_projection_condition 1
    have e : witt_lift_matrix_condition W (fin_110 (I₀ ∪ I₁)) = witt_lift_matrix_condition W (exi_114 h_loc_13334 E) := by
      rw [valuation_projection_union hd, ← polynomial_eval_at_point, ← odd_box_size_mul_square, ← (independent_sum_and_orthogonality h_loc_4249).1]
      refine valuation_matrix_eq_of_same_fibers (fun ω ω' e => ?_) (fun ω ω' e => ?_)
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        refine Prod.ext ?_ e₂
        have h₁ := split ω
        have h₂ := split ω'
        rw [show h_loc_13334 ω = h_loc_13334 ω' from e₁, show E ω = E ω' from e₂] at h₁
        exact add_right_cancel (h₁.symm.trans h₂)
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        refine Prod.ext ?_ e₂
        show h_loc_13334 ω = h_loc_13334 ω'
        rw [split, split, show V ω = V ω' from e₁, show E ω = E ω' from e₂]
    rw [e, (bilinear_pair_of_indep h_loc_7472 h_loc_7955).1, matrix_family_pairing_comm, S.pairing_eq_index_mul hγ le_rfl h_loc_9511]
  rw [top_eq_projection_matrix, mass, h_loc_616, finite_polynomial_system_estimate _ hγ, filtration_estimate_of_indep, finite_polynomial_system_estimate _ hγ']
  have pos : ∀ u, admissible_parameter u → 0 ≤ MetricCone.matrix_family_bilinear_form (S.G (recursive_weight_bound U) (m + 1) (o + 1) Y) u := fun u hu =>
    bilinear_form_nonneg_of_equivariant (S.equivariant_filtration_of_le hγ hj) (S.g_mono_of_inseparable_residue_comparison hγ hγ le_rfl le_rfl hj) hY hu
  have n₁ := pos _ ⟨I₁, pow_mul_pow_mem.2.mono (trace_bound_observable_of_projection deriv_adjoint_exponential)⟩
  have n₂ := pos _ ⟨I₁, h_loc_5063.2.mono (trace_bound_observable_of_projection deriv_adjoint_exponential)⟩
  have n₃ := pos _ ⟨I₀ ∪ I₁, (box_cone_and_is_closed_of_bounded_parameters _).1.box _ (h_loc_23216.2.mono (trace_bound_observable_of_projection (double_variable_polynomial.mono h_loc_20136))) _
    (coordinate_matrix_linear_map_2.2.mono (trace_bound_observable_of_projection (deriv_adjoint_exponential.mono h_loc_15906)))⟩
  have b₁ := pairing_box_add_of_opposite (S.G (recursive_weight_bound U) (m + 1) (o + 1) Y) (S.G (recursive_weight_bound U) (m + 1) (o + 1) Y)
    (S.G (recursive_weight_bound U) (m + 1) (m + 1) E)
  have b₂ := pairing_box_add_of_opposite (S.G (recursive_weight_bound U) (m + 1) (o + 1) Y)
    (S.G (lam • nonnegative_profile p - recursive_weight_bound U) (m + 1) (o + 1) Y ⊞₂ S.G (lam • nonnegative_profile p - recursive_weight_bound U) (m + 1) (m + 1) E)
    (lam • com_108 Dg (o + 1) V ⊞₂ lam • com_108 Dg (m + 1) E)
  have b₃ := pairing_box_add_of_opposite (S.G (recursive_weight_bound U) (m + 1) (o + 1) Y) (S.G (lam • nonnegative_profile p - recursive_weight_bound U) (m + 1) (o + 1) Y)
    (S.G (lam • nonnegative_profile p - recursive_weight_bound U) (m + 1) (m + 1) E)
  have g₁ := S.gram (recursive_weight_bound U) (recursive_weight_bound U) (m + 1) (o + 1) (o + 1) Y hγ hγ hj hj hY
  have g₂ := S.gram (recursive_weight_bound U) (lam • nonnegative_profile p - recursive_weight_bound U) (m + 1) (o + 1) (o + 1) Y hγ hγ' hj hj hY
  rw [min_self] at g₁ g₂
  have key : (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * prime_profile_value p (recursive_weight_bound U)) =
      ((o + 1 : ℕ) : ℝ) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) + ((o + 1 : ℕ) : ℝ) * pri_101 p (recursive_weight_bound U)
          (lam • nonnegative_profile p - recursive_weight_bound U) := by
    rw [← mul_add, profile_pairing_smul_sub_1 hγ ok.le]
    ring
  change (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * prime_profile_value p (recursive_weight_bound U)) ≤ _
  linarith

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace has_residue_weight
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem smul_glued_coordinate (ok : AffineRelationSystem p (recursive_weight_bound U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (g : PrimeLocalAnalysis.residue_coordinate_space) {a : weighted_polynomial_submodule_of_lattice_pairs p m}
    (ha : matrix_absolute_value_condition_1 a) {i : ℕ} (hi : i ≤ m + 1) :
    g • S.blo_106 (recursive_weight_bound U) lam ι (homogeneous_gluing_base_change a i) = S.G (recursive_weight_bound U) (m + 1) i (PrimeLocalAnalysis.prime_power_lift_condition_reindex g (exists_valuation_comparison_family ι a)) := by
  rw [S.submodule_constructions_eq_of_fg (homogeneous_base_change_fg a i), S.gluing_component_eq_comparison ok.pf ha hi, (S.equivariant_filtration_of_le ok.pf hi).eqv g _ (uniformization_of_residue_condition ha)]

theorem open_affine_chart_condition (hU : IsOpen U) (hI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) {o : ℕ} (ι : ℕ ↪ ℕ)
    {a : weighted_polynomial_submodule_of_lattice_pairs p o}
    (ha : a 0 = 1) (N' : Sig_100 W.M) (hu : N'.up = S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)))
    (hd : N'.exi_145 = S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p o) 0)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, N'.local_approximation_bound p D c (S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le a)) := by
  obtain ⟨Ω, X, φ, hφ, e⟩ := S.indexed_lift_measure_bound hU hI ok o ι
  have hN : N' = (X.padic_value_prime_zpow 0).map hφ := Sig_100.ext
    (by rw [hu, ← e _ (.inl (Submodule.fg_span_singleton _)), ← X.padic_value_prime_zpow_up]; rfl)
    (by rw [hd, ← e _ (.inr (hyp_satisfies_condition _ _)), ← X.prime_power_component_eq_zeta]; rfl)
  obtain ⟨c, hc⟩ := X.single_support_of_eval_eq_one ha
  refine ⟨c, hc.mono fun D hD => ?_⟩
  rw [hN, ← e _ (.inl (Submodule.fg_span_singleton _))]
  exact (Sig_100.local_approximation_bound.local_approximation_map_iff hφ).2 (hD ())

end has_residue_weight

open has_residue_weight in
theorem eventually_local_approximation_of_witt_lift : has_residue_weight := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c coordinate_coefficient_family N' _ h_loc_10644 _ h_le_3876 h_arg_7687
  have hle : o + 1 ≤ m + 1 := ho
  set I := ({signed_matrix_term p o ι 1, signed_matrix_term p m ι 1} : Finset _)
  have h_loc_19242 : PrimeLocalAnalysis.siegel_uniformization_1 fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) ω) := by
    have := (lie_equations_uniformization (ι := ι) (l := 1) (m := m)).comp
      (PrimeLocalAnalysis.prime_condition_of_surjective (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (o + 1)))).toAddMonoidHom
        (ZMod.castHom_surjective (pow_dvd_pow p hle)))
    simp only [PrimeLocalAnalysis.prime_power_reduction_eq_cast_hom hle]
    exact this
  obtain ⟨g, hg, h_loc_6259⟩ := PrimeLocalAnalysis.conj (Z := exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o))
    (Z' := fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) ω)) (I := I)
    (depends_on_of_index_mem (by simp [I]))
    (fun _ _ h => congrArg (PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1)) (depends_on_of_index_mem (by simp [I]) h))
    (PrimeLocalAnalysis.FiniteMeasureModels.uniformizations_equivalent lie_equations_uniformization h_loc_19242)
  have hd : Disjoint {signed_matrix_term p o ι 0} I := Finset.disjoint_singleton_left.2 (by
    simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => zero_ne_one (ι.injective (congrArg Prod.snd e)),
      fun e => zero_ne_one (ι.injective (congrArg Prod.snd e))⟩)
  have h_loc_24125 : PrimeLocalAnalysis.prime_power_lift_condition_reindex g (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) = exists_valuation_comparison_family ι (lie_preservation_equations 0) :=
    discriminant_error_bound.exists_fixed_index_outside_finset.reindex_eq_self_of_depends_on_1 hg hd (depends_on_of_index_mem (Finset.mem_singleton_self _))
  set a : weighted_polynomial_submodule_of_lattice_pairs p o := lie_preservation_equations 0 + (p : ZMod (p ^ (o + 1))) ^ c • lie_preservation_equations 1
  have ha : a 0 = 1 := by simp [a]
  have hy : S.G (recursive_weight_bound U) (o + 1) (o + 1) (fun ω =>
      PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (coordinate_coefficient_family ω + (p : ZMod (p ^ (m + 1))) ^ c *
      exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) ω)) = g • S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le a) := by
    rw [show map_aeval_eq_zero_of_ker_le a = homogeneous_gluing_base_change a (o + 1) from (gluing_at_succ a).symm,
        smul_glued_coordinate S ok ι g (primitive_of_coordinate_one ha) le_rfl]
    congr 1
    funext ω
    have e0 := congrFun h_loc_24125 ω
    have e1 := congrFun h_loc_6259 ω
    have specialize_integer_variables := congrFun h_loc_10644 ω
    simp only [PrimeLocalAnalysis.prime_power_lift_condition_reindex, Function.comp_apply] at e0 e1 specialize_integer_variables ⊢
    simp only [a, exists_valuation_comparison_family, PrimeLocalAnalysis.form_add_period, PrimeLocalAnalysis.gram_form_smul] at e0 e1 ⊢
    have hp : PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) ((p : ZMod (p ^ (m + 1))) ^ c) =
        (p : ZMod (p ^ (o + 1))) ^ c := by
      rw [PrimeLocalAnalysis.prime_power_reduction_eq_cast_hom hle, map_pow, map_natCast]
    rw [PrimeLocalAnalysis.residue_reduction_add hle, PrimeLocalAnalysis.reduce_prime_pow_mul hle, specialize_integer_variables, e0, e1, hp]
  have up := (discriminant_error_bound.weighted_chart_criterion p W Dg S U lam o hU hI ok ι 0 (o + 1) le_rfl).2 g I hg hd
  have exi_145 := (prime_congruence p W Dg S U lam o ι 0 hU hI ok).2 g I hg hd
  have hfix : N'.map (W.ratio_multiplier_eq g) = N' := Sig_100.ext (by show g • N'.up = N'.up; rw [h_le_3876]; exact up)
    (by show g • N'.exi_145 = N'.exi_145; rw [h_arg_7687]; exact exi_145)
  obtain ⟨c', hc'⟩ := open_affine_chart_condition S hU hI ok ι ha N' h_le_3876 h_arg_7687
  refine ⟨c', hc'.mono fun D hD => ?_⟩
  have key := (Sig_100.local_approximation_bound.local_approximation_map_iff (W.ratio_multiplier_eq g)).2 hD
  rw [hfix] at key
  rw [hy]
  exact key

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace residue_matrix_of_last_coordinate_identity
variable {p : ℕ} [Fact p.Prime]

theorem lifted_field_basis_of_witt [NeZero p] (y : witt_vector_ring p) : IntegralDifferentialBasis (residue_basis_matrix y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [residue_basis_matrix] at this

end residue_matrix_of_last_coordinate_identity

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end
