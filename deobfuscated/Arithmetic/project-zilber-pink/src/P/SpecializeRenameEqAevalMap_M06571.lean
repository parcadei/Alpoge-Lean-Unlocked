import P.LocalBoundMatrixImage_M96196
import P.PrimeDegreeBoundsMapCastIntMatrix_M49167

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.U
open Matrix finite_scale_index.L
open W (bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation rational_matrix_bound_2 WronskianValuationBounds ThetaLevelHypotheses SubspaceDivisorData GermExpressionBound valuative_differential_condition)
open N.A (ApproximateQuadraticForm LocalProjectiveCoordinates BoundedLieFiltration Dual OrbitChartFamily PolynomialExpressionBound transfer_invariant_valuation_predicate mem_orbit_chart_family_iff orbit_chart_family_le orbit_chart_family_antitone mem_orbit_chart_family_self approximate_quadratic_form_smul_diag)
open N.monodromy_comparison_condition (valuation_specialization_of_integral_generator coordinate_field_condition_matrix summand_witt_lift matrix_family_regular_at quotient_mk_eq_of_eventually_eq exists_image_pair_of_cartier)
open scoped N.monodromy_comparison_condition
open N.A (indexed_subspace intertwiner_subalgebra ev mem_matrix_space_eval uniformized_torsion_subgroup IndicatorDecomposition matrix_transform_compatible GradedDomain)
open Module (finrank)
variable {n : ℕ} {D : IsHypersurfacePresentation} {x u E w h : complex_coordinate_condition D.n ℝ} {P : matrix_transformation_group D.n} {T : ℝ} {S : Submodule ℝ (complex_coordinate_condition D.n ℝ)}

theorem transfer_lie_bounds {f : Module.End ℝ (complex_coordinate_condition D.n ℝ)} (k : ∀ v ∈ to_laurent_series D.n, f v ∈ to_laurent_series D.n) : ∃ m : ℤ, LinearMap.trace ℝ _ f = m := by
  choose m hm using fun i => exists_integral_basis_coordinate (P := 1) (k _ (coordinate_mem_field_1 (P := 1) i)) i
  exact ⟨∑ i, m i, by simp only [LinearMap.trace_eq_matrix_trace ℝ (exists_common_pullback_ring 1), trace, diag, LinearMap.toMatrix_apply, hm, Int.cast_sum]⟩

theorem proj_comp_smul_add (r : GradedDomain (N.monodromy_comparison_condition.lie_representation_of_adjoint_generation D) S) : ∃ π : Module.End ℝ (complex_coordinate_condition D.n ℝ), (∀ v ∈ to_laurent_series D.n, π v ∈ to_laurent_series D.n) ∧
    ∀ v, π v ∈ S ∧ (v ∈ S → π v = v) := by
  obtain ⟨S', c⟩ := S.exists_isCompl
  obtain ⟨q, hq⟩ : ∃ q : complex_coordinate_condition D.n ℤ →ₗ[ℤ] complex_coordinate_condition D.n ℝ, ∀ a, q a = 0 ↔ projective_line_zero_count a ∈ S :=
    ⟨((LinearMap.ofIsCompl c 0 S'.subtype).toAddMonoidHom.comp (int_coordinate_cast _)).toIntLinearMap, fun a => by
      obtain ⟨s, p, t, p', e⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := projective_line_zero_count a)))
      show LinearMap.ofIsCompl c 0 S'.subtype (projective_line_zero_count a) = 0 ↔ _
      rw [← e, map_add, LinearMap.ofIsCompl_apply_left c ⟨s, p⟩, LinearMap.ofIsCompl_apply_right c ⟨t, p'⟩, add_mem_cancel_left p,
        LinearMap.zero_apply, zero_add]
      exact ⟨fun z => (show t = 0 from z) ▸ zero_mem _, fun z => Submodule.disjoint_def.1 c.1 t z p'⟩⟩
  obtain ⟨g, hg⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  obtain ⟨A, e⟩ : ∃ A : transform_compatible D.n ℤ, ∀ a, A *ᵥ a = a - g (q.rangeRestrict a) :=
    ⟨LinearMap.toMatrix' (LinearMap.id - g ∘ₗ q.rangeRestrict), fun a => by rw [← toLin'_apply, toLin'_toMatrix']; rfl⟩
  refine ⟨(A.map (Int.cast : ℤ → ℝ)).mulVecLin, fun _ => integer_matrix_preserves_laurent_space A, fun v => ⟨?_, fun m =>
    (mul_vec_mem_of_generators (W := LinearMap.eqLocus _ LinearMap.id)).2 (fun b p => ?_) ((N.monodromy_comparison_condition.residue_set_subst_hom r).ge m)⟩⟩
  · rw [← (exists_common_pullback_ring 1).sum_repr v, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul, pullback_eq_cast_transpose_row, mulVecLin_apply, ← cast_mul_vec, e]
    exact Submodule.smul_mem _ _ ((hq _).1 ((map_sub _ _ _).trans (sub_eq_zero.2
      (congrArg Subtype.val (LinearMap.congr_fun hg (q.rangeRestrict _))).symm)))
  · obtain ⟨B, k⟩ := exists_integral_matrix_scaling (t := of fun i _ => b i) (q := ∏ i, (b i).den) fun i _ =>
      Finset.dvd_prod_of_mem (fun i => (b i).den) (Finset.mem_univ i)
    have shifted_commutator_sandwich_eq_zero : projective_line_zero_count B.diag = ((∏ i, (b i).den : ℕ) : ℝ) • cartier_operator_of_perfect_field b := funext fun i => (cast_vector_apply _ i).trans (congrFun₂ k i i)
    have mul_106 := cast_mul_vec A B.diag
    rw [e, show q.rangeRestrict B.diag = 0 from Subtype.ext ((hq _).2 (shifted_commutator_sandwich_eq_zero ▸ S.smul_mem _ p)), map_zero, sub_zero, shifted_commutator_sandwich_eq_zero,
      mulVec_smul] at mul_106
    exact (smul_right_injective _ (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (b i).den_ne_zero)) mul_106).symm

variable (D) in
def IndependentResidueFamily (x : complex_coordinate_condition D.n ℝ) (A : ℝ) (S : Submodule ℝ (complex_coordinate_condition D.n ℝ)) : Prop :=
  ∃ s : Set (complex_coordinate_condition D.n ℝ), (∀ v ∈ s, v ∈ to_laurent_series D.n ∧ 𝐐[D, x] v v ≤ A) ∧ S = Submodule.span ℝ s
theorem IndependentResidueFamily.mono {A B : ℝ} (g : IndependentResidueFamily D x A S) (l : A ≤ B) : IndependentResidueFamily D x B S :=
  g.imp fun _ a => ⟨fun v m => (a.1 v m).imp_right l.trans', a.2⟩
theorem IndependentResidueFamily.map (t : 2 ≤ T) {f : Module.End ℝ (complex_coordinate_condition D.n ℝ)} {i j : ℕ} (g : IndependentResidueFamily D x (T ^ i) S)
    (k : ∀ v ∈ to_laurent_series D.n, f v ∈ to_laurent_series D.n ∧ 𝐐[D, x] (f v) (f v) ≤ T ^ j * 𝐐[D, x] v v) (N : ℕ) :
    IndependentResidueFamily D x (T ^ (i + j * N)) (S.map (f ^ N)) := by
  obtain ⟨s, a, rfl⟩ := g
  refine ⟨_, Set.forall_mem_image.2 fun v m => ?_, Submodule.map_span _ _⟩
  induction N with
  | zero => exact a v m
  | succ N ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact ⟨(k _ ih.1).1, (k _ ih.1).2.trans ((mul_le_mul_of_nonneg_left ih.2 (by positivity)).trans_eq (by ring))⟩

def spe_100 (n : ℕ) : ℕ := 1 + (4 * n + 5 + eval_product_coeff_relation n + 1 + 1) * n * 4
theorem gen {a : Option (Fin D.n) → ℤ} {ψ : ℤ → ℝ} {γ : ℝ} (Z : PolynomialExpressionBound (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D x) (exists_common_pullback_ring P) a ψ h γ) (B : matrix_action_bound D x P T) (l : D.n ≤ n)
    (R : IndicatorDecomposition (coordinate_field_condition_matrix D x) x E w) (i : intertwiner_subalgebra w) (st : ∀ z ∈ OrbitChartFamily (exists_common_pullback_ring P) a 0, matrix_transform_compatible z (ev w 2)) (weighted_product_pos_and_bound : GradedDomain (N.monodromy_comparison_condition.lie_representation_of_adjoint_generation D) (ev w 2)) (m : ℤ) :
    IndependentResidueFamily D x (T ^ spe_100 n) (indexed_subspace w m) := by
  have M := (auxiliary_minor_bound D).minimal_prime_eq_ker_aeval x B.1
  have C := Z.C
  have t := B.2.1
  obtain ⟨φ, r⟩ := N.monodromy_comparison_condition.definable_coordinate_bounds (D := D)
  choose π p1 p2 using fun m => proj_comp_smul_add (N.A.graded_domain_indexed_subspace M R i r (fun φ ψ u x z => (local_approximation_bound.real_cast_bilinear_form _ _).trans (by
    rw [scaled_pairing_comm, specialization_mul_vec_eq, show valuation_specialization_of_integral_generator D (cartier_operator_of_perfect_field (ψ ∘ u)) x = 0 from z, map_zero, Rat.cast_zero])) weighted_product_pos_and_bound m)
  have wei_121 : OrbitChartFamily (exists_common_pullback_ring P) a 0 ≤ indexed_subspace w 0 := fun z k => (N.A.mem_zero_iff_transform M R i).2 (st z k)
  obtain ⟨s, hs⟩ : ∃ s : Finset (Fin D.n), ∀ j, j ∈ s ↔ 0 ≤ a (some j) := ⟨Finset.univ.filter fun j => 0 ≤ a (some j), by simp⟩
  obtain ⟨u, hu⟩ : ∃ u, u = ∑ j ∈ s, valuation_specialization_of_integral_generator D (exists_common_pullback_ring P j) w • derivation_eq_on_transcendence_basis P j := ⟨_, rfl⟩
  have u1 : u ∈ to_laurent_series D.n := hu ▸ sum_mem fun j k => smul_mem_laurent_space (by
    rw [N.A.kappa_eq_trace M R i p2 (wei_121 (orbit_chart_family_antitone ((hs j).1 k) (mem_orbit_chart_family_self j)))]
    exact transfer_lie_bounds fun v q => laurent_bracket_mem (coordinate_mem_field_1 j) (sub_mem (sub_mem (add_mem (add_mem (add_mem (p1 2 v q) (p1 1 v q)) (p1 0 v q))
      (p1 (-1) v q)) q) q)) (integer_point_mem_laurent_series _)
  have mem_subfield_of_algebraic_sequence : u - det_linear_evaluations_eq_det_mul_det D • w ∈ OrbitChartFamily (exists_common_pullback_ring P) a 1 := by
    rw [N.A.scaled_dual_basis_expansion C (scaled_basis_repr_formula (P := P)), ← Finset.sum_add_sum_compl s, hu, sub_add_cancel_left, neg_mem_iff]
    exact sum_mem fun j k => Submodule.smul_mem _ _ (orbit_chart_family_antitone (by have := mt (hs j).2 (Finset.mem_compl.1 k); omega) (derivation_mem_orbit_chart_family Z j))
  have matrix_intertwines_complexification := (R.matrix_intertwines_complexification M).trans ((quadratic_value_le_dimension (mem_homogeneous_system_1 B.1)).trans (nat_cast_le_pow_of_le l t))
  have integral_base_of_positive_level : (-4) ^ 2 ≤ T ^ 4 := by linarith [pow_le_pow_left₀ zero_le_two t 4]
  have h_le_4971 : 𝐐[D, x] w w ≤ T ^ (4 + (n + n)) := by
    rw [R.eq, approximate_quadratic_form_smul_diag]
    exact zero_free_polydisc_mul t integral_base_of_positive_level ((C.power_series_lift_of_generators _ _).trans (zero_free_polydisc_mul t matrix_intertwines_complexification ((C.approximate_quadratic_form_invariant _ _).trans_le matrix_intertwines_complexification) (C.dot_mul_vec_nonneg_of_mem _))) (C.dot_mul_vec_nonneg_of_mem _)
  have triple_sub_one_mul_eq_zero : 𝐐[D, x] u u ≤ T ^ (4 * n + 5 + eval_product_coeff_relation n) := hu ▸ (C.quadratic_form_sum_le fun j _ => (approximate_quadratic_form_smul_diag _ _).trans_le (zero_free_polydisc_mul t ((C.triple_iterate_le_of_ack_bound _ _).trans
    (zero_free_polydisc_mul t (B.tendsto_of_flat_valuation_transfer j) h_le_4971 (C.dot_mul_vec_nonneg_of_mem _))) ((B.exists_dual_coordinate_expansion l).2 j) (C.dot_mul_vec_nonneg_of_mem _))).trans ((zero_free_polydisc_mul t (sq_le_pow_add_of_le_pow t (Nat.cast_nonneg _)
      (nat_cast_le_pow_of_le ((Finset.card_le_univ s).trans ((Fintype.card_fin _).trans_le l)) t)) le_rfl (by positivity)).trans (pow_le_restrict_scalars t (by omega)))
  obtain ⟨v1, v2, -⟩ := N.A.indexed_subspace_extremes M R i
  have top : IndependentResidueFamily D x (T ^ 1) ⊤ := ⟨_, Set.forall_mem_range.2 fun j => ⟨coordinate_mem_field_1 j, B.tendsto_of_flat_valuation_transfer j⟩, (exists_common_pullback_ring P).span_eq.symm⟩
  have step : ∀ k : ℕ, k ≤ 4 → IndependentResidueFamily D x (T ^ (1 + (4 * n + 5 + eval_product_coeff_relation n + 1 + 1) * n * k)) (indexed_subspace w (k - 2)) := fun k q => by
    induction k with
    | zero => exact (v2 ((0 : ℕ) - 2) (by norm_num)).symm ▸ top
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℤ) - 2 = k - 2 + 1 by omega, (N.A.indexed_subspace_bounded_and_dual M R i).1.prime_degree_bounds_map_cast_int_matrix (N.A.weight_filtration_splitting_of_intertwiner i) coordinate_factor_ne_zero_1 (wei_121 (orbit_chart_family_antitone zero_le_one mem_subfield_of_algebraic_sequence))
        (Z.F.aeval_zero_of_universal_vanishing fun b v m => orbit_chart_family_antitone (add_comm b 1).le (Z.F.exists_integral_commutator_expansion _ _ _ mem_subfield_of_algebraic_sequence _ m)), add_sub_cancel]
      refine ((ih (by omega)).map t (j := 4 * n + 5 + eval_product_coeff_relation n + 1 + 1) (fun v m => ?_) _).mono (pow_le_restrict_scalars t ?_)
      · rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LieAlgebra.ad_apply]
        refine ⟨sub_mem (laurent_bracket_mem u1 m) (smul_mem_laurent_space ⟨(k - 2) * (scaled_mul_mem_filtration D.L ℤ).det, by rw [Int.cast_mul, det_linear_evaluations_eq_det_mul_det]⟩ m), (C.quadratic_sub_le _ _).trans ?_⟩
        have scaled_product_le_scaled_sq : (k : ℝ) ≤ 4 := by exact_mod_cast k.le_succ.trans q
        have d := zero_free_polydisc_add t triple_sub_one_mul_eq_zero (((mul_pow ((k - 2 : ℤ) : ℝ) _ 2).trans_le (zero_free_polydisc_mul t (le_trans (by
          push_cast; nlinarith [k.cast_nonneg (α := ℝ)]) integral_base_of_positive_level) (B.exists_dual_coordinate_expansion l).1 (sq_nonneg _))).trans (pow_le_restrict_scalars t (by omega)))
        rw [approximate_quadratic_form_smul_diag]
        linarith [mul_le_mul_of_nonneg_right (zero_free_polydisc_add t d d) (C.dot_mul_vec_nonneg_of_mem v), C.power_series_lift_of_generators u v]
      · rw [Module.finrank_fin_fun, mul_add_one, add_assoc 1]
        gcongr
  rcases (by omega : 3 ≤ m ∨ m ≤ -2 ∨ (m + 2).toNat ≤ 4 ∧ m = (m + 2).toNat - 2) with q | q | ⟨q, e⟩
  · exact ⟨∅, by simp, (v1 m q).trans Submodule.span_empty.symm⟩
  · exact v2 m q ▸ top.mono (pow_le_restrict_scalars t (Nat.le_add_right _ _))
  · rw [e]
    exact (step _ q).mono (pow_le_restrict_scalars t (by rw [spe_100]; gcongr))

theorem exists_independent_spanning_family_1 (m : x ∈ D.X) (l : D.n ≤ n) (t : 2 ≤ T) {e : ℕ} (g : IndependentResidueFamily D x (T ^ e) S) (k : u ∈ S) : ∃ (m : ℕ) (N : Fin m → complex_coordinate_condition D.n ℤ),
    LinearIndependent ℤ N ∧ S = Submodule.span ℝ (Set.range fun j => projective_line_zero_count (N j)) ∧
      ∀ j, 𝐐[D, x] (projective_line_zero_count (N j) - u) (projective_line_zero_count (N j) - u) ≤ T ^ (2 + (n + n + e) + 1 + 1) := by
  obtain ⟨s, a, rfl⟩ := g
  obtain ⟨f, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ s
  obtain ⟨μ, b⟩ := matrix_bound_of_compatible_representation m (fun j => (a _ (f1 j)).2) (Submodule.smul_mem _ (2 : ℝ)⁻¹ (f2.ge k))
  choose N hN using fun j => add_mem (smul_mem_laurent_space (c := 2) ⟨2, by norm_num⟩ (sum_mem (t := Finset.univ) fun i _ =>
    smul_mem_laurent_space ⟨μ i, rfl⟩ (a _ (f1 i)).1)) (a _ (f1 j)).1
  replace hN : ∀ j, projective_line_zero_count (N j) = _ := hN
  have li : LinearIndependent ℝ fun j => projective_line_zero_count (N j) := Fintype.linearIndependent_iff.2 fun g z => by
    have shifted_commutator_sandwich_eq_zero := Fintype.linearIndependent_iff.1 map_ring_bifiltration_exp_mul_exp (fun i => (∑ j, g j) * (2 * μ i) + g i) (by
      simpa only [hN, smul_add, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, ← Finset.sum_smul] using z)
    have mul_106 : (∑ j, g j) * ((2 * ∑ i, μ i + 1 : ℤ) : ℝ) = 0 := by
      have := Finset.sum_eq_zero (s := Finset.univ) fun i _ => shifted_commutator_sandwich_eq_zero i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
      push_cast
      linarith
    simpa only [(mul_eq_zero.1 mul_106).resolve_right (Int.cast_ne_zero.2 (by omega)), zero_mul, zero_add] using shifted_commutator_sandwich_eq_zero
  have C := matrix_reduction_of_auxiliary_bounds m
  refine ⟨_, N, .of_comp (int_coordinate_cast _).toIntLinearMap (li.restrict_scalars' ℤ), (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ?_)) ((finrank_span_eq_card li).trans (Fintype.card_fin _))).symm, fun j => ?_⟩
  · rw [hN]
    exact add_mem (Submodule.smul_mem _ _ (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (f1 i))))
      (Submodule.subset_span (f1 j))
  · have d := zero_free_polydisc_add t (zero_free_polydisc_mul t (pow_le_pow_left₀ zero_le_two t 2) (b.trans (zero_free_polydisc_mul t (sq_le_pow_add_of_le_pow t (Nat.cast_nonneg _) (nat_cast_le_pow_of_le ((Fintype.card_fin _).trans_le
      ((Submodule.finrank_le _).trans ((Module.finrank_fin_fun ℝ).trans_le l))) t)) le_rfl (by positivity))) (C.dot_mul_vec_nonneg_of_mem _))
      ((a _ (f1 j)).2.trans (pow_le_restrict_scalars t (by omega)))
    rw [hN, show (2 : ℝ) • ∑ i, (μ i : ℝ) • f i + f j - u = (2 : ℝ) • (∑ i, (μ i : ℝ) • f i - (2 : ℝ)⁻¹ • u) + f j by module]
    refine (C.quadratic_add_rat_smul _ _).trans ?_
    rw [approximate_quadratic_form_smul_diag]
    linarith [zero_free_polydisc_add t d d]

def filtered_independent_frame {W : ℤ → Submodule ℝ (complex_coordinate_condition D.n ℝ)} (m0 : x ∈ D.X) (R : IndicatorDecomposition (coordinate_field_condition_matrix D x) x E w) (F : BoundedLieFiltration W) (F' : Dual (valuation_specialization_of_integral_generator D) W)
    (st : ∀ z ∈ W 0, matrix_transform_compatible z (ev w 2)) {m : ℕ} {ν : Fin m → complex_coordinate_condition D.n ℤ} (li : LinearIndependent ℤ ν)
    (hN : ∀ j, projective_line_zero_count (ν j) ∈ uniformized_torsion_subgroup (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D x) x w 0) : D.CompactDomainData :=
  ⟨m, ν, ∅, ⟨isCompact_empty, Set.empty_subset _⟩, li, N.monodromy_comparison_condition.adjoint_commutator_estimate (auxiliary_minor_bound D) m0 R hN,
    ((auxiliary_minor_bound D).lie_word_functional_of_index_bounds m0 R F F' st).elim fun _ g_of_lefschetz_and_symmetric_operators => N.monodromy_comparison_condition.localized_indicator_weight_sub_eq (auxiliary_minor_bound D) m0 R hN g_of_lefschetz_and_symmetric_operators N.ContinuousMatrix.exp_ad_mul_vec, 0, fun _ _ _ h => h.elim⟩

theorem submodule_log_bound_1 : analytic_differential_hypothesis_5 := fun n => by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 + (n + n + spe_100 n) + 1 + 1 := ⟨_, rfl⟩
  refine ⟨2 * δ + 3 * n + 14, by omega, fun D l T C y x h s τ κ C0 g exists_valuation_comparison_family => ?_⟩
  obtain ⟨P, a, ψ, Z, B, rfl⟩ := exists_bounded_witt_lift g
  have M := (auxiliary_minor_bound D).minimal_prime_eq_ker_aeval x B.1
  have C := Z.C
  have t := B.2.1
  have symmetric_shear_conjugation := mul_pos (Nat.cast_pos.2 C0) (Real.log_pos (show (1 : ℝ) < T by linarith))
  obtain ⟨φ, r⟩ := N.monodromy_comparison_condition.definable_coordinate_bounds (D := D)
  obtain ⟨_, e, b, -, O, F, -, evr_100, blm_100, def_100⟩ := (auxiliary_minor_bound D).valuation_comparison_of_linear_forms r Z.F Z.D
    (fun b => orbit_chart_restriction (P := P) a b ▸ fun φ _ m => rational_cast_mem_real_span (mem_real_span_of_rational_duals.1 m φ)) B.1
  obtain ⟨st, weighted_product_pos_and_bound⟩ := def_100 Finset.univ (by simp)
  have R := O.exi_200 M F Finset.univ
  have differential_subsystem_condition := F.differential_subsystem_condition Finset.univ
  have e1 : ∑ i, e i ∈ OrbitChartFamily (exists_common_pullback_ring P) a 1 := sum_mem fun i _ => orbit_chart_family_antitone (evr_100 i).1 (evr_100 i).2.2.1
  replace blm_100 := blm_100.1
  rw [Finset.sum_add_distrib, ← map_sum] at blm_100
  generalize ∑ i, e i = E, N.A.DifferentialGeneratingSystem.analytic_sequence_of_auxiliary_hypotheses e (coordinate_field_condition_matrix D x ∘ e) Finset.univ = w at R differential_subsystem_condition st weighted_product_pos_and_bound e1 blm_100
  have com_109 : ∀ j, coordinate_field_condition_matrix D x (κ j) = -κ j := fun j => mem_positive_part_iff.1 (exists_valuation_comparison_family.pos j).2.2.1
  obtain ⟨ε, f1, f2⟩ := N.A.exists_homogeneous_of_bounded_polynomial M (τ := τ) com_109 (fun j => by
    have := (exists_valuation_comparison_family.pos j).2.2.2
    rwa [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at this) exists_valuation_comparison_family.mul_vec_eq_zero_iff_of_intertwining
  rw [← exists_valuation_comparison_family.sum] at f1 f2
  have key : ∀ g, N.ProductFieldAutomorphism D g → g *ᵥ x = x → g *ᵥ h = h → g *ᵥ ∑ j, ε j = E := fun g u p q => by
    refine N.A.lift_unique_of_jacobian C Z.F Z.D ?_ e1 (Z.homogeneous_pullback_vanishing symmetric_shear_conjugation ?_) blm_100
    · rw [mulVec_sum]
      exact sum_mem fun j _ => (Z.localized_indicator_weight_sub_eq (by rw [← mulVec_smul, ← (f1 j).1, map_commutator_expansion_1 u, q]) (exists_valuation_comparison_family.pos j).1).1
    · have := congrArg (g *ᵥ ·) f2
      simpa only [map_commutator_expansion_1 u, q, mulVec_zero, mulVec_sub, mulVec_add, ← coordinate_matrix_equivariant u, p] using this
  have e0 := key 1 ⟨by simp, fun _ => by simp⟩ (one_mulVec _) (one_mulVec _)
  rw [one_mulVec] at e0
  rw [e0] at key
  have sq : ∀ v, coordinate_field_condition_matrix D x v = -v → ⁅⁅v, x⁆, x⁆ = -v := fun v p => by
    rw [← lie_skew, ← lie_skew v, lie_neg, neg_neg]
    exact adjoint_condition_iff.1 p
  have valuation_specialization_of_integral_generator : coordinate_field_condition_matrix D x (∑ j, κ j) = -∑ j, κ j := by simp only [map_sum, com_109, Finset.sum_neg_distrib]
  have e2 : E - coordinate_field_condition_matrix D x E = ⁅∑ j, κ j, x⁆ := by
    rw [← e0, map_sum, ← Finset.sum_sub_distrib, sum_lie]
    exact Finset.sum_congr rfl fun j _ => (f1 j).2
  obtain rfl : w = (2 : ℝ) • ∑ j, κ j := by
    have analytic_at_of_local_condition := (R.analytic_at_of_local_condition M (mem_matrix_space_eval.2 R.top)).2
    have l1 := congrArg (coordinate_field_condition_matrix D x) analytic_at_of_local_condition
    have exists_square_decomposition_of_quartic := sq _ valuation_specialization_of_integral_generator
    rw [C.lie, C.lie, M.fix, C.sq, ← lie_skew _ E] at l1
    rw [← e2, sub_lie, analytic_at_of_local_condition, l1] at exists_square_decomposition_of_quartic
    rw [R.eq]
    linear_combination (norm := module) (-2 : ℝ) • exists_square_decomposition_of_quartic
  have G := gen Z B l R differential_subsystem_condition st weighted_product_pos_and_bound
  have sum_vanishes_iff_on_uniqueness_sets : ∀ v, v ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 ↔ ⁅∑ j, κ j, v⁆ = v := fun v => by
    rw [mem_matrix_space_eval, smul_lie, smul_right_inj (two_ne_zero' ℝ)]
  have p : (0 : ℝ) < T ^ (2 + (δ + n) + 1) := by positivity
  obtain ⟨m, ν, li, sp, galois_valuation_estimate⟩ := exists_independent_spanning_family_1 B.1 l t ((N.A.indexed_subspace_extremes M R differential_subsystem_condition).2.2 ▸ G 2)
    (Submodule.smul_mem _ (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) (mem_matrix_space_eval.2 R.top))
  rw [← hδ] at galois_valuation_estimate
  have indexed_univariate_polynomial := (quadratic_value_le_dimension (mem_homogeneous_system_1 B.1)).trans (nat_cast_le_pow_of_le l t)
  have t2 := pow_le_pow_left₀ zero_le_two t 2
  have nm : ∀ j, projective_line_zero_count (ν j) ∈ ev _ 2 := fun j => sp.ge (Submodule.subset_span ⟨j, rfl⟩)
  have cn := fun j => (zero_free_polydisc_mul t t2 (zero_free_polydisc_mul t (galois_valuation_estimate j) indexed_univariate_polynomial (C.dot_mul_vec_nonneg_of_mem _)) (mul_nonneg (C.dot_mul_vec_nonneg_of_mem _) (C.dot_mul_vec_nonneg_of_mem _))).trans_lt
    ((pow_lt_pow_right₀ (by linarith) (by omega)).trans_eq (pow_mul (T : ℝ) (2 + (δ + n) + 1) 2))
  have padic_valuation_scale : ∀ j, 𝐐[D, x] (projective_line_zero_count (ν j)) (projective_line_zero_count (ν j)) ≤ T ^ (2 * δ + 3 * n + 8 + 1 + 1) := fun j => by
    have d := zero_free_polydisc_add t (i := 2 * δ + 3 * n + 8) ((galois_valuation_estimate j).trans (pow_le_restrict_scalars t (by omega))) ((zero_free_polydisc_mul t (zero_free_polydisc_mul t t2 (sq_le_pow_add_of_le_pow t p.le le_rfl) (sq_nonneg _))
      ((R.matrix_intertwines_complexification M).trans indexed_univariate_polynomial) (C.dot_mul_vec_nonneg_of_mem _)).trans (pow_le_restrict_scalars t (by omega)))
    have := C.quadratic_add_rat_smul (projective_line_zero_count (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E) ((-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E)
    rw [sub_add_cancel, approximate_quadratic_form_smul_diag, mul_pow, neg_sq] at this
    linarith [zero_free_polydisc_add t d d]
  refine ⟨fun j => (Z.localized_indicator_weight_sub_eq (f1 j).1 (exists_valuation_comparison_family.pos j).1).2 fun z => (exists_valuation_comparison_family.pos j).2.1 (neg_eq_zero.1 ?_), fun μ => ?_,
    ⟨filtered_independent_frame B.1 R Z.F Z.D st li fun j => (N.A.mem_torsion_of_quadratic_bound M R p (nm j) (by linarith [cn j])).1, ⟨⟨B.1, (mem_fiber_iff (mem_homogeneous_system_1 B.1)).2 valuation_specialization_of_integral_generator⟩, ?_,
      by simpa only [Pi.one_apply, one_smul] using exists_valuation_comparison_family.differential_bound_of_chart_power 1, fun v => (sum_vanishes_iff_on_uniqueness_sets v).symm.trans (SetLike.ext_iff.1 sp v)⟩,
        fun j => (quadratic_form_eq_neg_dot_product _ _).trans_le ((padic_valuation_scale j).trans (pow_le_restrict_scalars t (by omega)))⟩, fun α s0 u mem_subfield_of_algebraic_sequence ⟨q, q0, bracket_quadratic_form_le, d⟩ triple_sub_one_mul_eq_zero u4 => ?_⟩
  · rw [← sq _ (com_109 j), ← (f1 j).2, z, map_zero, sub_zero, zero_lie]
  · obtain ⟨S, s1, s2⟩ := G ⌈2 * μ⌉
    refine ⟨projective_line_zero_count ⁻¹' S, fun v m => (quadratic_form_eq_neg_dot_product _ _).trans_le ((s1 _ m).2.trans (pow_le_restrict_scalars t (by omega))), (N.A.i_sup_eigenspaces_eq_scaled_filtration differential_subsystem_condition μ).trans ?_⟩
    rw [s2, Set.image_preimage_eq_of_subset (f := projective_line_zero_count) fun v m => (s1 v m).1]
  · have shifted_commutator_sandwich_eq_zero := (sum_vanishes_iff_on_uniqueness_sets E).1 (mem_matrix_space_eval.2 R.top)
    have mul_106 := C.bracket_involution_eigenvector valuation_specialization_of_integral_generator (shifted_commutator_sandwich_eq_zero.trans (one_smul ℝ E).symm)
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    show ⁅∑ j, κ j, ⁅∑ j, κ j, ⁅∑ j, κ j, x⁆⁆⁆ = ⁅∑ j, κ j, x⁆
    simp only [← e2, lie_sub, shifted_commutator_sandwich_eq_zero, mul_106, neg_one_smul, lie_neg, neg_neg]
  replace triple_sub_one_mul_eq_zero : bifiltration_and_deriv_compatibility_of_over α *ᵥ x = x := triple_sub_one_mul_eq_zero
  have a1 := key _ u.1 triple_sub_one_mul_eq_zero u4
  have a2 : ∀ v, 𝐐[D, x] (v + bifiltration_and_deriv_compatibility_of_over α *ᵥ v) (v + bifiltration_and_deriv_compatibility_of_over α *ᵥ v) ≤ 4 * 𝐐[D, x] v v := fun v => by
    have := quadratic_form_map_mul_vec u.1 x v v
    rw [triple_sub_one_mul_eq_zero] at this
    linarith [C.quadratic_add_rat_smul v (bifiltration_and_deriv_compatibility_of_over α *ᵥ v)]
  have a3 : bifiltration_and_deriv_compatibility_of_over α *ᵥ (2 : ℝ) • ∑ j, κ j = (2 : ℝ) • ∑ j, κ j := by rw [R.eq, mulVec_smul, map_commutator_expansion_1 u.1, ← coordinate_matrix_equivariant u.1, triple_sub_one_mul_eq_zero, a1]
  have inverse_matrix_relations : E ≠ 0 := fun z => (exists_valuation_comparison_family.pos ⟨0, s0⟩).2.1 (neg_eq_zero.1 (by
    have shifted_commutator_sandwich_eq_zero := (exists_valuation_comparison_family.pos ⟨0, s0⟩).2.2.2
    have mul_106 := congrArg (⁅κ ⟨0, s0⟩, ·⁆) e2
    simp only [z, map_zero, sub_zero, lie_zero, sum_lie, lie_sum] at mul_106
    replace mul_106 := mul_106.trans (Finset.sum_eq_single ⟨0, s0⟩ (fun j _ v => (exists_valuation_comparison_family.mul_vec_eq_zero_iff_of_intertwining ⟨0, s0⟩ j v.symm).2) (by simp))
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at shifted_commutator_sandwich_eq_zero
    rw [← sq _ (com_109 _), ← show ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, x⁆⁆⁆ = ⁅κ ⟨0, s0⟩, x⁆ from shifted_commutator_sandwich_eq_zero, ← mul_106, lie_zero, zero_lie]))
  obtain ⟨j⟩ : Nonempty (Fin m) := not_isEmpty_iff.1 fun _ => inverse_matrix_relations (by
    simpa only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] using sp.le (mem_matrix_space_eval.2 R.top))
  obtain ⟨V, hV⟩ := add_mem (smul_mem_laurent_space (c := q) ⟨q, rfl⟩ (integer_point_mem_laurent_series (ν j))) (smul_mul_vec_mem_laurent_space d (integer_point_mem_laurent_series (ν j)))
  replace hV : projective_line_zero_count V = (q : ℝ) • (projective_line_zero_count (ν j) + bifiltration_and_deriv_compatibility_of_over α *ᵥ projective_line_zero_count (ν j)) := hV.trans (smul_add _ _ _).symm
  have q' : (0 : ℝ) < q := Nat.cast_pos.2 q0
  have v1 : projective_line_zero_count V ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 := hV ▸ Submodule.smul_mem _ _ (add_mem (nm j) (mem_matrix_space_eval.2 (by
    rw [← mulVec_smul, ← mem_matrix_space_eval.1 (nm j), map_commutator_expansion_1 u.1, a3])))
  obtain ⟨v2, v3⟩ := N.A.mem_torsion_of_quadratic_bound M R (s := 2 * q * T ^ (2 + (δ + n) + 1)) (by positivity) v1 (by
    obtain ⟨z, hz⟩ : ∃ z, z = projective_line_zero_count (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E := ⟨_, rfl⟩
    have := cn j
    rw [← hz] at this
    rw [show projective_line_zero_count V - _ = (q : ℝ) • (z + bifiltration_and_deriv_compatibility_of_over α *ᵥ z) by rw [hV, hz, mulVec_sub, mulVec_smul, a1]; module, approximate_quadratic_form_smul_diag]
    nlinarith [mul_lt_mul_of_pos_left this (pow_pos q' 2),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (a2 z) (C.dot_mul_vec_nonneg_of_mem x)) (sq_nonneg (q : ℝ))])
  refine ⟨filtered_independent_frame B.1 R Z.F Z.D st (ν := fun _ : Fin 1 => V) (linearIndependent_unique_iff.2 fun z => v3 inverse_matrix_relations
    ((congrArg projective_line_zero_count z).trans (map_zero (int_coordinate_cast _)))) fun _ => v2, (0 : Fin 1), ?_, ?_⟩
  · show bifiltration_and_deriv_compatibility_of_over α *ᵥ projective_line_zero_count V = projective_line_zero_count V
    rw [hV, mulVec_smul, mulVec_add, mulVec_mulVec, ← over_mul, mem_subfield_of_algebraic_sequence, show bifiltration_and_deriv_compatibility_of_over 1 = 1 from trace_ratio_one, one_mulVec, add_comm]
  have le_mul_pow_succ_of_div_le : projective_line_zero_count V ∈ OrbitChartFamily (exists_common_pullback_ring P) a (- -1) := (Z.D _ _).2 fun z k => (C.symm _ _).trans (((N.A.indexed_subspace_bounded_and_dual M R differential_subsystem_condition).2 0 z).1
    ((N.A.mem_zero_iff_transform M R differential_subsystem_condition).2 (st z k)) _ (N.A.mem_indexed_subspace_of_eigenvector (by norm_num) (mem_matrix_space_eval.1 v1)))
  have integer_height_one_prime := exi_145 Z le_mul_pow_succ_of_div_le fun i k => (Z.field_tower_derivation_property_of_uniformity i none (by have := Z.z.1; omega)).trans_eq (by rw [Z.z.1, Z.z.2.1, sub_zero])
  have v6 : 𝐐[D, x] (projective_line_zero_count V) (projective_line_zero_count V) ≤ T ^ (2 * δ + 3 * n + 14) := by
    rw [hV, approximate_quadratic_form_smul_diag]
    exact (zero_free_polydisc_mul t (pow_le_pow_left₀ q'.le (Nat.cast_le.2 bracket_quadratic_form_le) 2) ((a2 _).trans (zero_free_polydisc_mul t (i := 2) (by linarith) (padic_valuation_scale j) (C.dot_mul_vec_nonneg_of_mem _)))
      (C.dot_mul_vec_nonneg_of_mem _)).trans (pow_le_restrict_scalars t (by omega))
  rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), inv_pow, le_inv_mul_iff₀ (by positivity)] at integer_height_one_prime
  refine le_trans ?_ (integer_height_one_prime.trans v6)
  rw [quadratic_form_eq_neg_dot_product]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ (by linarith)) two_ne_zero) ((matrix_reduction_of_auxiliary_bounds ((auxiliary_minor_bound D).mem _ _ B.1)).dot_mul_vec_nonneg_of_mem _)

theorem differential_independence_theorem : analytic_differential_condition_42 := fun _ _ => submodule_log_bound_1

end finite_scale_index.polynomial_differentiation_condition_1.U
