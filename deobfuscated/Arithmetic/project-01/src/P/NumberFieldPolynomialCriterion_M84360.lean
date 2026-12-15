import P.ExistsRightInverseMinorBound_M73061
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.admissible_local_sections.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (base_field GeneratedDegreeBound CommonFormallyEtaleHypersurfaceChart)
open AlgebraicCoordinates_1.MarkedFrame (GeneratedFunctionAlgebra filtered_span_condition TorusCoordinateRealization)
open scoped Classical
theorem number_field_polynomial_criterion_12 : arithmetic_specialization_condition_19 := fun eventually_distance_bound_of_rationality homogeneous_descent_of_ratio_generation exists_uniform_exponent_for_matrix_coefficients δ S f hf u => by
  have two := S.two
  have st := con_101 S hf
  have definable_vector_combination := exi_138 S hf u
  choose e e1 e2 using fun j => eventually_eq_of_finite ((st j).mono fun _ h => h.2.1)
  have : ∀ j, ∃ (ValuationPullbackBounds : ℕ → Finset scaled_corrections_mem_valuation_subring) (ControlledFiberMap : ℕ → scaled_corrections_mem_valuation_subring → Finset scaled_corrections_mem_valuation_subring), ∀ᶠ n in root_coroot_span, BranchedFiberData (exists_map_of_cone_preserving (relation_witness_row S n j)) (zpow_mul_mem_padic_int_iff S n j) (ValuationPullbackBounds n) (ControlledFiberMap n) ∧
      ∀ (G : GeneratedDegreeBound base_field 1) d, G.IsHomogeneous d → ∀ a, (parameter_pair_condition G (exists_map_of_cone_preserving (relation_witness_row S n j) a).rep → parameter_pair_condition (bind₁ (relation_witness_row S n j).F G) a.rep) ∧
        (a ∉ ValuationPullbackBounds n → parameter_pair_condition (bind₁ (relation_witness_row S n j).F G) a.rep → parameter_pair_condition G (exists_map_of_cone_preserving (relation_witness_row S n j) a).rep) := fun j =>
    ((st j).mono fun n h => exists_branched_fibers_and_pullback (relation_witness_row S n j) h.1).choice.imp fun _ h => h.choice
  choose ValuationPullbackBounds ControlledFiberMap ln using this
  have cont_diff_at_smul_fderiv_apply : ∀ j (T : ℕ → Finset scaled_corrections_mem_valuation_subring), (∀ᶠ n in root_coroot_span, (T n).card ≤ 2 * δ ^ 2) → S.N j {a | ∀ᶠ n in root_coroot_span, a.at n ∈ T n} :=
    fun j T h c => ⟨T, (h.and (definable_vector_combination j (c * (2 * δ ^ 2)))).mono fun _ a => (Nat.mul_le_mul_left _ a.1).trans a.2, fun _ a => a⟩
  have cr : ∀ j, ∀ᶠ n in root_coroot_span, (ValuationPullbackBounds j n).card ≤ 2 * δ ^ 2 := fun j => ((ln j).and (st j)).mono fun _ a =>
    a.1.1.cr.trans (Nat.mul_le_mul_left _ a.2.2.1)
  have mono : ∀ j s s', s ⊆ s' → S.N j s' → S.N j s := fun j s s' l h c => (h c).imp fun _ a => ⟨a.1, fun x y => a.2 x (l y)⟩
  have prime_degree_bounds_map_cast_int_matrix : ∀ j s, S.N j s → S.N (j + 1) (S.φ j '' s) := fun j s h c => by
    obtain ⟨T, a, b⟩ := h (c * δ)
    refine ⟨fun n => (T n).image (exists_map_of_cone_preserving (relation_witness_row S n j)), (a.and (st j)).mono fun n ⟨x, _, y, z, _⟩ => (Nat.mul_le_mul_left _
      Finset.card_image_le).trans (Nat.le_of_mul_le_mul_left (c := δ ^ 2) ?_ (by positivity)), ?_⟩
    · nlinarith [Nat.mul_le_mul_right (S.m n (j + 1)) y, Nat.mul_le_mul_left δ x]
    · rintro _ ⟨x, y, rfl⟩
      exact ((b x y).and (map_component_eq_row_map S j x)).mono fun n z => z.2 ▸ Finset.mem_image_of_mem _ z.1
  have hom : ∀ {A : GeneratedDegreeBound S.extended_coordinate_values 2}, CommonFormallyEtaleHypersurfaceChart A → ∀ n j, (bind₁ (S.ι n j) (S.smooth_mollifier_commutator_deriv_bound n A)).IsHomogeneous (S.m n j * A.totalDegree) :=
    fun h n j => (S.homogeneous_of_iterated_operator h.2 n).aeval _ (S.thi_100 n j).hom.1
  have pulled_back_operator_condition : ∀ j A, CommonFormallyEtaleHypersurfaceChart A → ∀ᶠ n in root_coroot_span, ∀ a, (parameter_pair_condition (bind₁ (S.ι n (j + 1)) (S.smooth_mollifier_commutator_deriv_bound n A)) (exists_map_of_cone_preserving (relation_witness_row S n j) a).rep →
      parameter_pair_condition (bind₁ (S.ι n j) (S.smooth_mollifier_commutator_deriv_bound n (f.pull A))) a.rep) ∧ (a ∉ ValuationPullbackBounds j n → parameter_pair_condition (bind₁ (S.ι n j) (S.smooth_mollifier_commutator_deriv_bound n (f.pull A))) a.rep →
        parameter_pair_condition (bind₁ (S.ι n (j + 1)) (S.smooth_mollifier_commutator_deriv_bound n A)) (exists_map_of_cone_preserving (relation_witness_row S n j) a).rep) := fun j A h => by
    filter_upwards [ln j, bind_commutes_with_extension S hf j h.2] with n l ⟨c, c0, k⟩ a
    have := l.2 _ _ (hom h n (j + 1)) a
    rwa [k, parameter_pair_condition_const_mul_iff c0] at this
  have specialize_integer_variables : ∀ j A, CommonFormallyEtaleHypersurfaceChart A → ∀ᶠ n in root_coroot_span, ∀ a, eval (field_range_le_of_ratios_generate (S.ι n (j + 1)) (exists_map_of_cone_preserving (relation_witness_row S n j) a).rep) (S.smooth_mollifier_commutator_deriv_bound n A) = 0 →
      eval (field_range_le_of_ratios_generate (S.ι n j) a.rep) (S.smooth_mollifier_commutator_deriv_bound n (f.pull A)) = 0 := fun j A h => by
    filter_upwards [bind_commutes_with_extension S hf j h.2] with n ⟨c, c0, k⟩ a z
    obtain ⟨c', c1, y⟩ := exists_smul_action_rep (relation_witness_row S n j) a
    have z := (eval_bind_2 _ _ _).trans z
    rw [y, eval_smul_of_homogeneous (hom h n (j + 1)), ← AlgebraicCoordinates_1.DifferentialLieComparison.eval_bind_eq_eval_action, k, map_mul, eval_C] at z
    exact (eval_bind_2 _ _ _).symm.trans (by simpa [c0, c1] using z)
  have exists_valuation_comparison_family : ∀ v {A : GeneratedDegreeBound S.extended_coordinate_values 2}, CommonFormallyEtaleHypersurfaceChart A → CommonFormallyEtaleHypersurfaceChart (f.pull^[v] A) := fun v _ h =>
    Function.Iterate.rec CommonFormallyEtaleHypersurfaceChart h (fun _ h => (f.singular_etale_pull_degree h).1) v
  have total_degree_aeval_le_sq : ∀ j, Tendsto (fun n => S.m n j) root_coroot_span atTop := fun j => tendsto_atTop.2 (definable_vector_combination j)
  refine ⟨e, fun j a z => ?_, fun j a => proportional_iff_eventually_proportional.2 ?_, ⟨fun j => ⟨((e2 j).and (st j)).exists.elim fun _ a => a.1 ▸ a.2.1,
    (e1 j).trans_eq (by rw [hf.1])⟩, fun i => ?_⟩, mono, fun j s s' h h' c => ?_, fun j s => ⟨fun h c => ?_, fun h => mono _ _ _
      (fun b x => ?_) (prime_degree_bounds_map_cast_int_matrix j _ h)⟩, prime_degree_bounds_map_cast_int_matrix, fun j => mono _ _ _ (fun a x => by_contra fun y => x ?_)
      (cont_diff_at_smul_fderiv_apply _ (fun n => (ValuationPullbackBounds j n).image (exists_map_of_cone_preserving (relation_witness_row S n j))) ((cr j).mono fun _ => Finset.card_image_le.trans)),
    fun j a a' x y z => finite_level_representatives_congr.2 ?_, fun j A a x => (dependent_pair_germ_bound S).2 (x.mono fun _ => And.left), fun j A B a _ _ => ?_,
    fun j => ⟨_, cont_diff_at_smul_fderiv_apply j (ValuationPullbackBounds j) (cr j), fun A h a x => eventually_congr ?_⟩, fun j A B a b r => ?_, fun j H h q => ?_⟩
  · obtain ⟨n, x, y⟩ := ((valuation_aeval_le_height_pow S j a).and (representation_of_zero_constraints (K := base_field))).exists
    rw [z] at x
    exact (a.at n).rep_nonzero ((S.thi_100 n j).nz _ fun i => (congrFun x i).symm.trans y)
  · filter_upwards [valuation_aeval_le_height_pow S (j + 1) (S.φ j a), map_component_eq_row_map S j a, valuation_aeval_le_height_pow S j a, st j,
      eventually_all.2 fun i => S.eval_sequence_specialization (S.p j a) (f.F i)] with n x y z ⟨_, _, _, c, _, k⟩ w
    obtain ⟨c', -, v⟩ := exists_smul_action_rep (relation_witness_row S n j) (a.at n)
    refine ⟨c' ^ S.m n (j + 1) * c, funext fun i => ?_⟩
    rw [x, y, v, Pi.smul_apply, show exi_110 n (f.cont_diff_at_complex_linear_apply (S.p j a)) i = _ from w i, z]
    refine (eval_smul_of_homogeneous ((S.thi_100 n (j + 1)).hom.1 i) _ _).trans ?_
    rw [← AlgebraicCoordinates_1.DifferentialLieComparison.eval_bind_eq_eval_action, k, map_mul, eval_C, eval_bind_2, ← mul_assoc]; rfl
  · have : ∀ᶠ n in root_coroot_span, δ ^ i * S.m n 0 = (∏ l ∈ Finset.range i, e l) * S.m n i := by
      induction i with
      | zero => exact .of_forall fun _ => rfl
      | succ i ih =>
        filter_upwards [ih, st i, e2 i] with n a b c
        rw [Finset.prod_range_succ, Nat.cast_succ, mul_assoc, ← c, b.2.2.1, mul_left_comm, ← a]; ring
    obtain ⟨n, a, -, -, b⟩ := (this.and (S.exists_group_factorization i)).exists
    rw [hf.1]
    exact Nat.le_of_mul_le_mul_right (a.trans_le ((Nat.mul_le_mul_left _ (show S.m n i ≤ δ * S.m n 0 from b)).trans_eq
      (by ring))) (S.thi_100 n 0).localized_indicator_weight_sub_eq
  · obtain ⟨T, a, b⟩ := h (2 * c)
    obtain ⟨T', a', b'⟩ := h' (2 * c)
    exact ⟨fun n => T n ∪ T' n, (a.and a').mono fun n x => (Nat.mul_le_mul_left _ (Finset.card_union_le _ _)).trans
      (by nlinarith [x.1, x.2]), fun x y => y.elim (fun y => (b x y).mono fun _ => Finset.mem_union_left _)
        fun y => (b' x y).mono fun _ => Finset.mem_union_right _⟩
  · obtain ⟨T, a, b⟩ := h (c * δ)
    refine ⟨fun n => (T n).biUnion (ControlledFiberMap j n), ?_, fun x y => ?_⟩
    · filter_upwards [a, st j, ln j] with n x ⟨_, _, z, _⟩ l
      refine (Nat.mul_le_mul_left _ (Finset.card_biUnion_le_card_mul _ _ _ fun b _ => l.1.le b)).trans
        (Nat.le_of_mul_le_mul_left (c := δ) ?_ (by omega))
      nlinarith [Nat.mul_le_mul_left (zpow_mul_mem_padic_int_iff S n j) x]
    · filter_upwards [b _ y, map_component_eq_row_map S j x, ln j] with n p q l
      exact Finset.mem_biUnion.2 ⟨_, p, (l.1.mem _ _).2 q.symm⟩
  · obtain ⟨g, hg⟩ := ((ln j).mono fun n l => (l.1.ne (b.at n)).imp fun _ => (l.1.mem _ _).1).choice
    have : S.φ j (g : Germ root_coroot_span scaled_corrections_mem_valuation_subring) = b := (residue_field_map_factorization_1 S).2 ((hg.and (germ_representative_eventually_eq g)).mono fun n y => (congrArg _ y.2).trans y.1)
    exact ⟨_, Set.mem_preimage.2 (this ▸ x), this⟩
  · rw [← ncard_eventual_representative_set (T := fun n => ControlledFiberMap j n (a.at n)) (((eventually_not_of_not_eventually y).and ((ln j).and (e2 j))).mono fun n w =>
      (w.2.1.1.eq _ w.1).trans w.2.2)]
    exact congrArg _ (Set.ext fun b => (residue_field_map_factorization_1 S).trans (eventually_congr ((ln j).mono fun n l => (l.1.mem _ _).symm)))
  · filter_upwards [(residue_field_map_factorization_1 S).1 x, map_component_eq_row_map S j a', proportional_iff_eventually_proportional.1 y, valuation_aeval_le_height_pow S j a, valuation_aeval_le_height_pow S j a', eventually_not_of_not_eventually (mt S.polynomial_window_estimate.2 z), eventually_specialize_jacobian_det S f,
      st j, hf.2] with n x1 deformed_anticommutator ⟨c', y⟩ p p' z eval_complexity_bound ⟨e0, _, _, c, c0, k⟩ F
    obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).1 (x1.trans deformed_anticommutator).symm
    rw [p, p'] at y
    rw [p, eval_complexity_bound] at z
    simp only [F] at z k
    obtain ⟨w, hw⟩ := (homogeneous_descent_of_ratio_generation base_field _ _ _ (S.thi_100 n j)).2.2.2.2 (toD ((S.d n).f.derivation_compatibility_of_realizations.map (S.d n).σ) (by omega)) (toD (relation_witness_row S n j) e0) _ _ c
      (S.thi_100 n (j + 1)).hom.1 c0 k _ _ b c' hb.symm y z
    exact (a.at n).mk_rep.symm.trans (((Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨w, hw.symm⟩).symm.trans (a'.at n).mk_rep)
  · refine (eventually_congr ((S.bordered_matrix_mul A B).mono fun n x => by rw [x, map_mul, parameter_pair_mul_iff])).trans ?_
    rw [Ultrafilter.eventually_or, Ultrafilter.eventually_or, eventually_and, ← dependent_pair_germ_bound, ← dependent_pair_germ_bound]; rfl
  · filter_upwards [pulled_back_operator_condition j A h, map_component_eq_row_map S j a, eventually_not_of_not_eventually x] with n p q w
    rw [q]; exact ⟨(p _).2 w, (p _).1⟩
  · obtain ⟨s, hs⟩ := generated_algebra_map_closure S f A B
    obtain ⟨c₀, exists_uniform_exponent_for_matrix_coefficients⟩ := exists_uniform_exponent_for_matrix_coefficients s
    have exists_finite_level_representatives : ∀ v, IsRelPrime (f.pull^[v] A) (f.pull^[v] B) := fun v => by
      induction v with
      | zero => exact r
      | succ v ih => simp only [Function.iterate_succ_apply']; exact (eventually_distance_bound_of_rationality.1 _ _ f).2 _ _ ih
    refine mono _ _ _ (fun x y => (((S.polynomial_window_estimate.1 y.1).and (S.polynomial_window_estimate.1 y.2)).and (valuation_aeval_le_height_pow S j x)).mono fun n w =>
      w.2 ▸ w.1) (eventual_branched_fiber_bound S hf u (fun j => (ln j).mono fun _ => And.left) (fun v j n x => eval (field_range_le_of_ratios_generate (S.ι n j) x.rep)
        (S.smooth_mollifier_commutator_deriv_bound n (f.pull^[v] A)) = 0 ∧ eval (field_range_le_of_ratios_generate (S.ι n j) x.rep) (S.smooth_mollifier_commutator_deriv_bound n (f.pull^[v] B)) = 0) c₀ (fun v j =>
        ((exists_uniform_exponent_for_matrix_coefficients _ _ _ (fun n => S.thi_100 n j) (total_degree_aeval_le_sq j) _ (base_change_of_compatible_maps (exists_valuation_comparison_family v a)) (hs v).1).1 _ (base_change_of_compatible_maps (exists_valuation_comparison_family v b)) (hs v).2
          (polynomial_coordinate_bound (exists_finite_level_representatives v))).mono fun n w => w.imp fun T y => ⟨y.1, fun x z => y.2 x z.1 z.2⟩) (fun v j => ?_) j)
    simp only [Function.iterate_succ_apply']
    exact ((specialize_integer_variables j _ (exists_valuation_comparison_family v a)).and (specialize_integer_variables j _ (exists_valuation_comparison_family v b))).mono fun n w x => And.imp (w.1 x) (w.2 x)
  · obtain ⟨s, hs⟩ := generated_algebra_map_closure S f H H
    obtain ⟨c₀, exists_uniform_exponent_for_matrix_coefficients⟩ := exists_uniform_exponent_for_matrix_coefficients s
    have exists_uniform_valuation_bound_of_is_algebraic : ∀ v (A : GeneratedDegreeBound S.extended_coordinate_values 2), (f.pow v).pull A = f.pull^[v] A := fun v => by
      induction v with
      | zero => exact f.pull_pow_zero
      | succ v ih => exact fun A => (E291425.DifferentialLieComparison.pull_comp _ _ A).trans (ih _)
    refine eventual_branched_fiber_bound S hf u (fun j => (ln j).mono fun _ => And.left) (fun v j n x => parameter_pair_condition (bind₁ (S.ι n j)
      (S.smooth_mollifier_commutator_deriv_bound n (f.pull^[v] H))) x.rep) c₀ (fun v j => (exists_uniform_exponent_for_matrix_coefficients _ _ _ (fun n => S.thi_100 n j) (total_degree_aeval_le_sq j) _ (base_change_of_compatible_maps (exists_valuation_comparison_family v h)) (hs v).1).2
        (mul_vec_mem_of_symmetry (exists_uniform_valuation_bound_of_is_algebraic v H ▸ q v))) (fun v j => ?_) j
    simp only [Function.iterate_succ_apply']
    exact (pulled_back_operator_condition j _ (exists_valuation_comparison_family v h)).mono fun n w x => (w x).1

end AlgebraicCoordinates_1.admissible_local_sections.U
