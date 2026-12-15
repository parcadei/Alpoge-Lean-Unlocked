import P.CutOutInWeight_M74852
import P.ExistsPrimeLeOfDerivativeDetNotMem_M31542

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.admissible_local_sections
open AlgebraicCoordinates_1.K AlgebraicCoordinates_1.T
open E291425 (base_field CommonFormallyEtaleHypersurfaceChart)
open MvPolynomial hiding funext
open Matrix hiding map
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul

theorem reduction_mul_vec_1 (g : ℕ → GL (Fin 3) base_field) :
    ∃ G : GL (Fin 3) Q, ∀ y, ∀ᶠ n in root_coroot_span, exi_110 n (G.1 *ᵥ y) = (g n).1 *ᵥ exi_110 n y := by
  obtain ⟨G, e⟩ : ∃ G : Matrix (Fin 3) (Fin 3) Q, ∀ y, ∀ᶠ n in root_coroot_span, exi_110 n (G *ᵥ y) = (g n).1 *ᵥ exi_110 n y :=
    ⟨of fun i j => exists_congruent_lift_of_small_coordinates base_field fun n => (g n).1 i j, fun y => (eventually_all.2 fun i => eventually_representative_eq
      (f := ∑ j, (fun n => (g n).1 i j) * exists_finite_level_representatives (y j)) (Eq.trans (Finset.sum_congr rfl fun j _ => by
        rw [map_mul, show exists_congruent_lift_of_small_coordinates base_field (exists_finite_level_representatives (y j)) = y j from representative_germ_eq _]; rfl) (map_sum (exists_congruent_lift_of_small_coordinates base_field) _ _).symm)).mono
      fun n h => funext fun i => (h i).trans (Finset.sum_apply _ _ _)⟩
  obtain ⟨G, rfl⟩ : IsUnit G := mulVec_injective_iff_isUnit.1 fun y y' h => funext fun i => finite_level_representatives_congr.2
    (((e y).and (e y')).mono fun n a => congrFun (mulVec_injective_iff_isUnit.2 (g n).isUnit
      (a.1.symm.trans ((congrArg (exi_110 n) h).trans a.2))) i)
  exact ⟨G, e⟩

theorem number_field_polynomial_of_rational_trace (den : MarkedFrame.intermediate_field_polynomial_condition_5) (eve_101 : MarkedFrame.analytic_derivative_condition_10) (aeval_mem_span_of_quotient_span : rational_trace) : number_field_coordinate_condition_1 := fun δ S f h_loc_19442 A B hA hB dg z hz z' hz' => by
  obtain ⟨g, hg⟩ := reduction_mul_vec_1 fun n => (S.d n).g
  have p : AlgebraicCoordinateData (fun n => (S.d n).D) fun n => (S.d n).U := .of_forall fun n => ⟨(S.d n).one_le_log_norm_discr_sum, (S.d n).one.2⟩
  have ap : ∀ a (y : Fin 3 → Q), ∀ᶠ n in root_coroot_span, exi_110 n (f.cont_diff_at_complex_linear_apply^[a] y) = ((S.d n).f.up (S.d n).σ)^[a] (exi_110 n y) := fun a y => by
    filter_upwards [h_loc_19442.pow a, eventually_all.2 fun i => S.eval_sequence_specialization y ((f.pow a).F i)] with n u v
    rw [← f.pow_apply_eq_iterate_1, ← u]
    exact funext v
  obtain ⟨G, evaluate_relation_family, h_mem_2255, p1, p2⟩ : ∃ G : EmbeddingParameters Q 2, CommonFormallyEtaleHypersurfaceChart G ∧ MarkedFrame.GeneratedFunctionAlgebra (weighted_product_bound (fun n => (S.d n).D) fun n => (S.d n).U) G ∧
      (∀ y, eval (g.1 *ᵥ y) G = 0 → eval (g.1 *ᵥ f.cont_diff_at_complex_linear_apply y) G = 0) ∧ ∀ y, aeval y (A * B) = 0 → eval (g.1 *ᵥ y) G = 0 := by
    obtain ⟨_, ⟨G, extend_with_witnesses, G2⟩, p1, p2⟩ := iterate_collision_bound (g := g) den eve_101 (filtered_span_of_algebraic_coordinates p) f (S.two.trans_eq h_loc_19442.1.symm)
      (fun y a b norm_bound_operator_action e i j => (mem_weighted_bound_iff_representation p).2 (weighted_degree_sequence_condition.hol_100 p ⟨1, by
        filter_upwards [hg y, ap a y, ap b y] with n u v w
        rw [u]
        exact ((S.d n).flat _ ⟨b, a, 1, norm_bound_operator_action, by rw [← v, ← w, e, one_smul]⟩).trans (le_mul_of_one_le_left
          (zero_le_one.trans (S.d n).one.2) (by simpa using (S.d n).one_le_log_norm_discr_sum))⟩ i j)) (A * B)
      (mul_ne_zero hA.1.1 hB.1.1) fun E a b => (a.dvd_or_dvd b).elim (hA.2 E a) (hB.2 E a)
    exact ⟨_, (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous (extend_with_witnesses.2.map _) ((map_ne_zero_iff _ (map_injective _ (RingHom.injective _))).2 extend_with_witnesses.1)).1,
      fun α => by rw [coeff_map]; exact Subtype.prop _, fun y a => (G2 _).2 (p1 y ((G2 y).1 a)), fun y a => (G2 y).2 (p2 y a)⟩
  obtain ⟨c', hc'⟩ := weighted_degree_of_product_bound p (z := fun α : G.support => G.coeff α) fun α => h_mem_2255 α
  have key : ∀ y, eval (g.1 *ᵥ y) G = 0 ↔ ∀ᶠ n in root_coroot_span, eval ((S.d n).g.1 *ᵥ exi_110 n y) (power_series_map_of_derivations n G) = 0 := fun y =>
    hom_103.trans (eventually_congr ((hg y).mono fun n h => by rw [h]))
  have inv := eventually_forall_of_all_sequences (p := fun n y => eval ((S.d n).g.1 *ᵥ y) (power_series_map_of_derivations n G) = 0 →
      eval ((S.d n).g.1 *ᵥ (S.d n).f.up (S.d n).σ y) (power_series_map_of_derivations n G) = 0) fun y => Ultrafilter.eventually_imp.2 fun h =>
    (((key _).1 (p1 y ((key y).2 h))).and (ap 1 y)).mono fun n a =>
      (congrArg (fun x => eval ((S.d n).g.1 *ᵥ x) (power_series_map_of_derivations n G)) a.2).symm.trans a.1
  have sub := eventually_forall_of_all_sequences (p := fun n y => eval y (S.smooth_mollifier_commutator_deriv_bound n (A * B)) = 0 → eval ((S.d n).g.1 *ᵥ y) (power_series_map_of_derivations n G) = 0) fun y =>
    Ultrafilter.eventually_imp.2 fun h => (key y).1 (p2 y (S.polynomial_window_estimate.2 h))
  have ev : ∀ z ∈ S.Y 0, ∀ᶠ n in root_coroot_span, ∃ t : finite_coordinate_space base_field 1, t ≠ 0 ∧ norm_kernel_descent t ≤ (S.d n).τ ∧
      exists_finite_level_representatives (algebraMap S.extended_coordinate_values Q (eval (z ∘ .inl) A)) n = eval t (bind₁ (S.ι n 0) (S.smooth_mollifier_commutator_deriv_bound n A)) ∧
      exists_finite_level_representatives (algebraMap S.extended_coordinate_values Q (eval (z ∘ .inl) B)) n = eval t (bind₁ (S.ι n 0) (S.smooth_mollifier_commutator_deriv_bound n B)) := fun z hz => by
    filter_upwards [hz, S.eval_sequence_specialization (fun i => (z (.inl i) : Q)) A, S.eval_sequence_specialization (fun i => (z (.inl i) : Q)) B, S.index_add_and_le_double 0 0]
      with n u a b l
    obtain ⟨t, x, e⟩ := u
    obtain ⟨t0, t1⟩ := (S.d n).low _ (by omega) t x
    rw [show exi_110 n (fun i => (z (.inl i) : Q)) = fun i => eval ((S.d n).σ ∘ t) (S.ι n 0 i) from
      funext fun i => congrFun e (.inl i), ← eval_bind_2] at a b
    exact ⟨_, fun w => t0 (funext fun i => (map_eq_zero _).1 (congrFun w i)), (AlgebraicCoordinates_1.X.height_comp_embedding_eq_normalized_log_height _ _).trans_le t1,
      (congrArg (exists_finite_level_representatives · n) (S.coe_eval_eq_eval_map _ A)).trans a, (congrArg (exists_finite_level_representatives · n) (S.coe_eval_eq_eval_map _ B)).trans b⟩
  obtain ⟨c, hc⟩ := aeval_mem_span_of_quotient_span δ G.totalDegree S.two
  have i := Int_100.analytic_at_matrix_of
  have k := Int_100.const
  obtain ⟨C, hC⟩ := ((i.mul (k A.totalDegree)).mul ((k 2).add ((k 4).mul ((k 1).add (((k c).mul (i.pow c)).mul
    ((k 1).add ((k c').mul (i.pow c')))))))).exists_denominator_dual_derivation_basis
  refine Subfield.mem_comap.2 ((mem_weighted_bound_iff_representation S.algebraic_coordinate_data_adjusted).2 ⟨C, ?_⟩)
  rw [map_div₀, map_mul, map_mul]
  have e1 := ev z hz
  have e2 := ev z' hz'
  generalize algebraMap S.extended_coordinate_values Q (eval (z ∘ .inl) A) = x1 at e1 ⊢
  generalize algebraMap S.extended_coordinate_values Q (eval (z ∘ .inl) B) = deformed_anticommutator at e1 ⊢
  generalize algebraMap S.extended_coordinate_values Q (eval (z' ∘ .inl) A) = cubic_parameter_bound at e2 ⊢
  generalize algebraMap S.extended_coordinate_values Q (eval (z' ∘ .inl) B) = delta_le_initial_mul_pow_two at e2 ⊢
  filter_upwards [e1, e2, representative_div (x1 * delta_le_initial_mul_pow_two) (deformed_anticommutator * cubic_parameter_bound), level_representative_mul x1 delta_le_initial_mul_pow_two, level_representative_mul deformed_anticommutator cubic_parameter_bound, inv, sub, hc',
    eventually_coeff_eq_representative_1 (τ := Fin 3) (K := base_field), eventually_singular_etale_chart evaluate_relation_family, eventually_total_degree_eq G, uniform_threshold_of_eventually c, S.index_add_and_le_double 0 G.totalDegree, S.bordered_matrix_mul A B]
    with n e1 e2 r1 r2 add_le_mul_add_div inv sub hc' co projective_realization_bound dq cn lv norm_bound_operator_action
  obtain ⟨t, t0, t1, a1, a2⟩ := e1
  obtain ⟨t', s0, s1, a3, le_one_sub_inv_mul⟩ := e2
  obtain ⟨h_le_5033, dedekind_valuation_condition_1⟩ := (S.d n).one
  rw [r1, r2, add_le_mul_add_div, a1, a2, a3, le_one_sub_inv_mul]
  refine (height_bound_of_homogeneous_zeros (H := (S.d n).τ + c * ((S.d n).D : ℝ) ^ c * ((S.d n).τ + ((S.d n).U + c' * ((S.d n).D : ℝ) ^ c' *
    (S.d n).U) / (δ : ℝ) ^ (S.d n).J)) ((S.homogeneous_of_iterated_operator hA.1.2 n).aeval _ (S.thi_100 n 0).hom.1)
    ((S.homogeneous_of_iterated_operator (dg ▸ hB.1.2) n).aeval _ (S.thi_100 n 0).hom.1) (fun r w => (hc n _ cn _ _ (S.norm_kronecker_eq_mul n 0) 0 r projective_realization_bound dq.le inv
      (le_trans (le_of_eq_of_le (congrArg norm_kernel_descent (funext fun α => co G α)) (AlgebraicCoordinates_1.X.kernel_norm_comp_le (fun α : (power_series_map_of_derivations n G).support =>
        (⟨α, mem_support_iff.2 (scalar_ne_zero_of_valued_family (mem_support_iff.1 α.2))⟩ : G.support)) (exi_110 n fun α => G.coeff α))) hc') (Nat.zero_le _) lv.2.2
      (sub _ ?_)).trans (le_add_of_nonneg_left (by positivity))) t0 s0 (t1.trans (le_add_of_nonneg_right (by positivity)))
    (s1.trans (le_add_of_nonneg_right (by positivity)))).trans ?_
  · rw [norm_bound_operator_action, map_mul, Function.iterate_zero_apply, ← eval_bind_mapped_coordinates, ← eval_bind_mapped_coordinates]
    exact w
  replace hC : ((S.d n).D * A.totalDegree * (2 + 4 * (1 + c * (S.d n).D ^ c * (1 + c' * (S.d n).D ^ c'))) : ℝ) ≤
      C * (S.d n).D ^ C := by exact_mod_cast hC _ (S.d n).one_le_log_norm_discr_sum
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (by positivity))
  rw [mul_assoc (_ * _ : ℝ) (2 + _), Nat.cast_mul, add_div, mul_div_assoc]
  have eventually_zero_of_wronskian_eq_zero : 0 ≤ (S.d n).U / (δ : ℝ) ^ (S.d n).J := by positivity
  have first_variable_not_mem_ideal : 0 ≤ c * ((S.d n).D : ℝ) ^ c * (c' * ((S.d n).D : ℝ) ^ c') * (S.d n).τ := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((S.d n).C.le _ (by omega))) (Nat.cast_nonneg _))
    (by nlinarith) (by positivity) (by positivity)
theorem number_field_polynomial_bound_74 : coefficient_height_condition_2 := fun _ => number_field_polynomial_of_rational_trace

end AlgebraicCoordinates_1.admissible_local_sections
