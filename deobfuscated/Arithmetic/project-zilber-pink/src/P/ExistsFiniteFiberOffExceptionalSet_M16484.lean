import P.HomogeneousVanishingBound_M90533
import P.CoordinateMapMulVec_M24127
import P.TransferInvariantValuationPredicate_M68763
import P.ExistsBoundedAnnihilatorOfAeval_M30289

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.IntegralFieldExtensions_4.decode_assignment
open Matrix finite_scale_index.Z.Ari_100 finite_scale_index.idempotent_component_hom finite_scale_index.idempotent_component_hom.Q finite_scale_index.indexed_polynomial_row.differential_independence_3 finite_scale_index.analytic_matrix_data.K inverse_matrix_relations
open multivariate_polynomial_analytic_hypothesis (Ari_100 valuation_neighborhood_condition pairing_condition_of_abs_det_le)
open W (aeval_eq_zero_iff_of_prime_relation bounded_complex_family)
open indexed_polynomial_row (uniform_number_field_property_2 valuation_size_condition BoundedCoefficientFamily)
open analytic_on_complex_ball (smooth_continuity_condition_2)
open analytic_on_complex_ball.P (intertwining_condition matrix_mul_action_eq_comp_apply one_matrix_action)
open analytic_matrix_data (height_estimate_of_quartic_duplication)
variable {D : IsHypersurfacePresentation}

theorem eq_one_of_small_displacement (D : IsHypersurfacePresentation) : ∃ Z : ℕ, ∀ γ ∈ D.norm_kronecker_eq_mul 3, Z * polynomial_differentiation_condition_1.quadratic_forms_eq_sum_embeddings D D.y₀ (arithmeticAction_1 γ D.y₀ - D.y₀) < 1 → γ = 1 := by
  have frame_residual : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨C, C0, h⟩ := analytic_on_complex_ball.P.exists_arithmetic_entry_bound (D := D) L.lie_norm_bound
  obtain ⟨T, hT⟩ := exists_nat_ge (C * ((1 + ‖D.y₀‖) * (1 + (1 + ‖D.y₀‖))))
  have fin : {A : transform_compatible D.n ℤ | ∀ i, A i ∈ {a : Fin D.n → ℤ | ∀ j, a j ∈ Set.Icc (-T : ℤ) T}}.Finite :=
    .pi' fun _ => .pi' fun _ => Set.finite_Icc _ _
  obtain ⟨c, c0, hc⟩ := ((isCompact_sphere 0 1).union ((fin.image fun A => A.map (Int.cast : ℤ → ℝ) *ᵥ D.y₀ - D.y₀).diff
    (t := {0})).isCompact).exists_forall_le' (f := polynomial_differentiation_condition_1.quadratic_forms_eq_sum_embeddings D D.y₀) (a := 0)
    (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).continuousOn fun v m =>
      (L.fiber_matrix_pos_def D.mem).dotProduct_mulVec_pos (m.elim (fun a z => by simp [z] at a) (·.2))
  obtain ⟨Z, int_109⟩ := exists_nat_ge c⁻¹
  refine ⟨Z, fun γ g l => by_contra fun n => l.not_ge (le_trans ?_ (mul_le_mul int_109 (?_ : c ≤ _) c0.le Z.cast_nonneg))⟩
  · exact (inv_mul_cancel₀ c0.ne').ge
  obtain l | l := le_total ‖arithmeticAction_1 γ D.y₀ - D.y₀‖ 1
  · refine hc _ (.inr ⟨⟨γ.1, fun i j => abs_le.1 (Int.cast_le (R := ℝ).1 ?_), rfl⟩, fun z =>
      n (arithmetic_action_free g (one_mem _) frame_residual ((sub_eq_zero.1 z).trans (one_matrix_action _).symm))⟩)
    rw [Int.cast_abs, Int.cast_natCast]
    refine (h γ (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level g) _ frame_residual i j).trans (le_trans ?_ hT)
    have := norm_le_norm_sub_add (arithmeticAction_1 γ D.y₀) D.y₀
    gcongr; linarith
  generalize arithmeticAction_1 γ D.y₀ - D.y₀ = v at l
  have v0 : ‖v‖ ≠ 0 := (one_pos.trans_le l).ne'
  have := hc (‖v‖⁻¹ • v) (.inl (by simp [norm_smul, v0]))
  rw [← smul_inv_smul₀ v0 v, polynomial_differentiation_condition_1.quadratic_forms_eq_sum_embeddings, mulVec_smul, smul_dotProduct, dotProduct_smul]
  exact this.trans (le_trans (le_mul_of_one_le_left (c0.le.trans this) l) (le_mul_of_one_le_left
    (mul_nonneg (norm_nonneg _) (c0.le.trans this)) l))
theorem exi_113 (cn : smooth_continuity_condition_2) (D : IsHypersurfacePresentation) : ∃ Z : ℕ, ∀ Γ N, indexed_polynomial_row.Sig_100 D Γ N → ∃ Ξ : Finset _, Γ.relIndex (D.norm_kronecker_eq_mul 3) ≤ Ξ.card ∧ uniform_number_field_property_2 D Γ Z Ξ := by
  classical
  refine (eq_one_of_small_displacement D).imp fun Z h Γ N l => ?_
  have frame_residual : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨Q, _, r, r1, r2, add_le_mul_add_div⟩ := exists_edge_representatives l.1 l.2.2.1 (le_refl (D.norm_kronecker_eq_mul 3))
  refine ⟨Finset.univ.image fun q => arithmeticAction_1 (r q) D.y₀, ?_, fun y m => ?_⟩
  · rw [Finset.card_image_of_injective _ fun q q' e => add_le_mul_add_div q q' (by
      rw [arithmetic_action_free (r1 q) (r1 q') frame_residual e, mul_inv_cancel]; exact one_mem _), Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective (fun q => QuotientGroup.mk ⟨_, inv_mem (r1 q)⟩) (QuotientGroup.forall_mk.2 fun γ =>
      (r2 _ (inv_mem γ.2)).imp fun q a => (QuotientGroup.eq.2 a).symm)
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 m
  refine ⟨rescaled_vector_mem (r1 q) frame_residual, fun y' m' γ g o => ?_⟩
  obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 m'
  have e := h _ (mul_mem (inv_mem (r1 q)) (mul_mem (l.2.2.2 g) (r1 q'))) (lt_of_eq_of_lt (congrArg _
    (((polynomial_differentiation_condition_1.A.lie_isomorphism_of_finite_family (lift_satisfies_family_condition cn (r1 q))).quadratic_forms_eq_sum_embeddings (a' := D.y₀) (m' := D.mem) _ _).symm.trans (congrArg _ ((mulVec_sub _ _ _).trans
      (congrArg (· - _) ((matrix_mul_action_eq_comp_apply _ _ _).symm.trans (by rw [mul_inv_cancel_left, matrix_mul_action_eq_comp_apply]))))))) o)
  rw [inv_mul_eq_one] at e
  obtain rfl := add_le_mul_add_div q q' (by rwa [e, mul_inv_cancel_right])
  exact ⟨right_eq_mul.1 e, rfl⟩
set_option maxHeartbeats 800000 in
theorem exi_107 (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (cls : polynomial_method_condition) {p j : ℕ} (E : ℕ) (pp : p.Prime) (c : Nat.Coprime 3 p) {G}
    (g : D.OrthogonalTripotentDecomposition 3 j G) (n : ∃ y ∈ D.X, G y ≠ 0) : ∃ m ≤ E ^ (2 * D.n ^ 2), ∃ f, D.OrthogonalTripotentDecomposition 3 (j * m) f ∧ (∃ y ∈ D.X, f y ≠ 0) ∧
      ∀ a ∈ SubspaceDivisorData D p E 3, ∀ y ∈ D.X, G (aeval_eq_zero_iff_of_prime_relation a y) = 0 → f y = 0 := by
  classical
  obtain ⟨ch, -⟩ := matrix_reduction_of_auxiliary_bounds D
  have frame_residual : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨t, ⟨t1, t2, matrix_submodule_bound_combined⟩, exi_136⟩ := exists_minimalFor_of_wellFoundedLT _ Finset.card (cls D p E 3 pp c).2
  have un : ∀ a ∈ t, ∀ b ∈ t, ∀ γ ∈ D.norm_kronecker_eq_mul 3, a = pairing_condition_of_abs_det_le γ.1 * b → a = b := fun a u b v γ w e => by_contra fun n =>
    (Finset.card_erase_lt_of_mem u).not_ge (exi_136 ⟨Finset.card_erase_le.trans t1, fun _ m => t2 (Finset.mem_of_mem_erase m),
      fun g m => by
        obtain ⟨δ, d, g₀, m₀, rfl⟩ := matrix_submodule_bound_combined g m
        obtain rfl | o := eq_or_ne g₀ a
        · exact ⟨δ * γ, mul_mem d w, b, Finset.mem_erase.2 ⟨Ne.symm n, v⟩, by rw [coordinate_map_mul_vec, mul_assoc, ← e]⟩
        · exact ⟨δ, d, g₀, Finset.mem_erase.2 ⟨o, m₀⟩, rfl⟩⟩ Finset.card_erase_le)
  have bounded_relation_complexity_of_section_coordinate := fun a : t => finite_family_of_ordered_iso (ordered_iso_of_subspace_divisor (t2 a.2))
  have dyadic_quadratic_valuation_bound : ∀ s : Finset t, ∏ a ∈ s, height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a.1) j G ∈ intertwining_condition D := fun s =>
    prod_mem fun a _ => automorphic_transform_mem cn L.lie_norm_bound L.lie_matrix_norm_bound ch (bounded_relation_complexity_of_section_coordinate a) g.1
  refine ⟨t.card, t1, ∏ a : t, height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a.1) j G, ⟨dyadic_quadratic_valuation_bound _, fun γ w y m => ?_⟩, ?_, fun a' u' y m z => ?_⟩
  · choose δ d π q e using fun a : t => matrix_submodule_bound_combined _ (divisor_data_mul_left_right (one_mem _) w ((one_mul γ).symm ▸ w) (t2 a.2))
    simp only [show inv_height_bound_iff_mul_mem (1 : matrix_transformation_group D.n) = 1 from map_one (finite_type_countable_fibre_relations _), one_mul] at e
    rw [Finset.prod_apply, Finset.prod_apply, pow_mul, ← Fintype.card_coe, ← Finset.card_univ, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    refine Fintype.prod_bijective (fun a : t => (⟨π a, q a⟩ : t)) (Finite.injective_iff_bijective.1 fun a b o => Subtype.ext
      (un _ a.2 _ b.2 _ (mul_mem (d a) (inv_mem (d b))) ?_)) _ _ fun a => height_estimate_arithmetic_action cn (bounded_relation_complexity_of_section_coordinate a) (bounded_relation_complexity_of_section_coordinate ⟨_, q a⟩) w (by
        rw [← action_matrix_mul_vec, ← action_matrix_mul_vec, ← L.matrix_transform_mul_1, ← L.matrix_transform_mul_1]; exact congrArg exists_positive_trace_ratio (e a)) (g.2 _ (d a)) m
    rw [← mul_one a.1, ← mul_one b.1, ← factor_mul_inv γ, ← mul_assoc, ← mul_assoc b.1, e, e, show π a = π b from congrArg Subtype.val o,
      coordinate_map_mul_vec, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (pairing_condition_of_abs_det_le (δ b)⁻¹.1), inverse_factor_mul_eq_one, one_mul]
  · have ir := (count_le_succ_height_mul_pi D ⊤ D.y₀ ⟨frame_residual, fun _ _ _ _ => trivial, fun _ _ => L.mem_derivation_residue_set_top⟩).2.2.2.2.2.2.2.1
    induction (Finset.univ : Finset t) using Finset.induction_on with
    | empty => exact ⟨_, frame_residual, one_ne_zero⟩
    | insert a s o ih =>
      by_contra! z
      obtain ⟨b, m', n⟩ := n
      obtain ⟨y, m, rfl⟩ := (L.bijective_mul_vec_and_image_cover (ordered_iso_of_subspace_divisor (t2 a.2))).2 m'
      exact (ir _ _ (automorphic_transform_mem cn L.lie_norm_bound L.lie_matrix_norm_bound ch (bounded_relation_complexity_of_section_coordinate a) g.1).1 (dyadic_quadratic_valuation_bound s).1 fun y m =>
        (congrFun (Finset.prod_insert o) y).symm.trans (z y m.1)).elim (fun u => n ((transformed_eval_zero_iff cn (bounded_relation_complexity_of_section_coordinate a) m).1 (u y ⟨m, L.mem_derivation_residue_set_top⟩)))
        fun u => ih.elim fun y v => v.2 (u y ⟨v.1, L.mem_derivation_residue_set_top⟩)
  obtain ⟨δ, d, a, u, rfl⟩ := matrix_submodule_bound_combined a' u'
  have := g.2 δ⁻¹ (inv_mem d) (arithmeticAction_1 δ (aeval_eq_zero_iff_of_prime_relation a y)) (rescaled_vector_mem d ((t2 u).1.2 y m))
  rw [rational_action_mul, matrix_action_eq_arithmetic_action_1] at z
  rw [fib_100.inverse_action_action, z, mul_zero] at this
  rw [Finset.prod_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨a, u⟩ : t)) ((transformed_eval_zero_iff (f := G) (k := j) cn (bounded_relation_complexity_of_section_coordinate ⟨a, u⟩) m).2 this)
theorem exists_equivariant_coordinate_algebra {X : ℝ} {A M E b n : ℕ} (h : 2 ≤ X) (hA : Real.log A ≤ X) (hM : Real.log M ≤ X) (hE : (E : ℝ) ≤ X)
    (l : n ≤ A * M ^ b + A * E ^ b) : Real.log (1 + n) ≤ (b + 2) * X := by
  have e := Real.add_one_le_exp X
  have a1 := Real.le_exp_of_log_le hA
  have a2 := Real.le_exp_of_log_le hM
  have a3 : (E : ℝ) ≤ Real.exp X := by linarith
  have le_one_sub_inv_mul : (n : ℝ) ≤ Real.exp X * Real.exp X ^ b + Real.exp X * Real.exp X ^ b := (Nat.cast_le.2 l).trans (by push_cast; gcongr)
  have iterate_two_pow_le_ack := one_le_mul_of_one_le_of_one_le (show 1 ≤ Real.exp X by linarith) (one_le_pow₀ (show 1 ≤ Real.exp X by linarith) (n := b))
  rw [Real.log_le_iff_le_exp (by positivity), add_mul, Real.exp_add, Real.exp_nat_mul, two_mul, Real.exp_add]
  nlinarith
def semiring_polynomial {R : Type} [CommSemiring R] (c : ℕ) (U : R) : R :=
  U * (4 * U ^ 2 * U + (U * ((4 * U ^ 2) ^ c + 4 * U ^ 2 * (3 * U)) + 4 * U ^ 2 * U)) * U
theorem dyadic_degree_bounds {U n k' w₁ w₂ J T r : ℝ} {c : ℕ} (matrix_inv_and_det_derivative_formulas : 2 ≤ U) (complex_block_matrix : 0 < J) (com_109 : 0 ≤ k') (a1 : 0 ≤ w₁) (a2 : 0 ≤ w₂) (adjoint_relation_of_local_coordinates : 0 ≤ T)
    (tendsto_inv_pow_at_top_zero : 0 ≤ r) (hn : n ≤ U) (hk : k' ≤ J * (4 * U ^ 2)) (h1 : w₁ ≤ U) (h2 : w₂ ≤ U) (hT : T ≤ U) (hr : r ≤ U) :
    n * (k' * w₂ + (w₁ * (J * (4 * U ^ 2) ^ c + k' * (U + 2 * r)) + k' * U)) * T < J * (⌊semiring_polynomial c U⌋₊ + 1) :=
  calc _ ≤ U * (J * (4 * U ^ 2) * U + (U * (J * (4 * U ^ 2) ^ c + J * (4 * U ^ 2) * (U + 2 * U)) + J * (4 * U ^ 2) * U)) * U := by
        gcongr
    _ = J * semiring_polynomial c U := by rw [semiring_polynomial]; ring
    _ < _ := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) complex_block_matrix

set_option maxHeartbeats 1000000 in
theorem theta_polynomial_of_trace (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (S : DerivationEmbeddingInvariance) : polynomial_comparison_condition_3 S := by
  intro theta_valuation_criterion aux polynomial_evaluation_condition_holds_8 h_arg_13458 pl lp cls scaled_product_le _ D₀ D ι _ cr
  classical
  by_cases al : NaturalScalarFamilyCondition (S.C D₀)
  swap
  · exact ⟨0, fun X _ _ _ _ _ x _ _ _ _ _ _ _ _ base_bound_of_witness => (al ⟨x, (base_bound_of_witness x (.inl rfl)).1.1, X,
      bounded_family_of_arithmetic_point (base_bound_of_witness x (.inl rfl)).1.1 (base_bound_of_witness x (.inl rfl)).2⟩).elim⟩
  obtain ⟨⟨c₁, theta_valuation_criterion⟩, ⟨c₂, aux⟩, ⟨c₃, lp⟩, Z, fb⟩ := And.intro (theta_valuation_criterion D₀ cr al D.n) (And.intro (aux D.n) (And.intro (lp D₀ cr) (exi_113 cn D)))
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨h_arg_3438, -⟩, -⟩, -⟩ := cr
  obtain ⟨b, hb⟩ : ∃ b, b = 3 * D₀.n ^ 2 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (b + 3 + 1) * (c₁ + c₃ + Z + 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := A.cont_diff_and_polynomial_of_linear_generators ((4 * .X ^ 2 + .X + (2 * (semiring_polynomial c₂ .X + 1) + 1)) ^ c₂)
  obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := A.cont_diff_and_polynomial_of_linear_generators ((4 * (.X ^ κ) ^ 2 * .X) ^ c₂ * .X ^ (2 * D.n ^ 2))
  simp only [semiring_polynomial, map_pow, map_add, map_mul, map_one, map_ofNat, Polynomial.aeval_X] at he lie_bracket_eq_zero_of_ne
  refine ⟨κ * e + e', fun X Γ N M A k x y p v E d s0 height_one_prime_weight _ pt _ hX cp st _ norm_bound_operator_action exi_138 => ?_⟩
  obtain ⟨A', s0, i0, sub⟩ : ∃ A', valuation_size_condition Γ M A' D.n X ∧ ι ∈ A' ∧ A ⊆ A' := ⟨_, s0, Finset.mem_insert_self _ _, Finset.subset_insert _ _⟩
  obtain ⟨h_loc_14320, exi_145, lv, log_product_ratio_le_matrix_bound, exists_uniform_length_of_degree_growth, legendre_parameter, ι', Y₀, h_arg_3978, prime_exponent, hA⟩ := id s0
  obtain ⟨⟨base_bound_of_witness, hx⟩, filtered_coefficient_height_estimate, hy⟩ := And.intro (pt x (.inl rfl)) (pt y (.inr rfl))
  have forall_image_iff : Ari_100 p (M ^ 3) := ⟨pow_pos lv.1 3, lv.2.1.trans (dvd_pow_self M three_ne_zero), cp.pow_left 3⟩
  have inverse_matrix_relations := generator_step_exponent_pos st
  have exists_kernel_vector_detecting_rows : (Module.finrank ℚ k + E : ℝ) ≤ X := (le_add_of_nonneg_right p.cast_nonneg).trans hX
  have uni_109 : (E : ℝ) ≤ X := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans exists_kernel_vector_detecting_rows
  obtain ⟨-, s₁, n₁, m₁, e₁⟩ := cls D₀ p E _ v.hp.1 forall_image_iff.2.2
  obtain ⟨Q, _, r, r1, r2, add_le_mul_add_div⟩ := exists_edge_representatives forall_image_iff.1 (le_refl (D₀.norm_kronecker_eq_mul (M ^ 3))) (le_refl (D₀.norm_kronecker_eq_mul 3))
  have differential_coefficient_eval : Fintype.card Q ≤ M ^ b := by
    haveI : NeZero (M ^ 3) := ⟨forall_image_iff.1.ne'⟩
    refine (Fintype.card_le_of_injective (fun q => (r q).1.map (Int.cast : ℤ → ZMod (M ^ 3))) fun q q' o => add_le_mul_add_div q q'
      ((mem_congruence_image_iff (r1 q) (r1 q')).2 (fib_100.local_conjugacy_of_period_lattice.2 o))).trans_eq ?_
    exact (show _ = ((M ^ 3) ^ D₀.n) ^ D₀.n from Fintype.card_fun.trans (by simp)).trans (by rw [hb, ← pow_mul, ← pow_mul, sq])
  have exists_minor_with_bounded_coordinates_1 : 1 ≤ X := one_le_two.trans log_product_ratio_le_matrix_bound
  have eva_110 : ∀ (t : ℝ) (j : ℕ), 0 ≤ t → t ≤ (b + 3 : ℕ) * X + 2 → j ≤ c₁ + c₃ + Z + 1 → t ^ j ≤ X ^ κ := fun t j t0 l l' => by
    rw [hκ, pow_mul]
    exact (pow_le_pow_left₀ t0 (l.trans (by
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_right (uniform_polynomial_relations log_product_ratio_le_matrix_bound (b + 3)) (zero_le_one.trans exists_minor_with_bounded_coordinates_1)])) j).trans
      (pow_le_pow_right₀ (one_le_pow₀ exists_minor_with_bounded_coordinates_1) l')
  replace exi_138 := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ exists_minor_with_bounded_coordinates_1 (Nat.le_add_right _ e')) d.cast_nonneg).trans_lt exi_138
  have UW : X ^ κ ≤ (N + X) ^ κ := pow_le_pow_left₀ (by linarith) (le_add_of_nonneg_left N.cast_nonneg) κ
  rw [pow_mul] at exi_138
  generalize X ^ κ = U at exi_138 eva_110 UW
  push_cast at eva_110
  have variable_degree_and_coeff_sum_le : 0 ≤ b * X := by positivity
  have rat_func_unit : X ≤ U := (pow_one X).symm.trans_le (eva_110 X 1 (by linarith) (by linarith) (by omega))
  have sup_minor_span_le : (Z : ℝ) ≤ U := le_trans (by exact_mod_cast Z.lt_two_pow_self.le) (eva_110 2 Z zero_le_two (by linarith) (by omega))
  have matrix_inv_and_det_derivative_formulas := log_product_ratio_le_matrix_bound.trans rat_func_unit
  have UY : U ≤ 4 * U ^ 2 := by nlinarith
  obtain ⟨ρ, w, z, em, bounded_complexity_polynomial_locus, ch, w₁, w₂, lw, pb⟩ := theta_valuation_criterion D ι' Y₀ h_loc_14320 exi_145 h_arg_3978
  have number_field_pair_height : ∀ m : ℕ, m ≤ (Y₀ + 2) ^ c₁ → (m : ℝ) ≤ U := fun m l => le_trans (by exact_mod_cast l)
    (eva_110 (Y₀ + 2) c₁ (by positivity) (by linarith) (by omega))
  have derivation_submodule := number_field_pair_height ρ (le_add_self.trans em.pos.2.2.2.2)
  have h_loc_10804 := number_field_pair_height w₂ (le_add_self.trans lw)
  replace pb : ∀ α ∈ A', Int_100 ((S.C D₀).θ 3) z α w₁ w₂ U := fun α i => by
    obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, -, f, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound, mul_vec_mem⟩ := pb _ _ (hA α i).1 (hA α i).2.1 lv.1
    have := Real.log_natCast_nonneg M
    exact ⟨p1, p2, projection_eq_of_bracket_eq_zero, by linarith, f, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound, fun i => bounded_arithmetic_theta_mono_congr_1 (mul_vec_mem i) (eva_110 _ _ (by positivity) (by linarith) (by omega))
      fun _ _ => rfl⟩
  obtain ⟨P₀, hP, coordinate_field_const⟩ : ∃ P₀ : Finset _, (∀ b, b ∈ P₀ ↔ ∃ α ∈ A', ∃ q, aeval_eq_zero_iff_of_prime_relation α (arithmeticAction_1 (r q) x) = b) ∧ P₀.card ≤ A'.card * M ^ b :=
    ⟨Finset.image₂ (fun α q => aeval_eq_zero_iff_of_prime_relation α (arithmeticAction_1 (r q) x)) A' Finset.univ, fun b => by simp,
      (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul_left _ differential_coefficient_eval)⟩
  obtain ⟨P₁, hP', h_loc_6147⟩ : ∃ P₁ : Finset _, (∀ b, b ∈ P₁ ↔ ∃ α ∈ A', ∃ g ∈ s₁, aeval_eq_zero_iff_of_prime_relation α (aeval_eq_zero_iff_of_prime_relation g y) = b) ∧ P₁.card ≤ A'.card * E ^ b :=
    ⟨Finset.image₂ (fun α g => aeval_eq_zero_iff_of_prime_relation α (aeval_eq_zero_iff_of_prime_relation g y)) A' s₁, fun b => Finset.mem_image₂, (Finset.card_image₂_le _ _ _).trans
      (Nat.mul_le_mul_left _ (n₁.trans (Nat.pow_le_pow_right inverse_matrix_relations (by omega))))⟩
  have h_subset_121 : ↑(P₀ ∪ P₁) ⊆ D.X := fun b m => (Finset.mem_union.1 m).elim
    (fun m => let ⟨α, i, q, e⟩ := (hP b).1 m; e ▸ (pb α i).1.2 _ (rescaled_vector_mem (r1 q) base_bound_of_witness.1))
    fun m => let ⟨α, i, _, q, e⟩ := (hP' b).1 m; e ▸ (pb α i).1.2 _ ((m₁ q).1.2 _ filtered_coefficient_height_estimate.1)
  have h_loc_16337 := exists_equivariant_coordinate_algebra log_product_ratio_le_matrix_bound legendre_parameter exists_uniform_length_of_degree_growth uni_109 ((Finset.card_union_le _ _).trans (add_le_add coordinate_field_const h_loc_6147))
  obtain ⟨s, 𝔇, β, h, cs, wr⟩ := ch _ h_subset_121
  have analytic_at_of_local_condition : 0 ≤ Real.log (1 + (P₀ ∪ P₁).card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
  replace cs := analytic_local_section_mono cs (eva_110 _ _ (by positivity) (by linarith) (by omega))
  obtain ⟨sz, hs⟩ := bounded_family_of_local_bound cs
  have hp : ∀ b ∈ P₀, bounded_complex_family (4 * U ^ 2) (s b) := fun b m => by
    have mem_span_variables_of_constant_coeff_zero := h_subset_121 (Finset.mem_union_left _ m)
    obtain ⟨α, i, q, rfl⟩ := (hP b).1 m
    obtain ⟨t, t0, o⟩ := elimination_data_of_arithmetic_action (def_100 (S.C D₀)) (r1 q) base_bound_of_witness.1
    obtain ⟨n0, u, u0, a⟩ := bounded_family_of_arithmetic_point base_bound_of_witness.1 hx
    exact coordinate_bound_mono_1 (hs _ mem_span_variables_of_constant_coeff_zero _ ((pl _ _ _ _ _ _ _ _ _ _ (pb α i)).1 _ (rescaled_vector_mem (r1 q) base_bound_of_witness.1) X (by linarith) (tagged_coordinates_ne_zero em mem_span_variables_of_constant_coeff_zero)
      ⟨o ▸ smul_ne_zero t0 n0, u / t, div_ne_zero u0 t0, fun i => by
        rw [o, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ t0]; exact a i⟩))
      (by nlinarith [mul_le_mul h_loc_10804 rat_func_unit (by linarith) (by linarith)])
  obtain ⟨h_arg_3910, l', fr⟩ := fb Γ N height_one_prime_weight
  have exi_122 := (hP _).2 ⟨ι, i0, (r2 1 (one_mem _)).choose, rfl⟩
  have h_le_5628 : Real.log N ≤ X := (Real.log_le_log (Nat.cast_pos.2 height_one_prime_weight.1) (Nat.cast_le.2 (Nat.le_of_dvd lv.1 ‹_›))).trans exists_uniform_length_of_degree_growth
  obtain ⟨K, K0, F, arithmetic_parameter_bound_3, zero_dependent_over_transport, nonproportional_of_distinct_unit_residues, aev_100, matrix_map_mul_1⟩ := aux D Γ N w _ (4 * U ^ 2) s 𝔇 β h exi_145 ⟨⟨ρ, _, z, (number_field_pair_height _ le_rfl).trans UY, em, bounded_complexity_polynomial_locus,
    analytic_local_section_mono cs UY⟩, wr, height_one_prime_weight, by linarith, by linarith, h_subset_121, _, Finset.mem_union_left _ exi_122, hp _ exi_122⟩
    (P₀.filter (· ∈ BoundedCoefficientFamily S k y x M A)) ((Finset.filter_subset _ _).trans Finset.subset_union_left) h_arg_3910 d Z _
    (2 * (⌊semiring_polynomial c₂ U⌋₊ + 1) + 1) 0 (fun b m => hp b (Finset.mem_filter.1 m).1)
    (norm_bound_operator_action.imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ o => ⟨o.1, o.2.1, fun b m => o.2.2 b (Finset.mem_filter.1 m).2⟩)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_trans (by
        have := Nat.floor_le (show 0 ≤ semiring_polynomial c₂ U by rw [semiring_polynomial]; positivity)
        push_cast
        gcongr
        exact this) (he U matrix_inv_and_det_derivative_formulas)) d.cast_nonneg) exi_138)
  have matrix_lattice_of_coprime_level : ∀ α ∈ A', ∀ δ ∈ D₀.norm_kronecker_eq_mul (M ^ 3), ∃ γ ∈ Γ, ∀ u, aeval_eq_zero_iff_of_prime_relation α (arithmeticAction_1 δ u) = arithmeticAction_1 γ (aeval_eq_zero_iff_of_prime_relation α u) :=
    fun α i δ q => ((polynomial_evaluation_condition_holds_8 D₀ D _ X Γ M A' h_arg_3438 s0 α i).1 δ q).imp fun γ o => ⟨lv.2.2.1 o.1, fun u => by
      rw [← matrix_action_eq_arithmetic_action_1, ← rational_action_mul, o.2, rational_action_mul, matrix_action_eq_arithmetic_action_1]⟩
  have specializes_of_normalized_monomials : ∀ α ∈ A, ∃ g ∈ s₁, valuation_neighborhood_condition D F (aeval_eq_zero_iff_of_prime_relation α (aeval_eq_zero_iff_of_prime_relation g y)) K := fun α i => by
    by_contra! no
    obtain ⟨k', G, transcendence_basis_specialization_step, evaluate_relation_family, bounded_relation_complexity_comp, h_le_391, h_mem_741⟩ := aev_100 K (s₁.image fun g => aeval_eq_zero_iff_of_prime_relation α (aeval_eq_zero_iff_of_prime_relation g y)) (fun b m => Finset.mem_union_right _
      ((hP' b).2 ⟨α, sub i, Finset.mem_image.1 m⟩)) fun b m => let ⟨g, a, e⟩ := Finset.mem_image.1 m; e ▸ no g a
    obtain ⟨ψ, h1, h2, h3⟩ := (pl _ _ _ _ _ _ _ _ _ _ (pb α (sub i))).2 _ _ G evaluate_relation_family.1.1 ((scaled_product_le _ _ _ _ _ _ _ _ _ _ z one_pos bounded_relation_complexity_comp).1 sz)
    obtain ⟨g, c, -, z0⟩ := lp X _ _ k x y p v E 1 _ ((K + K) * (⌊semiring_polynomial c₂ U⌋₊ + 1)) (fun _ => ψ) forall_image_iff base_bound_of_witness filtered_coefficient_height_estimate hy exists_kernel_vector_detecting_rows (by positivity) st
      (fun _ => ⟨h1, h2⟩) (fun γ c t t' g1 g2 cg => by
        obtain ⟨q, a⟩ := r2 γ c
        obtain ⟨γ', c', e1⟩ := matrix_lattice_of_coprime_level α (sub i) _ a
        have mem_span_variables_of_constant_coeff_zero := rescaled_vector_mem c base_bound_of_witness.1
        refine ⟨0, (h3 _ mem_span_variables_of_constant_coeff_zero).2 _ (h_mem_741 _ ((pb α (sub i)).1.2 _ mem_span_variables_of_constant_coeff_zero) _ ?_)⟩
        change valuation_neighborhood_condition D F (aeval_eq_zero_iff_of_prime_relation α _) _
        rw [← inv_mul_cancel_right γ (r q), matrix_mul_action_eq_comp_apply, e1]
        exact ((h_arg_13458 D).2.2 Γ lv.2.2.2 _ F arithmetic_parameter_bound_3 γ' c' _ ((pb α (sub i)).1.2 _ (rescaled_vector_mem (r1 q) base_bound_of_witness.1)) _).2 ((congrArg _ (by ring)).mp
          (zero_dependent_over_transport _ (Finset.mem_filter.2 ⟨(hP _).2 ⟨α, sub i, q, rfl⟩, α, i, r q, r1 q, t, t', g1, g2,
            fib_100.conjugate_period_lattice_trans (fib_100.conjugate_period_lattice_mul fib_100.conjugate_period_lattice_refl (fib_100.is_symm_congr ((mem_congruence_image_iff c (r1 q)).1 a))) cg, rfl⟩)))) (by
        have := dyadic_degree_bounds (c := c₂) matrix_inv_and_det_derivative_formulas (show (0 : ℝ) < K + K by positivity) k'.cast_nonneg w₁.cast_nonneg w₂.cast_nonneg
          (by positivity) ρ.cast_nonneg (exists_minor_with_bounded_coordinates_1.trans rat_func_unit) transcendence_basis_specialization_step (number_field_pair_height w₁ (le_self_add.trans lw)) h_loc_10804
          (eva_110 (X + 2) c₃ (by positivity) (by linarith) (by omega)) derivation_submodule
        push_cast
        simpa only [mul_one] using this)
    replace z0 := (h3 _ (c.1.2 _ filtered_coefficient_height_estimate.1)).1 z0
    obtain ⟨δ, c1, g, m, rfl⟩ := e₁ g c
    obtain ⟨γ, c2, e1⟩ := matrix_lattice_of_coprime_level α (sub i) δ c1
    have := evaluate_relation_family.2 γ⁻¹ (inv_mem c2) _ (rescaled_vector_mem (lv.2.2.2 c2) (h_subset_121 (Finset.mem_union_right _ ((hP' _).2 ⟨α, sub i, g, m, rfl⟩))))
    rw [fib_100.inverse_action_action, ← e1, ← matrix_action_eq_arithmetic_action_1 δ, ← rational_action_mul (pairing_condition_of_abs_det_le δ.1), show G (aeval_eq_zero_iff_of_prime_relation α (aeval_eq_zero_iff_of_prime_relation (pairing_condition_of_abs_det_le δ.1 * g) y)) = 0 from z0, mul_zero] at this
    exact h_le_391 _ (Finset.mem_image_of_mem _ m) this
  obtain ⟨j, G, derivation_coordinate_eq_sum, g1, g2, lift_compatibility_of_intertwining⟩ := matrix_map_mul_1 (by_contra fun o => (nonproportional_of_distinct_unit_residues h_arg_3910 (fun b m => ⟨1, one_mem _, b, m, (one_matrix_action b).symm⟩) l' fr).elim
    fun b a => a.2 (IntegralFieldExtensions_4.A.valuation_exponent_congr (f := fun _ => 0) (fun y m => (not_not.1 fun u => o ⟨y, m, u⟩).symm) (Asymptotics.isBigO_zero _ _)))
  obtain ⟨m, m1, f, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := exi_107 cn matrix_reduction_of_auxiliary_bounds count_le_succ_height_mul_pi cls E v.hp.1 (cp.coprime_dvd_left lv.2.1) g1 g2
  have is_compatible_lie_extension : (0 : ℝ) ≤ N := N.cast_nonneg
  refine ⟨_, f, le_trans ?_ ((lie_bracket_eq_zero_of_ne _ (by linarith)).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))), f1, f2,
    fun α i => ?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul (derivation_coordinate_eq_sum.trans (by gcongr; linarith)) ((Nat.cast_le.2 m1).trans (by rw [Nat.cast_pow]; gcongr; linarith))
      m.cast_nonneg (by positivity)
  obtain ⟨g, a, o⟩ := specializes_of_normalized_monomials α i
  obtain ⟨g', a', e1⟩ := (polynomial_evaluation_condition_holds_8 D₀ D _ X Γ M A' h_arg_3438 s0 α (sub i)).2 p E v.hp.1 cp g (m₁ a)
  obtain ⟨t, rfl⟩ := lv.2.1
  refine map_ring_bifiltration_exp_mul_exp g' ⟨a'.1, a'.2.1, equiv_iff_entrywise_congruent.2 ((equiv_iff_entrywise_congruent.1 a'.2.2).imp fun _ ⟨T, u, u'⟩ => ⟨_, nsmul_mem u t, u'.trans (mul_smul _ _ _)⟩)⟩ _
    ((pb α (sub i)).1.2 _ filtered_coefficient_height_estimate.1) ?_
  rw [← rational_action_mul, ← e1, rational_action_mul]
  exact lift_compatibility_of_intertwining _ (Finset.mem_union_right _ ((hP' _).2 ⟨α, sub i, g, a, rfl⟩)) o

end finite_scale_index.IntegralFieldExtensions_4.decode_assignment
