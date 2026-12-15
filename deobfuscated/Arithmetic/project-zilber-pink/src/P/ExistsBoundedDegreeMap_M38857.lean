import P.ExistsBoundedAnnihilatorOfAeval_M35161
import P.AevalPreservesCongruence_M14378
import P.ExistsBoundedDegreeMap_M43601

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6.mv_polynomial_derivative_bound
open finite_scale_index Matrix Finset AckermannBounds_1 K K.P
open finite_scale_index.bounded_affine_hypersurface_realization hiding WeightedIrreducibilityBounds ValuationPullbackBounds ZeroFreePolydisc ArithmeticProjectorData Ari_100

section
variable {S : K.Sc} {j : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {M N : InvolutionPreservingRepresentation ι}
theorem bounds_under_vector_action {r : ℕ} {A : FiniteReductionBounds r} {ϖ v : coefficient_family_condition_1 r} {s : Finset (coefficient_family_condition_1 r)} {col} : WeightedIrreducibilityBounds (S.arithmetic_function_family_of_intertwining j) (complex_vector_action A ϖ s col v) := fun p q => by
  rw [complex_vector_action, of_apply]
  split_ifs
  exacts [dependent_of_quartic_eq_one (S.definable_vector_combination j) 1 (by omega) (by rw [exists_combined_theta_data, show ∀ z : ℂ, z ^ 4 = z * z * (z * z) from fun z => by ring, power_growth_estimate_of_le_pow]; simp), zero_dependent_over_transport]
omit [Fintype ι] in
theorem exists_bounded_homogeneous_matrix : WeightedIrreducibilityBounds (S.arithmetic_function_family_of_intertwining j) (1 : InvolutionPreservingRepresentation ι) := fun p q => by rw [one_apply]; split_ifs; exacts [def_101, zero_dependent_over_transport]
theorem polynomial_expression_bound_variable_matrix {σ : Type} [Fintype σ] (a : Fintype.card σ ≤ S.arithmetic_function_family_of_intertwining 1) (b : Fintype.card ι ≤ S.arithmetic_function_family_of_intertwining 1) (f : ι → ι → σ) {R : ℕ} (l : S.arithmetic_function_family_of_intertwining 4 ≤ R) :
    PolynomialExpressionBound R (of fun p q => MvPolynomial.X (f p q) : Matrix ι ι (MvPolynomial σ ℤ)).det := by
  have : PolynomialMethods.ZeroFreePolydisc R (of fun p q => MvPolynomial.X (f p q) : Matrix ι ι (MvPolynomial σ ℤ)).det := by
    rw [det_apply']
    refine closed_projective_embedding_mono (monomial_sum_bound (R := S.arithmetic_function_family_of_intertwining 3) ?_ fun e _ => closed_projective_embedding_mono (zero_free_polydisc_mul_1 (R := S.arithmetic_function_family_of_intertwining 2) (a.trans S.up) ?_ (closed_projective_embedding_mono (polynomial_bounds_prod a b
      fun i _ => zero_free_polydisc_variable (exists_rescaled_parameter_bounds (S.definable_vector_combination 1)) _) (S.optional_place_transition 1 8)) (exists_rescaled_parameter_bounds (S.definable_vector_combination 2))) (S.optional_place_transition 2 8)) ((S.optional_place_transition 3 4).trans l)
    · rw [card_univ, Fintype.card_perm]
      exact ((Nat.factorial_le b).trans (is_unit_factorial_of_le_1 _)).trans ((S.optional_place_transition 1 1).trans S.up)
    · rw [← map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ)]
      exact zero_free_polydisc_const (exists_int_eq_coordinate (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; exact Int.ofNat_le.2 (exists_rescaled_parameter_bounds (S.definable_vector_combination 2))) (exists_rescaled_parameter_bounds (S.definable_vector_combination 2)))
  exact ⟨this.1, fun m => by simpa using ((ValuedSubfields_1.arithmetic_valuation_condition_holds R _ (dependent_map (Int.castRingHom ℂ) (this.2 m))).2.2.2.2.2.2 _ (Rat.cast_intCast _).symm).2⟩
variable (c : ∀ j, #(univ : Finset ι) ≤ S.arithmetic_function_family_of_intertwining j)
include c
omit [DecidableEq ι] in
theorem weighted_bounds_mul_1 (a : WeightedIrreducibilityBounds (S.arithmetic_function_family_of_intertwining j) M) (b : WeightedIrreducibilityBounds (S.arithmetic_function_family_of_intertwining j) N) : WeightedIrreducibilityBounds (S.arithmetic_function_family_of_intertwining (j + 2)) (M * N) := fun p q => cont_diff_at_smul_fderiv_apply (c _) fun k _ => exists_bounded_conjugate_cocharacter (a p k) (b k q)
theorem weighted_bounds_of_dependent_parameters {d : ℝ} {u : ℚ} (a : is_dependent_over_set (S.arithmetic_function_family_of_intertwining 6) (d : ℂ)) (b : is_dependent_over_set (S.arithmetic_function_family_of_intertwining 6) (u : ℂ)) (y : WeightedIrreducibilityBounds (S.arithmetic_function_family_of_intertwining 6) M) : WeightedIrreducibilityBounds (S.arithmetic_function_family_of_intertwining 12) (transfer_of_algebraic_independent_images d u M) := fun p q =>
  exi_101 (j := 11) (exists_bounded_homogeneous_matrix p q) (exists_bounded_conjugate_cocharacter (j := 10) (exists_bounded_conjugate_cocharacter (j := 9) (up (exists_bounded_conjugate_cocharacter (o153732 (c := 2) (exists_rescaled_parameter_bounds (S.definable_vector_combination _))) b)) (dependent_inv (exi_101 (j := 8) def_101 (exists_bounded_conjugate_cocharacter (j := 7) (up a)
    (uniform_points_of_polynomial_relations b (exists_rescaled_parameter_bounds (S.definable_vector_combination _))))))) (exi_101 (j := 9) (up (y p q)) (exists_bounded_conjugate_cocharacter (j := 8) (up b) (weighted_bounds_mul_1 c y y p q))))
end
variable {F G : Sc}
theorem valuation_condition_of_domain_vector (hG : domain_vector_condition F G) : residue_specialization_mem_principle G := by
  intro r A ϖ s col E η μ w hη _ R b l
  have eta_pos : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  have c : #s ≤ G R := (card_le_card_of_injOn (t := Fintype.piFinset fun _ => Icc (-1 : ℤ) 1) (wt A ϖ) (fun m a =>
    Fintype.mem_piFinset.2 fun i => mem_Icc.2 (abs_le.1 (w.norm_sq_mul_pow_le_sum_of_squares m a i))) fun m _ m' _ e => sub_eq_zero.1 (by_contra fun d => by
      have := w.pos _ d
      rw [mulVec_sub, ← w.homogeneous_eval_ne_zero_and_place, ← w.homogeneous_eval_ne_zero_and_place, sub_right_injective e, sub_self, dotProduct_zero] at this
      exact this.false)).trans (le_trans (by simp) ((pow_le_span_bounded_monomials (a := 3) ((exists_rescaled_parameter_bounds b).trans (Nat.le_add_right _ _))
        (l.trans (Nat.le_add_right _ _))).trans (((product_coordinate_model_of_automorphic_norm hG.1 b).optional_place_transition 0 1).trans (fin hG b 1))))
  refine ⟨c, fun p a i => ?_, fun I I' β t i => ?_⟩
  · obtain ⟨u, v⟩ := w.algebraic_independent_of_adjoin_eq_top (P := fun m => (∀ i, 0 ≤ m i) ∧ ∑ i, m i ≤ #{m' ∈ s | ∑ i, m' i < ∑ i, m i}) (by simp) (fun m a i _ k =>
      ⟨fun j => add_nonneg (k.1 j) (by rw [Pi.single_apply]; split_ifs <;> simp), by
        have e : ∑ j, (m + Pi.single i 1 : coefficient_family_condition_1 r) j = ∑ j, m j + 1 := by simp [sum_add_distrib]
        rw [e]
        exact k.2.trans_lt (Int.ofNat_lt.2 (card_lt_card ⟨monotone_filter_right _ fun _ _ h => by omega,
          fun h => (mem_filter.1 (h (mem_filter.2 ⟨a, by omega⟩))).2.false⟩))⟩) p a
    rw [abs_of_nonneg (u i)]
    exact (single_le_sum (fun j _ => u j) (mem_univ i)).trans (v.trans (Int.ofNat_le.2 ((card_filter_le _ _).trans c)))
  clear c
  obtain ⟨-, cn⟩ := t.sub i
  obtain ⟨_, ⟨σ, rfl⟩, m0, -⟩ := t.nd i
  let g := (I' i).orderEmbOfFin rfl
  have g1 : ∀ a, g a ∈ I' i := orderEmbOfFin_mem _ _
  have g2 : ∀ j ∈ I' i, ∃ a, g a = j := fun j a => (range_orderEmbOfFin _ rfl).ge a
  have re := fun a => w.projector_single_of_mem (g1 a)
  refine ⟨_, A.submatrix g g, fun a => complex_vector_action A ϖ s col (Pi.single (g a) 1), fun a => -(η (g a) : ℂ)⁻¹, fun τ a => μ τ (g a),
    fun a => bounds_under_vector_action (S := product_coordinate_model_of_automorphic_norm hG.1 b) (j := 0), cn.1,
    by rw [transpose_submatrix, w.sym], (PosDef.of_dotProduct_mulVec_pos w.sym w.pos).submatrix g.injective, fun S ⟨a, b⟩ c => ?_,
    ⟨σ, fun z => ?_⟩, fun a => ⟨w.two _, w.single_coordinate_action_ne_zero _, coordinate_action_field_condition E, ?_, fun τ => by rw [action_eigenvector, single_dotProduct, one_mul], fun b =>
      ⟨fun n => ⟨w.neg _ _ (g.injective.ne n), ?_⟩, ?_⟩⟩, ⟨w.exists_simple_lie_retract, fun a => w.exists_local_analytic_factorization.1.2 _ (g1 a)⟩,
    fun W h => w.exists_local_analytic_factorization.2 ⟨h.1, fun j a => let ⟨b, e⟩ := g2 j a; e ▸ h.2 b⟩⟩
  · classical
    have := (cn.2 {j ∈ I' i | ∃ a ∈ S, g a = j} (filter_subset _ _) ⟨_, mem_filter.2 ⟨g1 a, a, b, rfl⟩⟩ fun j u k v z => by
      obtain ⟨-, a, b, rfl⟩ := mem_filter.1 u
      obtain ⟨d, rfl⟩ := g2 k v
      exact mem_filter.2 ⟨v, d, c a b d z, rfl⟩).ge
    exact Set.eq_univ_of_forall fun a => let ⟨_, _, u, e⟩ := mem_filter.1 (this (g1 a)); g.injective e ▸ u
  · obtain ⟨j, a, b⟩ := m0
    obtain ⟨d, rfl⟩ := g2 j a
    exact b (congrFun z d)
  · rw [coordinate_action_adjoint_eq_transpose, transpose_action_diagonal eta_pos, smul_smul, prod_eq_single (g a) (fun j _ n => by simp [n]) (by simp)]
    simp [eta_pos]
  · have := w.neg _ _ (g.injective.ne n)
    have e : Pi.single (g a) 1 ⬝ᵥ A *ᵥ -Pi.single (g b) 1 = -A (g a) (g b) := by simp [mulVec_neg]
    have k := w.exists_integral_commutator_expansion (re a) (re b).exi_106 (by omega)
    rw [if_neg (by omega), zero_smul, sub_eq_zero] at k
    simp only [w.IntegralMatrixLift, Matrix.mul_smul, Matrix.smul_mul, k]
  · simp only [w.action_gram_eq_invariant (re b), w.commutator_eq_pairing_smul, w.differential_anticommutes_with_action, Int.cast_smul_eq_zsmul]
    simp

theorem eventually_exists_algebraic_model (hG : domain_vector_condition F G) : weighted_column_valuation_pullback G := by
  intro r A ϖ s col E η μ w hη norm_sq_mul_pow_le_sum_of_squares R I I' β π h_loc_15100 _ projective_family_weight_2 hR t
  classical
  have eta_pos : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  let c : coefficient_family_condition_1 r → ℝ := fun b => (∏ i, η i ^ b i)⁻¹
  let Y := fun b => complex_vector_action A ϖ s col b - (c b : ℂ) • (complex_vector_action A ϖ s col b)ᵀ
  have c0 : ∀ b ∈ β, 0 < c b := fun b m => inv_pos.2 (by
    have := prod_pos (s := univ) fun i _ => zpow_pos (hη i).2 (b i)
    simp only [mul_zpow, prod_mul_distrib, ← _root_.zpow_mul] at this
    rwa [bounded_affine_hypersurface_realization.prod_neg_one_zpow, show ∑ i, _ = _ from (dotProduct_comm _ _).trans
      ((t.eventually_exists_algebraic_model b m).2.1 _ ⟨_, rfl⟩), zpow_zero, mul_one] at this)
  have x1 := fun b m => w.action_transpose_projectors (t.eventually_exists_algebraic_model b m).1
  have deformed_anticommutator : ∀ b ∈ β, complex_vector_action A ϖ s col b * ((complex_vector_action A ϖ s col b)ᵀ * complex_vector_action A ϖ s col b) = complex_vector_action A ϖ s col b := fun b m => by
    rw [← mul_assoc, (x1 b m).1, weighted_derivative_sequence, deriv_coordinate_ratio (d' := fun _ => 1) fun p q e => if_pos (by
      simpa using (w.up (t.eventually_exists_algebraic_model b m).1 p.2).1.1 (e ▸ q.2)), diagonal_one, mul_one]
  have cubic_parameter_bound : ∀ b ∈ β, (complex_vector_action A ϖ s col b)ᵀ * (complex_vector_action A ϖ s col b)ᵀ = 0 := fun b m => by rw [← transpose_mul, (x1 b m).2.2, transpose_zero]
  have y2 : ∀ b ∈ β, Y b * Y b = -(c b : ℂ) • coefficient_bound_of_algebraic_independence fun p : s => (b ⬝ᵥ wt A ϖ p) ^ 2 := fun b m => by
    simp only [Y, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, x1 b m, cubic_parameter_bound b m, smul_zero, zero_sub, sub_zero, neg_smul]
    rw [← neg_add', ← smul_add, weighted_derivative_sequence, weighted_derivative_sequence, diagonal_add]
    refine congrArg (fun d => -((c b : ℂ) • diagonal d)) (funext fun p => ?_)
    obtain ⟨-, a, b⟩ := w.up (t.eventually_exists_algebraic_model b m).1 p.2
    simp only [mem_filter, mem_univ, true_and]
    generalize _ ⬝ᵥ wt A ϖ p.1 = x at a b
    interval_cases x <;> simp
  have h_le_4472 : ∀ b ∈ β, Y b * (Y b * Y b) = -(c b : ℂ) • Y b := fun b m => by
    have a := (x1 b m).2.2
    have d := congrArg transpose (deformed_anticommutator b m)
    simp only [transpose_mul, transpose_transpose, mul_assoc] at d
    simp only [Y, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, a, deformed_anticommutator b m, cubic_parameter_bound b m, d, ← mul_assoc (complex_vector_action A ϖ s col b) (complex_vector_action A ϖ s col b),
      ← mul_assoc (complex_vector_action A ϖ s col b)ᵀ (complex_vector_action A ϖ s col b)ᵀ, zero_mul, mul_zero]
    module
  have derivation_expansion_with_integral_remainder : ∀ b ∈ β, ∀ b' ∈ β, b ≠ b' → Y b * Y b' = Y b' * Y b := fun b m b' m' n => by
    have k : ∀ u v, bounded_affine_hypersurface_realization.ArithmeticProjectorData A I u → bounded_affine_hypersurface_realization.ArithmeticProjectorData A I v → u ⬝ᵥ A *ᵥ v = 0 → Commute (complex_vector_action A ϖ s col u) (complex_vector_action A ϖ s col v) := fun u v a a' e =>
      sub_eq_zero.1 ((w.exists_integral_commutator_expansion a a' (by omega)).trans (by simp [e]))
    have e := (t.eventually_exists_algebraic_model b m).2.2.2 b' m' n
    have a := (t.eventually_exists_algebraic_model b m).1
    have a' := (t.eventually_exists_algebraic_model b' m').1
    simp only [Y, w.IntegralMatrixLift]
    exact ((k _ _ a a' e).sub_right (((k _ _ a a'.exi_106 (by simp [mulVec_neg, e])).smul_right _).smul_right _)).sub_left
      ((((k _ _ a.exi_106 a' (by simp [e])).sub_right (((k _ _ a.exi_106 a'.exi_106 (by simp [mulVec_neg, e])).smul_right _).smul_right
        _)).smul_left _).smul_left _)
  have analytic_condition_on_extension : ∀ {M N : InvolutionPreservingRepresentation s}, complex_matrix_condition_9 E M → complex_matrix_condition_9 E N → complex_matrix_condition_9 E (M * N) := fun a b p q => sum_mem fun k _ => mul_mem (a p k) (b k q)
  have h_loc_19584 : complex_matrix_condition_9 E (1 : InvolutionPreservingRepresentation s) := fun p q => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  let S := is_term_fintype_sum 0 h_loc_15100
  have cs : ∀ j, #(univ : Finset s) ≤ S.arithmetic_function_family_of_intertwining j := fun j => (card_univ.trans (Fintype.card_coe s)).trans_le (projective_family_weight_2.trans (S.up j.zero_le))
  have : Nonempty s := ⟨⟨0, w.z.1⟩⟩
  choose! pp qq exists_coordinate_slice_degree_lt_three using fun b (m : b ∈ β) => w.aeval_preserves_congruence (t.eventually_exists_algebraic_model b m).1
  have length_sq_le : S.arithmetic_function_family_of_intertwining (12 + 2 * #β) ≤ G R := by
    have a : #β ≤ #((univ : Finset s) ×ˢ (univ : Finset s)) := card_le_card_of_injOn (fun b => (pp b, qq b)) (fun _ _ => by simp)
      fun b m b' m' e => by
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        exact add_left_cancel ((exists_coordinate_slice_degree_lt_three b m).symm.trans (by rw [e1, e2, exists_coordinate_slice_degree_lt_three b' m']))
    rw [card_product] at a
    have a' := a.trans (mat_101 (x := R) (cs 0) (cs 0))
    have evr_100 : 65536 ≤ exists_uniform_valuation_bound_of_is_algebraic R := h_loc_15100.trans (translated_subobject_le R)
    have blm_100 := translated_subobject_le R
    exact (iterate_ack_le_1 4 _ _).trans ((ack_le_ack (by omega) (le_trans (by omega : R + (12 + 2 * #β) ≤ 4 * exists_uniform_valuation_bound_of_is_algebraic R) ((mat_101 (a := 4) (by omega) le_rfl).trans
      ((product_coordinate_model_of_automorphic_norm hG.1 h_loc_15100).optional_place_transition 0 2)))).trans ((determinant_equations_of_local_bounds hG.1 _).trans (((product_coordinate_model_of_automorphic_norm hG.1 h_loc_15100).resolution_step_of_smooth 1).ge.trans (fin hG h_loc_15100 2))))
  have sY : ∀ b ∈ β, ∀ u : ℚ, (∃ k ≤ 80 * (Fintype.card s * Fintype.card s), (u : ℂ) = k) →
      WeightedIrreducibilityBounds (S.arithmetic_function_family_of_intertwining 12) (transfer_of_algebraic_independent_images (c b) u (Y b)) ∧ WeightedIrreducibilityBounds (S.arithmetic_function_family_of_intertwining 12) (transfer_of_algebraic_independent_images (c b) u (-Y b)) := fun b m u ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ => by
    have e : (c b : ℂ) = (∏ i, (η i : ℂ) ^ (pp b).1 i) * (∏ i, (η i : ℂ) ^ (qq b).1 i)⁻¹ := by
      simp only [c, exists_coordinate_slice_degree_lt_three b m, Pi.add_apply, zpow_add₀ (eta_pos _), prod_mul_distrib, mul_inv,
        mul_inv_cancel_left₀ (prod_ne_zero_iff.2 fun i _ => zpow_ne_zero ((pp b).1 i) (eta_pos i))]
      push_cast; rfl
    have c1 : is_dependent_over_set (S.arithmetic_function_family_of_intertwining 1) (c b : ℂ) := by rw [e]; exact exists_bounded_conjugate_cocharacter (j := 0) (hR (pp b)) (dependent_inv (hR (qq b)))
    have u1 : is_dependent_over_set (S.arithmetic_function_family_of_intertwining 1) (u : ℂ) := mul_106 ▸ o153732 (shifted_commutator_sandwich_eq_zero.trans ((mat_101 ((exists_rescaled_parameter_bounds h_loc_15100).trans (translated_subobject_le R)) (mat_101 (cs 0) (cs 0))).trans (S.optional_place_transition 0 2)))
    have mixed_anticommutator_eq_scaled_delta : WeightedIrreducibilityBounds (S.arithmetic_function_family_of_intertwining 4) (Y b) := fun p q => exists_subst_hom_preserving_constant (bounds_under_vector_action p q) (exists_bounded_conjugate_cocharacter c1 (bounds_under_vector_action q p))
    exact ⟨weighted_bounds_of_dependent_parameters cs (up c1) (up u1) fun p q => up (mixed_anticommutator_eq_scaled_delta p q), weighted_bounds_of_dependent_parameters cs (up c1) (up u1) fun p q => (congrArg _ (zero_sub _)).mp (exists_subst_hom_preserving_constant zero_dependent_over_transport (mixed_anticommutator_eq_scaled_delta p q))⟩
  clear exists_coordinate_slice_degree_lt_three
  obtain ⟨K, K', translated_coordinate_estimate, ⟨com_109, shifted_commutator_sandwich_eq_zero⟩, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison⟩ : ∃ K K' : InvolutionPreservingRepresentation s, (WeightedIrreducibilityBounds (S.arithmetic_function_family_of_intertwining (12 + 2 * #β)) K ∧ WeightedIrreducibilityBounds (S.arithmetic_function_family_of_intertwining (12 + 2 * #β)) K') ∧ (K * K' = 1 ∧ complex_matrix_condition_9 E K ∧ complex_matrix_condition_9 E K' ∧ Kᴴ * diagonal (fun p : s =>
      ∏ i, (η i : ℂ) ^ p.1 i) * K = diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) ∧
      (∀ I₁, I ⊆ I₁ → bounded_affine_hypersurface_realization.NormalizedWeightCoordinates (local_number_field_estimate A ϖ s col I₁) K K' ∧ bounded_affine_hypersurface_realization.NormalizedWeightCoordinates (local_number_field_estimate A ϖ s col I₁) K' K) ∧
      (∀ T, ((∀ b ∈ β, T * Y b = Y b * T) → T * K = K * T) ∧ ((∀ b ∈ β, T * Y b = -Y b * T) → T * K = K' * T)) ∧
      (∀ Z, K ^ 4 * Z = Z * K ^ 4 → ∀ b ∈ β, Y b * Z = Z * Y b) ∧ ∀ Z : InvolutionPreservingRepresentation s, K ^ 4 * Z = Z → K * Z = Z ∧ ∀ b ∈ β, Y b * Z = 0 := by
    have definable_coordinate_bounds := fun b m => (t.eventually_exists_algebraic_model b m).1
    clear y2 length_sq_le
    replace x1 := fun b m => (x1 b m).2.2
    clear t
    induction β using Finset.induction with
    | empty => exact ⟨1, 1, ⟨exists_bounded_homogeneous_matrix, exists_bounded_homogeneous_matrix⟩, ⟨by simp, h_loc_19584, h_loc_19584, by simp⟩, by simp [bounded_affine_hypersurface_realization.NormalizedWeightCoordinates], by simp⟩
    | insert b β n ih =>
      simp only [forall_mem_insert] at c0 x1 deformed_anticommutator cubic_parameter_bound h_le_4472 definable_coordinate_bounds sY ⊢
      obtain ⟨G, G', integral_and_residue_independent, ⟨symmetric_shear_conjugation, g1, g2, lift_compatibility_of_intertwining⟩, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups, continuous_polynomial_of_lie_reduction⟩ := ih c0.2 deformed_anticommutator.2 cubic_parameter_bound.2 h_le_4472.2
        (fun a m a' m' => derivation_expansion_with_integral_remainder a (mem_insert_of_mem m) a' (mem_insert_of_mem m')) sY.2 definable_coordinate_bounds.2 x1.2
      have cg : Commute (Y b) G := (polynomial_bound_of_joint_filtration _).1 fun a m => derivation_expansion_with_integral_remainder b (mem_insert_self _ _) a (mem_insert_of_mem m) fun e => n (e ▸ m)
      obtain ⟨u, u0, u1, mem_subfield_of_algebraic_sequence⟩ := exists_rational_commuting_parameter c0.1 h_le_4472.1 symmetric_shear_conjugation cg
      have i := transfer_mul_neg_eq_one c0.1 h_le_4472.1 u
      have block_matrix_complexity_bound : (c b : ℂ) ∈ E := by simp only [c]; push_cast; exact inv_mem (prod_mem fun i _ => zpow_mem (hη i).1 _)
      have successor_subspace : (u : ℂ) ∈ E := SubfieldClass.ratCast_mem E u
      have exists_kernel_vector_detecting_rows : ∀ Y : InvolutionPreservingRepresentation s, complex_matrix_condition_9 E Y → complex_matrix_condition_9 E (transfer_of_algebraic_independent_images (c b) u Y) := fun Y a p q => add_mem (h_loc_19584 p q) (mul_mem (div_mem
        (mul_mem (ofNat_mem E 2) successor_subspace) (add_mem (one_mem _) (mul_mem block_matrix_complexity_bound (pow_mem successor_subspace 2)))) (add_mem (a p q) (mul_mem successor_subspace (analytic_condition_on_extension a a p q))))
      have specialized_y_eq_d : complex_matrix_condition_9 E (Y b) := fun p q => sub_mem (coordinate_action_field_condition E p q) (mul_mem block_matrix_complexity_bound (coordinate_action_field_condition E q p))
      have c1 : Commute G (transfer_of_algebraic_independent_images (c b) u (Y b)) := transfer_intertwines u cg.symm
      have c2 : G' * transfer_of_algebraic_independent_images (c b) u (-Y b) = transfer_of_algebraic_independent_images (c b) u (-Y b) * G' := transfer_intertwines u (by
        rw [← mul_one (G' * _), ← symmetric_shear_conjugation, ← mul_assoc, mul_assoc G', cg.neg_left.eq, ← mul_assoc, mul_eq_one_comm.1 symmetric_shear_conjugation, one_mul])
      refine ⟨G * transfer_of_algebraic_independent_images (c b) u (Y b), transfer_of_algebraic_independent_images (c b) u (-Y b) * G', by
        rw [card_insert_of_notMem n]
        exact ⟨weighted_bounds_mul_1 cs integral_and_residue_independent.1 fun p q => up ((sY.1 u u0).1 p q) le_self_add, weighted_bounds_mul_1 cs (fun p q => up ((sY.1 u u0).2 p q) le_self_add) integral_and_residue_independent.2⟩,
        ⟨by rw [mul_assoc, ← mul_assoc _ _ G', i, one_mul, symmetric_shear_conjugation], analytic_condition_on_extension g1 (exists_kernel_vector_detecting_rows _ specialized_y_eq_d),
        analytic_condition_on_extension (exists_kernel_vector_detecting_rows _ fun p q => neg_mem (specialized_y_eq_d p q)) g2, ?_⟩, fun I₁ l => ?_, fun T => ⟨fun a => ?_, fun a => ?_⟩, fun Z e => ?_, fun Z e => ?_⟩
      · have a := transpose_action_diagonal (A := A) (ϖ := ϖ) (s := s) (col := col) (v := b) eta_pos
        have a' := congrArg transpose a
        rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose] at a'
        have z : ∏ i, (η i : ℂ) ^ b i ≠ 0 := prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (eta_pos i)
        rw [conjTranspose_mul, mul_assoc _ Gᴴ, mul_assoc, ← mul_assoc _ G, lift_compatibility_of_intertwining, ← mul_assoc,
          show (transfer_of_algebraic_independent_images (c b) u (Y b))ᴴ = transfer_of_algebraic_independent_images (c b) u (Y b)ᴴ by simp [transfer_of_algebraic_independent_images], ← transfer_intertwines (Y := -Y b) u (by
            simp [Y, c, mul_sub, sub_mul, a, a', smul_smul, z, coordinate_action_adjoint_eq_transpose, show (complex_vector_action A ϖ s col b)ᵀᴴ = complex_vector_action A ϖ s col b by rw [← coordinate_action_adjoint_eq_transpose, conjTranspose_conjTranspose]]), mul_assoc,
          mul_eq_one_comm.1 i, mul_one]
      · have a := normalized_weights_shift c0.1 (w.exists_simple_lie_retract _ (variable_mem_neg_weight (definable_coordinate_bounds.1.mono l))) (w.exists_simple_lie_retract _ (w.transpose_action_mem_lattice (definable_coordinate_bounds.1.mono l))) x1.1 cubic_parameter_bound.1 deformed_anticommutator.1 u
        exact ⟨(level_subgroup_of_matrix_and_polynomial I₁ l).1.mul a.1, a.2.mul (level_subgroup_of_matrix_and_polynomial I₁ l).2⟩
      · rw [← mul_assoc, (polynomial_bound_of_joint_filtration T).1 a.2, mul_assoc, transfer_intertwines u a.1, mul_assoc]
      · rw [← mul_assoc, (polynomial_bound_of_joint_filtration T).2 a.2, mul_assoc, transfer_intertwines u a.1, ← mul_assoc, c2]
      · refine ⟨u1 Z e, determinant_bounds_of_local_subgroups Z (((IsUnit.of_mul_eq_one _ i).pow 4).mul_right_cancel ?_)⟩
        rwa [mul_assoc, mul_assoc, (Commute.pow_right (transfer_intertwines u (u1 Z e).symm) 4).eq, ← mul_assoc, ← c1.mul_pow]
      · have a : transfer_of_algebraic_independent_images (c b) u (Y b) * Z = Z := by simp [transfer_of_algebraic_independent_images, add_mul, mul_assoc, mem_subfield_of_algebraic_sequence Z e]
        have := continuous_polynomial_of_lie_reduction Z (by simpa only [c1.mul_pow, pow_succ (transfer_of_algebraic_independent_images (c b) u (Y b)), pow_zero, one_mul, mul_assoc, a] using e)
        exact ⟨by rw [mul_assoc, a, this.1], mem_subfield_of_algebraic_sequence Z e, this.2⟩
  have h_loc_20332 := mul_eq_one_comm.1 com_109
  have integer_matrix_certificate_spec : ∀ i π, valuation_bound_weighted_family (bounded_lattice_pairs_of_mem s (I' i) π) * K = K' * valuation_bound_weighted_family (bounded_lattice_pairs_of_mem s (I' i) π) ∧ valuation_bound_weighted_family (bounded_lattice_pairs_of_mem s (I' i) π) * K' = K * valuation_bound_weighted_family (bounded_lattice_pairs_of_mem s (I' i) π) := fun i π => by
    refine (fun a => ⟨a, ?_⟩) ((ad_mul_vec_eq_inclusion_mul_ad_mul_projection _).2 fun b m => ?_)
    swap
    · rw [← one_mul (_ * K'), ← com_109, mul_assoc, ← mul_assoc K', ← a, mul_assoc _ K, com_109, mul_one]
    · have a := (t.eventually_exists_algebraic_model b m).2.2.1 i
      have a' : Odd (sum_109 (I' i) (-b)) := by simpa [sum_109] using a
      simp only [Y, w.IntegralMatrixLift, mul_sub, mul_smul_comm, weighted_family_product_bound, a.neg_one_zpow, a'.neg_one_zpow, neg_mul, sub_mul, smul_mul_assoc]
      module
  have tt : ∀ U V : Finset s, valuation_bound_weighted_family U * valuation_bound_weighted_family V = valuation_bound_weighted_family V * valuation_bound_weighted_family U := fun _ _ => exists_continuous_polynomial_divided_difference _ _
  have sq : ∀ b ∈ β, (-c b : ℂ) ≠ 0 := fun b m => neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (c0 b m).ne')
  refine ⟨K, K', fun p q => is_dependent_over_set_mono_1 (translated_coordinate_estimate.1 p q) length_sq_le, fun p q => is_dependent_over_set_mono_1 (translated_coordinate_estimate.2 p q) length_sq_le, fun I₁ l => ⟨⟨com_109, shifted_commutator_sandwich_eq_zero⟩, fun σ => ((ad_mul_vec_eq_inclusion_mul_ad_mul_projection _).1 fun b m => ?_).symm, fun X m => ⟨(mul_106 I₁ l).1 X m, (mul_106 I₁ l).2 X m⟩⟩,
    fun C h => (ad_mul_vec_eq_inclusion_mul_ad_mul_projection C).1 fun b m => h _ (sub_mem (variable_mem_neg_weight (t.eventually_exists_algebraic_model b m).1) (Submodule.smul_mem _ _ (w.transpose_action_mem_lattice (t.eventually_exists_algebraic_model b m).1))),
    fun σ Z m pp a0 a1 => Matrix.ext fun p q => by_contra fun n => ?_, fun _ tb => ⟨?_, fun V hV => ?_⟩⟩
  · have k : ∀ b : coefficient_family_condition_1 r, b ⬝ᵥ μ σ = 0 → Commute (complex_vector_action A ϖ s col b) (coefficient_bound_of_algebraic_independence fun p : s => p.1 ⬝ᵥ μ σ) := fun b e =>
      sub_eq_zero.1 ((action_eigenvector _).trans (by rw [e, zero_smul]))
    have e := (t.eventually_exists_algebraic_model b m).2.1 _ ⟨σ, rfl⟩
    simp only [Y, w.IntegralMatrixLift]
    exact ((k b e).sub_left (((k _ (by simp [e])).smul_left _).smul_left _)).symm
  · have e := scaled_product_le_scaled_sq Z (exists_admissible_scale_index com_109 (integer_matrix_certificate_spec 0 _) (integer_matrix_certificate_spec 1 _) (tt _ _) (weight_involution_sq _) (weight_involution_sq _) a0 a1)
    rw [mul_assoc K', (ad_mul_vec_eq_inclusion_mul_ad_mul_projection Z).1 fun b m => (e b m).symm, ← mul_assoc K', h_loc_20332, one_mul] at a1
    obtain ⟨r1, -, add_le_mul_add_div⟩ := exists_separating_difference m pp n
    obtain ⟨i, v⟩ := t.tr _ _ ⟨σ, rfl⟩ add_le_mul_add_div r1 fun b k => by
      have c1 : Z * (Y b * Y b) = Y b * Y b * Z := (Commute.mul_left (e b k) (e b k)).symm
      rw [y2 b k, mul_smul_comm, smul_mul_assoc] at c1
      have c2 := sq_eq_sq_iff_eq_or_eq_neg.1 (diagonal_eq_of_commute (smul_right_injective _ (sq b k) c1) n)
      have z := (t.eventually_exists_algebraic_model b k).2.1 _ ⟨σ, rfl⟩
      have curve_point_vanishing_of_fiber_hypotheses := w.pos (q.1 - p.1 + b) fun e => r1 (by rw [eq_neg_of_add_eq_zero_left e, neg_dotProduct, z, neg_zero])
      have integer_ring_criterion_of_saturation := w.pos (q.1 - p.1 + -b) fun e => r1 (by rw [add_neg_eq_zero.1 e, z])
      rw [w.sq_le_sum_norm_pow_sq, add_le_mul_add_div.1, (t.eventually_exists_algebraic_model b k).1.1] at curve_point_vanishing_of_fiber_hypotheses
      rw [w.sq_le_sum_norm_pow_sq, add_le_mul_add_div.1, (t.eventually_exists_algebraic_model b k).1.exi_106.1, mulVec_neg, dotProduct_neg] at integer_ring_criterion_of_saturation
      rw [w.bounded_polynomial_projection, ← w.det_scaled_evaluations_eq_smul] at curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation ⊢
      omega
    have := congrFun₂ (Fin.forall_fin_two (p := fun i => valuation_bound_weighted_family (bounded_lattice_pairs_of_mem s (I' i) (π i)) * Z = -(Z * valuation_bound_weighted_family (bounded_lattice_pairs_of_mem s (I' i) (π i)))).2 ⟨a0, a1⟩ i) p q
    simp only [valuation_bound_weighted_family, diagonal_mul, Matrix.neg_apply, mul_diagonal, map_mem_up_iff] at this
    rw [← sub_add_cancel q.1 p.1, sum_compl_coordinates_add] at this
    simp only [add_assoc, Int.even_add (m := sum_109 (I' i) (q.1 - p.1)), v, true_iff] at this
    refine n (?_ : Z p q = 0)
    split_ifs at this
    exacts [by linear_combination -this / 2, by linear_combination this / 2]
  · simpa only [card_even_complement] using tb.cd
  obtain ⟨π', e⟩ : ∃ π' : Fin 2 → ℤ, ∀ i, V i = bounded_lattice_pairs_of_mem s (I' i) (π' i) := (Classical.skolem (p := fun i t => V i = bounded_lattice_pairs_of_mem s (I' i) t)).1
    fun i => (hV i).elim (⟨_, ·⟩) fun e =>
    ⟨π i + 1, e.1.trans (Finset.ext fun p => by simp only [mem_compl, map_mem_up_iff]; grind)⟩
  obtain ⟨p₀, h₀⟩ : ∃ p₀ : s, ∀ p ∈ V 0, p ∉ V 1 → (∀ b ∈ β, b ⬝ᵥ wt A ϖ p = 0) → p = p₀ := by
    by_cases x : ∃ p ∈ V 0, p ∉ V 1 ∧ ∀ b ∈ β, b ⬝ᵥ wt A ϖ p = 0
    swap
    · exact ⟨⟨0, w.z.1⟩, fun p a b c => absurd ⟨p, a, b, c⟩ x⟩
    obtain ⟨q, a', b', c'⟩ := x
    refine ⟨q, fun p a b c => tb.cr.elim (fun ⟨pair_eq_code_of_equality, f1, f2⟩ => absurd ?_ b) fun f => Subtype.ext (f _ p.2 _ q.2
      (fun b m => ⟨c b m, c' b m⟩) (Fin.forall_fin_two.2 (by simp only [e, map_mem_up_iff] at a b a' b'; grind)))⟩
    have k : ∀ W : Finset s, ¬ (W = (bounded_lattice_pairs_of_mem s (I' 0) (π 0))ᶜ ∧ #W = #(bounded_lattice_pairs_of_mem s (I' 0) (π 0))) := fun W ⟨u, v⟩ => f2 (by
      rw [← card_even_complement, two_mul, ← Fintype.card_coe s, ← card_add_card_compl (bounded_lattice_pairs_of_mem s (I' 0) (π 0)), ← u, v])
    have v1 := hV 1
    simp only [← pair_eq_code_of_equality, ← f1] at v1
    exact (((hV 0).resolve_right (k _)).trans (v1.resolve_right (k _)).symm).le a
  refine le_of_eq_of_le ?_ (exi_111 _ _ (LinearMap.proj p₀) fun x a b => funext fun p => by_contra fun n => ?_)
  · rw [weighted_derivative_sequence, rank_diagonal, Fintype.card_subtype]
    simpa [-univ_eq_attach] using ((hV 0).elim (congrArg card) And.right).symm
  have pair_eq_code_of_equality : ∀ p ∉ V 0, (weighted_derivative_sequence (V 0) *ᵥ x) p = 0 := fun p h => by simp [weighted_derivative_sequence, mulVec_diagonal, h]
  generalize weighted_derivative_sequence (V 0) *ᵥ x = x at a b n pair_eq_code_of_equality
  have f1 : ∀ p ∈ V 1, ∀ q, (K' * of fun p (_ : s) => x p) p q = 0 := fun p h q => show (K' *ᵥ x) p = 0 by
    simpa [← mulVec_mulVec, weighted_derivative_sequence, mulVec_diagonal, h] using congrFun a p
  obtain ⟨symmetric_shear_conjugation, g1⟩ := connected_invariant_open_comparison (of fun p _ => x p) (fourth_power_mul_eq com_109 (integer_matrix_certificate_spec 0 (π' 0)) (integer_matrix_certificate_spec 1 (π' 1)) (tt _ _) (Matrix.ext fun p q => by
    by_cases h : p ∈ V 0 <;> simp [← e, valuation_bound_weighted_family, h, pair_eq_code_of_equality]) (Matrix.ext fun p q => by by_cases h : p ∈ V 1 <;> simp [← e, valuation_bound_weighted_family, h, f1]))
  rw [← symmetric_shear_conjugation, ← mul_assoc, h_loc_20332, one_mul] at f1
  refine n (h₀ p (by_contra fun h => n (pair_eq_code_of_equality p h)) (fun h => n (f1 p h p)) (fun b m => ?_) ▸ b)
  have := congrFun₂ ((mul_assoc (Y b) _ _).trans ((congrArg _ (g1 b m)).trans (mul_zero _))) p p
  rw [y2 b m, smul_mul_assoc, coefficient_bound_of_algebraic_independence, Matrix.smul_apply, diagonal_mul] at this
  exact_mod_cast pow_eq_zero_iff two_ne_zero |>.1 (Int.cast_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
    (sq b m))).resolve_right n))

theorem exists_bounded_degree_map (hG : domain_vector_condition F G) : sized_presentation_condition G := by
  intro r A ϖ s col E η μ w hη _ R I' π n g h_loc_15100 projective_family_weight_2 nR ⟨⟨c, _, h_loc_384⟩, ⟨m₀, h₀, e₀, s₀⟩, sep, iso⟩ cn
  have eta_pos : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  have c₀ : exi_103 A ϖ g m₀ = {0} := Finset.ext fun k => by
    have a := fun i => (s₀ i).symm.trans (adjacent_indicator_difference w c h₀ i)
    have b := a ⟨0, by omega⟩
    induction k using Fin.induction with
    | zero => simp at b; grind
    | succ i ih => have := a i; simp at this ih ⊢; grind
  have o : ∀ m a b, sum_109 I' (m + (scaled_product_le g b - scaled_product_le g a)) = sum_109 I' m := fun m a b => sum_compl_coordinates_add.trans (add_eq_left.2 (sum_eq_zero
    fun j u => partial_sum_sub_eq_zero_off_image j fun v => mem_compl.1 u (forall_mem_image (p := (· ∈ I')).2 (fun i _ => h_loc_384 i) j v)))
  have o' : ∀ m k, sum_109 I' (m + scaled_product_le g k) = sum_109 I' m := fun m k => by simpa [scaled_product_zero] using o m 0 k
  let U' : Finset s := {p | Even (sum_109 I' p.1 + π) ∧ #(exi_103 A ϖ g p) = 1}
  have mU : ∀ p, p ∈ U' ↔ Even (sum_109 I' p.1 + π) ∧ #(exi_103 A ϖ g p) = 1 := by simp [U']
  have bounded_polynomial_projection : ∀ p ∈ U', ∃ k, ∃ m ∈ s, (Even (sum_109 I' m + π) ∧ exi_103 A ϖ g m = {0}) ∧ exi_103 A ϖ g p = {k} ∧ p.1 = m + scaled_product_le g k := fun p u => by
    obtain ⟨k, e⟩ := card_eq_one.1 ((mU p).1 u).2
    exact ⟨k, _, (oscillation_fiber_eq_singleton w c p.2 e 0).1, ⟨(o _ _ _).symm ▸ ((mU p).1 u).1, (oscillation_fiber_eq_singleton w c p.2 e 0).2⟩, e, by simp [scaled_product_zero]⟩
  have pB : ∀ m ∈ s, Even (sum_109 I' m + π) → exi_103 A ϖ g m = {0} → weighted_derivative_sequence U' * pair_indexed_matrix s g m = pair_indexed_matrix s g m := fun m a b e => Matrix.ext fun p k => by
    rw [weighted_derivative_sequence, diagonal_mul, pair_indexed_matrix, of_apply]
    by_cases q : p.1 = m + scaled_product_le g k
    · rw [if_pos ((mU p).2 (by rw [q, o', (polynomial_sum_range_bound w c a e k).2]; exact ⟨b, rfl⟩)), one_mul]
    · rw [if_neg q, mul_zero]
  have bounded_weighted_family_estimate : ∀ C, FilteredCoefficientConditions (local_number_field_estimate A ϖ s col (univ.image g)) C → ∀ p q, C p q ≠ 0 → exi_103 A ϖ g p = exi_103 A ϖ g q := fun C k p q z =>
    oscillation_bound_congr fun i => (w.weight_eq_of_entry_ne_zero (k _ (coordinates_mem_of_support (w.projector_single_of_mem (mem_image_of_mem g (mem_univ i))).2)) z).1
  have h_loc_11205 : FilteredCoefficientConditions (local_number_field_estimate A ϖ s col (univ.image g)) (weighted_derivative_sequence U') := coefficient_conditions_image w fun a b ne => (diagonal_intertwining fun p q e => by
    have := (differential_valuation_family_mono w c p.2 ne).1 (e ▸ q.2)
    simp only [mU, e, o, index_set_erase_insert w c p.2 ne (e ▸ q.2), card_insert_of_notMem (mt mem_of_mem_erase this.2), card_erase_add_one this.1]).symm
  let u : Fin (n + 1) → s := fun k => ⟨_, (polynomial_sum_range_bound w c h₀ c₀ k).1⟩
  have block_diagonal_adjoint : ∀ x : InvolutionPreservingRepresentation s, x.submatrix u u = (pair_indexed_matrix s g m₀)ᵀ * x * pair_indexed_matrix s g m₀ := fun x => Matrix.ext fun a b =>
    ((mul_pair_indexed_matrix_apply w c h₀ c₀ _ a b).trans ((congrFun₂ (transpose_mul xᵀ _) a _).symm.trans (mul_pair_indexed_matrix_apply w c h₀ c₀ _ _ a))).symm
  refine ⟨U', (and_iff_right_of_imp fun k₀ => ⟨⟨fun p a => map_mem_up_iff.2 ((mU p).1 a).1, h_loc_11205, fun C k => exists_field_containing_roots fun p q z => ?_, fun X m z => ?_⟩, fun σ C k =>
    exists_field_containing_roots fun p q z => ?_, k₀.imp fun _ => And.right⟩).2 ⟨bounded_affine_hypersurface_realization.ZeroFreePolydisc A ϖ s g (of fun a b => .X (u a, u b)), fun p q => ?_, ?_⟩⟩
  · have a := fun j m => (w.weight_eq_of_entry_ne_zero (k _ (coordinates_mem_of_support (w.projector_single_of_mem (i := j) m).2)) z).1
    have := sep _ p.2 _ q.2 a
    simp only [mU, oscillation_bound_congr fun i => a _ (h_loc_384 i)]
    grind
  · refine (((w.cont_diff_at_smul_fderiv_apply cn).min (_ ⊓ LinearMap.ker (LinearMap.mulRight ℂ (weighted_derivative_sequence U'))) inf_le_left fun Y a Z b => ⟨w.exists_simple_lie_retract Y a Z b.1, ?_⟩).resolve_right
      fun e => ?_).le ⟨m, z⟩
    · show (Y * Z - Z * Y) * weighted_derivative_sequence U' = 0
      rw [sub_mul, mul_assoc, mul_assoc, ← h_loc_11205 Y a, ← mul_assoc Z, show Z * weighted_derivative_sequence U' = 0 from b.2, mul_zero, zero_mul, sub_zero]
    · have := congrFun₂ (e.ge (coordinates_mem_of_support (w.projector_single_of_mem (mem_image_of_mem g (mem_univ ⟨0, by omega⟩))).2)).2 ⟨m₀, h₀⟩ ⟨m₀, h₀⟩
      simp [basis_action_eq_diagonal, weighted_derivative_sequence, mU, e₀, c₀, s₀ _] at this
  · simp only [weighted_derivative_sequence, mul_diagonal, diagonal_mul, mul_ne_zero_iff, ite_ne_right_iff] at z
    obtain ⟨⟨shifted_commutator_sandwich_eq_zero, m, a1, a2, a3, le_one_sub_inv_mul⟩, l, m', evr_100, blm_100, def_100, par_102⟩ := And.intro (bounded_polynomial_projection p z.1.1.1) (bounded_polynomial_projection q z.2.1)
    have st : ∀ m ∈ s, exi_103 A ϖ g m = {0} → Std A ϖ g 0 m := fun m a e i => by simp [adjacent_indicator_difference w c a, e]
    simp only [le_one_sub_inv_mul, par_102, add_dotProduct, singleton_injective (a3.symm.trans ((bounded_weighted_family_estimate C k p q z.1.2).trans def_100)),
      iso _ ⟨σ, rfl⟩ m a1 m' evr_100 a2.1 blm_100.1 (st m a1 a2.2) (st m' evr_100 blm_100.2)]
  · rw [bounded_affine_hypersurface_realization.ZeroFreePolydisc, of_apply, exi_136]
    split_ifs
    · exact polynomial_expression_bound_variable_matrix (S := product_coordinate_model_of_automorphic_norm hG.1 h_loc_15100) (((Fintype.card_prod _ _).trans (by rw [Fintype.card_coe])).trans_le ((mat_101 projective_family_weight_2 projective_family_weight_2).trans
        ((product_coordinate_model_of_automorphic_norm hG.1 h_loc_15100).optional_place_transition 0 1))) (((Fintype.card_fin _).trans_le (card_le_univ _)).trans ((Fintype.card_fin _).trans_le
        (le_trans (show n + 1 ≤ exists_uniform_valuation_bound_of_is_algebraic R by nlinarith [reduced_gram_coordinate_bound R]) ((product_coordinate_model_of_automorphic_norm hG.1 h_loc_15100).optional_place_transition 0 1)))) (fun a b => (u (orderEmbOfFin _ rfl a), u (orderEmbOfFin _ ‹_› b)))
        (fin hG h_loc_15100 4)
    all_goals exact ⟨by simp, by simp⟩
  intro G
  have h_loc_16674 : ∀ x, G x = bounded_affine_hypersurface_realization.ZeroFreePolydisc A ϖ s g (x.submatrix u u) := fun x => Matrix.ext fun p q => by
    simp only [G, bounded_affine_hypersurface_realization.ZeroFreePolydisc, map_apply, of_apply]
    split_ifs
    · refine (map_matrix_coefficient (MvPolynomial.aeval (R := ℤ) fun i : s × s => x i.1 i.2).toRingHom _ _ _).trans ?_
      congr 1
      ext a b
      simp
    · exact map_zero _
  simp only [h_loc_16674]
  refine ⟨by rw [block_diagonal_adjoint, Matrix.mul_one, transpose_pair_matrix_mul_self w c h₀ c₀, polydisc_one w c], fun x x1 deformed_anticommutator cubic_parameter_bound delta_le_initial_mul_pow_two => ?_⟩
  have h_mem_1595 : ∀ m ∈ s, Even (sum_109 I' m + π) → exi_103 A ϖ g m = {0} → x * pair_indexed_matrix s g m = pair_indexed_matrix s g m * x.submatrix u u := fun m a b e => by
    have t := congrArg transpose (pB _ h₀ e₀ c₀)
    rw [transpose_mul, weighted_derivative_sequence, diagonal_transpose] at t
    have := congrArg (· * pair_indexed_matrix s g m₀) (deformed_anticommutator (pair_indexed_matrix s g m * (pair_indexed_matrix s g m₀)ᵀ) (coefficient_conditions_image w fun a' b' ne => by
      rw [← Matrix.mul_assoc, mul_pair_matrix_eq_mul_single w c a e ne, Matrix.mul_assoc, ← transpose_scale_dominates, ← transpose_mul, mul_pair_matrix_eq_mul_single w c h₀ c₀ ne.symm, transpose_mul,
        transpose_single, Matrix.mul_assoc]))
    rw [← Matrix.mul_assoc (weighted_derivative_sequence U'), pB m a b e, Matrix.mul_assoc (pair_indexed_matrix s g m), weighted_derivative_sequence, t] at this
    simpa only [block_diagonal_adjoint, Matrix.mul_assoc, transpose_pair_matrix_mul_self w c h₀ c₀, Matrix.mul_one] using this.symm
  have d1 : (x.submatrix u u).det = 1 := by
    refine delta_le_initial_mul_pow_two _ (Set.mem_of_eq_of_mem (det_eq_prod_roots_charpoly _) (multiset_prod_mem (S := Submonoid.closure _) _
      fun t a => Submonoid.subset_closure ?_)) ?_
    · obtain ⟨v, v0, v1⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ t).symm.trans (Polynomial.isRoot_of_mem_roots a))
      refine fun k => v0 ?_
      rw [← one_mulVec v, ← transpose_pair_matrix_mul_self w c h₀ c₀, ← mulVec_mulVec, mulVec_injective_iff_isUnit.2 k (a₁ := pair_indexed_matrix s g m₀ *ᵥ v) (a₂ := 0) (by
        rw [mulVec_mulVec, Matrix.sub_mul, h_mem_1595 _ h₀ e₀ c₀, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
          smul_eq_mul_diagonal, ← Matrix.mul_sub, ← mulVec_mulVec, mulVec_zero]
        exact (congrArg _ v1).trans (mulVec_zero _)), mulVec_zero]
    let M := {p : s // Even (sum_109 I' p.1 + π) ∧ exi_103 A ϖ g p = {0}}
    let e : Fin (n + 1) × M → {p : s // Even (sum_109 I' p.1 + π) ∧ #(exi_103 A ϖ g p) = 1} := fun z => ⟨⟨_, (polynomial_sum_range_bound w c z.2.1.2 z.2.2.2 z.1).1⟩,
      (o' _ _).symm ▸ z.2.2.1, congrArg card (polynomial_sum_range_bound w c z.2.1.2 z.2.2.2 z.1).2⟩
    have embed_doubled_index : ∀ (a b : M) k l, a.1.1 + scaled_product_le g k = b.1.1 + scaled_product_le g l ↔ l = k ∧ a = b := fun a b k l => ⟨fun z => by
      obtain rfl := singleton_injective ((polynomial_sum_range_bound w c a.1.2 a.2.2 k).2.symm.trans ((congrArg _ z).trans (polynomial_sum_range_bound w c b.1.2 b.2.2 l).2))
      exact ⟨rfl, Subtype.ext (Subtype.ext (add_right_cancel z))⟩, fun z => by rw [z.1, z.2]⟩
    have differential_criterion_of_chordal_bounds : ∀ p q : s, ¬ (Even (sum_109 I' q.1 + π) ∧ #(exi_103 A ϖ g q) = 1) → x p q = (1 : InvolutionPreservingRepresentation s) p q := fun p q z => by
      have := congrFun₂ (x1.trans (one_mul _).symm) p q
      rwa [weighted_derivative_sequence, ← diagonal_one, diagonal_sub, mul_diagonal, mul_diagonal, if_neg (mt (mU q).1 z), sub_zero, mul_one, mul_one] at this
    rw [twoBlockTriangular_det' x _ fun p a q b => (differential_criterion_of_chordal_bounds p q b).trans (one_apply_ne fun z => b (z ▸ a)),
      show x.toSquareBlockProp (fun p : s => ¬ (Even (sum_109 I' p.1 + π) ∧ #(exi_103 A ϖ g p) = 1)) = 1 from Matrix.ext fun p q =>
        (differential_criterion_of_chordal_bounds _ _ q.2).trans (if_congr Subtype.ext_iff.symm rfl rfl), det_one,
      mul_one, ← det_submatrix_equiv_self (Equiv.ofBijective e ⟨fun a b z => have := (embed_doubled_index _ _ _ _).1 (congrArg (·.1.1) z)
        Prod.ext this.1.symm this.2, fun p => let ⟨k, m, a1, a2, _, le_one_sub_inv_mul⟩ := bounded_polynomial_projection _ ((mU _).2 p.2)
          ⟨(k, ⟨⟨m, a1⟩, a2⟩), Subtype.ext (Subtype.ext le_one_sub_inv_mul.symm)⟩⟩)] at cubic_parameter_bound
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨#(univ : Finset M), card_pos.2 ⟨⟨⟨m₀, h₀⟩, e₀, c₀⟩, mem_univ _⟩, ?_⟩
    rw [← prod_const, ← det_blockDiagonal fun _ : M => x.submatrix u u]
    refine (congrArg det (Matrix.ext fun a b => Eq.trans ?_ ((congrFun₂ (h_mem_1595 _ b.2.1.2 b.2.2.1 b.2.2.2) (e a).1 b.1).symm.trans
      (mul_pair_indexed_matrix_apply w c b.2.1.2 b.2.2.2 x _ b.1)))).trans cubic_parameter_bound
    simp [mul_apply, pair_indexed_matrix, e, embed_doubled_index, ite_and, blockDiagonal_apply]
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := exists_intertwining_pair_matrix w c eta_pos m₀ _ d1
  refine ⟨Matrix.ext fun p q => ?_, p2, projection_eq_of_bracket_eq_zero, fun y e => transpose_mul_form_eq_form_mul _ ?_⟩
  · rw [weighted_derivative_sequence, mul_diagonal, mul_diagonal]
    split_ifs with a
    · obtain ⟨k, m, a1, a2, -, le_one_sub_inv_mul⟩ := bounded_polynomial_projection q a
      rw [show q = ⟨_, (polynomial_sum_range_bound w c a1 a2.2 k).1⟩ from Subtype.ext le_one_sub_inv_mul, ← mul_pair_indexed_matrix_apply w c a1 a2.2 x, ← mul_pair_indexed_matrix_apply w c a1 a2.2 (bounded_affine_hypersurface_realization.ZeroFreePolydisc A ϖ s g _),
        p1 m a1 a2.2, h_mem_1595 m a1 a2.1 a2.2]
    · simp
  have hB : (pair_indexed_matrix s g m₀ * diagonal fun k => ∏ i, (η i : ℂ) ^ (m₀ + scaled_product_le g k) i) = (diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) *
      pair_indexed_matrix s g m₀ := Matrix.ext fun p k => by
    simp only [mul_diagonal, diagonal_mul, pair_indexed_matrix, of_apply]
    split_ifs with a <;> simp [*]
  rw [transpose_submatrix, block_diagonal_adjoint yᵀ, Matrix.mul_assoc _ (pair_indexed_matrix s g m₀), hB, Matrix.mul_assoc, Matrix.mul_assoc _ (pair_indexed_matrix s g m₀),
    ← h_mem_1595 _ h₀ e₀ c₀, Matrix.mul_assoc, ← Matrix.mul_assoc yᵀ, ← Matrix.mul_assoc (yᵀ * _), e, ← hB, ← Matrix.mul_assoc,
    transpose_pair_matrix_mul_self w c h₀ c₀, Matrix.one_mul]
end PolynomialMethods.prime_finset_condition_6.mv_polynomial_derivative_bound
