import P.EventuallyReduceMulSpanPow_M52378

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.BoundedArithmeticTheta
open Matrix Finset valuative_approximation RootCorootAxioms
open L (SurjectiveParabolicLieEndomorphism ad_mul_vec_eq_neg_swap ad_mul_vec_eq_commutator ad_neg_2 ad_smul_of_comm_ring scaled_pairing_comm ad_skew_adjoint)

theorem field_tower_derivation_property_of_uniformity {ι : Type} [Fintype ι] (x : ι → ℝ) {s : ℝ} (h : 1 ≤ s) :
    ∃ k ≤ Fintype.card ι, ∀ i, s ^ 3 ^ k < x i → (s ^ 3 ^ k) ^ 3 ≤ x i := by
  by_contra! w
  choose f a b using fun k : Fin (Fintype.card ι + 1) => w k k.is_le
  have : ∀ k k', k < k' → f k ≠ f k' := fun k k' l e => ((b k).trans_le ((pow_mul s _ 3).ge.trans
    (pow_le_pow_right₀ h (Nat.pow_le_pow_right three_pos (show k + 1 ≤ k'.1 from l))))).not_gt (e ▸ a k')
  simpa using Fintype.card_le_of_injective f fun k k' e => le_antisymm (not_lt.1 fun l => this _ _ l e.symm)
    (not_lt.1 fun l => this _ _ l e)
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] {v : Val K} {T W : Submodule K (complex_coordinate_condition n K)} {R : EquivariantProjection L T} {e p : transform_compatible n K}
  {s x y : complex_coordinate_condition n K} {k β δ : Fin R.m} {r t : ℝ} {g : GL (Fin n) K}
def sum_sq_norm_inner_matrix_mul_vec_eq (v : Val K) (y : complex_coordinate_condition n K) : ℝ := ⨆ i, v.ν (y i)
theorem normalized_form_apply : 0 ≤ sum_sq_norm_inner_matrix_mul_vec_eq v y := Real.iSup_nonneg fun _ => v.ν.nonneg _
theorem factorial_arithmetic_family : Ari_100 v (sum_sq_norm_inner_matrix_mul_vec_eq v y) y := le_ciSup (f := fun i => v.ν (y i)) (Finite.bddAbove_range _)
theorem factorial_exp_bound_le_log_sum (h : Ari_100 v r y) (p : 0 ≤ r) : sum_sq_norm_inner_matrix_mul_vec_eq v y ≤ r := Real.iSup_le h p
theorem factorial_bound_smul (c : K) : sum_sq_norm_inner_matrix_mul_vec_eq v (c • y) = v.ν c * sum_sq_norm_inner_matrix_mul_vec_eq v y := by
  simp only [sum_sq_norm_inner_matrix_mul_vec_eq, Pi.smul_apply, smul_eq_mul, map_mul, Real.mul_iSup_of_nonneg (v.ν.nonneg c)]
theorem coordinate_bound_pos_and_attained (h : y ≠ 0) : 0 < sum_sq_norm_inner_matrix_mul_vec_eq v y := let ⟨i, o⟩ := Function.ne_iff.1 h; (v.ν.pos o).trans_le (factorial_arithmetic_family i)
theorem adjoint_norm_le_product : sum_sq_norm_inner_matrix_mul_vec_eq v (ad L K x *ᵥ y) ≤ sum_sq_norm_inner_matrix_mul_vec_eq v x * sum_sq_norm_inner_matrix_mul_vec_eq v y := factorial_exp_bound_le_log_sum (SeparatingLevelCoordinates.exi_110 (fun i j => by
  rw [ad, Matrix.sum_apply]
  exact log_sum_le_weighted_fibre_sum _ normalized_form_apply fun k _ => (map_mul v.ν _ _).trans_le ((mul_le_of_le_one_right (v.ν.nonneg _)
    (ModularMatrix_2.separating_coordinates_int_matrix (L.c k) i j)).trans (factorial_arithmetic_family k))) factorial_arithmetic_family normalized_form_apply normalized_form_apply) (mul_nonneg normalized_form_apply normalized_form_apply)
theorem factorial_exp_bound_prod (h : ∀ j k, v.ν (x j) * v.ν (y k) ≤ r) (p : 0 ≤ r) : sum_sq_norm_inner_matrix_mul_vec_eq v x * sum_sq_norm_inner_matrix_mul_vec_eq v y ≤ r := by
  rw [sum_sq_norm_inner_matrix_mul_vec_eq, Real.iSup_mul_of_nonneg normalized_form_apply]
  exact Real.iSup_le (fun j => by rw [sum_sq_norm_inner_matrix_mul_vec_eq, Real.mul_iSup_of_nonneg (v.ν.nonneg _)]; exact Real.iSup_le (h j) p) p
theorem exists_uniform_power_bound_1 (m : s ∈ T) (k : Fin R.m) : v.ν (R.α k s) ≤ sum_sq_norm_inner_matrix_mul_vec_eq v s := le_of_mul_le_mul_right (by
  rw [← factorial_bound_smul, ← ((R.isolate_weight_component s m).2 k).1]; exact adjoint_norm_le_product) (coordinate_bound_pos_and_attained (R.proj_comp_smul_add k).1)
theorem arithmetic_family_sum {ι : Type} (S : Finset ι) {f : ι → complex_coordinate_condition n K} (p : 0 ≤ r) (h : ∀ i ∈ S, Ari_100 v r (f i)) : Ari_100 v r (∑ i ∈ S, f i) :=
  fun j => by rw [Finset.sum_apply]; exact log_sum_le_weighted_fibre_sum _ p fun i m => h i m j
theorem arithmetic_family_sub_sum_projections (b : ∀ k, SeparatingLevelCoordinates v r (R.π k)) (p : 1 ≤ r) (q : 0 ≤ t) (h : Ari_100 v t y) : Ari_100 v (r * t) (y - ∑ k, R.π k *ᵥ y) :=
  arithmetic_family_sub_2 (monomial_circuit_antitone h (le_mul_of_one_le_left q p)) (arithmetic_family_sum _ (by positivity) fun k _ => (b k).exi_110 h (by positivity) q)
theorem group_preserves_bilinear_form (m : g ∈ G L K) (x y : complex_coordinate_condition n K) : (g.1 *ᵥ x) ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ g.1 *ᵥ y = x ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ y := by
  rw [← vecMul_transpose g.1 x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, (Adj_101.mem_weight_space_iff.1 m).1.scaled_mul_mem_filtration g.mul_inv]
def IsScaledOrthogonalProjection (W : Submodule K (complex_coordinate_condition n K)) (p : transform_compatible n K) : Prop := (∀ y, p *ᵥ y ∈ W) ∧ ∀ y ∈ W, p *ᵥ y = y
theorem IsScaledOrthogonalProjection.exists_alg_equiv_of_fixed_values (h : IsScaledOrthogonalProjection W p) (m : g ∈ lie_subspace_stabilizer L W) (a : ∀ y ∈ W, ad L K x *ᵥ y ∈ W) :
    (ad L K (g.1 *ᵥ x) * p).trace = (ad L K x * p).trace := by
  have b : p * (g⁻¹.1 * p * g.1) = g⁻¹.1 * p * g.1 := matrix_ext_of_eval_eq fun y => by
    simp only [← mulVec_mulVec]; exact h.2 _ (m.2.2 _ (h.1 _))
  have c : g⁻¹.1 * p * g.1 * (ad L K x * p) = ad L K x * p := matrix_ext_of_eval_eq fun y => by
    simp only [← mulVec_mulVec]; rw [h.2 (g.1 *ᵥ _) (m.2.1 _ (a _ (h.1 y))), exists_uniform_adjoint_residual_bound]
  rw [(Adj_101.mem_weight_space_iff.1 m.1).1.adjoint_matrix_eq g.mul_inv, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc, ← b, ← mul_assoc, trace_mul_comm, c]
theorem IsScaledOrthogonalProjection.exists_integral_commutator_expansion (h : IsScaledOrthogonalProjection W p) (a : ∀ w ∈ W, ad L K x *ᵥ w ∈ W) (b : ∀ w ∈ W, ad L K y *ᵥ w ∈ W) :
    (ad L K (ad L K x *ᵥ y) * p).trace = 0 := by
  have c : ∀ x y, (∀ w ∈ W, ad L K y *ᵥ w ∈ W) → ad L K x * ad L K y * p = ad L K x * p * (ad L K y * p) := fun x y b =>
    matrix_ext_of_eval_eq fun w => by simp only [← mulVec_mulVec]; rw [h.2 _ (b _ (h.1 w))]
  rw [ad_mul_vec_eq_commutator, sub_mul, trace_sub, c x y b, c y x a, trace_mul_comm, sub_self]
variable [CharZero K]
theorem exists_integral_regular_representation (k : Fin R.m) (a b : complex_coordinate_condition n K) : (R.π (R.polynomial_family_relation_of_det_bound k) *ᵥ a) ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ b = a ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ R.π k *ᵥ b := by
  rw [mulVec_mulVec, ← transpose_intertwines_killing_form, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
theorem weight_le_of_projection_ne_zero (m : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, R.α k s = u k) {i : ℤ} (a : y ∈ lo L s i) (o : R.π k *ᵥ y ≠ 0) : u k ≤ i :=
  not_lt.1 fun l => o (le_mul_of_difference_bound (LinearMap.ker (R.π k).mulVecLin) (fun _ b _ c => projection_vanishes_on_other_weight R k m c fun z =>
    (b.trans_lt l).ne' (Int.cast_injective ((q k).symm.trans z))) a)
theorem coordinate_eq_zero_of_single_mem_span (d : (scaled_mul_mem_filtration L K).det ≠ 0) (m : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, R.α k s = u k)
    (a : ∀ x ∈ lo L s 0, x ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ y = 0) : y ∈ lo L s (-1) := by
  have z : ∀ w, (∀ x, x ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ w = 0) → w = 0 := fun w h => eq_zero_of_mulVec_eq_zero d (dotProduct_eq_zero_iff.1 fun x =>
    (dotProduct_comm _ _).trans (h x))
  refine pow_mul_mem_of_span_mul_le R _ ((congrArg (· ∈ lo L s (-1)) (z _ fun x => ?_)).mpr (zero_mem _)) fun k o => mem_lo_of_mem_wt_of_le (not_lt.1 fun l => o (z _ fun x => ?_)) (siegel_geometry_of_local_estimates R m (q k))
  · have := a _ (mem_lo_of_mem_wt_of_le le_rfl (wei_121 R m (R.dec x).1))
    rwa [sub_dotProduct, sum_dotProduct, ← (Function.Involutive.bijective (derivation_transform_involutive R)).sum_comp, sum_congr rfl fun k _ => exists_integral_regular_representation k x y,
      ← dotProduct_sum, ← mulVec_sum, ← dotProduct_sub, ← mulVec_sub] at this
  · obtain ⟨c, w⟩ := exists_smul_eq_projection R (R.polynomial_family_relation_of_det_bound k) x
    rw [← exists_integral_regular_representation, ← w]
    exact a _ (Submodule.smul_mem _ _ (mem_lo_of_mem_wt_of_le (j := -u k) (by omega) (siegel_geometry_of_local_estimates R m (by rw [((R.isolate_weight_component s m).2 k).2, q, Int.cast_neg]))))
def transfer_of_algebraic_independent_images (R : EquivariantProjection L T) (k : Fin R.m) : K := R.z (R.polynomial_family_relation_of_det_bound k) ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ R.z k
omit [CharZero K] in
theorem dot_product_ad_eq (k : Fin R.m) (y : complex_coordinate_condition n K) : R.c k ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ y = R.z (R.polynomial_family_relation_of_det_bound k) ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ ad L K y *ᵥ R.z k := by
  rw [EquivariantProjection.c, ad_skew_adjoint, ad_mul_vec_eq_neg_swap, mulVec_neg, dotProduct_neg, neg_neg]
theorem pairing_eq_mul_trace_ad (k : Fin R.m) (y : complex_coordinate_condition n K) : R.c k ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ y = transfer_of_algebraic_independent_images R k * (ad L K y * R.π k).trace := by
  have : transfer_of_algebraic_independent_images R k • R.π k = vecMulVec (R.z k) (R.z (R.polynomial_family_relation_of_det_bound k) ᵥ* scaled_mul_mem_filtration L K) := matrix_ext_of_eval_eq fun w => by
    obtain ⟨c, q⟩ := exists_smul_eq_projection R k w
    rw [vecMulVec_mulVec, ← dotProduct_mulVec, ← (R.proj_comp_smul_add (R.polynomial_family_relation_of_det_bound k)).2.1, exists_integral_regular_representation, smul_mulVec, ← q, mulVec_smul, dotProduct_smul, smul_smul,
      op_smul_eq_smul, smul_eq_mul, mul_comm, transfer_of_algebraic_independent_images]
  rw [← smul_eq_mul, ← trace_smul, ← mul_smul_comm, this, mul_vecMulVec, trace_vecMulVec, dotProduct_comm (_ *ᵥ _),
    ← dotProduct_mulVec, dot_product_ad_eq]
theorem exists_polynomial_circuit_coefficients (a : ∀ s ∈ T, R.α k s = 0) : False := two_ne_zero ((exists_rescaled_parameter_bounds R k).symm.trans (a _ (eq_zero_of_forall_lie_eq_zero R k)))
theorem weight_coordinate_add (a : ∀ s ∈ T, R.α δ s = R.α k s + R.α β s) (j : Fin R.m) : R.A j δ = R.A j k + R.A j β :=
  Int.cast_injective (α := K) (by rw [Int.cast_add, ← isa_101, ← isa_101, ← isa_101, a _ (eq_zero_of_forall_lie_eq_zero R j)])
variable (h : IrreducibleChartCriterion R e)
include h
theorem IrreducibleChartCriterion.root_pairing_trichotomy_2 (w : e *ᵥ R.z β = R.z β) (k : Fin R.m) :
    (k = β ∧ R.A β k = 2) ∨ (k = R.polynomial_family_relation_of_det_bound β ∧ R.A β k = -2) ∨ (-1 ≤ R.A β k ∧ R.A β k ≤ 1 ∧ β ≠ k ∧ β ≠ R.polynomial_family_relation_of_det_bound k) := by
  obtain rfl | d := eq_or_ne k β
  · exact .inl ⟨rfl, (R.co k).2.1⟩
  obtain rfl | d' := eq_or_ne k (R.polynomial_family_relation_of_det_bound β)
  · exact .inr (.inl ⟨rfl, by rw [(analytic_on_complex_ball β β).2, (R.co β).2.1]⟩)
  have := abs_le.1 ((h.polynomial_family_relation_of_det_bound β w).2.2 k d d')
  exact .inr (.inr ⟨this.1, this.2, d.symm, fun q => d' (by rw [q, derivation_transform_involutive])⟩)
theorem IrreducibleChartCriterion.supported_monomial_degree_bound (w : e *ᵥ R.z β = R.z β) (a : ∀ s ∈ T, R.α δ s = R.α k s + R.α β s) : R.A β k = -1 := by
  have := weight_coordinate_add a β
  rw [(R.co β).2.1] at this
  obtain ⟨rfl, -⟩ | ⟨-, b⟩ | ⟨-, b, -⟩ := h.root_pairing_trichotomy_2 w δ
  · exact (exists_polynomial_circuit_coefficients fun s m => right_eq_add.1 (a s m)).elim
  all_goals obtain ⟨-, c⟩ | ⟨rfl, c⟩ | ⟨c, -⟩ := h.root_pairing_trichotomy_2 w k
  any_goals omega
  exact (exists_polynomial_circuit_coefficients fun s m => by rw [a s m, ((R.isolate_weight_component s m).2 β).2, neg_add_cancel]).elim
theorem IrreducibleChartCriterion.eq_zero_of_pairing_vanishes (w : e *ᵥ R.z β = R.z β) (a : 0 ≤ R.A β k) : ad L K (R.z β) *ᵥ R.z k = 0 := by_contra fun o => by
  obtain ⟨δ, d, -⟩ := h.up w o fun q => by rw [q, (analytic_on_complex_ball β β).2, (R.co β).2.1] at a; omega
  have := h.supported_monomial_degree_bound w d
  omega
theorem IrreducibleChartCriterion.exists_basis_with_residue_control (w : e *ᵥ R.z β = R.z β) (a : ∀ s ∈ T, R.α δ s = R.α k s + R.α β s) : ∃ c : K,
    ad L K (R.z β) *ᵥ R.z k = c • R.z δ ∧ R.z k = c • ad L K (R.z (R.polynomial_family_relation_of_det_bound β)) *ᵥ R.z δ := by
  have b : ad L K (R.z (R.polynomial_family_relation_of_det_bound β)) *ᵥ ad L K (R.z β) *ᵥ R.z k = R.z k := by
    rw [eval_complexity_bound, h.eq_zero_of_pairing_vanishes (k := k) (h.polynomial_family_relation_of_det_bound β w).1 (by rw [(analytic_on_complex_ball β k).1, h.supported_monomial_degree_bound w a]; norm_num), mulVec_zero, add_zero, ad_mul_vec_eq_neg_swap (R.z _), ad_neg_2, neg_mulVec,
      ((R.isolate_weight_component _ (R.co β).1).2 k).1, ((R.co β).2.2 k).1, h.supported_monomial_degree_bound w a]
    simp
  have c : ∀ s ∈ T, ad L K s *ᵥ ad L K (R.z β) *ᵥ R.z k = R.α δ s • ad L K (R.z β) *ᵥ R.z k := fun s t => by
    rw [eval_complexity_bound, ((R.isolate_weight_component s t).2 k).1, ((R.isolate_weight_component s t).2 β).1, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, a s t, add_smul, add_comm]
  have o : ad L K (R.z β) *ᵥ R.z k ≠ 0 := fun o => (R.proj_comp_smul_add k).1 (by rw [← b, o, mulVec_zero])
  obtain t | ⟨j, l, t⟩ := stable_under_fiber_extension R fun s t => ⟨_, c s t⟩
  · exact (exists_polynomial_circuit_coefficients fun s m => (smul_eq_zero.1 ((c s m).symm.trans ((R.isolate_weight_component s m).1 _ t))).resolve_right o).elim
  obtain rfl : j = δ := R.inj _ _ fun s m => smul_left_injective K o (show _ • _ = _ • _ by
    rw [← c s m, ← t, mulVec_smul, ((R.isolate_weight_component s m).2 j).1, smul_comm])
  exact ⟨l, t.symm, by rw [← mulVec_smul, t, b]⟩
theorem IrreducibleChartCriterion.sym (w : e *ᵥ R.z β = R.z β) (w' : e *ᵥ R.z k = R.z k) : R.A β k = R.A k β := by
  have := (h.addition_formula_derivatives w (eq_zero_of_forall_lie_eq_zero R k) (isa_101 R k)).symm.trans ((congrArg _ (sum_congr rfl fun _ _ => mul_comm _ _)).trans
    (h.addition_formula_derivatives w' (eq_zero_of_forall_lie_eq_zero R β) (isa_101 R β)))
  have m := (positive_and_le_of_fixed_vector w).1
  have m' := (positive_and_le_of_fixed_vector w').1
  obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨a, b, c, d⟩ := h.root_pairing_trichotomy_2 w k
  · rfl
  · rw [(analytic_on_complex_ball β β).1, (analytic_on_complex_ball β β).2]
  obtain ⟨a', b'⟩ := abs_le.1 ((h.polynomial_family_relation_of_det_bound k w').2.2 β c d)
  generalize R.A β k = x at *
  generalize R.A k β = y at *
  interval_cases x <;> interval_cases y <;> omega
theorem IrreducibleChartCriterion.transfer_of_algebraic_independent_images (w : e *ᵥ R.z β = R.z β) (w' : e *ᵥ R.z k = R.z k) : transfer_of_algebraic_independent_images R β = transfer_of_algebraic_independent_images R k :=
  h.continuous_symplectic_family_aux (BoundedArithmeticTheta.transfer_of_algebraic_independent_images R · = BoundedArithmeticTheta.transfer_of_algebraic_independent_images R k) w' rfl (fun β γ a b p q => h.eq_zero_of_pairing_vanishes a (Eq.ge (by_contra fun o => p (Eq.trans (by
    have := scaled_pairing_comm (L := L) (R.c β) (R.c γ)
    rw [dot_product_ad_eq, dot_product_ad_eq, ((R.isolate_weight_component _ (eq_zero_of_forall_lie_eq_zero R γ)).2 β).1, ((R.isolate_weight_component _ (eq_zero_of_forall_lie_eq_zero R β)).2 γ).1, isa_101, isa_101, h.sym b a] at this
    simp only [mulVec_smul, dotProduct_smul] at this
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 o) this) q)))) w
theorem IrreducibleChartCriterion.root_weight_of_positive_form {U : Finset (Fin R.m)} (u0 : ∀ k ∈ U, e *ᵥ R.z k = R.z k ∧ R.polynomial_family_relation_of_det_bound k ∉ U) (u1 : ∀ β k δ, e *ᵥ R.z β = R.z β →
    e *ᵥ R.z k = R.z k → (∀ s ∈ T, R.α δ s = R.α k s + R.α β s) → β ∉ U → k ∉ U → δ ∉ U) (w : e *ᵥ R.z k = R.z k) :
    k ∈ U ↔ 0 < ∑ β ∈ U, R.A β k := by
  have a : ∀ k, e *ᵥ R.z k = R.z k → R.polynomial_family_relation_of_det_bound k ∉ U → 0 ≤ ∑ β ∈ U, R.A β k ∧ (k ∈ U → 0 < ∑ β ∈ U, R.A β k) := fun k w o => by
    choose σ a b using h.cusp_norm_bounds w
    have c : ∀ j, R.A k (σ j) = -R.A k j := fun j => Int.cast_injective (α := K) (by
      rw [← isa_101, a j _ (eq_zero_of_forall_lie_eq_zero R k), isa_101, exists_rescaled_parameter_bounds]; push_cast; ring)
    have d : ∀ j, σ (σ j) = j := fun j => R.inj _ _ fun s t => by rw [a _ s t, a j s t, c]; push_cast; ring
    have p : ∀ j ∈ U.filter (σ · ∉ U), 0 ≤ R.A k j := fun j m => not_lt.1 fun l => by
      obtain ⟨m, m'⟩ := mem_filter.1 m
      obtain ⟨-, q⟩ | ⟨rfl, -⟩ | ⟨q, -⟩ := h.root_pairing_trichotomy_2 w j
      exacts [by omega, o m, u1 _ _ j (h.polynomial_family_relation_of_det_bound k w).1 (b j (u0 j m).1) (fun s t => by
        rw [a j s t, ((R.isolate_weight_component s t).2 k).2, show R.A k j = -1 by omega]; push_cast; ring) o m' m]
    rw [sum_congr rfl fun β m => h.sym (u0 β m).1 w, ← sum_filter_add_sum_filter_not U (σ · ∈ U), sum_involution (fun j _ => σ j)
      (fun j _ => by rw [c, add_neg_cancel]) (fun j _ o z => o (by have := c j; rw [z] at this; omega))
      (fun j m => by simpa only [mem_filter, d, and_comm] using m) fun j _ => d j, zero_add]
    refine ⟨sum_nonneg p, fun m => sum_pos' p ⟨k, mem_filter.2 ⟨m, ?_⟩, by rw [(R.co k).2.1]; norm_num⟩⟩
    rwa [R.inj (σ k) (R.polynomial_family_relation_of_det_bound k) fun s t => by rw [a k s t, ((R.isolate_weight_component s t).2 k).2, (R.co k).2.1]; push_cast; ring]
  refine ⟨fun m => (a k w (u0 k m).2).2 m, fun l => by_contra fun o => l.not_ge ?_⟩
  have := (a _ (h.polynomial_family_relation_of_det_bound k w).1 (by rwa [derivation_transform_involutive])).1
  rwa [sum_congr rfl fun β _ => (analytic_on_complex_ball k β).2, sum_neg_distrib, neg_nonneg] at this
end finite_scale_index.finitary_prime_condition.BoundedArithmeticTheta
