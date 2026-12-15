import P.AevalPreservesCongruence_M33056
import P.AffineRelationSystem_M77000
import P.LieWordBoundOfInjectiveSumElim_M63997
import P.GradedIntegralityOfIndependentCoordina_M08529

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.PrimeMatrices_2
open Matrix finite_scale_index.E finite_scale_index.E.comm_ring_condition finite_scale_index.Z.Ari_100 finite_scale_index.L IsUltrametricDist PrimePeriodMatrices PolynomialFunctionFields finite_scale_index.analytic_matrix_data.K
open W (aeval_eq_zero_iff_of_prime_relation valuative_differential_condition)
open SiegelGeometry.F (exists_symplectic_action_with_shift coordinate_field projective_image_homogenization_principle zilber_pink_height_conjecture Closed_1 matrix_domain_condition dim)
variable {l : ℕ} [Fact l.Prime] {D : IsHypersurfacePresentation} {M a b B : ℕ} {ε : transform_compatible D.n ℚ_[l]} {n : ℕ} {A u v : transform_compatible n ℚ_[l]} {s t : ℚ_[l]}

def ex (A : transform_compatible n ℚ_[l]) (s : ℚ_[l]) : transform_compatible n ℚ_[l] := IsNilpotent.exp (s • A)
theorem determinant_product_equations_add (h : IsNilpotent A) (s t : ℚ_[l]) : ex A (s + t) = ex A s * ex A t := by
  rw [ex, add_smul]
  exact IsNilpotent.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t) (h.smul s) (h.smul t)
theorem ex_zero_2 : ex A 0 = 1 := by rw [ex, zero_smul, IsNilpotent.exp_zero]
theorem ex_mul_ex_eq_one_of_add_eq_zero (h : IsNilpotent A) (e : s + t = 0) : ex A s * ex A t = 1 := by rw [← determinant_product_equations_add h, e, ex_zero_2]
theorem exp_mul_of_sq_mul_eq_zero (h : IsNilpotent A) (e : A * (A * u) = 0) : ex A s * u = u + s • (A * u) := by
  obtain ⟨k, h⟩ := h
  rw [ex, IsNilpotent.exp_eq_sum (k := k + 2) (by rw [smul_pow, pow_add A, h, zero_mul, smul_zero]), Finset.sum_mul, Finset.sum_range_succ',
    Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by
      rw [smul_pow, pow_succ A, pow_succ A, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc, e]; simp]
  simp [add_comm]
theorem ex_le_exp_mul (h : IsNilpotent A) : ∃ c : ℕ, ∀ (b : ℕ) s, ‖s‖ ≤ (l : ℝ) ^ b → ‖ex A s‖ ≤ (l : ℝ) ^ (c * (b + 1)) := by
  obtain ⟨k, h⟩ := h
  obtain ⟨c, e⟩ := pow_unbounded_of_one_lt (∑ i ∈ Finset.range k, ‖(i.factorial : ℚ)⁻¹ • A ^ i‖) (exists_quartic_decomposition (l := l))
  refine ⟨c + k, fun b s p => ?_⟩
  rw [ex, IsNilpotent.exp_eq_sum (k := k) (by rw [smul_pow, h, smul_zero])]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i m => ?_
  rw [smul_pow, smul_comm, norm_smul, norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) p i) ((Finset.single_le_sum (fun _ _ => norm_nonneg _) m).trans e.le)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ exists_quartic_decomposition.le (by nlinarith [Finset.mem_range.1 m, Nat.zero_le (c * b)])
theorem exponent_norm_bounded_of_ne_zero (h : IsNilpotent A) (z : A ≠ 0) : ∃ c : ℕ, ∀ s, ‖ex A s‖ ≤ 1 → ‖s‖ ≤ (l : ℝ) ^ c := by
  obtain ⟨k, p, q⟩ : ∃ k, A * A ^ k ≠ 0 ∧ A * (A * A ^ k) = 0 := by_contra fun c => by
    obtain ⟨k, h⟩ := h
    have : ∀ k, A * A ^ k ≠ 0 := fun k => k.rec (by simpa using z) fun k i e => c ⟨k, i, by rwa [pow_succ'] at e⟩
    exact this k (by rw [h, mul_zero])
  obtain ⟨c, e⟩ := pow_unbounded_of_one_lt (‖A ^ k‖ / ‖A * A ^ k‖) (exists_quartic_decomposition (l := l))
  refine ⟨c, fun s m => le_trans ((le_div_iff₀ (norm_pos_iff.2 p)).2 ?_) e.le⟩
  rw [← norm_smul, ← sub_eq_iff_eq_add'.2 (exp_mul_of_sq_mul_eq_zero h q), sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans (max_le ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) m)) (norm_neg _).le)
theorem norm_le_one_of_sub_one_lt_one (h : ‖u - 1‖ < 1) : ‖u‖ ≤ 1 := (square_corner_bounds_inv h).elim fun _ p => p.2.1
theorem mul_mem_analytic_subring (h : ‖u - 1‖ < 1) (h' : ‖v - 1‖ < 1) : ‖u * v - 1‖ < 1 := by
  rw [show u * v - 1 = u * (v - 1) + (u - 1) by noncomm_ring]
  exact (norm_add_le_max _ _).trans_lt (max_lt (((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_sub_one_lt_one h))).trans_lt h') h)
theorem inv_mem_rational_points (h : ‖u - 1‖ < 1) (e : u * v = 1) : ‖v - 1‖ < 1 := by
  obtain ⟨w, p, -, q⟩ := square_corner_bounds_inv h
  obtain rfl : w = v := by rw [← mul_one w, ← e, ← mul_assoc, mul_eq_one_comm.1 p, one_mul]
  rw [norm_sub_rev, show 1 - w = (u - 1) * w by rw [sub_mul, p, one_mul]]
  exact ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) q)).trans_lt h
variable (o : AffineRelationSystem D M ε) {A : transform_compatible D.n ℚ_[l]} (h : IsNilpotent A)
def UniformBounds_1 (b B : ℕ) : Subgroup (rational_matrix_subgroup o) where
  carrier := {g | ∃ s, (‖s‖ ≤ (l : ℝ) ^ b ∧ ‖s‖ ≤ (l : ℝ) ^ B) ∧ ∀ t, ‖t‖ ≤ (l : ℝ) ^ B → ‖ex A (-t) * Q o g * ex A (s + t) - 1‖ < 1}
  one_mem' := ⟨0, by simp, fun t _ => by rw [map_one, mul_one, ex_mul_ex_eq_one_of_add_eq_zero h (by ring), sub_self, norm_zero]; exact one_pos⟩
  mul_mem' := fun {g g'} ⟨s, p, q⟩ ⟨s', p', q'⟩ => ⟨s' + s, ⟨(norm_add_le_max _ _).trans (max_le p'.1 p.1),
    (norm_add_le_max _ _).trans (max_le p'.2 p.2)⟩, fun t m => by
      have := mul_mem_analytic_subring (q t m) (q' (s + t) ((norm_add_le_max _ _).trans (max_le p.2 m)))
      rwa [← mul_assoc, ← mul_assoc, mul_assoc _ (ex A (s + t)), ex_mul_ex_eq_one_of_add_eq_zero h (by ring), mul_one, mul_assoc _ (Q o g), ← map_mul,
        ← add_assoc] at this⟩
  inv_mem' := fun {g} ⟨s, p, q⟩ => ⟨-s, by simpa using p, fun t m => inv_mem_rational_points (q (-s + t) ((norm_add_le_max _ _).trans
    (max_le (by simpa using p.2) m))) (by
      rw [← mul_assoc, ← mul_assoc, mul_assoc _ (ex A (s + _)), ex_mul_ex_eq_one_of_add_eq_zero h (by ring), mul_one, mul_assoc _ (Q o g), ← map_mul,
        mul_inv_cancel, map_one, mul_one, ex_mul_ex_eq_one_of_add_eq_zero h (by ring)])⟩
theorem bounded_exponential_approximation_exists {g : rational_matrix_subgroup o} (m : g ∈ UniformBounds_1 o h b B) : ∃ s, ‖s‖ ≤ (l : ℝ) ^ b ∧ ‖s‖ ≤ (l : ℝ) ^ B ∧ ‖Q o g * ex A s - 1‖ < 1 :=
  m.imp fun s p => ⟨p.1.1, p.1.2, by simpa [ex_zero_2] using p.2 0 (by simp)⟩
theorem homogeneous_mem_span_of_degree_gt (uniform_bound_self_adjoint_integral_matrix : graded_fraction_analytic_polynomial_bound) (c : UnitRatioConditions D) (M0 : 0 < M) {Z : complex_coordinate_condition D.n ℚ_[l]} (z : ε *ᵥ Z = Z) (h : IsNilpotent (ad D.L ℚ_[l] Z)) (z0 : Z ≠ 0) :
    ∃ c : ℕ, ∀ b B, b + c ≤ B → ∃ α : Fin (l ^ b) → rational_matrix_subgroup o, (∀ j, α j ∈ UniformBounds_1 o h (b + c) B) ∧
      ∀ j j', α j * (α j')⁻¹ ∈ LocalSubgroupData o 1 → j = j' := by
  obtain ⟨c₀, e₀⟩ := ex_le_exp_mul h
  obtain ⟨c₁, e₁⟩ := exponent_norm_bounded_of_ne_zero h fun e => z0 (ad_injective_1 D.mem (e.trans (map_zero (matrix_to_derivation_polynomial D.L ℚ_[l])).symm))
  have p0 := zero_lt_one.trans (exists_quartic_decomposition (l := l))
  have com_109 : ad D.L ℚ_[l] Z * (1 - ε) = 0 := ext_iff_mulVec.2 fun x => by
    rw [mul_sub, mul_one, ← o.pl.1.2.1, sub_mulVec, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap, mulVec_neg, mulVec_mulVec, o.pl.1.2.1, ← mulVec_mulVec, z,
      sub_self, zero_mulVec]
  have shifted_commutator_sandwich_eq_zero : ∀ s, ex (ad D.L ℚ_[l] Z) s * (1 - ε) = 1 - ε := fun s => by rw [exp_mul_of_sq_mul_eq_zero h (by rw [com_109, mul_zero]), com_109, smul_zero, add_zero]
  have mul_106 : ∀ B s, ‖s‖ ≤ (l : ℝ) ^ B → ∃ g : rational_matrix_subgroup o, ∀ t, ‖t‖ ≤ (l : ℝ) ^ B →
      ‖ex (ad D.L ℚ_[l] Z) (-t) * Q o g * ex (ad D.L ℚ_[l] Z) (s + t) - 1‖ < 1 := fun B s p => by
    obtain ⟨R, tendsto_inv_pow_at_top_zero, hR⟩ : ∃ R > 0, ∀ s, ‖s‖ ≤ (l : ℝ) ^ B → ‖ex (ad D.L ℚ_[l] Z) s‖ ≤ R := ⟨_, by positivity, e₀ B⟩
    have e : ad D.L ℚ_[l] (-s • Z) = -s • ad D.L ℚ_[l] Z := map_smul (matrix_to_derivation_polynomial D.L ℚ_[l]) _ _
    obtain ⟨α, m, q⟩ := uniform_bound_self_adjoint_integral_matrix D l M (-s • Z) c M0 o.eventually_distance_bound_of_rationality (e ▸ h.smul _) (2 * R * R)⁻¹ (by positivity)
    rw [e] at q
    have k : ∀ t, ‖t‖ ≤ (l : ℝ) ^ B → ‖ex (ad D.L ℚ_[l] Z) (-t) * intermediate_field_of_polynomial_hypotheses ℚ_[l] α * ex (ad D.L ℚ_[l] Z) (s + t) - 1‖ < 1 := fun t x => by
      rw [← ex_mul_ex_eq_one_of_add_eq_zero h (show -t + -s + (s + t) = 0 by ring), determinant_product_equations_add h (-t), ← sub_mul, ← mul_sub]
      refine (norm_mul₃_le.trans (mul_le_mul (mul_le_mul (hR _ (by rwa [norm_neg])) ((matrix_norm_lt_iff (by positivity)).2 q).le (norm_nonneg _) tendsto_inv_pow_at_top_zero.le)
        (hR _ ((norm_add_le_max _ _).trans (max_le p x))) (norm_nonneg _) (by positivity))).trans_lt ?_
      field_simp; norm_num
    have i : intermediate_field_of_polynomial_hypotheses ℚ_[l] α * intermediate_field_of_polynomial_hypotheses ℚ_[l] α⁻¹ = 1 := by rw [← map_mul, mul_nonsing_inv _ (is_unit_det_of_ordered_family_iso (ordered_family_iso_of_period_isogeny m)), map_one]
    have y := k 0 (by simp)
    have y' := k (-s) (by rwa [norm_neg])
    rw [neg_zero, ex_zero_2, one_mul, add_zero] at y
    rw [neg_neg, add_neg_cancel, ex_zero_2, mul_one] at y'
    replace y' := inv_mem_rational_points y' (v := intermediate_field_of_polynomial_hypotheses ℚ_[l] α⁻¹ * ex (ad D.L ℚ_[l] Z) (-s)) (by
      rw [← mul_assoc, mul_assoc _ _ (intermediate_field_of_polynomial_hypotheses _ α⁻¹), i, mul_one, ex_mul_ex_eq_one_of_add_eq_zero h (by ring)])
    obtain ⟨g, rfl⟩ := mk o ((padic_transform_and_inverse_bounds o.pl).2 ⟨m, by
      rw [o.adjoint_commutator_estimate m, ← shifted_commutator_sandwich_eq_zero s, ← mul_assoc]; exact (norm_mul_le _ _).trans (mul_le_one₀ (norm_le_one_of_sub_one_lt_one y) (norm_nonneg _) (nat_cast_add_one_ne_zero o.pl)), by
      rw [o.adjoint_commutator_estimate (doubled_coordinates_bound m), ← shifted_commutator_sandwich_eq_zero (-s), ← mul_assoc]; exact (norm_mul_le _ _).trans (mul_le_one₀ (norm_le_one_of_sub_one_lt_one y') (norm_nonneg _) (nat_cast_add_one_ne_zero o.pl))⟩)
    exact ⟨g, k⟩
  refine ⟨c₁, fun b B e => ?_⟩
  have nz : ∀ z : ℤ, ‖(z : ℚ_[l]) / l ^ (b + c₁)‖ = ‖(z : ℚ_[l])‖ * l ^ (b + c₁) := fun z => by
    rw [norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
  have n1 : ∀ z : ℤ, ‖(z : ℚ_[l]) / l ^ (b + c₁)‖ ≤ l ^ (b + c₁) := fun z =>
    (nz z).trans_le (mul_le_of_le_one_left (by positivity) (Padic.norm_int_le_one z))
  choose g hg using fun j : Fin (l ^ b) => mul_106 B _ ((n1 j).trans (pow_le_pow_right₀ exists_quartic_decomposition.le e))
  refine ⟨g, fun j => ⟨_, ⟨n1 j, (n1 j).trans (pow_le_pow_right₀ exists_quartic_decomposition.le e)⟩, hg j⟩, fun j j' m => ?_⟩
  have y := hg j 0 (by simp)
  have y' := hg j' 0 (by simp)
  rw [neg_zero, ex_zero_2, one_mul, add_zero] at y y'
  have := e₁ (-(((j : ℤ) : ℚ_[l]) / l ^ (b + c₁)) + ((j' : ℤ) : ℚ_[l]) / l ^ (b + c₁)) (by
    have := norm_le_one_of_sub_one_lt_one (mul_mem_analytic_subring (mul_mem_analytic_subring (inv_mem_rational_points y (v := ex _ (-_) * Q o (g j)⁻¹) (by
      rw [← mul_assoc, mul_assoc (Q o _), ex_mul_ex_eq_one_of_add_eq_zero h (add_neg_cancel _), mul_one, ← map_mul, mul_inv_cancel, map_one]))
      ((mem_local_subgroup_iff_norm_le.1 m).trans_lt (inv_lt_one_of_one_lt₀ (by simpa using exists_quartic_decomposition (l := l))))) y')
    rwa [mul_assoc _ (Q o (g j)⁻¹), ← map_mul, inv_mul_cancel_left, ← mul_assoc, mul_assoc _ (Q o (g j')⁻¹), ← map_mul,
      inv_mul_cancel, map_one, mul_one, ← determinant_product_equations_add h] at this)
  rw [neg_add_eq_sub, ← sub_div, ← Int.cast_sub, nz, pow_add, ← mul_assoc, mul_le_iff_le_one_left (by positivity),
    ← le_div_iff₀ (by positivity), one_div, ← inv_pow, ← Padic.norm_p (p := l)] at this
  have := Int.eq_zero_of_abs_lt_dvd (exists_monic_division_degree_bound this) (by
    have := j.2; have := j'.2
    rw [← Nat.cast_pow, abs_lt]; omega)
  omega
theorem tower_1 (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (ch : holds_after_finite_extension.differential_continuity_condition_36) (bounded_aeval_int : absolute_value_hypothesis) (al : alg_of_size_of_invariant_siegel_quot) (n1 : exists_symplectic_action_with_shift) (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M * l) :
    ∃ T : CompatibleLevelOperators (rational_matrix_subgroup o) (complex_coordinate_condition D.n ℝ), T.Ω = D.X ∧ T.BranchedFiberData = BranchedFiberData o ∧ ∀ a, T.Γ a = LocalSubgroupData o (a + 1) ∧ T.F a = exists_local_analytic_test D (D.norm_kronecker_eq_mul (M * l ^ (a + 1))) ∧
      T.valuation_tuple_equivalent a T.Ω ∧ T.mollify_support_and_fderiv a T.Ω = W.differential_anticommutes_with_action D := by
  obtain ⟨c, -⟩ := ch D
  have m0 : ∀ a, 0 < M * l ^ (a + 1) := fun a => Nat.mul_pos M0 (pow_pos derivation_finset_prod _)
  have ad_cube_apply_eq_ad_apply : ∀ a, 3 ∣ M * l ^ (a + 1) := fun a => lie_word_functional_list.trans (mul_dvd_mul_left _ (dvd_pow_self _ a.succ_ne_zero))
  choose r θ 𝒯 b using fun a => bounded_aeval_int D _ (m0 a) (ad_cube_apply_eq_ad_apply a)
  choose k G using fun a => differential_independence_3.exists_projective_graded_generators (b a)
  have e : ∀ (g : rational_matrix_subgroup o) γ, inv_height_bound_iff_mul_mem γ = g.1.1 → (∀ x, g • x = arithmeticAction_1 γ x) ∧ (exists_positive_trace_ratio g.1.1).map Complex.ofReal = γ.1.map Int.cast := fun g γ p =>
    ⟨fun x => (congrArg (aeval_eq_zero_iff_of_prime_relation · x) p).symm.trans (eval_mul_arithmetic_action γ x), p ▸ Matrix.ext fun _ _ => by simp [exists_positive_trace_ratio, inv_height_bound_iff_mul_mem]⟩
  have F : ∀ a, automorphic_forms_1 D.X (fun g : rational_matrix_subgroup o => D.automorphy_factor_pow_ne_zero_and_continuous ((exists_positive_trace_ratio g.1.1).map Complex.ofReal)) (analytic_on_complex_ball.P.intertwining_condition D) (LocalSubgroupData o a) = exists_local_analytic_test D (D.norm_kronecker_eq_mul (M * l ^ a)) := fun a =>
    funext fun k => Set.ext fun f => and_congr_right fun _ => ⟨fun p γ m x q => by
      obtain ⟨g, u, v⟩ := exists_local_subgroup_lift (o := o) m
      rw [← (e g γ v.symm).1, ← (e g γ v.symm).2]; exact p g u x q, fun p g m x q => by
      obtain ⟨γ, u, v⟩ := level_data_iff_exists.1 m
      beta_reduce; rw [(e g γ v).1, (e g γ v).2]; exact p γ u x q⟩
  refine ⟨⟨D.X, fun a => LocalSubgroupData o (a + 1), BranchedFiberData o, _, analytic_on_complex_ball.P.intertwining_condition D, r, θ, 𝒯, k, fun g x => mul_vec_apply_mem_subring (symplectic_similitude_product_transport g), fun g h x m =>
    (automorphy_factor_action cn (finite_family_of_ordered_iso (symplectic_similitude_product_transport h)) m).imp_right fun p => Eq.trans ?_ (p _), fun a b e g m => ?_, fun _ _ => local_subgroup_subset_branched_fiber, fun _ _ => inverse_mem_of_mul_eq_one,
    fun _ _ _ p _ => branched_fiber_mul_mem p, branched_fiber_forall, fun r a b e g p _ => conjugate_mem_local_subgroup (by omega) p, fun r a => exists_finite_local_coset_cover r _, fun g m x p q => ?_,
    fun g k f => automorphic_transform_mem cn lie_norm_bound lie_matrix_norm_bound c (finite_family_of_ordered_iso (symplectic_similitude_product_transport g)), fun a => (F _).symm ▸ G a, fun a x p y q u => ?_, n1, exists_bounded_integer_kernel_generators⟩,
    rfl, rfl, fun a => ⟨rfl, F _, ?_⟩⟩
  · exact congrArg (D.automorphy_factor_pow_ne_zero_and_continuous · x) ((congrArg (Matrix.map · Complex.ofReal) (matrix_transform_mul_1 _ _)).trans (Matrix.map_mul (f := Complex.ofRealHom)))
  · simpa using conjugate_mem_local_subgroup (a := a + 1) (by omega) (local_subgroup_subset_branched_fiber (one_mem (LocalSubgroupData o 0))) m
  · obtain ⟨γ, u, v⟩ := level_data_iff_exists.1 m
    rw [differential_independence_3.arithmetic_action_free (generated_le_of_subset (ad_cube_apply_eq_ad_apply 0) u) (one_mem _) p (by rw [← (e g γ v).1, q, analytic_on_complex_ball.P.one_matrix_action])] at v
    exact Subtype.ext (Units.ext (v.symm.trans matrix_lift_one))
  · obtain ⟨γ, v, w⟩ := ((b a).sep x p y q).1 u
    obtain ⟨g, s, t⟩ := exists_local_subgroup_lift (o := o) v
    exact ⟨g, s, w.trans ((e g γ t.symm).1 x).symm⟩
  · have t := al D _ _ _ _ (m0 a) (ad_cube_apply_eq_ad_apply a) (b a) ⊤ D.y₀ ⟨analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients, fun _ _ _ _ => trivial, fun _ _ => mem_derivation_residue_set_top⟩
    rwa [show mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul _) (D.analytic_sequence_of_auxiliary_hypotheses ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact rescaled_vector_mem g n.1)
      fun y n => differential_independence_3.mem_orbit_closure_of_mem ⟨n, mem_derivation_residue_set_top⟩, IsHypersurfacePresentation.dyadic_quadratic_valuation_bound, inf_eq_right.2 fun _ _ => mem_derivation_residue_set_top] at t
theorem local_subgroup_action_eq (W : Set (complex_coordinate_condition D.n ℝ)) : permuted_coordinate_valuation_gap (LocalSubgroupData o a) W = mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul (M * l ^ a)) W := Set.ext fun _ =>
  ⟨fun ⟨g, m, x, p, e⟩ => let ⟨γ, u, v⟩ := level_data_iff_exists.1 m; ⟨γ, u, x, p, e.trans ((congrArg (aeval_eq_zero_iff_of_prime_relation · x) v).symm.trans (eval_mul_arithmetic_action γ x))⟩,
    fun ⟨γ, m, x, p, e⟩ => let ⟨g, u, v⟩ := exists_local_subgroup_lift (o := o) m; ⟨g, u, x, p, e.trans ((congrArg (aeval_eq_zero_iff_of_prime_relation · x) v).trans (eval_mul_arithmetic_action γ x)).symm⟩⟩

theorem symplectic_comparison_of_auxiliary_bounds (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (ch : holds_after_finite_extension.differential_continuity_condition_36) (bounded_aeval_int : absolute_value_hypothesis) (al : alg_of_size_of_invariant_siegel_quot) (n1 : exists_symplectic_action_with_shift) (shifted_commutator_sandwich_eq_zero : coordinate_field) (mul_106 : projective_image_homogenization_principle) (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (sp : fib_100.tagged_matrix_inverse_separation_condition) (uniform_bound_self_adjoint_integral_matrix : graded_fraction_analytic_polynomial_bound)
    (ul : E7.period_isogeny_commutes_with_congruence) (exists_common_pullback_ring : prime_field_condition_10) (add_lt_of_lt_1 : dedekind_domain_condition_22) (bdd : bounded_integer_quantification_condition) : complex_solution_set := by
  intro D l _ M ε is_term_sum lie_word_functional_list co scaled_det_eq_of_mem_span pl Z w r z Δ E hx map_zeta_ratio_inv_action z0 h
  have o : AffineRelationSystem D M ε := ⟨co, pl, ul D l M Fact.out lie_word_functional_list co⟩
  have exists_square_decomposition_of_quartic := (Fact.out : l.Prime).two_le
  obtain ⟨T, t1, t2, matrix_submodule_bound_combined⟩ := tower_1 o cn ch bounded_aeval_int al n1 exists_bounded_integer_kernel_generators (by omega) scaled_det_eq_of_mem_span
  obtain ⟨c, fx⟩ := PrimePeriodMatrices.projection_sum_smul_eq_self (o := o) hx
  obtain ⟨S, hS⟩ := T.fin c 0
  obtain ⟨c₀, e₀⟩ := ex_le_exp_mul h
  obtain ⟨c₁, e₁⟩ := homogeneous_mem_span_of_degree_gt o uniform_bound_self_adjoint_integral_matrix (not_countable_image_ball sp is_term_sum) (by omega) map_zeta_ratio_inv_action h z0
  have m0 : ∀ a, 0 < M * l ^ (a + 1) := fun a => by positivity
  have map_ring_bifiltration_exp_mul_exp : ∀ k f, D.OrthogonalTripotentDecomposition 3 k f → f ∈ T.F 0 k := fun k f p => (matrix_submodule_bound_combined 0).2.1 ▸ differential_independence_3.analytic_tests_antitone (generated_le_of_subset (by simpa using scaled_det_eq_of_mem_span)) p
  have wei_121 := E.pos.2.2.2.1
  have PositiveWeightFrame : PositiveWeightFrame T z w := ⟨wei_121, fun i => map_ring_bifiltration_exp_mul_exp _ _ (E.exists_valuation_comparison_family i), fun y n => Function.ne_iff.1 fun e : z y = 0 => (E.exists_nilpotent_stabilizer y (t1 ▸ n)).elim
    fun a h => h.1 (by rw [e, dotProduct_zero]), fun a k f p => by
      rw [(matrix_submodule_bound_combined a).2.1] at p
      exact t1 ▸ (E.int _ k f (m0 a) p).imp fun P u => ⟨u.1, fun m => (u.2.1 m).1, u.2.2⟩,
    fun _ _ _ _ _ _ _ _ _ _ G i v w a _ b c => weierstrass_series_ideal.graded_integrality_of_independent_coordinates G i v w a b c, shifted_commutator_sandwich_eq_zero, mul_106⟩
  have sum_mul_map_sub_sum : ∀ a W, T.valuation_tuple_equivalent a W → valuation_tuple_equivalent D (M * l ^ (a + 1)) W := fun a W s => by
    have : ∀ Y, SiegelGeometry.F.Closed_1 D.X {f | ∃ k, D.OrthogonalTripotentDecomposition (M * l ^ (a + 1)) k f} Y ↔ T.SubspaceDivisorData a Y := fun Y => by
      rw [CompatibleLevelOperators.saturation_of_divisor_data, differential_independence_3.closed_iff_separated_by_functions, (matrix_submodule_bound_combined a).2.1, t1]
      exact and_congr_right fun _ => forall₃_congr fun _ _ _ => ⟨fun ⟨f, ⟨k, p⟩, q⟩ => ⟨k, f, p, q⟩, fun ⟨k, f, p, q⟩ => ⟨f, ⟨k, p⟩, q⟩⟩
    exact ⟨(this _).2 s.1, s.2.1, fun Y Y' p q => s.2.2 Y Y' ((this _).1 p) ((this _).1 q)⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * S.card * ((W.differential_anticommutes_with_action D).factorial * (2 * w + 1) ^ W.differential_anticommutes_with_action D) * Δ * M ^ D.n ^ 2 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = K + (4 * c₀ + 1) * D.n ^ 2 + W.differential_anticommutes_with_action D ^ 2 + c₁ + 1 := ⟨_, rfl⟩
  refine ⟨(l + (1 + 2 * w)) * C ^ (W.differential_anticommutes_with_action D + 1), fun y v f B gy hf ⟨x, x1, deformed_anticommutator⟩ exists_computable_phase_bound => ?_⟩
  obtain ⟨m, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ : ∃ m, 0 < m ∧ (v + w) * w + 1 < l ^ m ∧ l ^ m ≤ (v + 2) ^ (l + (1 + 2 * w)) := by
    refine ⟨_, Nat.succ_pos _, Nat.lt_pow_succ_log_self exists_square_decomposition_of_quartic _, ?_⟩
    have p : ∀ k, k + 1 ≤ (v + 2) ^ k := fun k => Nat.lt_pow_self (by omega)
    rw [Nat.pow_succ', pow_add, pow_add, pow_one, two_mul, pow_add]
    exact Nat.mul_le_mul (by linarith [p l]) ((Nat.pow_log_le_self _ (by omega)).trans (le_trans (by nlinarith [Nat.zero_le (v * w * w)])
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (p w) (p w)))))
  rw [pow_mul]
  refine le_trans ?_ (Nat.pow_le_pow_left ad_cube_apply_eq_ad_apply _)
  rw [← pow_mul]
  refine Nat.pow_le_pow_right derivation_finset_prod (not_lt.1 fun lt => ?_)
  have local_congruence_of_intertwining : Monotone fun i => m * C ^ i := fun _ _ e => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) e)
  obtain ⟨j, eventually_eq_of_equal_invariants⟩ := PositiveWeightFrame.ne x (t1 ▸ x1)
  obtain ⟨i, id, H⟩ := exists_maximal_independent_restriction PositiveWeightFrame (t2 ▸ fx) hS exists_common_pullback_ring (d := W.differential_anticommutes_with_action D) (Δ := fun a => Δ * (M * l ^ (a + 1)) ^ D.n ^ 2) (ℓ := fun i => c₀ * (m * C ^ i + 1))
    (U := fun i => UniformBounds_1 o h (m * C ^ i) B) (y := y) (fun a R d C Y e δ => differential_independence_3.rel_index_bound_and_finite_cover add_lt_of_lt_1 (T.dyadic_quadratic_valuation_bound a) R)
    (fun a => ⟨(matrix_submodule_bound_combined a).2.2.1, (matrix_submodule_bound_combined a).2.2.2, fun k f p => by_contra fun n => by
      rw [(matrix_submodule_bound_combined a).2.1] at p
      rw [t1] at n
      exact (E.dim _ k _ f (m0 a) p (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
        (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt
        (Nat.lt_succ_self _)⟩)
    (fun a b e g p => p.imp fun s q => ⟨⟨q.1.1.trans (pow_le_pow_right₀ exists_quartic_decomposition.le (local_congruence_of_intertwining e)), q.1.2⟩, q.2⟩) (fun i g p => by
      have k : ∀ g ∈ UniformBounds_1 o h (m * C ^ i) B, ‖Q o g‖ ≤ (l : ℝ) ^ (c₀ * (m * C ^ i + 1)) := fun g p => by
        obtain ⟨s, u, -, t⟩ := bounded_exponential_approximation_exists o h p
        rw [← mul_one (Q o g), ← ex_mul_ex_eq_one_of_add_eq_zero h (add_neg_cancel s), ← mul_assoc]
        exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_sub_one_lt_one t)).trans (e₀ _ _ (by rwa [norm_neg])))
      exact t2 ▸ ⟨k g p, k _ (inv_mem p)⟩)
    ((T.dyadic_quadratic_valuation_bound 0).transfer_invariant_valuation_predicate.mul _ _ _ (map_ring_bifiltration_exp_mul_exp _ _ hf) _ (PositiveWeightFrame.exists_valuation_comparison_family j)) (by omega) ⟨x, t1 ▸ x1, mul_ne_zero deformed_anticommutator eventually_eq_of_equal_invariants⟩ (t1 ▸ gy.1) (fun g p =>
      let ⟨s, _, u, t⟩ := bounded_exponential_approximation_exists o h p; mul_eq_zero_of_left (exists_computable_phase_bound s _ g.2.1 u ((matrix_norm_lt_iff one_pos).1 t)) _) fun g a W s p n => by
      obtain ⟨r, q⟩ := (differential_comparison_family (o := o)).1 (bdd D l M ε is_term_sum lie_word_functional_list co scaled_det_eq_of_mem_span pl _ a W (general_position_smul g gy) (sum_mul_map_sub_sum a W s) p (t1 ▸ n))
      refine ⟨r, fun α N B e s' u u' t => t2 ▸ q α ⟨N - a, B, ?_, ?_, Set.image_subset_iff.2 t⟩⟩
      · rw [show a + 1 + (N - a) = N + 1 by omega]; exact sum_mul_map_sub_sum N B s'
      · rw [← local_subgroup_action_eq o, ← (matrix_submodule_bound_combined a).1]
        exact Set.Subset.antisymm ((coordinate_closure_mono le_rfl (u.trans subset_coordinate_closure)).trans (CompatibleLevelOperators.valuation_image_subset_of_divisor s.1)) u'
  obtain ⟨b, hb⟩ : ∃ b, b = m * C ^ i := ⟨_, rfl⟩
  have evr_100 : m ≤ b := hb ▸ Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  obtain ⟨b', e⟩ : ∃ b', b * C = (K + (2 * (c₀ * (b + 1)) + 1) * D.n ^ 2 + m * W.differential_anticommutes_with_action D ^ 2 + b') + c₁ := by
    obtain ⟨b', e⟩ := Nat.exists_eq_add_of_le (show K + (2 * (c₀ * (b + 1)) + 1) * D.n ^ 2 + m * W.differential_anticommutes_with_action D ^ 2 + c₁ ≤ b * C by
      have := Nat.mul_le_mul_right (D.n ^ 2) (show 2 * (c₀ * (b + 1)) + 1 ≤ b * (4 * c₀ + 1) by nlinarith)
      have := Nat.mul_le_mul_right (W.differential_anticommutes_with_action D ^ 2) evr_100
      have := Nat.le_mul_of_pos_left (K + c₁) (show 0 < b by omega)
      rw [hC]; nlinarith)
    exact ⟨b', by omega⟩
  have e' : m * C ^ (i + 1) = b * C := by rw [hb, pow_succ, mul_assoc]
  obtain ⟨α, a1, a2⟩ := e₁ _ B ((e'.trans e).ge.trans ((local_congruence_of_intertwining (Nat.succ_le_succ id)).trans lt.le))
  refine (H _ α (by rwa [e', e]) (by rwa [(matrix_submodule_bound_combined 0).1])).not_gt ?_
  calc _ = K * l ^ ((2 * (c₀ * (b + 1)) + 1) * D.n ^ 2) * ((v + w) * w + 1) ^ W.differential_anticommutes_with_action D ^ 2 := by rw [hK, ← hb, mul_pow, pow_mul]; ring
    _ < l ^ K * l ^ ((2 * (c₀ * (b + 1)) + 1) * D.n ^ 2) * (l ^ m) ^ W.differential_anticommutes_with_action D ^ 2 := Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self exists_square_decomposition_of_quartic) (by positivity)) (Nat.pow_le_pow_left dot_product_singleton_words.le _) (by positivity)
    _ ≤ _ := by rw [← pow_mul, ← pow_add, ← pow_add]; exact Nat.pow_le_pow_right derivation_finset_prod (Nat.le_add_right _ _)

end finite_scale_index.indexed_polynomial_row.PrimeMatrices_2
