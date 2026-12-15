import P.AdjointIntertwining_M61463
import P.AdjointOrbitApproximation_M06423
import P.ExistsUniformResidueBound_M58449

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.M
open Matrix Filter Topology finite_scale_index.L finite_scale_index.E finite_scale_index.E.comm_ring_condition
open W (BoundedCentralizerWitness bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation rational_matrix_bound_2 WronskianValuationBounds)
variable {D : IsHypersurfacePresentation} {r M : ℕ} [hr : Fact r.Prime] {α β : transform_compatible D.n ℚ}

theorem subalgebra_compatible_of_orthogonal {x : ℚ} {q : ℕ} {z : ℤ} (q0 : 0 < q) (h : q * x = z) : x.den ∣ q := by
  have := Rat.den_dvd z q
  rwa [Rat.divInt_eq_div, ← h, Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 q0.ne'), Int.natCast_dvd_natCast] at this
theorem exists_integer_of_denominator_dvd {x : ℚ} {q : ℕ} (h : x.den ∣ q) : ∃ z : ℤ, q * x = z :=
  h.elim fun c e => ⟨c * x.num, by rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]; push_cast; ring⟩
theorem matrix_relation_combine {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : complex_coordinate_condition D.n R) : (ad D.L R x).map φ = ad D.L S (φ ∘ x) := by
  ext; simp only [ad, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_intCast, Function.comp]
theorem injective_complex_linear_extension {n : ℕ} : Function.Injective (complex_linear_map_of_rational (l := r) (n := n)) := Matrix.map_injective Rat.cast_injective
theorem period_isogeny_mul (a : α ∈ PeriodIsogenyData D r M) (b : β ∈ PeriodIsogenyData D r M) : α * β ∈ PeriodIsogenyData D r M :=
  let ⟨_, c, e⟩ := (bounded_doubled_coordinates r D M).mul_mem ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
  injective_complex_linear_extension (r := r) ((map_mul (intermediate_field_of_polynomial_hypotheses ℚ_[r]) α β).trans e) ▸ c
theorem doubled_coordinates_bound (a : α ∈ PeriodIsogenyData D r M) : ∃ β ∈ PeriodIsogenyData D r M, α * β = 1 := by
  obtain ⟨h, β, B, i, a1, a2, a3, e⟩ := (exists_generated_affine_relation hr.1.pos).1 a
  have i' : exists_positive_trace_ratio α * exists_positive_trace_ratio β = 1 := by rw [← matrix_transform_mul_1, i, trace_ratio_one]
  refine ⟨β, (exists_generated_affine_relation hr.1.pos).2 ⟨⟨SurjectiveParabolicLieEndomorphism.exi_104 h.1 i, (inv_eq_right_inv i' ▸ analytic_on_complex_ball.P.finite_family_inv ⟨⟨isUnit_det_of_right_inverse i', hom_intertwines_ad h⟩, h.2⟩).2⟩,
    α, -(B * β), mul_eq_one_comm.1 i, a2, a1, fun p q => neg_mem (a3.mul a2 p q), ?_⟩, i⟩
  rw [← i, e, add_mul, one_mul, smul_mul_assoc, smul_neg, add_neg_cancel_right]
theorem isogeny_mem_bounded_centralizer (add_le_mul_add_div : 3 < r) (split_frame_polynomial_bound : ∀ α (q : ℕ), D.OrderedFamilyIso D α → q.Coprime 3 → IsIntegral ℤ (((q : ℚ) / 3) • (α - 1)) → bifiltration_and_deriv_compatibility_of_over α ∈ BoundedCentralizerWitness D)
    (a : α ∈ PeriodIsogenyData D r 3) : bifiltration_and_deriv_compatibility_of_over α ∈ BoundedCentralizerWitness D := by
  obtain ⟨j, A, e⟩ := a.2.2
  refine split_frame_polynomial_bound α (r ^ j) (ordered_family_iso_of_period_isogeny a) (((Nat.coprime_primes hr.1 Nat.prime_three).2 add_le_mul_add_div.ne').pow_left j) ?_
  rw [div_eq_inv_mul, mul_smul, Nat.cast_pow, e, Nat.cast_ofNat, inv_smul_smul₀ three_ne_zero]
  exact A.isIntegral.map (local_parameter ℚ).toIntAlgHom
theorem isogeny_norm_bound (a : α ∈ PeriodIsogenyData D r M) {B : ℕ} (constantZero_1 : B ≠ 0) (h : ‖complex_linear_map_of_rational (l := r) α‖ ≤ B) : rational_matrix_bound_2 (B * r) α := by
  obtain ⟨-, _, _, -, a1, -⟩ := (exists_generated_affine_relation hr.1.pos).1 a
  refine ⟨r ^ (Nat.log r B + 1), pow_pos hr.1.pos _, Nat.mul_le_mul_right r (Nat.pow_log_le_self r constantZero_1), fun p q =>
    (exists_int_of_padic_norm_le_one (mul_mem (natCast_mem _ _) (a1 p q)) ?_).elim fun z => subalgebra_compatible_of_orthogonal (pow_pos hr.1.pos _)⟩
  rw [Rat.cast_mul, norm_mul, Rat.cast_natCast, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_one₀ (pow_pos (Nat.cast_pos.2 hr.1.pos) _)]
  exact ((padic_inv_norm_le_of_dvd (Nat.cast_nonneg B)).1 h p q).trans (by exact_mod_cast (Nat.lt_pow_succ_log_self hr.1.one_lt B).le)
theorem exists_congruence_lift_1 {j : ℕ} {γ : matrix_transformation_group D.n} (m : γ ∈ D.norm_kronecker_eq_mul (3 * r ^ j)) : ‖complex_linear_map_of_rational (l := r) (pairing_condition_of_abs_det_le γ) - 1‖ ≤ ‖(r : ℚ_[r])‖ ^ j := by
  choose B hB using (((canonical_heights D _).1 γ).1 m).2
  have e : γ.1 - 1 = ((r : ℤ) ^ j) • ((3 : ℤ) • of B) := Matrix.ext fun p q => (hB p q).trans (by simp; ring)
  rw [show complex_linear_map_of_rational (pairing_condition_of_abs_det_le γ) = local_parameter ℚ_[r] γ.1 from ContinuousPrimeFamilies.map_integral_transform γ, ← (local_parameter ℚ_[r]).map_one, ← map_sub, e, local_parameter_nsmul_1, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (nz _)).trans_eq (by simp)
theorem prime_isogeny_norm_estimate (add_le_mul_add_div : 3 < r) (a : α ∈ PeriodIsogenyData D r 3) {j : ℕ} (h : ‖complex_linear_map_of_rational (l := r) α - 1‖ < ‖(r : ℚ_[r])‖ ^ j) : ∃ γ ∈ D.norm_kronecker_eq_mul (3 * r ^ j), pairing_condition_of_abs_det_le γ = α := by
  obtain ⟨β, b, i⟩ := doubled_coordinates_bound a
  obtain ⟨-, _, B, -, a1, -, a3, e⟩ := (exists_generated_affine_relation hr.1.pos).1 a
  obtain ⟨-, _, _, -, evr_100, -⟩ := (exists_generated_affine_relation hr.1.pos).1 b
  obtain ⟨v, exists_uniform_adjoint_residual_bound, n1, power_growth_estimate_of_le_pow⟩ := square_corner_bounds_inv (h.trans_le (pow_le_one₀ tendsto_inv_pow_at_top_zero.le intertwine_and_conjugate_hom.le))
  obtain rfl : v = complex_linear_map_of_rational β := (inv_eq_right_inv exists_uniform_adjoint_residual_bound).symm.trans (inv_eq_right_inv ((map_mul (intermediate_field_of_polynomial_hypotheses ℚ_[r]) α β).symm.trans (by rw [i, map_one])))
  choose A hA using fun p q => exists_int_of_padic_norm_le_one (a1 p q) ((padic_inv_norm_le_of_dvd zero_le_one).1 n1 p q)
  choose A' hA' using fun p q => exists_int_of_padic_norm_le_one (evr_100 p q) ((padic_inv_norm_le_of_dvd zero_le_one).1 power_growth_estimate_of_le_pow p q)
  obtain rfl : α = local_parameter ℚ (of A) := Matrix.ext hA
  obtain rfl : β = local_parameter ℚ (of A') := Matrix.ext hA'
  have sum_imaginary_smul_eq : Function.Injective (local_parameter ℚ (n := D.n)) := Matrix.map_injective Int.cast_injective
  have i' : of A * of A' = 1 := sum_imaginary_smul_eq (by rw [map_mul, i, map_one])
  have c : ∀ x, local_parameter ℚ (ad D.L ℤ x) = ad D.L ℚ (Int.castRingHom ℚ ∘ x) := matrix_relation_combine _
  have iR : local_parameter ℝ (of A) * exists_positive_trace_ratio (local_parameter ℚ (of A')) = 1 :=
    (congrArg (· * exists_positive_trace_ratio (local_parameter ℚ (of A'))) (local_parameter_base_change (K := ℝ) _).symm).trans ((matrix_transform_mul_1 _ _).symm.trans (by rw [i, trace_ratio_one]))
  refine ⟨⟨_, _, i', mul_eq_one_comm.1 i'⟩, ((canonical_heights D _).1 _).2 ⟨⟨?_, subset_antisymm ?_ ?_⟩, ?_⟩, rfl⟩
  · refine fun x => sum_imaginary_smul_eq ?_
    rw [map_mul, map_mul, c, c, a.1.1]
    exact congrArg (ad D.L ℚ · * _) (funext fun k => (RingHom.map_mulVec _ _ x k).symm)
  · rintro _ ⟨y, m, rfl⟩
    exact Set.mem_of_eq_of_mem (congrArg (· *ᵥ y) (local_parameter_base_change (K := ℝ) _).symm) (a.1.2 y m)
  · exact fun y m => ⟨_, b.1.2 y m, (mulVec_mulVec y _ _).trans ((congrArg (· *ᵥ y) iR).trans (one_mulVec y))⟩
  intro p q
  have e1 : (((of A - 1 : transform_compatible D.n ℤ) p q : ℤ) : ℚ) = (3 : ℕ) * B p q :=
    congrFun₂ (show local_parameter ℚ (of A - 1) = ((3 : ℕ) : ℚ) • B by rw [map_sub, map_one, e, add_sub_cancel_left]) p q
  have e2 := ((matrix_norm_lt_iff (pow_pos tendsto_inv_pow_at_top_zero j)).1 h p q).le
  rw [show complex_linear_map_of_rational (local_parameter ℚ (of A)) = local_parameter ℚ_[r] (of A) from local_parameter_base_change _, ← (local_parameter ℚ_[r]).map_one, ← map_sub] at e2
  obtain ⟨k, z, spe_100⟩ := a3 p q
  have cp : ∀ k, IsCoprime ((3 : ℕ) : ℤ) (r ^ k) := fun k =>
    (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes Nat.prime_three hr.1).2 add_le_mul_add_div.ne)).pow_right
  rw [Nat.cast_mul, Nat.cast_pow]
  exact (cp j).mul_dvd ((cp k).dvd_of_dvd_mul_left ⟨z, Int.cast_injective (α := ℚ) (by
    rw [Int.cast_mul, e1, Int.cast_mul, ← spe_100]; push_cast; ring)⟩) (exists_monic_division_degree_bound e2)

omit hr in
theorem wronskian_bounds_of_group_data (num : finite_fiber_closure) (tr : monomial_parameter_count_condition) (exists_valuation_comparison_family : polynomial_extension_criterion) {D₀ : IsHypersurfacePresentation} (s₀ : W.valuative_differential_condition D₀) {y₀} (hy : y₀ ∈ D₀.X) (n : ℕ) : ∃ d : ℕ, ∀ D ι (X : ℕ),
    W.valuative_differential_condition D → D.n ≤ n → W.bounded_presentation_embedding D₀ D ι X X → WronskianValuationBounds D (2 * (d * X) ^ 2) (aeval_eq_zero_iff_of_prime_relation ι y₀) := by
  obtain ⟨c, c0, num⟩ := num n
  have ev : ∀ m : Fin (n + 1), ∀ᶠ t in 𝓝 y₀, ∀ D ι (X : ℕ), W.valuative_differential_condition D → D.n = m → W.bounded_presentation_embedding D₀ D ι X X →
      256 * c * quadratic_forms_eq_sum_embeddings D (aeval_eq_zero_iff_of_prime_relation ι y₀) (aeval_eq_zero_iff_of_prime_relation ι (t - y₀)) < 1 := fun m => by
    by_cases! h : ∀ D ι (X : ℕ), W.valuative_differential_condition D → D.n = m → ¬ W.bounded_presentation_embedding D₀ D ι X X
    · exact .of_forall fun _ D ι X a b c => (h D ι X a b c).elim
    obtain ⟨D', ι', X', a', b', c'⟩ := h
    have k : Continuous fun t => aeval_eq_zero_iff_of_prime_relation ι' (t - y₀) := continuous_const.matrix_mulVec (continuous_sub_right y₀)
    filter_upwards [(((k.dotProduct ((continuous_const (y := D'.exists_exponential_summability (aeval_eq_zero_iff_of_prime_relation ι' y₀))).matrix_mulVec k)).const_mul (256 * c : ℝ)).tendsto
      y₀).eventually_lt_const (u := 1) (by simp [aeval_eq_zero_iff_of_prime_relation])] with t l D ι X a b d
    obtain ⟨g, g1, g2, -⟩ := exists_valuation_comparison_family D₀ D ι D' ι' _ _ _ _ s₀ a a' d c' (b.trans b'.symm)
    have e : ∀ v, g *ᵥ aeval_eq_zero_iff_of_prime_relation ι v = aeval_eq_zero_iff_of_prime_relation ι' v := fun v => (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) g2)
    rwa [← (tr D D' g g1).2.1, e, e]
  obtain ⟨t, ht⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds (eventually_all.2 ev)
  refine ⟨∏ i, (t i).den, fun D ι X sp le eval_eq_zero_of_aeval_eq_zero_of_indep => ⟨eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.1 _ hy, fun a a0 => ?_⟩⟩
  replace ht : 256 * c * quadratic_forms_eq_sum_embeddings D (aeval_eq_zero_iff_of_prime_relation ι y₀) (exists_positive_trace_ratio ι *ᵥ (cartier_operator_of_perfect_field t - y₀)) < 1 := ht ⟨D.n, Nat.lt_succ_of_le le⟩ D ι X sp rfl eval_eq_zero_of_aeval_eq_zero_of_indep
  obtain ⟨⟨q, q0, coordinate_field_condition_var, exi_145⟩, -, -, m, -⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep
  obtain ⟨-, -, -, -, -, -, n1, power_growth_estimate_of_le_pow⟩ := num D le _ (m _ hy) _ (m _ hy)
  have pd : ∀ v, v ≠ 0 → 0 < quadratic_forms_eq_sum_embeddings D (aeval_eq_zero_iff_of_prime_relation ι y₀) v := fun v => (mem_homogeneous_system_1 (m _ hy)).2.dotProduct_mulVec_pos
  have nn : ∀ v, 0 ≤ quadratic_forms_eq_sum_embeddings D (aeval_eq_zero_iff_of_prime_relation ι y₀) v := fun v => (mem_homogeneous_system_1 (m _ hy)).2.posSemidef.dotProduct_mulVec_nonneg v
  choose u hu using fun i k => exists_integer_of_denominator_dvd (exi_145 i k)
  choose w hw using fun k => exists_integer_of_denominator_dvd (Finset.dvd_prod_of_mem (fun i => (t i).den) (Finset.mem_univ k))
  have d0 : 0 < ∏ i, (t i).den := Finset.prod_pos fun i _ => (t i).pos
  generalize ∏ i, (t i).den = d at hw d0 ⊢
  have eT : cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (of u *ᵥ w)) = (d * q : ℝ) • (aeval_eq_zero_iff_of_prime_relation ι y₀ + exists_positive_trace_ratio ι *ᵥ (cartier_operator_of_perfect_field t - y₀)) := by
    rw [mulVec_sub, show aeval_eq_zero_iff_of_prime_relation ι y₀ = exists_positive_trace_ratio ι *ᵥ y₀ from rfl, add_sub_cancel, lifted_matrix_mul_vec]
    refine funext fun i => (congrArg Rat.cast (show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (of u *ᵥ w) i = d * q * (ι *ᵥ t) i from ?_)).trans (by simp [cartier_operator_of_perfect_field])
    simp only [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, of_apply, ← hu, ← hw, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have exists_unimodular_congr_lower_bound_of_diag : ∀ x : complex_coordinate_condition D.n ℤ, cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x) = (x ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ x : ℤ) := fun x => by
    simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, scaled_mul_mem_filtration, mulVec, dotProduct]
  have shifted_commutator_sandwich_eq_zero := exists_unimodular_congr_lower_bound_of_diag (ad D.L ℤ (of u *ᵥ w) *ᵥ a)
  rw [show cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (ad D.L ℤ (of u *ᵥ w) *ᵥ a)) = ad D.L ℝ (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (of u *ᵥ w))) *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) from funext fun i =>
    (RingHom.map_mulVec ((Rat.castHom ℝ).comp (Int.castRingHom ℚ)) _ a i).trans (by rw [matrix_relation_combine]; rfl), eT, ad_smul_of_comm_ring, ad_add_3, smul_mulVec, add_mulVec,
    mulVec_smul, smul_dotProduct, dotProduct_smul, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    scaled_pairing_comm (ad D.L ℝ (exists_positive_trace_ratio ι *ᵥ _) *ᵥ _) (ad D.L ℝ (aeval_eq_zero_iff_of_prime_relation ι y₀) *ᵥ _), smul_eq_mul, smul_eq_mul] at shifted_commutator_sandwich_eq_zero
  have is_compatible_lie_extension := pd (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) fun e => a0 (funext fun i => by simpa [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero] using congrFun e i)
  have mul_106 := exists_unimodular_congr_lower_bound_of_diag a
  change 1 ≤ _ * quadratic_forms_eq_sum_embeddings D _ _
  generalize cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = b at shifted_commutator_sandwich_eq_zero mul_106 is_compatible_lie_extension ⊢
  generalize exists_positive_trace_ratio ι *ᵥ (cartier_operator_of_perfect_field t - y₀) = v at shifted_commutator_sandwich_eq_zero ht
  generalize aeval_eq_zero_iff_of_prime_relation ι y₀ = y at *
  have f : quadratic_forms_eq_sum_embeddings D y b = -(b ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ b) + 2 * ((ad D.L ℝ y *ᵥ b) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ ad D.L ℝ y *ᵥ b) := by
    rw [ad_skew_adjoint, quadratic_forms_eq_sum_embeddings, show D.exists_exponential_summability y = -(scaled_mul_mem_filtration D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)) from rfl]
    simp only [neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_smul, dotProduct_neg,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have c1 : (1 : ℝ) ≤ c := by exact_mod_cast c0
  have evr_100 := abs_le.1 (abs_le_of_sq_le_sq (b := quadratic_forms_eq_sum_embeddings D y b / 16) ((power_growth_estimate_of_le_pow _ _).2.trans ((mul_le_mul ((power_growth_estimate_of_le_pow y b).1.trans
    (mul_le_mul_of_nonneg_right n1 is_compatible_lie_extension.le)) (power_growth_estimate_of_le_pow v b).1 (nn _) (by positivity)).trans (by nlinarith [mul_pos is_compatible_lie_extension is_compatible_lie_extension]))) (by positivity))
  have blm_100 := abs_le.1 ((abs_le_of_sq_le_sq ((power_growth_estimate_of_le_pow _ _).2.trans_eq (sq _).symm) (nn _)).trans ((power_growth_estimate_of_le_pow v b).1.trans
    (mul_le_mul_of_nonneg_right (show quadratic_forms_eq_sum_embeddings D y v ≤ 1 / 16 by nlinarith [nn v]) is_compatible_lie_extension.le)))
  have s0 : (0 : ℝ) < (d * q) ^ 2 := by positivity
  have z : (0 : ℝ) < (2 * ((ad D.L ℤ (of u *ᵥ w) *ᵥ a) ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ ad D.L ℤ (of u *ᵥ w) *ᵥ a) - (d * q) ^ 2 * (a ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ a) : ℤ) := by
    push_cast; rw [← shifted_commutator_sandwich_eq_zero, ← mul_106]; nlinarith
  have map_zeta_ratio_inv_action := (Int.cast_one_le_of_pos (R := ℝ) (Int.cast_pos.1 z))
  have l : ((d : ℝ) * q) ^ 2 ≤ (d * X) ^ 2 := by gcongr
  push_cast at map_zeta_ratio_inv_action ⊢
  rw [← shifted_commutator_sandwich_eq_zero, ← mul_106] at map_zeta_ratio_inv_action
  nlinarith

end finite_scale_index.polynomial_differentiation_condition_1.M
