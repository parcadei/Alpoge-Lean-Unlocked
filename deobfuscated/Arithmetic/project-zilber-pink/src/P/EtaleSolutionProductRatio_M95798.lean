import P.ExistsUniformValuationBoundOfIsAlgebra_M77903
import P.LocalCongruenceOfIntertwining_M77392
import P.ExistsUniformValuationBoundOfIsAlgebra_M06671
import P.AnalyticDifferentialHypothesisHolds_M96144

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.PeriodIsogenyData
open finite_scale_index finite_scale_index.IsHypersurfacePresentation finite_scale_index.lie_matrix_subgroup.Int_100 Matrix Complex Filter Topology Metric Asymptotics
open PolynomialMethods.K (Sc ScaleDominates o097893 det_102 bound_of_contains_special_linear special_linear_bound_aux)
open finite_scale_index.L (exists_congruent_lift_of_small_coordinates SurjectiveParabolicLieEndomorphism)
open finite_scale_index.N (ProductFieldAutomorphism)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility analytic_differential_hypothesis_6)
variable {n : ℕ}

theorem exists_approx_of_decomposition_invariant {γ : transform_compatible n ℤ} (h : ConjugatePeriodLattice 3 γ 1) (k : ℕ) : ∃ W : transform_compatible n ℤ, W.det ≠ 0 ∧ γ ^ 3 ^ k - 1 = (3 : ℤ) ^ k • (W * (γ - 1)) := by
  choose A hA using h
  have e : γ - 1 = (3 : ℤ) • Matrix.of A := Matrix.ext hA
  induction k with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨W, w, f⟩ := ih
    obtain ⟨c, hc⟩ : ∃ c, c = (3 : ℤ) ^ k • (W * Matrix.of A) := ⟨_, rfl⟩
    have f' : γ ^ 3 ^ k = 1 + (3 : ℤ) • c := by rw [← sub_eq_iff_eq_add', f, e, hc, mul_smul_comm, smul_comm]
    refine ⟨(1 + (3 : ℤ) • (c + c * c)) * W, ?_, ?_⟩
    · rw [det_mul, det_one_add_smul]
      exact mul_ne_zero (by omega) w
    · rw [pow_succ 3 k, pow_mul, pow_succ' (3 : ℤ) k, mul_smul, mul_assoc, ← mul_smul_comm ((3 : ℤ) ^ k), ← f, f']
      simp only [pow_succ, pow_zero, one_mul, add_sub_cancel_left, add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, mul_one,
        mul_assoc]
      module
theorem compressed_linear_combination {γ M : transform_compatible n ℤ} (h : ConjugatePeriodLattice 3 γ 1) {k : ℕ} (e : (γ ^ 3 ^ k - 1) * M = 0) : (γ - 1) * M = 0 := by
  obtain ⟨W, w, f⟩ := exists_approx_of_decomposition_invariant h k
  rw [f, smul_mul_assoc, mul_assoc] at e
  have := congrArg (W.adjugate * ·) ((smul_eq_zero.1 e).resolve_left (by positivity))
  beta_reduce at this
  rw [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, mul_zero] at this
  exact (smul_eq_zero.1 this).resolve_left w
def indexed_series_transform (f : ℕ → transform_compatible n ℤ) : Prop := ∀ i j, (fun k => (f k i j : ℝ)) =O[atTop] fun k => (9 : ℝ) ^ k
theorem indexed_series_transform.fg_adjoin_and_is_transcendence_basis {f g : ℕ → transform_compatible n ℤ} (h : indexed_series_transform f) (h' : indexed_series_transform g) : indexed_series_transform fun k => f k - g k := fun i j =>
  ((h i j).sub (h' i j)).congr_left fun _ => (Int.cast_sub _ _).symm
theorem mem_of_coordinate_extension {P : transform_compatible n ℤ → Prop} (q : ∀ a, P a → ConjugatePeriodLattice 3 a 1 ∧ indexed_series_transform fun k => a ^ 3 ^ k) (o : P 1) (m : ∀ {a b}, P a → P b → P (a * b))
    {a b c : transform_compatible n ℤ} (ha : P a) (hb : P b) (hc : P c) (norm_bound_operator_action : Commute a b) (ac : Commute a c) (eval_eq_zero_of_aeval_eq_zero_of_indep : Commute b c) :
    (c - 1) * ((b - 1) * (a - 1)) = 0 := by
  have h := (((q _ (m (m ha hb) hc)).2.fg_adjoin_and_is_transcendence_basis (q _ (m ha hb)).2).fg_adjoin_and_is_transcendence_basis ((q _ (m ha hc)).2.fg_adjoin_and_is_transcendence_basis (q _ ha).2)).fg_adjoin_and_is_transcendence_basis
    (((q _ (m hb hc)).2.fg_adjoin_and_is_transcendence_basis (q _ hb).2).fg_adjoin_and_is_transcendence_basis ((q _ hc).2.fg_adjoin_and_is_transcendence_basis (q _ o).2))
  obtain ⟨k, hk⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => ((h i j).trans_isLittleO
    (isLittleO_pow_pow_of_lt_left (r₂ := 27) (by norm_num) (by norm_num))).bound one_half_pos).exists
  have e0 : (a * b * c) ^ 3 ^ k - (a * b) ^ 3 ^ k - ((a * c) ^ 3 ^ k - a ^ 3 ^ k) - ((b * c) ^ 3 ^ k - b ^ 3 ^ k - (c ^ 3 ^ k - 1 ^ 3 ^ k)) =
      (a ^ 3 ^ k - 1) * ((b ^ 3 ^ k - 1) * (c ^ 3 ^ k - 1)) := by
    rw [(ac.mul_left eval_eq_zero_of_aeval_eq_zero_of_indep).mul_pow, norm_bound_operator_action.mul_pow, ac.mul_pow, eval_eq_zero_of_aeval_eq_zero_of_indep.mul_pow, one_pow]
    simp only [mul_sub, sub_mul, one_mul, mul_one, mul_assoc]
    abel
  obtain ⟨E, e1⟩ : ∃ E, (a ^ 3 ^ k - 1) * ((b ^ 3 ^ k - 1) * (c ^ 3 ^ k - 1)) = (27 : ℤ) ^ k • E := by
    obtain ⟨_, -, f1⟩ := exists_approx_of_decomposition_invariant (q _ ha).1 k
    obtain ⟨_, -, f2⟩ := exists_approx_of_decomposition_invariant (q _ hb).1 k
    obtain ⟨_, -, map_ring_bifiltration_exp_mul_exp⟩ := exists_approx_of_decomposition_invariant (q _ hc).1 k
    rw [f1, f2, map_ring_bifiltration_exp_mul_exp, smul_mul_smul_comm, smul_mul_smul_comm, ← mul_pow, ← mul_pow]
    exact ⟨_, rfl⟩
  obtain rfl : E = 0 := Matrix.ext fun i j => by_contra fun z => by
    have l := hk i j
    have p : (0 : ℝ) < 27 ^ k := by positivity
    have u : (1 : ℝ) ≤ |(E i j : ℝ)| := by exact_mod_cast Int.one_le_abs z
    beta_reduce at l
    rw [e0, e1, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, norm_mul, Real.norm_of_nonneg p.le,
      Real.norm_eq_abs] at l
    nlinarith
  have cm : ∀ {x y : transform_compatible n ℤ}, Commute x y → Commute (x - 1) (y ^ 3 ^ k - 1) := fun h =>
    ((h.pow_right _).sub_right (Commute.one_right _)).sub_left (Commute.one_left _)
  have e2 := compressed_linear_combination (q _ ha).1 (e1.trans (smul_zero _))
  rw [(cm norm_bound_operator_action).left_comm] at e2
  have spe_100 := compressed_linear_combination (q _ hb).1 e2
  rw [(cm ac).eq, (cm eval_eq_zero_of_aeval_eq_zero_of_indep).left_comm] at spe_100
  exact compressed_linear_combination (q _ hc).1 spe_100

theorem eta_100 {L : IntegralLieBracket n} {y : complex_coordinate_condition n ℝ} (h : y ∈ homogeneous_system_of_integral_extension L) {U : transform_compatible n ℚ} (a : SurjectiveParabolicLieEndomorphism L (1 + U)) (z : U * (U * U) = 0) :
    ∃ N, U - (2 : ℚ)⁻¹ • (U * U) = ad L ℚ N := finite_scale_index.L.exists_ad_eq_of_derivation h fun x => by
  have st : ∀ s t : ℚ, SurjectiveParabolicLieEndomorphism L (1 + s • U + t • (U * U)) → SurjectiveParabolicLieEndomorphism L (1 + (s + 1) • U + (t + s) • (U * U)) := fun s t b => by
    convert a.mul b using 1
    simp only [mul_add, add_mul, mul_smul_comm, one_mul, mul_one, z]
    module
  have h1 : SurjectiveParabolicLieEndomorphism L (1 + (1 : ℚ) • U + (0 : ℚ) • (U * U)) := by rwa [one_smul, zero_smul, add_zero]
  have e1 := h1 x
  have e2 := st _ _ h1 x
  have spe_100 := st _ _ (st _ _ h1) x
  have finite_prime_condition_of_max_valuation_diff := st _ _ (st _ _ (st _ _ h1)) x
  generalize U * U = W at e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff ⊢
  simp only [add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, finite_scale_index.L.ad_add_3, finite_scale_index.L.ad_sub_1, finite_scale_index.L.ad_smul_of_comm_ring, mul_add, add_mul, mul_sub, sub_mul,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff ⊢
  linear_combination (norm := module) (-4 : ℚ) • e1 + (3 : ℚ) • e2 - (4 / 3 : ℚ) • spe_100 + (1 / 4 : ℚ) • finite_prime_condition_of_max_valuation_diff

variable {D : IsHypersurfacePresentation}
theorem ball_subset_of_local_bounds (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : analytic_differential_hypothesis_6) {β : ℂ → complex_coordinate_condition D.n ℝ} (m : Set.MapsTo β matrix_point_compatibility D.X) (a : DifferentiableOn ℂ (fun u => D.co D.y₀ (β u)) matrix_point_compatibility) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ matrix_point_compatibility, ‖β u + D.y₀‖ ≤ C * SiegelGeometry.holds_for_admissible_forms.exists_integral_lift_of_integer u := by
  obtain ⟨b, hb⟩ : ∃ b : ℂ → complex_coordinate_condition D.n ℝ, ∀ u, b u = fun i => (D.co D.y₀ (β u) i).re := ⟨_, fun _ => rfl⟩
  have h : ∀ u ∈ matrix_point_compatibility, b u ∈ L.block_diagonal_adjoint D.L D.y₀ ∧ (1 - ad D.L ℝ (b u)) *ᵥ (β u + D.y₀) = (2 : ℝ) • D.y₀ := fun u hu => by
    obtain ⟨c, hc, e⟩ := (L.map_mem_valuation_subring_iff D.mem).1.subset (m hu)
    have : b u = c := by rw [hb, ← e, L.normalized_pairing_eq D.mem hc]; exact L.real_part_pairing_eq_1 _ _
    rw [this, mulVec_add, (L.cayley_transform_eq_iff hc).1 e.symm, ← add_mulVec, add_add_sub_cancel, add_mulVec, one_mulVec, two_smul]
    exact ⟨hc, rfl⟩
  obtain ⟨s, s0, hs⟩ := holds_after_finite_extension.AnalyticMap_3.involution_compression (h I (by simp : 0 < I.im)).1.2
  refine ⟨2 * (D.n * ‖L.finite_type_of_open_fiber_point D.L D.y₀ *ᵥ D.y₀‖) / s, by positivity, fun u hu => ?_⟩
  have u0 : 0 < u.im := hu
  have com_109 : 0 < SiegelGeometry.holds_for_admissible_forms.exists_integral_lift_of_integer u := div_pos (pow_pos (norm_pos_iff.2 fun e => by
    have := congrArg im e
    rw [add_im, I_im, zero_im] at this
    linarith) 2) u0
  have e := (h u hu).2
  generalize β u + D.y₀ = v at e ⊢
  by_cases z : v = 0
  · rw [z, norm_zero]; positivity
  have im : ∀ w, (I * (((v ⬝ᵥ L.finite_type_of_open_fiber_point D.L D.y₀ *ᵥ v : ℝ) : ℂ) + ∑ i, (((v ᵥ* (L.finite_type_of_open_fiber_point D.L D.y₀ * ad D.L ℝ v)) i : ℝ) : ℂ) * D.co D.y₀ (β w) i)).im =
      v ⬝ᵥ (L.finite_type_of_open_fiber_point D.L D.y₀ * (1 - ad D.L ℝ (b w))) *ᵥ v := fun w => by
    rw [mul_sub, mul_one, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, L.ad_mul_vec_eq_neg_swap, mulVec_neg, dotProduct_neg, sub_neg_eq_add,
      mulVec_mulVec, dotProduct_mulVec v (_ * _), hb, I_mul_im, add_re, ofReal_re, re_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => re_ofReal_mul _ _)
  have k := (ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ (((DifferentiableOn.fun_sum fun i _ => (differentiableOn_pi.1 a i).const_mul _).const_add _).const_mul I)
    (fun w hw => ((h w hw).1.2.dotProduct_mulVec_pos z).trans_eq (im w).symm) u hu).1
  rw [im, im, div_le_iff₀ com_109, ← mulVec_mulVec v _ (1 - ad D.L ℝ (b u)), e, mulVec_smul, dotProduct_smul, smul_eq_mul] at k
  have d := (le_abs_self _).trans (abs_dot_product_le_1 (norm_le_pi_norm v) (norm_le_pi_norm (L.finite_type_of_open_fiber_point D.L D.y₀ *ᵥ D.y₀)))
  rw [div_mul_eq_mul_div, le_div_iff₀ s0]
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 z)
  nlinarith [(hs v).trans k, mul_le_mul_of_nonneg_right d com_109.le]

section
variable {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {s : Sc} {i j : ℕ} {x x' : K} {P P' : transform_compatible n K}
def AnalyticParametrization (s : Sc) (j : ℕ) (x : K) : Prop := |x| ≤ (s.arithmetic_function_family_of_intertwining j : K)
def pair_indexed_matrix (s : Sc) (j : ℕ) (P : transform_compatible n K) : Prop := ∀ p q, AnalyticParametrization s j (P p q)
theorem AnalyticParametrization.reindex_bounded_family (m : ℕ) [ScaleDominates s m i] (h : |x| ≤ m) (l : i ≤ j := by first | decide | omega) : AnalyticParametrization s j x := h.trans (Nat.cast_le.2 (o097893 s m j l))
theorem AnalyticParametrization.up (h : AnalyticParametrization s i x) (l : i ≤ j := by omega) : AnalyticParametrization s j x := .reindex_bounded_family (s.arithmetic_function_family_of_intertwining i) h l
theorem pair_indexed_matrix.up (h : pair_indexed_matrix s i P) (l : i ≤ j := by omega) : pair_indexed_matrix s j P := fun p q => (h p q).up l
theorem AnalyticParametrization.mul (h : AnalyticParametrization s j x) (h' : AnalyticParametrization s j x') : AnalyticParametrization s (j + 1) (x * x') := .reindex_bounded_family (s.arithmetic_function_family_of_intertwining j * s.arithmetic_function_family_of_intertwining j) (by
  rw [abs_mul, Nat.cast_mul]; exact mul_le_mul h h' (abs_nonneg _) (Nat.cast_nonneg _))
theorem AnalyticParametrization.add (h : AnalyticParametrization s j x) (h' : AnalyticParametrization s j x') : AnalyticParametrization s (j + 1) (x + x') := .reindex_bounded_family (s.arithmetic_function_family_of_intertwining j + s.arithmetic_function_family_of_intertwining j) (by
  rw [Nat.cast_add]; exact (abs_add_le _ _).trans (add_le_add h h'))
theorem AnalyticParametrization.exi_106 (h : AnalyticParametrization s j x) : AnalyticParametrization s j (-x) := (abs_neg x).trans_le h
theorem AnalyticParametrization.fg_adjoin_and_is_transcendence_basis (h : AnalyticParametrization s j x) (h' : AnalyticParametrization s j x') : AnalyticParametrization s (j + 1) (x - x') := sub_eq_add_neg x x' ▸ h.add h'.exi_106
theorem AnalyticParametrization.derivation_valuation_bound_mono {z : ℤ} (h : AnalyticParametrization s j z) : AnalyticParametrization s j (z : K) := by unfold AnalyticParametrization at *; exact_mod_cast h
theorem pair_indexed_matrix.tendsto_of_flat_valuation_transfer : pair_indexed_matrix s j (1 : transform_compatible n K) := fun p q => .reindex_bounded_family 1 (by rw [one_apply]; split_ifs <;> simp)
theorem AnalyticParametrization.differential_elimination_bound {R : ℕ} {b : ContainsSpecialLinear_1 R} (h : AnalyticParametrization (det_102 b) j x) (l : j ≤ 9999 := by omega) : |x| ≤ A 1 R := le_trans h (Nat.cast_le.2 (special_linear_bound_aux b j l))
variable [ScaleDominates s n 0]
theorem AnalyticParametrization.pol_100 {f : Fin n → K} (h : ∀ k, AnalyticParametrization s j (f k)) : AnalyticParametrization s (j + 1) (∑ k, f k) := .reindex_bounded_family (n * s.arithmetic_function_family_of_intertwining j)
  ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => h k).trans_eq (by simp)))
theorem AnalyticParametrization.dot_singleton_coordinate {u v : Fin n → K} (h : ∀ k, AnalyticParametrization s j (u k)) (h' : ∀ k, AnalyticParametrization s j (v k)) : AnalyticParametrization s (j + 2) (u ⬝ᵥ v) := .pol_100 fun k => (h k).mul (h' k)
theorem pair_indexed_matrix.mul (h : pair_indexed_matrix s j P) (h' : pair_indexed_matrix s j P') : pair_indexed_matrix s (j + 2) (P * P') := fun p q => AnalyticParametrization.dot_singleton_coordinate (h p) fun k => h' k q
theorem pair_indexed_matrix.det (h : pair_indexed_matrix s j P) : AnalyticParametrization s (j + 2) P.det := .reindex_bounded_family (n.factorial * s.arithmetic_function_family_of_intertwining j ^ n)
  ((Matrix.det_le (abv := AbsoluteValue.abs) h).trans_eq (by simp))
theorem pair_indexed_matrix.exists_spanning_families_of_power_bound (h : pair_indexed_matrix s j P) : pair_indexed_matrix s (j + 2) P.adjugate := fun p q => adjugate_apply P p q ▸ pair_indexed_matrix.det fun k l => by
  rw [updateRow_apply]
  split_ifs
  exacts [.reindex_bounded_family 1 (by rw [Pi.single_apply]; split_ifs <;> simp), h k l]
end
theorem coordinate_sq_le_inv_diag {P : transform_compatible n ℝ} (h : P.PosDef) (x : complex_coordinate_condition n ℝ) (i : Fin n) : x i ^ 2 ≤ P⁻¹ i i * (x ⬝ᵥ P *ᵥ x) := by
  have e : P *ᵥ P⁻¹ *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have e' : (P⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ P *ᵥ x = x i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Pᵀ = P from h.1, e, single_one_dotProduct]
  rw [show P⁻¹ i i = (P⁻¹ *ᵥ Pi.single i 1) i by rw [mulVec_single_one]; rfl]
  generalize P⁻¹ *ᵥ Pi.single i 1 = u at e e'
  have := discrim_le_zero (a := u i) (b := 2 * x i) (c := x ⬝ᵥ P *ᵥ x) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (x + t • u)
    simp only [star_trivial, mulVec_add, mulVec_smul, e, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, e',
      dotProduct_single_one, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at this
    linarith
  rw [discrim] at this
  linarith
theorem mul_ad_eq_zero_of_weights : (scaled_mul_mem_filtration D.L ℤ).det ≠ 0 := Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (L.killing_det_ne_zero (R := ℝ) D.mem))
section
variable {s : Sc} [ScaleDominates s D.n 0] (hc : ∀ i, pair_indexed_matrix s 0 (D.L.c i)) {y y' : complex_coordinate_condition D.n ℝ}
include hc
theorem exists_unimodular_congr_lower_bound_of_diag : pair_indexed_matrix s 3 (scaled_mul_mem_filtration D.L ℤ) := fun p q => AnalyticParametrization.pol_100 fun k => (hc p).mul (hc q) k k
theorem exists_uniform_theta_exponent (m : y ∈ homogeneous_system_of_integral_extension D.L) (q : ‖y‖ ≤ s.arithmetic_function_family_of_intertwining 0) : pair_indexed_matrix s 8 (D.exists_exponential_summability y) ∧ pair_indexed_matrix s 8 (D.exists_exponential_summability y)⁻¹ := by
  have exists_bounded_integer_kernel_generators : pair_indexed_matrix s 3 (scaled_mul_mem_filtration D.L ℝ) := fun p q => (exists_unimodular_congr_lower_bound_of_diag hc p q).derivation_valuation_bound_mono
  have d : AnalyticParametrization s 5 (scaled_mul_mem_filtration D.L ℝ).det⁻¹ := .reindex_bounded_family 1 (by
    rw [abs_inv, Nat.cast_one, ← show ((scaled_mul_mem_filtration D.L ℤ).det : ℝ) = (scaled_mul_mem_filtration D.L ℝ).det from Int.cast_det _]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs mul_ad_eq_zero_of_weights))
  have coordinate_evaluation_condition : pair_indexed_matrix s 6 (scaled_mul_mem_filtration D.L ℝ)⁻¹ := fun p q => by rw [Matrix.inv_def, Ring.inverse_eq_inv]; exact d.mul (exists_bounded_integer_kernel_generators.exists_spanning_families_of_power_bound p q)
  have a : pair_indexed_matrix s 2 (ad D.L ℝ y) := fun p r => by
    rw [ad, Matrix.sum_apply]; exact AnalyticParametrization.pol_100 fun k => AnalyticParametrization.mul ((norm_le_pi_norm y k).trans q) (hc k p r).derivation_valuation_bound_mono
  have t : pair_indexed_matrix s 6 (L.affine_map_intertwines D.L y) := fun p q => by
    rw [L.affine_map_intertwines, sq]; exact (pair_indexed_matrix.tendsto_of_flat_valuation_transfer p q).add ((AnalyticParametrization.reindex_bounded_family (x := (2 : ℝ)) 2 (by norm_num)).mul (a.mul a p q))
  have e : (D.exists_exponential_summability y)⁻¹ = -(L.affine_map_intertwines D.L y * (scaled_mul_mem_filtration D.L ℝ)⁻¹) := inv_eq_right_inv (by
    change -(scaled_mul_mem_filtration D.L ℝ * L.affine_map_intertwines D.L y) * _ = 1
    rw [neg_mul_neg, mul_assoc, ← mul_assoc (L.affine_map_intertwines D.L y), L.intertwiner_mul_self m.1, one_mul, mul_nonsing_inv _ (L.killing_det_ne_zero D.mem).isUnit])
  exact ⟨fun p q => (exists_bounded_integer_kernel_generators.up.mul t p q).exi_106, e ▸ fun p q => (t.mul coordinate_evaluation_condition p q).exi_106⟩
theorem hom_100 (m : y ∈ D.X) (m' : y' ∈ D.X) (q : ‖y‖ ≤ s.arithmetic_function_family_of_intertwining 0) {κ : ℝ} (k : 1 ≤ κ) (e : H.Eqv D κ y y') : ‖y'‖ ≤ s.arithmetic_function_family_of_intertwining 12 * κ ∧
    ∀ a, ProductFieldAutomorphism D a → a *ᵥ y = y' → ∀ p r, |a p r| ≤ s.arithmetic_function_family_of_intertwining 12 * κ ∧ |a⁻¹ p r| ≤ s.arithmetic_function_family_of_intertwining 12 * κ := by
  obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := exists_uniform_theta_exponent hc (L.mem_homogeneous_system_1 m) q
  have analytic_at_of_local_condition : (0 : ℝ) ≤ s.arithmetic_function_family_of_intertwining 12 := Nat.cast_nonneg _
  have lo : ∀ x w, x ⬝ᵥ D.exists_exponential_summability y *ᵥ x ≤ κ * w → AnalyticParametrization s 12 w → ∀ i, |x i| ≤ s.arithmetic_function_family_of_intertwining 12 * κ := fun x w h b i =>
    abs_le_of_sq_le_sq ((coordinate_sq_le_inv_diag (deriv_eval_eq_sum_linear_coeff_mul_deriv m) x i).trans ((mul_le_mul ((le_abs_self _).trans ((deriv_eq_sub_base_value i i).up (j := 12))) (h.trans (mul_le_mul
      (le_self_pow₀ k two_ne_zero) ((le_abs_self _).trans b) (nonneg_of_mul_nonneg_right ((dot_mul_vec_nonneg_of_mem m x).trans h) (by linarith))
        (by positivity))) (dot_mul_vec_nonneg_of_mem m x) analytic_at_of_local_condition).trans_eq (by ring))) (by positivity)
  have qq : ∀ y ∈ D.X, y ⬝ᵥ D.exists_exponential_summability y *ᵥ y = D.y₀ ⬝ᵥ D.exists_exponential_summability D.y₀ *ᵥ D.y₀ := fun y m => by
    obtain ⟨b, hb, rfl⟩ := trdeg_of_independent_coordinate_polynomials m
    rw [quadratic_form_change_basis hb.1, (inv_mul_vec_mul_vec_and_converse hb.1 _).1]
  have hy : ∀ k, AnalyticParametrization s 0 (y k) := fun k => (norm_le_pi_norm y k).trans q
  have eval_product_coeff_relation : ∀ r, AnalyticParametrization s 12 (Pi.single r 1 ⬝ᵥ D.exists_exponential_summability y *ᵥ Pi.single r 1) := fun r => by
    rw [mulVec_single_one, single_one_dotProduct]; exact (derivation_coordinate_eq_sum r r).up
  refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 (lo y' _ (e y').2 ?_), fun a h f p r => ⟨?_, ?_⟩⟩
  · rw [qq y' m', ← qq y m]
    exact AnalyticParametrization.dot_singleton_coordinate (fun k => (hy k).up) fun k => AnalyticParametrization.dot_singleton_coordinate (derivation_coordinate_eq_sum k) fun k => (hy k).up
  · have := lo (a *ᵥ Pi.single r 1) _ (e _).2 (by rw [← f, quadratic_form_change_basis h, (inv_mul_vec_mul_vec_and_converse h _).1]; exact eval_product_coeff_relation r) p
    rwa [mulVec_single_one] at this
  · have := lo (a⁻¹ *ᵥ Pi.single r 1) _ (by rw [← quadratic_form_change_basis h, f]; exact (e _).1) (eval_product_coeff_relation r) p
    rwa [mulVec_single_one] at this
end

variable {M R a : ℕ} {y : V a → complex_coordinate_condition D.n ℝ} {T : Fin a → matrix_transformation_group D.n} {z : V a}
theorem exists_simultaneous_valuation_decomposition (g : TranslatedThresholdFamily D R) (p : EquivariantAnalyticProjection M y T) {t : ℝ} (hz : z ∈ WeightedColumnData (3 / 4) a) (l : 4 * ‖z‖ ^ 2 ≤ t) :
    H.Eqv D ((8 * (t + 1)) ^ R) (y fun _ => t * I) (y z) := by
  have t0 : 0 ≤ t := le_trans (by positivity) l
  have t1 : 0 < t + 7 / 8 := by positivity
  have mt : Set.MapsTo (fun u : ℂ => (fun _ => t * I : V a) + u • (z - fun _ => t * I)) (ball 0 ((t + 1) / (t + 7 / 8))) (WeightedColumnData 1 a) :=
    fun u hu j => by
      have h1 : ‖z j - t * I‖ ≤ t + 7 / 8 := abs_le_of_sq_le_sq' (by
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z j) 2
        have h2 := hz j
        rw [Complex.sq_norm, normSq_apply] at this ⊢
        simp only [sub_re, sub_im, mul_I_re, mul_I_im, ofReal_re, ofReal_im, neg_zero, sub_zero]
        nlinarith) t1.le |>.2
      have h2 := (abs_le.1 ((abs_im_le_norm (u * (z j - t * I))).trans ((norm_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left h1 (norm_nonneg u))))).1
      rw [mem_ball_zero_iff, lt_div_iff₀ t1] at hu
      change -1 < ((t : ℂ) * I + u * (z j - t * I)).im
      rw [add_im, mul_I_im, ofReal_re]
      linarith
  have := g.exists_scalar_matrix _ 0 _ (p.2.1.comp mt) (p.2.2.1.comp (fun u _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const)) mt) 1 (by
    rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ t1]; linarith)
  simp only [Function.comp_apply, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, norm_one] at this
  rwa [div_sub_one t1.ne', div_div_div_cancel_right₀ t1.ne', show (t + 1) / (t + 1 - (t + 7 / 8)) = 8 * (t + 1) by ring] at this
theorem transcendence_under_algebraic_extension : WeightedColumnData (3 / 4) a ⊆ WeightedColumnData 1 a := fun _ h j => lt_trans (by norm_num) (h j)
theorem eq_zero_of_pairing_vanishes : (0 : V a) ∈ WeightedColumnData (3 / 4) a := fun _ => (by norm_num : -(3 / 4 : ℝ) < 0)
theorem equivalence_bound_along_parameter (g : TranslatedThresholdFamily D R) (p : EquivariantAnalyticProjection M y T) (hz : z ∈ WeightedColumnData (3 / 4) a) : H.Eqv D (32 ^ (2 * R) * (1 + ‖z‖) ^ (4 * R)) (y 0) (y z) := by
  have := norm_nonneg z
  refine eqv_mono (p.2.1 (transcendence_under_algebraic_extension eq_zero_of_pairing_vanishes)) (p.2.1 (transcendence_under_algebraic_extension hz)) ?_ (equiv_trans_1 (by positivity) (by positivity)
    (is_symm_smul_single_zero (exists_simultaneous_valuation_decomposition g p eq_zero_of_pairing_vanishes (by rw [norm_zero]; nlinarith))) (exists_simultaneous_valuation_decomposition g p hz le_rfl))
  rw [← pow_add, ← two_mul R, show 4 * R = 2 * (2 * R) by ring, pow_mul (1 + ‖z‖), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
theorem period_lattice_transform (p : EquivariantAnalyticProjection M y T) {γ : matrix_transformation_group D.n} (l : γ ∈ D.norm_kronecker_eq_mul 3) {m : V a} (r : ∀ j, (m j).im = 0 ∧ 0 ≤ (m j).re)
    (e : ∀ z ∈ WeightedColumnData 1 a, y (z + m) = arithmeticAction_1 γ (y z)) : indexed_series_transform fun k => γ.1 ^ 3 ^ k := fun i j => by
  have mt : Set.MapsTo (fun u : ℂ => u • m) matrix_point_compatibility (WeightedColumnData 1 a) := fun u hu j => by
    change -1 < (u * m j).im
    rw [mul_im, (r j).1, mul_zero, zero_add]
    exact neg_one_lt_zero.trans_le (mul_nonneg (le_of_lt hu) (r j).2)
  obtain ⟨C, C0, h⟩ := ball_subset_of_local_bounds SiegelGeometry.holds_for_admissible_forms.analytic_differential_hypothesis_holds_1 (β := fun u => y (u • m)) (p.2.1.comp mt) (p.2.2.1.differentiableOn.comp (by fun_prop) mt)
  obtain ⟨K, K0, hK⟩ := exists_uniform_residue_bound D
  have hc : ∀ k : ℕ, I + k ∈ matrix_point_compatibility := fun k => (by simp : 0 < (I + k).im)
  have f : ∀ k : ℕ, exists_congruent_lift_of_small_coordinates ℝ (γ ^ k) *ᵥ y ((I + (0 : ℕ)) • m) = y ((I + k) • m) := fun k => by
    induction k with
    | zero => rw [pow_zero]; exact one_matrix_action _
    | succ k ih => rw [Nat.cast_succ k, ← add_assoc, add_smul _ (1 : ℂ), one_smul, e ((I + k) • m) (mt (hc k)), ← ih, pow_succ']; exact matrix_mul_action_eq_comp_apply _ _ _
  refine .of_bound (K * ((1 + ‖D.y₀‖ + C * 9) * (1 + ‖y ((I + (0 : ℕ)) • m)‖))) (.of_forall fun k => ?_)
  have h1 := hK _ (finite_family_of_level (pow_mem l (3 ^ k))).1 (y ((I + (0 : ℕ)) • m)) (p.2.1 (mt (hc 0))) i j
  have shifted_commutator_sandwich_eq_zero : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
  have mul_106 : (1 : ℝ) ≤ 9 ^ k := one_le_pow₀ (by norm_num)
  have h2 : SiegelGeometry.holds_for_admissible_forms.exists_integral_lift_of_integer (I + (3 ^ k : ℕ)) ≤ 9 * 9 ^ k := by
    have : ‖I + ((3 ^ k : ℕ) : ℂ) + I‖ ≤ _ := norm_add₃_le
    rw [norm_I, norm_natCast, show ((3 ^ k : ℕ) : ℝ) = 3 ^ k by simp] at this
    rw [SiegelGeometry.holds_for_admissible_forms.exists_integral_lift_of_integer, add_im, I_im, natCast_im, add_zero, div_one, show (9 : ℝ) ^ k = 3 ^ k * 3 ^ k by rw [← mul_pow]; norm_num]
    exact (pow_le_pow_left₀ (norm_nonneg _) (this.trans (by linarith : _ ≤ (3 : ℝ) * 3 ^ k)) 2).trans_eq (by ring)
  have h3 : ‖y ((I + (3 ^ k : ℕ)) • m)‖ ≤ C * (9 * 9 ^ k) + ‖D.y₀‖ :=
    (norm_le_add_norm_add _ D.y₀).trans (add_le_add ((h _ (hc (3 ^ k))).trans (mul_le_mul_of_nonneg_left h2 C0)) le_rfl)
  rw [f] at h1
  rw [Real.norm_of_nonneg (zero_le_one.trans mul_106), mul_assoc, mul_right_comm]
  exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by
    nlinarith [mul_le_mul_of_nonneg_left mul_106 (norm_nonneg D.y₀)]) (by positivity)) K0)

theorem exists_combined_theta_data (j l : Fin a) : ((Pi.single j 1 : V a) l).im = 0 ∧ 0 ≤ ((Pi.single j 1 : V a) l).re := by
  rw [Pi.single_apply]; split_ifs <;> simp
theorem triple_sub_one_mul_eq_zero (p : EquivariantAnalyticProjection M y T) (matrix_submodule_bound_combined : ∀ j, T j ∈ D.norm_kronecker_eq_mul 3) (i j k : Fin a) : ((T k).1 - 1) * (((T j).1 - 1) * ((T i).1 - 1)) = 0 := by
  have matrix_tuple_value := fun j => (⟨T j, matrix_submodule_bound_combined j, rfl, _, exists_combined_theta_data j, (p.2.2.2 j).2.2⟩ : ∃ γ ∈ D.norm_kronecker_eq_mul 3, γ.1 = (T j).1 ∧ ∃ m : V a,
    (∀ j, (m j).im = 0 ∧ 0 ≤ (m j).re) ∧ ∀ z ∈ WeightedColumnData 1 a, y (z + m) = arithmeticAction_1 γ (y z))
  have cm : ∀ i j, Commute (T i).1 (T j).1 := fun i j => ((p.2.2.2 i).2.1 j).units_val
  refine mem_of_coordinate_extension (P := fun A => ∃ γ ∈ D.norm_kronecker_eq_mul 3, γ.1 = A ∧ ∃ m : V a,
    (∀ j, (m j).im = 0 ∧ 0 ≤ (m j).re) ∧ ∀ z ∈ WeightedColumnData 1 a, y (z + m) = arithmeticAction_1 γ (y z)) ?_
    ⟨1, one_mem _, rfl, 0, fun _ => ⟨rfl, le_rfl⟩, fun z _ => by rw [add_zero, one_matrix_action]⟩ ?_ (matrix_tuple_value i) (matrix_tuple_value j) (matrix_tuple_value k) (cm i j) (cm i k) (cm j k)
  · rintro _ ⟨γ, l, rfl, m, r, e⟩
    exact ⟨(((L.canonical_heights D 3).1 γ).1 l).2, period_lattice_transform p l r e⟩
  · rintro _ _ ⟨γ, l, rfl, m, r, e⟩ ⟨γ', l', rfl, m', r', e'⟩
    refine ⟨γ * γ', mul_mem l l', rfl, m' + m, fun j => ⟨by rw [Pi.add_apply, add_im, (r j).1, (r' j).1, add_zero],
      add_nonneg (r' j).2 (r j).2⟩, fun z h => ?_⟩
    rw [← add_assoc, e (z + m') fun j => by rw [Pi.add_apply, add_im, (r' j).1, add_zero]; exact h j, e' z h, matrix_mul_action_eq_comp_apply]
theorem hypersurface_bound_of_jacobian (b : ContainsSpecialLinear_1 R) [ScaleDominates (det_102 b) D.n 0] (hc : ∀ i, pair_indexed_matrix (det_102 b) 0 (D.L.c i)) (degree_factor : a ≤ R) (weighted_projectors_mul_inverse : ∀ j, real_matrix_condition D.L D.y₀ (T j))
    (cm : ∀ i j, Commute (T i).1 (T j).1) (derivation_pairing : ∀ j, pair_indexed_matrix (det_102 b) 13 (T j).1)
    (h : ∀ i j k, ((T k).1 - 1) * (((T j).1 - 1) * ((T i).1 - 1)) = 0) :
    ∃ N, lie_index_condition (A 1 R) N ∧ ∀ j, analytic_on_complex_ball.local_parameter D (T j) = D.e2 (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (N j))) := by
  obtain ⟨U, hU⟩ : ∃ U : Fin a → transform_compatible D.n ℚ, ∀ j, (Int.castRingHom ℚ).mapMatrix ((T j).1 - 1) = U j := ⟨_, fun _ => rfl⟩
  have paired_splitting_comparison : ∀ i j k, U k * (U j * U i) = 0 := fun i j k => by rw [← hU, ← hU, ← hU, ← map_mul, ← map_mul, h, map_zero]
  clear h
  have e1 : ∀ j, 1 + U j = exists_congruent_lift_of_small_coordinates ℚ (T j) := fun j => by rw [← hU, map_sub, map_one, add_sub_cancel]; rfl
  choose N hN using fun j => eta_100 D.mem (U := U j) (by rw [e1]; exact L.mul_ad_eq_ad_mul (weighted_projectors_mul_inverse j)) (paired_splitting_comparison j j j)
  refine ⟨N, ⟨degree_factor.trans (bound_of_contains_special_linear b R), fun j i => ?_, fun i j k => ⟨L.eq_zero_of_ad_eq_zero D.mem ?_, ?_⟩⟩, fun j => ?_⟩
  · obtain ⟨u, hu⟩ : ∃ u, u = (T j).1 - 1 := ⟨_, rfl⟩
    have bu : pair_indexed_matrix (det_102 b) 14 u := by rw [hu]; exact fun i k => (derivation_pairing j i k).fg_adjoin_and_is_transcendence_basis (pair_indexed_matrix.tendsto_of_flat_valuation_transfer i k)
    have exists_approximation_of_norm_lt : pair_indexed_matrix (det_102 b) 17 (u + u - u * u) := fun i k => ((bu i k).add (bu i k)).up.fg_adjoin_and_is_transcendence_basis (bu.mul bu i k)
    have f1 : scaled_mul_mem_filtration D.L ℚ *ᵥ (N j + N j) = Int.castRingHom ℚ ∘ fun i => (D.L.c i * (u + u - u * u)).trace := funext fun i => by
      rw [← single_one_dotProduct i (scaled_mul_mem_filtration D.L ℚ *ᵥ (N j + N j)), L.dot_killing_mul_vec_eq_trace_2, show ad D.L ℚ (Pi.single i 1) =
        (Int.castRingHom ℚ).mapMatrix (D.L.c i) by simp [ad, Pi.single_apply], show ad D.L ℚ (N j + N j) =
          (Int.castRingHom ℚ).mapMatrix (u + u - u * u) by rw [L.ad_add_3, ← hN, map_sub, map_add, map_mul, hu, hU]; module, ← map_mul]
      exact (Int.cast_sum Finset.univ fun k => (D.L.c i * (u + u - u * u)) k k).symm
    have f2 : (scaled_mul_mem_filtration D.L ℤ).adjugate.map (Int.castRingHom ℚ) * scaled_mul_mem_filtration D.L ℚ = ((scaled_mul_mem_filtration D.L ℤ).det : ℚ) • (1 : transform_compatible D.n ℚ) := by
      rw [show (scaled_mul_mem_filtration D.L ℤ).adjugate.map (Int.castRingHom ℚ) = (scaled_mul_mem_filtration D.L ℚ).adjugate from (Int.castRingHom ℚ).map_adjugate (scaled_mul_mem_filtration D.L ℤ),
        adjugate_mul, show ((scaled_mul_mem_filtration D.L ℤ).det : ℚ) = (scaled_mul_mem_filtration D.L ℚ).det from Int.cast_det _]
    have map_ring_bifiltration_exp_mul_exp := (Int.castRingHom ℚ).map_mulVec (scaled_mul_mem_filtration D.L ℤ).adjugate (fun i => (D.L.c i * (u + u - u * u)).trace) i
    rw [← f1, mulVec_mulVec, f2, smul_mulVec, one_mulVec, eq_intCast, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at map_ring_bifiltration_exp_mul_exp
    refine K.derivation_place_bound_1.dependent_of_bounded_fraction (add_self_eq_zero.not.2 (mul_ad_eq_zero_of_weights (D := D))) ((exists_unimodular_congr_lower_bound_of_diag hc).det.add (exists_unimodular_congr_lower_bound_of_diag hc).det).differential_elimination_bound (AnalyticParametrization.dot_singleton_coordinate (j := 20) 
      ((exists_unimodular_congr_lower_bound_of_diag hc).exists_spanning_families_of_power_bound.up (by omega) i) fun l => AnalyticParametrization.pol_100 fun k => (hc l).up.mul exists_approximation_of_norm_lt k k).exi_106.differential_elimination_bound ?_
    rw [Int.cast_neg, Int.cast_add, add_neg_eq_zero]
    exact Eq.trans (by rw [of_apply]; ring) map_ring_bifiltration_exp_mul_exp.symm
  · have c : Commute (U i) (U j) := by
      rw [← hU, ← hU]; exact (((cm i j).sub_right (Commute.one_right _)).sub_left (Commute.one_left _)).map _
    have c1 := c.sub_right ((c.mul_right c).smul_right (2 : ℚ)⁻¹)
    rw [L.ad_mul_vec_eq_commutator, ← hN, ← hN]
    exact sub_eq_zero.2 (c1.sub_left ((c1.mul_left c1).smul_left _)).eq
  · rw [← hN, ← hN, ← hN]
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, paired_splitting_comparison, mul_zero, smul_zero, sub_zero]
  · have f : exists_congruent_lift_of_small_coordinates ℚ (T j) + exists_congruent_lift_of_small_coordinates ℚ (T j) = 1 + 1 + (ad D.L ℚ (N j) + ad D.L ℚ (N j)) + ad D.L ℚ (N j) * ad D.L ℚ (N j) := by
      rw [← e1, ← hN]
      simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, paired_splitting_comparison, mul_zero, smul_zero, sub_zero]
      module
    have := congrArg (Rat.castHom ℂ).mapMatrix f
    simp only [map_add, map_mul, map_one] at this
    rw [IsHypersurfacePresentation.e2, sq, show analytic_on_complex_ball.local_parameter D (T j) = (Rat.castHom ℂ).mapMatrix (exists_congruent_lift_of_small_coordinates ℚ (T j)) from Matrix.ext fun i k =>
      (Rat.cast_intCast ((T j).1 i k)).symm,
      show ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (N j))) = (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (N j)) from Matrix.ext fun i k => by
        simp [ad, block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, Matrix.sum_apply]]
    linear_combination (norm := module) (2 : ℂ)⁻¹ • this

theorem exists_universal_support_polynomial : parabolic_automorphism_condition_1 := fun D M R a y T g degree_factor p q => by
  have b := g.cont_diff_at_smul_fderiv_apply.1
  have : ScaleDominates (det_102 b) D.n 0 := ⟨g.cont_diff_at_smul_fderiv_apply.2.1⟩
  have hc : ∀ i, pair_indexed_matrix (det_102 b) 0 (D.L.c i) := g.cont_diff_at_smul_fderiv_apply.2.2
  have lv : ∀ {M γ}, γ ∈ D.norm_kronecker_eq_mul M ↔ real_matrix_condition D.L D.y₀ γ ∧ ConjugatePeriodLattice M γ.1 1 := (L.canonical_heights D _).1 _
  have matrix_submodule_bound_combined : ∀ j, T j ∈ D.norm_kronecker_eq_mul 3 := fun j => lv.2 ((lv.1 (p.2.2.2 j).1).imp_right fun h i k => (Int.natCast_dvd_natCast.2 p.1).trans (h i k))
  have S := fun (z : V a) (hz : z ∈ WeightedColumnData (3 / 4) a) => hom_100 hc (p.2.1 (transcendence_under_algebraic_extension eq_zero_of_pairing_vanishes)) (p.2.1 (transcendence_under_algebraic_extension hz)) q (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z)))) (equivalence_bound_along_parameter g p hz)
  have derivation_pairing : ∀ j i k, AnalyticParametrization (det_102 b) 13 ((T j).1 i k) ∧ AnalyticParametrization (det_102 b) 13 ((T j)⁻¹.1 i k) := fun j i k => by
    have := (S (Pi.single j 1) fun l => (eq_zero_of_pairing_vanishes l).trans_eq (exists_combined_theta_data j l).1.symm).2 _ (finite_family_of_level (matrix_submodule_bound_combined j)).1
      (((p.2.2.2 j).2.2 0 (transcendence_under_algebraic_extension eq_zero_of_pairing_vanishes)).symm.trans (congrArg y (zero_add _))) i k
    rw [inv_eq_right_inv (L.lift_mul_inv_and_inv_mul (R := ℝ) (T j)).1, Pi.norm_single, norm_one, one_add_one_eq_two] at this
    change |((T j).1 i k : ℝ)| ≤ _ ∧ |((T j)⁻¹.1 i k : ℝ)| ≤ _ at this
    clear S
    exact ⟨.reindex_bounded_family ((det_102 b).arithmetic_function_family_of_intertwining 12 * (32 ^ (2 * R) * 2 ^ (4 * R))) (by exact_mod_cast this.1),
      .reindex_bounded_family ((det_102 b).arithmetic_function_family_of_intertwining 12 * (32 ^ (2 * R) * 2 ^ (4 * R))) (by exact_mod_cast this.2)⟩
  obtain ⟨N, h, h'⟩ := hypersurface_bound_of_jacobian b hc degree_factor (fun j => (lv.1 (matrix_submodule_bound_combined j)).1) (fun i j => ((p.2.2.2 i).2.1 j).units_val) (fun j i k => (derivation_pairing j i k).1) (triple_sub_one_mul_eq_zero p matrix_submodule_bound_combined)
  refine ⟨N, h, fun j => ⟨h' j, fun i k => ⟨(derivation_pairing j i k).1.differential_elimination_bound, (derivation_pairing j i k).2.differential_elimination_bound⟩⟩, fun z hz => (S z hz).1.trans ?_⟩
  clear S
  rw [← mul_assoc]
  exact mul_le_mul (by exact_mod_cast bound_of_contains_special_linear b ((det_102 b).arithmetic_function_family_of_intertwining 12 * 32 ^ (2 * R))) (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg z))
    (bound_of_contains_special_linear b (4 * R))) (by positivity) (Nat.cast_nonneg _)

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.PeriodIsogenyData
