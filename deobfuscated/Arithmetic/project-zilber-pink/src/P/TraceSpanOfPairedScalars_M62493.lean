import P.ExistsBoundedIntegerKernelGenerators_M39599
import P.LocalComponentLifting_M26917

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.A
open Matrix Filter Topology IsUltrametricDist finite_scale_index.L finite_scale_index.E.comm_ring_condition Module
open NormedSpace (exp)
open indexed_polynomial_row (recursive_degree_bound_1 polynomial_base exists_spanning_field_generators local_bracket_compatibility RationalMatrixFamilyBounds)
open scoped Nat
variable {n l : ℕ} [Fact l.Prime] {L : IntegralLieBracket n}

theorem exists_uniformizer_pow_mul_unit_1 {m : ℕ} (h : m ≠ 0) : ‖((m ! : ℚ_[l]))⁻¹‖ * ‖(l : ℚ_[l])‖ ^ m ≤ 1 := by
  have h1 : ¬ l ^ m ∣ m ! := fun d =>
    (padicValNat_factorial_lt_of_ne_zero l h).not_ge ((padicValNat_dvd_iff_le m.factorial_ne_zero).1 d)
  have h2 : ‖(l : ℚ_[l])‖ ^ m < ‖(m ! : ℚ_[l])‖ := lt_of_not_ge fun h =>
    h1 (by exact_mod_cast exists_monic_division_degree_bound (l := l) (z := (m ! : ℕ)) (j := m) (by rwa [Int.cast_natCast]))
  rw [norm_inv, inv_mul_le_iff₀ (lt_trans (pow_pos tendsto_inv_pow_at_top_zero m) h2), mul_one]
  exact h2.le

section
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℚ_[l] 𝔸] [IsUltrametricDist 𝔸]
theorem derivation_aeval_of_algebra_map_compat [CompleteSpace 𝔸] {δ : 𝔸} (h : ‖δ‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : ∃ r, exp δ = 1 + δ + r ∧ ‖r‖ * ‖(l : ℚ_[l])‖ ^ 2 ≤ ‖δ‖ ^ 2 ∧
    ∀ 𝒜 : NonUnitalSubalgebra ℚ_[l] 𝔸, IsClosed (𝒜 : Set 𝔸) → δ ∈ 𝒜 → r ∈ 𝒜 := by
  have p0 := tendsto_inv_pow_at_top_zero (l := l)
  have e : exp δ = ∑' m : ℕ, ((m ! : ℚ_[l]))⁻¹ • δ ^ m := congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℚ_[l])) δ
  refine ⟨∑' m : ℕ, (((m + 2)! : ℚ_[l]))⁻¹ • δ ^ (m + 2), ?_, ?_, fun 𝒜 c m => tsum_mem c fun i => SMulMemClass.smul_mem _ ?_⟩
  · rw [e, ← (summable_norm_exp_terms h).of_norm.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ]
  · rw [← le_div_iff₀ (by positivity)]
    refine norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun m => ?_
    rw [le_div_iff₀ (by positivity), norm_smul]
    have h1 : ‖δ ^ (m + 2)‖ ≤ ‖(l : ℚ_[l])‖ ^ m * ‖δ‖ ^ 2 := (norm_pow_le' δ (by omega)).trans (by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h.trans (pow_le_of_le_one p0.le intertwine_and_conjugate_hom.le two_ne_zero)) m)
        (by positivity))
    have h2 := mul_le_mul_of_nonneg_right (exists_uniformizer_pow_mul_unit_1 (l := l) (m := m + 2) (by omega)) (sq_nonneg ‖δ‖)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (by positivity)).trans
      (le_of_eq_of_le ?_ (h2.trans_eq (one_mul _)))
    ring
  · induction i with
    | zero => rw [zero_add, pow_two]; exact mul_mem m m
    | succ i ih => rw [add_right_comm, pow_succ]; exact mul_mem ih m

theorem padic_limit_quadratic_error {δ X : 𝔸} (h : ‖δ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) {a : ℕ → 𝔸} (ha : ∀ k, 1 + (l : ℚ_[l]) ^ k • a k = δ ^ l ^ k)
    (hX : Tendsto a atTop (𝓝 X)) : ‖(l : ℚ_[l])‖ * ‖X - (δ - 1)‖ ≤ ‖δ - 1‖ ^ 2 := by
  have p0 := tendsto_inv_pow_at_top_zero (l := l)
  have p1 := intertwine_and_conjugate_hom (l := l)
  have a0 : a 0 = δ - 1 := by
    have := ha 0
    rw [pow_zero, pow_zero, pow_one, one_smul] at this
    rw [← this, add_sub_cancel_left]
  rw [← a0] at h ⊢
  have h' : ‖a 0‖ ≤ ‖(l : ℚ_[l])‖ := h.trans (pow_le_of_le_one p0.le p1.le two_ne_zero)
  refine le_of_tendsto' ((hX.sub_const (a 0)).norm.const_mul _) fun k => ?_
  induction k with
  | zero => simp
  | succ k ih =>
    have evr_100 : ‖a k‖ ≤ ‖a 0‖ := by
      have := norm_add_le_max (a k - a 0) (a 0)
      rw [sub_add_cancel] at this
      exact this.trans (max_le (le_of_mul_le_mul_left (ih.trans (by nlinarith [norm_nonneg (a 0)])) p0) le_rfl)
    have n1 : ‖(l : ℚ_[l]) ^ k • a k‖ ≤ ‖a 0‖ := by
      rw [norm_smul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ p0.le p1.le)).trans evr_100
    obtain ⟨c, d, e⟩ := exists_binomial_remainder (n1.trans (h'.trans p1.le)) l
    rw [ha, ← pow_mul, ← pow_succ, ← ha, add_assoc, add_right_inj, ← Nat.cast_smul_eq_nsmul ℚ_[l], mul_smul_comm, smul_comm,
      ← smul_add, pow_succ, mul_smul] at e
    have e' : (l : ℚ_[l]) • (a (k + 1) - a 0) = (l : ℚ_[l]) • (a k - a 0) + c * a k := by
      rw [smul_sub, smul_right_injective 𝔸 (pow_ne_zero k (analytic_at_of_local_condition (l := l))) e, smul_sub]; abel
    rw [← norm_smul, e']
    refine (norm_add_le_max _ _).trans (max_le (by rwa [norm_smul]) ((norm_mul_le _ _).trans ?_))
    rw [pow_two]
    exact mul_le_mul (d.trans n1) evr_100 (norm_nonneg _) (norm_nonneg _)
end

theorem recursive_bound_iff_norm_le {g : transform_compatible n ℚ_[l]} {r : ℝ} (h : 0 ≤ r) : recursive_degree_bound_1 r g ↔ ‖g‖ ≤ r := (padic_inv_norm_le_of_dvd h).symm
theorem padic_norm_mul_vec_le (A : transform_compatible n ℚ_[l]) (x : complex_coordinate_condition n ℚ_[l]) : ‖A *ᵥ x‖ ≤ ‖A‖ * ‖x‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
  show ‖∑ j, A i j * x j‖ ≤ _ from norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => (norm_mul_le _ _).trans
    (mul_le_mul ((padic_inv_norm_le_of_dvd (norm_nonneg A)).1 le_rfl i j) (norm_le_pi_norm x j) (norm_nonneg _) (norm_nonneg _))
theorem norm_mul_vec_le_of_norm_le_one {A : transform_compatible n ℚ_[l]} (h : ‖A‖ ≤ 1) (x : complex_coordinate_condition n ℚ_[l]) : ‖A *ᵥ x‖ ≤ ‖x‖ :=
  (padic_norm_mul_vec_le A x).trans (mul_le_of_le_one_left (norm_nonneg _) h)
theorem prime_linear_presentation_add (x : complex_coordinate_condition n ℚ_[l]) : ‖ad L ℚ_[l] x‖ ≤ ‖x‖ := norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ =>
  (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (nz (L.c i))).trans (norm_le_pi_norm x i))
theorem exists_uniform_correspondence_bound_1 (x y : complex_coordinate_condition n ℚ_[l]) : ‖ad L ℚ_[l] x *ᵥ y‖ ≤ ‖x‖ * ‖y‖ := (padic_norm_mul_vec_le _ _).trans (mul_le_mul_of_nonneg_right (prime_linear_presentation_add x) (norm_nonneg _))
theorem norm_sub_le_of_ultrametric {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y : E} {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (max_le a (by rwa [norm_neg]))
theorem norm_add_le_of_ultrametric {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y : E} {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (norm_add_le_max _ _).trans (max_le a b)
theorem eq_zero_of_norm_contraction {E : Type} [NormedAddCommGroup E] {x : E} {c : ℝ} (h : ‖x‖ ≤ c * ‖x‖) (c1 : c < 1) : x = 0 :=
  norm_le_zero_iff.1 (by nlinarith [norm_nonneg x])
theorem mem_fixed_kernel_iff {a x : complex_coordinate_condition n ℚ_[l]} : x ∈ exists_bounded_integer_kernel_generators L a ↔ ad L ℚ_[l] a *ᵥ x = 0 := Iff.rfl
theorem mem_normalizer_iff_1 {K : Type} [Field K] {V : polynomial_base n K} {a : complex_coordinate_condition n K} : a ∈ exists_spanning_field_generators L V ↔ ∀ b ∈ V, ad L K a *ᵥ b ∈ V := by
  simp only [exists_spanning_field_generators, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun b _ => by rw [ad_mul_vec_eq_neg_swap, neg_mem_iff]

theorem weighted_product_pos_and_bound {K : Type} [Field K] (V : polynomial_base n K) (f : transform_compatible n K) :
    finrank K (V.map f.mulVecLin) + finrank K ↥(V ⊓ LinearMap.ker f.mulVecLin) = finrank K V := by
  rw [← LinearMap.finrank_range_add_finrank_ker (f.mulVecLin.domRestrict V), LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
theorem finrank_map_mul_vec_of_injective_on {K : Type} [Field K] {V : polynomial_base n K} {f : transform_compatible n K} (h : ∀ x ∈ V, f *ᵥ x = 0 → x = 0) :
    finrank K (V.map f.mulVecLin) = finrank K V := by
  rw [← weighted_product_pos_and_bound V f, show V ⊓ LinearMap.ker f.mulVecLin = ⊥ from eq_bot_iff.2 fun x m => h x m.1 m.2, finrank_bot, add_zero]

theorem homogeneous_piece_bound_of_fg {S V : polynomial_base n ℚ_[l]} (le : S ≤ V) {c : ℝ} (c1 : c < 1) (h : ∀ x ∈ V, ∃ s ∈ S, ‖x - s‖ ≤ c * ‖x‖) : V ≤ S := fun x m => by
  obtain ⟨s, ms, e⟩ := S.closed_of_finiteDimensional.exists_infDist_eq_dist ⟨0, S.zero_mem⟩ x
  obtain ⟨s', ms', d⟩ := h _ (sub_mem m (le ms))
  have := Metric.infDist_le_dist_of_mem (x := x) (S.add_mem ms ms')
  rw [e, dist_eq_norm, dist_eq_norm, ← sub_sub] at this
  exact sub_eq_zero.1 (eq_zero_of_norm_contraction (this.trans d) c1) ▸ ms

variable {V : polynomial_base n ℚ_[l]} {v v' : transform_compatible n ℚ_[l]}
theorem mul_vec_mem_of_mem_adjoin {W W' : polynomial_base n ℚ_[l]} (le : W' ≤ W) (h : ∀ x ∈ V, ∀ w ∈ W, ad L ℚ_[l] x *ᵥ w ∈ W') {A : transform_compatible n ℚ_[l]}
    (m : A ∈ NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V)) : ∀ w ∈ W, A *ᵥ w ∈ W' := by
  induction m using NonUnitalAlgebra.adjoin_induction with
  | mem A m => obtain ⟨x, m, rfl⟩ := m; exact h x m
  | add A B _ _ a b => exact fun w m => (add_mulVec A B w).symm ▸ add_mem (a w m) (b w m)
  | zero => exact fun w _ => (zero_mulVec w).symm ▸ zero_mem _
  | mul A B _ _ a b => exact fun w m => mulVec_mulVec w A B ▸ a _ (le (b w m))
  | smul c A _ a => exact fun w m => (smul_mulVec c A w).symm ▸ W'.smul_mem c (a w m)
theorem padic_norm_sub_one_le (h : padic_matrix_condition L V v) : ‖v - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := (recursive_bound_iff_norm_le (by positivity)).1 h.2.1
theorem exists_bounded_inverse (h : padic_matrix_condition L V v) : ∃ v', v * v' = 1 ∧ ‖v‖ ≤ 1 ∧ ‖v'‖ ≤ 1 :=
  square_corner_bounds_inv ((padic_norm_sub_one_le h).trans_lt (pow_lt_one₀ tendsto_inv_pow_at_top_zero.le intertwine_and_conjugate_hom two_ne_zero))
theorem norm_le_norm_mul_vec (h : padic_matrix_condition L V v) (x : complex_coordinate_condition n ℚ_[l]) : ‖x‖ ≤ ‖v *ᵥ x‖ := by
  obtain ⟨v', i, -, b⟩ := exists_bounded_inverse h
  have := norm_mul_vec_le_of_norm_le_one b (v *ᵥ x)
  rwa [mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec] at this
theorem padic_matrix_one : padic_matrix_condition L V 1 := ⟨fun x => by simp, fun i j => by simp, by simp⟩
theorem padic_matrix_condition_mul (h : padic_matrix_condition L V v) (h' : padic_matrix_condition L V v') : padic_matrix_condition L V (v * v') := by
  obtain ⟨_, -, b, -⟩ := exists_bounded_inverse h
  refine ⟨h.1.mul h'.1, (recursive_bound_iff_norm_le (by positivity)).2 ?_, ?_⟩
  · rw [show v * v' - 1 = v * (v' - 1) + (v - 1) by noncomm_ring]
    exact norm_add_le_of_ultrametric ((padic_value_prime_zpow b _).trans (padic_norm_sub_one_le h')) (padic_norm_sub_one_le h)
  · rw [show v * v' - 1 = (v - 1) * (v' - 1) + (v - 1) + (v' - 1) by noncomm_ring]
    exact add_mem (add_mem (mul_mem h.2.2 h'.2.2) h.2.2) h'.2.2
theorem map_eq_of_ad_invariant (h : padic_matrix_condition L V v) {W : polynomial_base n ℚ_[l]} (s : ∀ x ∈ V, ∀ w ∈ W, ad L ℚ_[l] x *ᵥ w ∈ W) : W.map v.mulVecLin = W :=
  Submodule.eq_of_le_of_finrank_eq (by
    rintro _ ⟨w, m, rfl⟩
    simpa [sub_mulVec] using add_mem (mul_vec_mem_of_mem_adjoin le_rfl s h.2.2 w m) m)
    (finrank_map_mul_vec_of_injective_on fun x _ e => norm_le_zero_iff.1 ((norm_le_norm_mul_vec h x).trans_eq (by rw [e, norm_zero])))
theorem mul_vec_eq_self_of_ad_zero (h : padic_matrix_condition L V v) {z : complex_coordinate_condition n ℚ_[l]} (s : ∀ x ∈ V, ad L ℚ_[l] x *ᵥ z = 0) : v *ᵥ z = z := by
  have : (v - 1) *ᵥ z = 0 := mul_vec_mem_of_mem_adjoin (W := ⨅ x ∈ V, exists_bounded_integer_kernel_generators L x) (W' := ⊥) bot_le (fun x m w k => by
    simp only [Submodule.mem_iInf] at k; exact k x m) h.2.2 z (by simp only [Submodule.mem_iInf]; exact s)
  rwa [sub_mulVec, one_mulVec, sub_eq_zero] at this
theorem is_closed_adjoint_algebra : IsClosed (NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V) : Set (transform_compatible n ℚ_[l])) :=
  (NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V)).toSubmodule.closed_of_finiteDimensional
theorem exp_ad_remainder_bound {z : complex_coordinate_condition n ℚ_[l]} (m : z ∈ V) (h : ‖z‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : padic_matrix_condition L V (exp (ad L ℚ_[l] z)) ∧ ‖exp (ad L ℚ_[l] z) - 1‖ ≤ ‖z‖ ∧
    ∃ r, exp (ad L ℚ_[l] z) = 1 + ad L ℚ_[l] z + r ∧ ‖r‖ * ‖(l : ℚ_[l])‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have h' := (prime_linear_presentation_add (L := L) z).trans h
  obtain ⟨r, e, b, c⟩ := derivation_aeval_of_algebra_map_compat h'
  have a : ad L ℚ_[l] z ∈ NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V) := NonUnitalAlgebra.subset_adjoin _ ⟨z, m, rfl⟩
  replace e : exp (ad L ℚ_[l] z) = 1 + ad L ℚ_[l] z + r := e
  replace b := b.trans (pow_le_pow_left₀ (norm_nonneg _) (prime_linear_presentation_add z) 2)
  have k : ‖exp (ad L ℚ_[l] z) - 1‖ ≤ ‖z‖ := by
    rw [e, add_assoc, add_sub_cancel_left]
    exact norm_add_le_of_ultrametric (prime_linear_presentation_add z) (le_of_mul_le_mul_right (b.trans ((pow_two _).trans_le (mul_le_mul_of_nonneg_left h (norm_nonneg _))))
      (pow_pos tendsto_inv_pow_at_top_zero 2))
  refine ⟨⟨E.comm_ring_condition.exp_nilpotent_intertwining h', (recursive_bound_iff_norm_le (by positivity)).2 (k.trans h), ?_⟩, k, r, e, b⟩
  rw [e, add_assoc, add_sub_cancel_left]
  exact add_mem a (c _ is_closed_adjoint_algebra a)
theorem subset_polynomial_exp_ad (x : complex_coordinate_condition n ℚ_[l]) : Continuous fun v : transform_compatible n ℚ_[l] => v *ᵥ x := Continuous.matrix_mulVec continuous_id continuous_const
theorem is_closed_parabolic_lie_automorphisms : IsClosed {v : transform_compatible n ℚ_[l] | SurjectiveParabolicLieEndomorphism L v} := by
  have c0 : Continuous (ad L ℚ_[l]) := (matrix_to_derivation_polynomial L ℚ_[l]).continuous_on_pi
  simp only [SurjectiveParabolicLieEndomorphism, Set.setOf_forall]
  exact isClosed_iInter fun x => isClosed_eq (continuous_id.mul continuous_const) ((c0.comp (subset_polynomial_exp_ad x)).mul continuous_id)
theorem is_compact_padic_matrix_set : IsCompact {v | padic_matrix_condition L V v} := by
  have e : {v | padic_matrix_condition L V v} = Metric.closedBall 1 (‖(l : ℚ_[l])‖ ^ 2) ∩ ({v | SurjectiveParabolicLieEndomorphism L v} ∩ (· - 1) ⁻¹'
      (NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V) : Set (transform_compatible n ℚ_[l]))) :=
    Set.ext fun v => ⟨fun h => ⟨mem_closedBall_iff_norm.2 (padic_norm_sub_one_le h), h.1, h.2.2⟩,
      fun h => ⟨h.2.1, (recursive_bound_iff_norm_le (by positivity)).2 (mem_closedBall_iff_norm.1 h.1), h.2.2⟩⟩
  rw [e]
  exact (isCompact_closedBall (1 : transform_compatible n ℚ_[l]) _).inter_right (is_closed_parabolic_lie_automorphisms.inter (is_closed_adjoint_algebra.preimage (continuous_sub_right 1)))

theorem bounded_decomposition_estimate {b : ℝ} {a a' : complex_coordinate_condition n ℚ_[l]} (map_tensor_action_1 : a ∈ V) (ma' : a' ∈ V) (s : Lie.Sub L V) (evr_100 : 1 ≤ b) (nonarchimedean_sum_le_one_mul : ‖a‖ ≤ 1)
    (norm_bound_operator_action : ∀ x ∈ V ⊓ exists_bounded_integer_kernel_generators L a, V ⊓ exists_bounded_integer_kernel_generators L a ≤ exists_bounded_integer_kernel_generators L x) (dec : ∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ x - ad L ℚ_[l] a *ᵥ z ∈ exists_bounded_integer_kernel_generators L a)
    (cont_diff_at_smul_fderiv_apply : b ^ 4 * ‖a' - a‖ ≤ ‖(l : ℚ_[l])‖ ^ 3) :
    ∃ v, (padic_matrix_condition L V v ∧ (V ⊓ exists_bounded_integer_kernel_generators L a).map v.mulVecLin = V ⊓ exists_bounded_integer_kernel_generators L a') ∧ ‖v - 1‖ ≤ b * ‖a' - a‖ := by
  have p0 := tendsto_inv_pow_at_top_zero (l := l)
  have p1 := intertwine_and_conjugate_hom (l := l)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖a' - a‖ := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := hδ ▸ norm_nonneg _
  rw [← hδ] at cont_diff_at_smul_fderiv_apply ⊢
  have definable_formula_exists_arrays : b * (b * δ) ≤ ‖(l : ℚ_[l])‖ ^ 3 := le_trans (by
    rw [← mul_assoc, ← pow_two]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ evr_100 (by norm_num)) δ0) cont_diff_at_smul_fderiv_apply
  have bracket_quadratic_form_le : b * δ ≤ ‖(l : ℚ_[l])‖ ^ 3 := (le_mul_of_one_le_left (by positivity) evr_100).trans definable_formula_exists_arrays
  have add_le_mul_add_div : ‖(l : ℚ_[l])‖ ^ 3 ≤ ‖(l : ℚ_[l])‖ := pow_le_of_le_one p0.le p1.le (by norm_num)
  have exists_unimodular_congr_lower_bound_of_diag : ∀ k z x : complex_coordinate_condition n ℚ_[l], ‖k‖ ≤ b * δ → ‖z‖ ≤ b * ‖x‖ → ‖ad L ℚ_[l] k *ᵥ z‖ ≤ ‖(l : ℚ_[l])‖ * ‖x‖ := fun k z x h h' =>
    (exists_uniform_correspondence_bound_1 k z).trans ((mul_le_mul h h' (norm_nonneg _) (by positivity)).trans (by
      rw [mul_left_comm, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (definable_formula_exists_arrays.trans add_le_mul_add_div) (norm_nonneg _)))
  obtain ⟨⟨v, k⟩, ⟨⟨wed_100, exists_monic_division_degree_bound⟩, local_test_mul_left, mk⟩, exi_136⟩ := (((is_compact_padic_matrix_set (L := L) (V := V)).inter_right
    (Metric.isClosed_closedBall (x := 1) (ε := b * δ))).prod ((isCompact_closedBall (0 : complex_coordinate_condition n ℚ_[l]) (b * δ)).inter_right
    (V ⊓ exists_bounded_integer_kernel_generators L a).closed_of_finiteDimensional)).exists_isMinOn
    ⟨(1, 0), ⟨padic_matrix_one, Metric.mem_closedBall_self (by positivity)⟩, Metric.mem_closedBall_self (by positivity), zero_mem _⟩
    (f := fun p => ‖a' - p.1 *ᵥ (a + p.2)‖)
    (continuous_const.sub (Continuous.matrix_mulVec continuous_fst (continuous_const.add continuous_snd))).norm.continuousOn
  rw [mem_closedBall_zero_iff] at local_test_mul_left
  rw [mem_closedBall_iff_norm] at exists_monic_division_degree_bound
  obtain ⟨_, -, integral_field_realization_norm_of_coords, -⟩ := exists_bounded_inverse wed_100
  have sum_mul_map_sub_sum := map_eq_of_ad_invariant wed_100 s
  obtain ⟨y, my, specialize_coefficients⟩ := sum_mul_map_sub_sum.ge ma'
  replace specialize_coefficients : v *ᵥ y = a' := specialize_coefficients
  obtain ⟨x, hx⟩ : ∃ x, x = y - (a + k) := ⟨_, rfl⟩
  have homogeneous_relation_matrix : x ∈ V := hx ▸ sub_mem my (add_mem map_tensor_action_1 mk.1)
  have pair_eq_code_of_equality : ‖x‖ ≤ ‖a' - v *ᵥ (a + k)‖ := by rw [← specialize_coefficients, ← mulVec_sub, ← hx]; exact norm_le_norm_mul_vec wed_100 x
  have mem_succ_of_bounded_iteration : ‖x‖ ≤ δ := pair_eq_code_of_equality.trans ((exi_136 (a := (1, 0)) ⟨⟨padic_matrix_one, Metric.mem_closedBall_self (by positivity)⟩,
    Metric.mem_closedBall_self (by positivity), zero_mem _⟩).trans_eq (by simp [hδ]))
  obtain ⟨z, prime_ideal_matrix_lift, nz, admissible_of_bounded_matrix_tests⟩ := dec x homogeneous_relation_matrix
  have h_loc_21373 : ‖z‖ ≤ b * δ := nz.trans (mul_le_mul_of_nonneg_left mem_succ_of_bounded_iteration (by positivity))
  obtain ⟨k', hk'⟩ : ∃ k', k' = k + (x - ad L ℚ_[l] a *ᵥ z) := ⟨_, rfl⟩
  have h_le_7823 : ‖k'‖ ≤ b * δ := hk' ▸ norm_add_le_of_ultrametric local_test_mul_left (norm_sub_le_of_ultrametric (mem_succ_of_bounded_iteration.trans (le_mul_of_one_le_left δ0 evr_100)) ((norm_mul_vec_le_of_norm_le_one ((prime_linear_presentation_add a).trans nonarchimedean_sum_le_one_mul) z).trans h_loc_21373))
  obtain ⟨hE, deriv_adjoint_exponential, r, odd_box_size_mul_square, galois_valuation_estimate⟩ := exp_ad_remainder_bound (L := L) (neg_mem prime_ideal_matrix_lift) (by
    rw [norm_neg]; exact h_loc_21373.trans (bracket_quadratic_form_le.trans (pow_le_pow_of_le_one p0.le p1.le (by norm_num))))
  have x0 : x = 0 := eq_zero_of_norm_contraction (pair_eq_code_of_equality.trans ((exi_136 (a := (_, k')) ⟨⟨padic_matrix_condition_mul wed_100 hE, mem_closedBall_iff_norm.2 (by
      rw [show ∀ u, v * u - 1 = v * (u - 1) + (v - 1) from fun u => by noncomm_ring]
      exact norm_add_le_of_ultrametric ((padic_value_prime_zpow integral_field_realization_norm_of_coords _).trans (deriv_adjoint_exponential.trans ((norm_neg z).trans_le h_loc_21373))) exists_monic_division_degree_bound)⟩, mem_closedBall_zero_iff.2 h_le_7823,
      hk' ▸ add_mem mk ⟨sub_mem homogeneous_relation_matrix (s a map_tensor_action_1 z prime_ideal_matrix_lift), admissible_of_bounded_matrix_tests⟩⟩).trans (by
    have e : y - (1 + ad L ℚ_[l] (-z) + r) *ᵥ (a + k') = -(ad L ℚ_[l] k' *ᵥ z) - r *ᵥ (a + k') := by
      rw [add_mulVec, add_mulVec, one_mulVec, ad_neg_2, neg_mulVec, ← ad_mul_vec_eq_neg_swap, ad_add_3, add_mulVec, eq_add_of_sub_eq hx.symm]
      nth_rw 1 [hk']
      abel
    show ‖a' - (v * exp (ad L ℚ_[l] (-z))) *ᵥ (a + k')‖ ≤ _
    rw [← specialize_coefficients, ← mulVec_mulVec, ← mulVec_sub, odd_box_size_mul_square, e]
    refine (norm_mul_vec_le_of_norm_le_one integral_field_realization_norm_of_coords _).trans (norm_sub_le_of_ultrametric (by rw [norm_neg]; exact exists_unimodular_congr_lower_bound_of_diag _ _ _ h_le_7823 nz) ((padic_norm_mul_vec_le _ _).trans ((mul_le_of_le_one_right
      (norm_nonneg _) (norm_add_le_of_ultrametric nonarchimedean_sum_le_one_mul (h_le_7823.trans (bracket_quadratic_form_le.trans (add_le_mul_add_div.trans p1.le))))).trans (le_of_mul_le_mul_right (galois_valuation_estimate.trans ?_) (pow_pos p0 2)))))
    rw [norm_neg, pow_two]
    refine (mul_le_mul h_loc_21373 nz (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_left_comm, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right definable_formula_exists_arrays (norm_nonneg _)).trans_eq (by ring)))) p1
  rw [x0, eq_comm, sub_eq_zero] at hx
  have sign_order_of_weights_3 : y ∈ V ⊓ exists_bounded_integer_kernel_generators L a := hx ▸ add_mem ⟨map_tensor_action_1, ad_mul_vec_self_1 a⟩ mk
  have e1 : V ⊓ exists_bounded_integer_kernel_generators L a = V ⊓ exists_bounded_integer_kernel_generators L y := by
    refine Submodule.eq_of_le_of_finrank_le (le_inf inf_le_left (norm_bound_operator_action y sign_order_of_weights_3)) ?_
    have h1 := Submodule.finrank_mono (homogeneous_piece_bound_of_fg (S := V.map (ad L ℚ_[l] y).mulVecLin ⊔ V ⊓ exists_bounded_integer_kernel_generators L a) (V := V)
      (sup_le (by rintro _ ⟨w, m, rfl⟩; exact s y my w m) inf_le_left) p1 fun w m => by
        obtain ⟨z, prime_ideal_matrix_lift, nz, kw⟩ := dec w m
        refine ⟨_, Submodule.add_mem_sup ⟨z, prime_ideal_matrix_lift, rfl⟩ ⟨sub_mem m (s a map_tensor_action_1 z prime_ideal_matrix_lift), kw⟩, ?_⟩
        rw [mulVecLin_apply, Lie.exists_integral_commutator_expansion, hx, ad_add_3, add_mulVec, show ∀ p q : complex_coordinate_condition n ℚ_[l], w - (p + q + (w - p)) = -q from fun p q => by abel,
          norm_neg]
        exact exists_unimodular_congr_lower_bound_of_diag _ _ _ local_test_mul_left nz)
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (V.map (ad L ℚ_[l] y).mulVecLin) (V ⊓ exists_bounded_integer_kernel_generators L a)
    exact Nat.le_of_add_le_add_left ((weighted_product_pos_and_bound V (ad L ℚ_[l] y)).le.trans (h1.trans h2))
  refine ⟨v, ⟨wed_100, le_antisymm ?_ fun w m => ?_⟩, exists_monic_division_degree_bound⟩
  · rw [e1]
    rintro _ ⟨w, m, rfl⟩
    exact ⟨sum_mul_map_sub_sum.le ⟨w, m.1, rfl⟩, mem_fixed_kernel_iff.2 (by rw [← specialize_coefficients, mulVecLin_apply, ← wed_100.1.exists_integral_commutator_expansion, mem_fixed_kernel_iff.1 m.2, mulVec_zero])⟩
  · obtain ⟨u, mu, rfl⟩ := sum_mul_map_sub_sum.ge m.1
    refine ⟨u, e1.ge ⟨mu, norm_le_zero_iff.1 ((norm_le_norm_mul_vec wed_100 _).trans_eq ?_)⟩, rfl⟩
    rw [mulVecLin_apply, wed_100.1.exists_integral_commutator_expansion, specialize_coefficients]
    exact norm_eq_zero.2 m.2

theorem polynomial_number_field_valuation : number_field_valuation_condition_11 := fun _ _ _ _ _ _ _ _ map_tensor_action_1 _ ma' s evr_100 nonarchimedean_sum_le_one_mul norm_bound_operator_action dec cont_diff_at_smul_fderiv_apply => (bounded_decomposition_estimate map_tensor_action_1 ma' s evr_100 nonarchimedean_sum_le_one_mul norm_bound_operator_action dec cont_diff_at_smul_fderiv_apply).imp fun _ => And.left

theorem eval_mem_weight_filtration {R : Type} [Ring R] (S : Subring R) {A : R} (h : A ∈ S) (g : Polynomial ℤ) : Polynomial.aeval A g ∈ S :=
  Algebra.adjoin_le (S := subalgebraOfSubring S) (Set.singleton_subset_iff.2 h) (Polynomial.aeval_mem_adjoin_singleton ℤ A)
variable (n l) in
def exists_ball_differentiable_scaled_chart : Subring (transform_compatible n ℚ_[l]) where
  carrier := {A | ‖A‖ ≤ 1}
  mul_mem' a b := (padic_value_prime_zpow a _).trans b
  one_mem' := pow_le_pow_of_exponent_bound
  add_mem' := norm_add_le_of_ultrametric
  zero_mem' := norm_zero.trans_le zero_le_one
  neg_mem' a := (norm_neg _).trans_le a
def trace_span_of_paired_scalars {K : Type} [Field K] (V : polynomial_base n K) : Subalgebra K (transform_compatible n K) where
  carrier := {A | ∀ x ∈ V, A *ᵥ x ∈ V}
  mul_mem' {A B} a b x m := mulVec_mulVec x A B ▸ a _ (b x m)
  add_mem' a b x m := (add_mulVec _ _ x).symm ▸ add_mem (a x m) (b x m)
  algebraMap_mem' c x m := by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem c m

variable {a : complex_coordinate_condition n ℚ_[l]}
theorem mem_subalgebra_of_ad_mem (h : coordinate_comparison L a) : ∃ Q : transform_compatible n ℚ_[l], ‖Q‖ ≤ 1 ∧ ad L ℚ_[l] a * (1 - ad L ℚ_[l] a * Q) = 0 ∧
    ∀ S : Subalgebra ℚ_[l] (transform_compatible n ℚ_[l]), ad L ℚ_[l] a ∈ S → Q ∈ S := by
  obtain ⟨nonarchimedean_sum_le_one_mul, -, f, -, e, sp⟩ := h
  have e1 := f.X_mul_divX_add
  have e2 := f.divX.X_mul_divX_add
  by_cases c0 : f.coeff 0 = 0
  · rw [c0, map_zero, add_zero, ← e2] at e1
    generalize f.divX.coeff 0 = c at e1
    generalize f.divX.divX = g at e1
    have c1 : ‖(c : ℚ_[l])‖ = 1 := le_antisymm (Padic.norm_int_le_one c) (not_lt.1 fun d =>
      Polynomial.not_isUnit_X (sp.squarefree Polynomial.X ⟨g.map (Int.castRingHom (ZMod l)), by
        rw [← e1, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, eq_intCast,
          (ZMod.intCast_zmod_eq_zero_iff_dvd c l).2 (Padic.norm_intCast_lt_one_iff.1 d), map_zero, add_zero, mul_assoc]⟩))
    have c2 : (c : ℚ_[l]) ≠ 0 := norm_ne_zero_iff.1 (c1.trans_ne one_ne_zero)
    refine ⟨(-(c : ℚ_[l])⁻¹) • Polynomial.aeval (ad L ℚ_[l] a) g, ?_, smul_right_injective _ c2 ?_,
      fun S m => S.smul_mem (eval_mem_weight_filtration S.toSubring m g) _⟩
    · rw [norm_smul, norm_neg, norm_inv, c1, inv_one, one_mul]
      exact eval_mem_weight_filtration (exists_ball_differentiable_scaled_chart n l) ((prime_linear_presentation_add a).trans nonarchimedean_sum_le_one_mul) g
    · rw [← e1, map_mul, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        ← Int.cast_smul_eq_zsmul ℚ_[l]] at e
      simp only
      rwa [← mul_smul_comm, smul_sub, ← mul_smul_comm, smul_smul, mul_neg, mul_inv_cancel₀ c2, neg_one_smul, mul_neg, sub_neg_eq_add,
        smul_zero, add_comm]
  · have := congrArg (· *ᵥ a) e
    rw [← e1, mul_comm] at this
    simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, add_mulVec,
      ← mulVec_mulVec, ad_mul_vec_self_1, mulVec_zero, zero_add, smul_mulVec, one_mulVec, zero_mulVec] at this
    rw [(smul_eq_zero.1 this).resolve_left c0, ad_zero_2]
    exact ⟨0, norm_zero.trans_le zero_le_one, zero_mul _, fun S _ => zero_mem S⟩
theorem centralizer_commutes_of_adjoin {K : Type} [Field K] [CharZero K] {a b x : complex_coordinate_condition n K} (h : ad L K b ∈ Algebra.adjoin K {ad L K a}) (m : ad L K a *ᵥ b = 0)
    (m' : ad L K a *ᵥ x = 0) : ad L K b *ᵥ x = 0 := by
  have k : ∀ B ∈ Algebra.adjoin K {ad L K a}, ∃ c : K, ∀ x, ad L K a *ᵥ x = 0 → B *ᵥ x = c • x := fun B m => by
    induction m using Algebra.adjoin_induction with
    | mem B m => exact ⟨0, fun x e => by rw [Set.mem_singleton_iff.1 m, e, zero_smul]⟩
    | algebraMap c => exact ⟨c, fun x _ => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
    | add _ _ _ _ p q =>
      obtain ⟨c, p⟩ := p
      obtain ⟨d, q⟩ := q
      exact ⟨c + d, fun x e => by rw [add_mulVec, p x e, q x e, add_smul]⟩
    | mul _ _ _ _ p q =>
      obtain ⟨c, p⟩ := p
      obtain ⟨d, q⟩ := q
      exact ⟨d * c, fun x e => by rw [← mulVec_mulVec, q x e, mulVec_smul, p x e, smul_smul]⟩
  obtain ⟨c, e⟩ := k _ h
  rcases smul_eq_zero.1 ((e b m).symm.trans (ad_mul_vec_self_1 b)) with z | z
  · rw [e x m', z, zero_smul]
  · rw [z, ad_zero_2, zero_mulVec]
theorem projection_fixes_subspace_1 {π : transform_compatible n ℚ_[l]} (h : IsScaledOrthogonalProjection L π V) {x : complex_coordinate_condition n ℚ_[l]} (m : x ∈ V) : π *ᵥ x = x := by
  obtain ⟨y, rfl⟩ := h.2.2.2.1.ge m
  rw [mulVecLin_apply, mulVec_mulVec, h.2.1]
theorem spectral_projection_mem_eigenspace {π : transform_compatible n ℚ_[l]} (h : IsScaledOrthogonalProjection L π V) (x : complex_coordinate_condition n ℚ_[l]) : π *ᵥ x ∈ V := h.2.2.2.1.le ⟨x, rfl⟩
theorem scaled_projection_self_adjoint {π : transform_compatible n ℚ_[l]} (h : IsScaledOrthogonalProjection L π V) (x y : complex_coordinate_condition n ℚ_[l]) : (π *ᵥ x) ⬝ᵥ scaled_mul_mem_filtration L ℚ_[l] *ᵥ y = x ⬝ᵥ scaled_mul_mem_filtration L ℚ_[l] *ᵥ π *ᵥ y := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.2.2.1]
theorem ad_projection_apply_eq {J : complex_coordinate_condition n ℝ} (blo_104 : J ∈ homogeneous_system_of_integral_extension L) {π : transform_compatible n ℚ_[l]} (h : IsScaledOrthogonalProjection L π V) (nonarchimedean_sum_le_one_mul : a ∈ exists_spanning_field_generators L V) {x : complex_coordinate_condition n ℚ_[l]} (m : x ∈ V) :
    ad L ℚ_[l] (π *ᵥ a) *ᵥ x = ad L ℚ_[l] a *ᵥ x := by
  have w : ad L ℚ_[l] (π *ᵥ a) *ᵥ x - ad L ℚ_[l] a *ᵥ x ∈ V := sub_mem (h.2.2.2.2 _ (spectral_projection_mem_eigenspace h a) x m) (mem_normalizer_iff_1.1 nonarchimedean_sum_le_one_mul x m)
  rw [← sub_eq_zero]
  rw [← sub_mulVec, ← ad_sub_1, ad_mul_vec_eq_neg_swap, neg_mem_iff] at w
  rw [← sub_mulVec, ← ad_sub_1, ad_mul_vec_eq_neg_swap, neg_eq_zero]
  refine eq_zero_of_mulVec_eq_zero (killing_det_ne_zero (R := ℚ_[l]) blo_104) (funext fun i => ?_)
  have e := scaled_projection_self_adjoint h (Pi.single i 1) (ad L ℚ_[l] x *ᵥ (π *ᵥ a - a))
  rw [projection_fixes_subspace_1 h w, ← neg_neg (_ ⬝ᵥ _), ← ad_skew_adjoint, ← projection_fixes_subspace_1 h (x := ad L ℚ_[l] x *ᵥ _) (h.2.2.2.2 x m _ (spectral_projection_mem_eigenspace h _)), scaled_projection_self_adjoint h, mulVec_sub π,
    projection_fixes_subspace_1 h (spectral_projection_mem_eigenspace h a), sub_self] at e
  simpa using e.symm

theorem valuation_property_of_number_field : padic_matrix_image_of_inf_condition := by
  rintro n L l _ ⟨J, blo_104⟩ a π V T' g g' c local_condition_of_not_dvd pj nonarchimedean_sum_le_one_mul partial_derivative_relations gg le hT mollify_support_and_fderiv
  have p0 := tendsto_inv_pow_at_top_zero (l := l)
  have add_le_mul_add_div : ‖(l : ℚ_[l])‖ ^ 3 < 1 := pow_lt_one₀ p0.le intertwine_and_conjugate_hom (by norm_num)
  obtain ⟨Q, h_loc_20795, complex_auxiliary_function_1, mQ⟩ := mem_subalgebra_of_ad_mem local_condition_of_not_dvd
  have sQ : ∀ x ∈ V, Q *ᵥ x ∈ V := mQ (trace_span_of_paired_scalars V) (mem_normalizer_iff_1.1 nonarchimedean_sum_le_one_mul)
  have differential_coefficient_eval : ad L ℚ_[l] a * Q = Q * ad L ℚ_[l] a := mQ (Subalgebra.centralizer _ {ad L ℚ_[l] a})
    (fun _ m => Set.mem_singleton_iff.1 m ▸ rfl) _ rfl
  have component_mul_projection_apply : ∀ x, (1 - ad L ℚ_[l] a * Q) *ᵥ x = x - ad L ℚ_[l] a *ᵥ Q *ᵥ x := fun x => by rw [sub_mulVec, one_mulVec, mulVec_mulVec]
  have ad_commutes_with_local_operators : ∀ x ∈ V, x - ad L ℚ_[l] a *ᵥ Q *ᵥ x ∈ V ⊓ exists_bounded_integer_kernel_generators L a := fun x m =>
    ⟨sub_mem m (mem_normalizer_iff_1.1 nonarchimedean_sum_le_one_mul _ (sQ x m)), mem_fixed_kernel_iff.2 (by rw [← component_mul_projection_apply, mulVec_mulVec, complex_auxiliary_function_1, zero_mulVec])⟩
  have pairing_bound_of_geometric_decay : ∀ x ∈ T', ‖ad L ℚ_[l] a *ᵥ Q *ᵥ x‖ ≤ ‖(l : ℚ_[l])‖ ^ 3 * ‖x‖ := fun x m => by
    obtain ⟨x₀, m₀, d⟩ := partial_derivative_relations x (le m)
    have e : ad L ℚ_[l] a *ᵥ Q *ᵥ x = Q *ᵥ ad L ℚ_[l] a *ᵥ (x - x₀) := by
      rw [mulVec_sub, mem_fixed_kernel_iff.1 m₀.2, sub_zero, mulVec_mulVec, mulVec_mulVec, differential_coefficient_eval]
    have d' := (padic_norm_mul_vec_le (g - g') x).trans (mul_le_mul_of_nonneg_right ((recursive_bound_iff_norm_le (by positivity)).1 gg) (norm_nonneg _))
    rw [sub_mulVec, (hT x m).1] at d'
    rw [e]
    refine (norm_mul_vec_le_of_norm_le_one h_loc_20795 _).trans ((norm_mul_vec_le_of_norm_le_one ((prime_linear_presentation_add a).trans local_condition_of_not_dvd.1) _).trans (d.trans ((mul_le_mul_of_nonneg_left d' (by positivity)).trans_eq ?_)))
    rw [pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow, Padic.norm_p, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero),
      one_pow, one_mul]
  have prime_bound_of_valuation_reduction : V ⊓ exists_bounded_integer_kernel_generators L (π *ᵥ a) = V ⊓ exists_bounded_integer_kernel_generators L a := Submodule.ext fun x => and_congr_right fun m => by
    show _ *ᵥ x = 0 ↔ _ *ᵥ x = 0
    rw [ad_projection_apply_eq blo_104 pj nonarchimedean_sum_le_one_mul m]
  obtain ⟨a', ma', ea'⟩ := (Submodule.eq_of_le_of_finrank_le (S₁ := T'.map (1 - ad L ℚ_[l] a * Q).mulVecLin) (S₂ := V ⊓ exists_bounded_integer_kernel_generators L a)
    (by rintro _ ⟨x, m, rfl⟩; rw [mulVecLin_apply, component_mul_projection_apply]; exact ad_commutes_with_local_operators x (le m)) (mollify_support_and_fderiv.trans_eq (finrank_map_mul_vec_of_injective_on fun x m e => by
      rw [component_mul_projection_apply, sub_eq_zero] at e
      exact eq_zero_of_norm_contraction ((congrArg norm e).trans_le (pairing_bound_of_geometric_decay x m)) add_le_mul_add_div).symm)).ge (prime_bound_of_valuation_reduction.le ⟨spectral_projection_mem_eigenspace pj a, ad_mul_vec_self_1 _⟩)
  rw [mulVecLin_apply, component_mul_projection_apply] at ea'
  have n1 : ‖π *ᵥ a‖ ≤ 1 := (norm_mul_vec_le_of_norm_le_one ((recursive_bound_iff_norm_le zero_le_one).1 pj.1) a).trans local_condition_of_not_dvd.1
  have power_growth_estimate_of_le_pow : ‖a'‖ ≤ 1 := by
    have := norm_add_le_max (π *ᵥ a) (ad L ℚ_[l] a *ᵥ Q *ᵥ a')
    rw [← eq_add_of_sub_eq ea'] at this
    exact (le_max_iff.1 this).elim (·.trans n1) fun h => by rw [eq_zero_of_norm_contraction (h.trans (pairing_bound_of_geometric_decay a' ma')) add_le_mul_add_div, norm_zero]; exact zero_le_one
  obtain ⟨v, wed_100, ev⟩ := polynomial_number_field_valuation n L l ⟨J, blo_104⟩ V 1 _ (spectral_projection_mem_eigenspace pj a) a' (le ma') pj.2.2.2.2 le_rfl n1
    (by rw [prime_bound_of_valuation_reduction]; exact fun x m y m' => centralizer_commutes_of_adjoin (local_condition_of_not_dvd.2.1 x m.2) m.2 m'.2)
    (fun x m => ⟨_, sQ x m, (norm_mul_vec_le_of_norm_le_one h_loc_20795 x).trans_eq (one_mul _).symm, by rw [ad_projection_apply_eq blo_104 pj nonarchimedean_sum_le_one_mul (sQ x m)]; exact (prime_bound_of_valuation_reduction.ge (ad_commutes_with_local_operators x m)).2⟩)
    (by rw [one_pow, one_mul, ← ea', sub_sub_cancel]; exact (pairing_bound_of_geometric_decay a' ma').trans (mul_le_of_le_one_right (by positivity) power_growth_estimate_of_le_pow))
  rw [prime_bound_of_valuation_reduction] at ev
  exact ⟨v, wed_100, (Submodule.eq_of_le_of_finrank_le ((le_inf le (hT a' ma').2).trans ev.ge)
    ((Submodule.finrank_map_le _ _).trans mollify_support_and_fderiv)).symm⟩

theorem integral_automorphism_iff {g : transform_compatible n ℚ_[l]} : local_bracket_compatibility L g ↔ SurjectiveParabolicLieEndomorphism L g ∧ ‖g‖ ≤ 1 ∧ ∃ g', g * g' = 1 ∧ ‖g'‖ ≤ 1 :=
  ⟨fun h => ⟨h.1.2, (recursive_bound_iff_norm_le zero_le_one).1 h.2.1, _, mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 h.1.1), (recursive_bound_iff_norm_le zero_le_one).1 h.2.2⟩,
    fun ⟨h, b, _, i, b'⟩ => ⟨⟨IsUnit.of_mul_eq_one _ i, h⟩, (recursive_bound_iff_norm_le zero_le_one).2 b, (recursive_bound_iff_norm_le zero_le_one).2 (inv_eq_right_inv i ▸ b')⟩⟩

theorem level_presentation_criterion : polynomial_coefficient_condition_5 := by
  rintro n L l _ ⟨J, blo_104⟩ G _ ϱ G₀ mem_level_three_of_related group_action_of_lie_data x homogeneous_relation_matrix ε e
  have p0 := tendsto_inv_pow_at_top_zero (l := l)
  have first_factor_relation_of_product : ad L ℚ_[l] x ∈ sum_eval_partial_derivatives l (G₀.toSubmonoid.map ϱ) := (Submodule.span_le (p := (sum_eval_partial_derivatives l _).comap (matrix_to_derivation_polynomial L ℚ_[l]))).2 (by
    rintro a ⟨g, m, -, t⟩
    obtain ⟨i, i0, -, m768693⟩ := Subgroup.exists_pow_mem_of_index_ne_zero group_action_of_lie_data g
    have t1 : Tendsto (fun j : ℕ => ϱ g ^ (m * l ^ j)) atTop (𝓝 1) := by
      simpa [smul_inv_smul₀ (pow_ne_zero _ (analytic_at_of_local_condition (l := l)))] using ((weight_lt_of_forall_direction_lt (l := l)).smul t).add_const 1
    have t2 := (tendsto_finset_sum (Finset.range i) fun k _ => t1.pow k).mul t
    have := (automorphy_factor_submodule.limit_mem_automorphy_submodule (l := l) (G := G₀.toSubmonoid.map ϱ) (fun j => ⟨(g ^ i) ^ (m * l ^ j), G₀.pow_mem m768693 _, by
      rw [← mul_smul_comm, smul_inv_smul₀ (pow_ne_zero _ analytic_at_of_local_condition), geom_sum_mul, add_sub_cancel, map_pow, map_pow, pow_right_comm]⟩) t2).smul
      (i : ℚ_[l])⁻¹
    simp only [one_pow, Finset.sum_const, Finset.card_range, smul_mul_assoc, one_mul] at this
    rwa [← Nat.cast_smul_eq_nsmul ℚ_[l], inv_smul_smul₀ (Nat.cast_ne_zero.2 i0.ne')] at this) homogeneous_relation_matrix
  obtain ⟨C, C0, hC⟩ := (matrix_to_derivation_polynomial L ℚ_[l]).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 (ad_injective_1 blo_104))
  have C1 : (0 : ℝ) < C := C0
  obtain ⟨η, eta_pos, hη⟩ : ∃ η > 0, C * η < ε := ⟨ε / (2 * C), by positivity, by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith⟩
  obtain ⟨k, ⟨A, ⟨g₀, m₀, e₀⟩, dA⟩, shifted_commutator_sandwich_eq_zero, mul_106⟩ := ((first_factor_relation_of_product η eta_pos).and ((aeval_map_subring (l := l) (‖ad L ℚ_[l] x‖ + η) (pow_pos p0 2)).and
    (aeval_map_subring (l := l) ((‖ad L ℚ_[l] x‖ + η) ^ 2) (mul_pos p0 eta_pos)))).exists
  have t0 : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero k analytic_at_of_local_condition
  refine ⟨g₀, m₀, ‖(l : ℚ_[l])‖ ^ k * η, by positivity, fun g group_preserves_bilinear_form d => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B, g - 1 = (l : ℚ_[l]) ^ k • B := ⟨_, (smul_inv_smul₀ t0 _).symm⟩
  have h_le_1636 : ‖B - ad L ℚ_[l] x‖ ≤ η := by
    have := (recursive_bound_iff_norm_le (by positivity)).1 d
    rw [e₀, ← sub_sub, hB, ← smul_sub, norm_smul, norm_pow] at this
    rw [← sub_add_sub_cancel B A]
    exact norm_add_le_of_ultrametric (le_of_mul_le_mul_left this (by positivity)) dA.le
  have power_bounds_of_rank_le : ‖g - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ k * (‖ad L ℚ_[l] x‖ + η) := by
    rw [hB, norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_norm_le B (ad L ℚ_[l] x)]) (by positivity)
  obtain ⟨b, Y, a1, a2, -⟩ := eta_100 (l := l) (power_bounds_of_rank_le.trans shifted_commutator_sandwich_eq_zero.le)
  obtain ⟨y, rfl⟩ := E.ContinuousPrimeFamilies.aev_100 blo_104 Y _ b (fun k => ⟨pow_ne_zero k analytic_at_of_local_condition, by rw [a1]; exact parabolic_lie_automorphism_pow group_preserves_bilinear_form.1.2 _⟩) weight_lt_of_forall_direction_lt a2
  obtain ⟨y, rfl⟩ : ∃ y', y = (l : ℚ_[l]) ^ k • y' := ⟨_, (smul_inv_smul₀ t0 _).symm⟩
  have h3 := (padic_limit_quadratic_error (power_bounds_of_rank_le.trans shifted_commutator_sandwich_eq_zero.le) a1 a2).trans (pow_le_pow_left₀ (norm_nonneg _) power_bounds_of_rank_le 2)
  rw [hB, ad_smul_of_comm_ring, ← smul_sub, norm_smul, norm_pow, mul_left_comm, mul_pow, pow_two, mul_assoc] at h3
  refine ⟨y, _, ⟨1, one_pos, a2.congr fun j => by rw [one_mul, ← a1, add_sub_cancel_left, inv_smul_smul₀ (pow_ne_zero _ analytic_at_of_local_condition)]⟩, t0,
    lt_of_le_of_lt ?_ hη⟩
  have := hC.le_mul_dist y x
  rw [dist_eq_norm, dist_eq_norm, ← sub_add_sub_cancel _ B] at this
  exact this.trans (mul_le_mul_of_nonneg_left (norm_add_le_of_ultrametric (le_of_mul_le_mul_left
    ((le_of_mul_le_mul_left h3 (by positivity)).trans mul_106.le) p0) h_le_1636) C1.le)

end finite_scale_index.integral_polynomial_hypothesis.A
