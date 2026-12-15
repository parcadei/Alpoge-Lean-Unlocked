import P.ExistsCommonCoordinateIndexing_M27992
import P.ArithmeticAction_M96474
import P.ValuationNatCastLeOne_M78181

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.PrimeMatrixOrbits
open Matrix Finset finite_scale_index.L Adj_101 ModularMatrix_2
section
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] [CharZero K] {v : Val K} {x y y' z h : complex_coordinate_condition n K} {g g' : GL (Fin n) K} {c : ℕ}
  {i k : ℤ} {r r' b : ℝ}
theorem eq_zero_of_weight_gt_bound (d : IntegralMatrixRealization L c x) (m : y ∈ wt L x k) (o : c < |k|) : y = 0 :=
  Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep (ad L K x).mulVecLin k) y m (d.ge.trans (iSup₂_le fun j a =>
    le_iSup₂_of_le (j : K) (fun e => o.not_ge ((Int.cast_injective (α := K) e : j = k) ▸ abs_le.2 a)) le_rfl) trivial)
theorem nilpotent_ad_of_nonzero_weight (d : IntegralMatrixRealization L c x) (m : y ∈ wt L x k) (o : k ≠ 0) : IsNilpotent (ad L K y) := ⟨2 * c + 1, exists_approx_of_decomposition_invariant d fun i a z p => by
  have : ∀ j : ℕ, ad L K y ^ j *ᵥ z ∈ wt L x (j * k + i) := fun j => by
    induction j with
    | zero => simpa using p
    | succ j q => rw [pow_succ', ← mulVec_mulVec, show ((j + 1 : ℕ) : ℤ) * k + i = k + (j * k + i) by push_cast; ring]; exact mul_vec_mem_of_weight_add m q
  rw [zero_mulVec]
  refine eq_zero_of_weight_gt_bound d (this _) ?_
  push_cast
  rcases o.lt_or_gt with o | o
  · exact lt_abs.2 (Or.inr (by nlinarith [a.2]))
  · exact lt_abs.2 (Or.inl (by nlinarith [a.1]))⟩
theorem action_mod_subspace_eq_linear_term (e : determinant_product_equations L y g) (W : Submodule K (complex_coordinate_condition n K)) (s : ∀ w ∈ W, ad L K y *ᵥ w ∈ W) (p : ad L K y *ᵥ ad L K y *ᵥ z ∈ W) :
    g.1 *ᵥ z - (z + ad L K y *ᵥ z) ∈ W := by
  obtain ⟨j, hj⟩ := e.1
  rw [e.2, IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (Nat.le_add_right j 2) hj), sum_range_succ', sum_range_succ']
  simp only [add_mulVec, sum_mulVec, smul_mulVec, zero_add, pow_one, pow_zero, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul, one_mulVec, add_assoc, add_comm z, add_sub_cancel_right]
  refine sum_mem fun i m => W.smul_of_tower_mem _ ?_
  clear m
  rw [pow_add, ← mulVec_mulVec]
  induction i with
  | zero => rwa [pow_zero, one_mulVec, pow_succ, pow_one, ← mulVec_mulVec]
  | succ i q => rw [pow_succ' _ i, ← mulVec_mulVec]; exact s _ q
theorem action_eq_add_ad (e : determinant_product_equations L y g) (p : ad L K y *ᵥ ad L K y *ᵥ z = 0) : g.1 *ᵥ z = z + ad L K y *ᵥ z :=
  sub_eq_zero.1 (action_mod_subspace_eq_linear_term e ⊥ (fun w m => by rw [m]; exact mulVec_zero _) p)
theorem mem_projection_of_ad_eq_zero (e : determinant_product_equations L y g) (p : ad L K y *ᵥ z = 0) : g ∈ projection_sum_smul_eq_self z := mem_iff_fixed.2 (by rw [action_eq_add_ad e (by rw [p, mulVec_zero]), p, add_zero])
theorem exp_ad_and_neg_eq (e : determinant_product_equations L y g) (e' : determinant_product_equations L y g') : g = g' := Units.ext (e.2.trans e'.2.symm)
theorem determinant_product_equations_add (e : determinant_product_equations L y g) (e' : determinant_product_equations L y' g') (p : ad L K y *ᵥ y' = 0) : determinant_product_equations L (y + y') (g * g') := by
  have : Commute (ad L K y) (ad L K y') := sub_eq_zero.1 (by rw [← ad_mul_vec_eq_commutator, p, ad_zero_2])
  rw [determinant_product_equations, ad_add_3, Units.val_mul, e.2, e'.2]
  exact ⟨this.isNilpotent_add e.1 e'.1, (IsNilpotent.exp_add_of_commute this e.1 e'.1).symm⟩
theorem exists_int_of_ex_eq_one_1 : determinant_product_equations L (0 : complex_coordinate_condition n K) 1 := by rw [determinant_product_equations, ad_zero_2]; exact ⟨.zero, IsNilpotent.exp_zero.symm⟩
theorem exp_mem_growth_group (e : determinant_product_equations L y g) : g ∈ G L K := exp_ad_mem_group e.1 e.2
theorem exists_bounded_integral_realization (p : IsNilpotent (ad L K y)) : ∃ X : K → GL (Fin n) K, ∀ s, determinant_product_equations L (s • y) (X s) ∧ ∀ s', (X s')⁻¹ * X s = X (s - s') := by
  have k : ∀ s : K, ∃ g, determinant_product_equations L (s • y) g := fun s => have : IsNilpotent (ad L K (s • y)) := ad_smul_of_comm_ring (L := L) s y ▸ p.smul s
    ⟨exp_ad_unit this, this, rfl⟩
  choose X hX using k
  refine ⟨X, fun s => ⟨hX s, fun s' => inv_mul_eq_of_eq_mul (exp_ad_and_neg_eq (hX s) ?_)⟩⟩
  have := determinant_product_equations_add (hX s') (hX (s - s')) (by rw [ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, ad_mul_vec_self_1, smul_zero, smul_zero])
  rwa [← add_smul, add_sub_cancel] at this
omit [CharZero K]
theorem commute_ad_of_fixed (a : g ∈ G L K) (f : g ∈ projection_sum_smul_eq_self h) : g.1 * ad L K h = ad L K h * g.1 := by rw [(mem_weight_space_iff.1 a).1, mem_iff_fixed.1 f]
theorem mem_product_preservers_of_projection (p : 0 ≤ r) (a : g ∈ bounded_linear_family L v r) (f : g ∈ projection_sum_smul_eq_self h) : g ∈ preserves_product_and_polynomial L v h r' := by
  have k : ∀ g ∈ bounded_linear_family L v r, g ∈ projection_sum_smul_eq_self h → SeparatingLevelCoordinates v 1 g.1 ∧ ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → Ari_100 v s x → ∃ y ∈ lo L h i, Ari_100 v s y ∧
      Ari_100 v (|r'| * s) (g.1 *ᵥ x - y) := fun g a f => have := ((mem_congruence_subgroup_iff_1 p).1 a).2.1.1
    ⟨this, fun i x m s q u => ⟨_, intertwiner_maps_lower_filtration (commute_ad_of_fixed a.1 f) m, one_mul s ▸ this.exi_110 u one_pos.le q, fun j => by simp; positivity⟩⟩
  exact ⟨k g a f, k _ (inv_mem a) (inv_mem f)⟩
theorem bounded_family_preserves_polynomials (p : 0 ≤ r) (a : g ∈ bounded_linear_family L v r) : g ∈ preserves_product_and_polynomial L v h r := by
  have k : ∀ g ∈ bounded_linear_family L v r, SeparatingLevelCoordinates v 1 g.1 ∧ ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → Ari_100 v s x → ∃ y ∈ lo L h i, Ari_100 v s y ∧
      Ari_100 v (|r| * s) (g.1 *ᵥ x - y) := fun g a => ⟨a.2.1.1, fun i x m s q u => ⟨x, m, u, by
    simpa only [sub_mulVec, one_mulVec] using SeparatingLevelCoordinates.exi_110 (A := g.1 - 1) a.2.1.2 u (abs_nonneg r) q⟩⟩
  exact ⟨k g a, k _ (inv_mem a)⟩
theorem arithmetic_function_family_smul {ι : Type} {x : ι → K} {s : K} (a : v.ν s ≤ r) (p : Ari_100 v r' x) : Ari_100 v (r * r') (s • x) := fun j =>
  (map_mul _ _ _).trans_le (mul_le_mul a (p j) (v.ν.nonneg _) ((v.ν.nonneg _).trans a))
theorem arithmetic_family_mono_2 {ι : Type} {x : ι → K} (p : Ari_100 v r x) (l : r ≤ r') : Ari_100 v r' x := fun j => (p j).trans l
theorem arithmetic_family_neg_3 {ι : Type} {x : ι → K} (p : Ari_100 v r x) : Ari_100 v r (-x) := fun j => (v.ν.map_neg _).trans_le (p j)
theorem exists_normalized_smul (v : Val K) (d : y ≠ 0) : ∃ (s : K) (j : Fin n), (s • y) j = 1 ∧ Ari_100 v 1 (s • y) := by
  obtain ⟨j₀, h₀⟩ := Function.ne_iff.1 d
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun j => v.ν (y j)) ⟨j₀, mem_univ _⟩
  have p := (v.ν.pos h₀).trans_le (hj j₀ (mem_univ _))
  exact ⟨(y j)⁻¹, j, inv_mul_cancel₀ (v.ν.pos_iff.1 p), fun i => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_iff₀ p, mul_one]; exact hj i (mem_univ _)⟩
theorem det_filtration_matrix_ne_zero (o : AffineRelationSystem L v c b) : (scaled_mul_mem_filtration L K).det ≠ 0 := fun e => by simpa [e, not_le.2 one_pos] using o.2
end
theorem congruence_of_matrix_intertwining {l : ℕ} [Fact l.Prime] {a u p j j' : ℕ} (h : j < l ^ (a - u)) (h' : j' < l ^ (a - u)) (pu : p ≤ u)
    (d : ‖(j : ℚ_[l]) - j'‖ * l ^ a ≤ l ^ p) : j = j' := by
  have l1 : (1 : ℝ) < l := Nat.one_lt_cast.2 (Fact.out : l.Prime).one_lt
  rcases le_total a u with o | o
  · rw [Nat.sub_eq_zero_of_le o, pow_zero] at h h'; omega
  have := (Padic.norm_int_le_pow_iff_dvd (p := l) (j - j') (a - u)).1 (by
    rw [Nat.cast_sub o, neg_sub, zpow_sub₀ (one_pos.trans l1).ne', zpow_natCast, zpow_natCast, le_div_iff₀ (by positivity)]
    push_cast
    exact d.trans (pow_le_pow_right₀ l1.le pu))
  have := Int.eq_zero_of_abs_lt_dvd this (by rw [← Nat.cast_pow, abs_lt]; omega)
  omega
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t g : rational_transform_condition_1 n l} (d : LocalMatrixAlgebraData L l c a β B δ w t)
  {y : complex_coordinate_condition n ℚ_[l]}
theorem derivation_finset_prod (k : ℕ) : (1 : ℝ) ≤ l ^ k := one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos)
theorem prime_pow_le_pow {j k : ℕ} (h : j ≤ k) : (l : ℝ) ^ j ≤ l ^ k := pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) h
theorem inv_pow_antitone {j k : ℕ} (h : j ≤ k) : ((l : ℝ) ^ k)⁻¹ ≤ ((l : ℝ) ^ j)⁻¹ := inv_anti₀ (one_pos.trans_le (derivation_finset_prod j)) (prime_pow_le_pow h)
theorem padic_value_prime_zpow (k : ℤ) : (exists_homogeneous_polynomial_over_algebra l).ν ((l : ℚ_[l]) ^ k) = (l : ℝ) ^ (-k) := Padic.norm_p_zpow k
include d in
theorem polynomial_bound_by_sixth_power {k : ℕ} (h : k ≤ 3) (j : ℕ) (m : j ∣ k.factorial) : ((l : ℝ) ^ β)⁻¹ ≤ ‖(j : ℚ_[l])‖ := by
  obtain ⟨i, e⟩ := m
  have := (factorial_valuation_lower_bound _ L d.ok.1).2 k (by have := d.ok.1.1; omega)
  rw [e, Nat.cast_mul, map_mul] at this
  exact (inv_le_iff_one_le_mul₀' (one_pos.trans_le (derivation_finset_prod β))).2 (this.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right ((exists_homogeneous_polynomial_over_algebra l).ν.nonneg _) (valuation_nat_cast_le_one_12 _ i)) (by positivity)))
include d in
theorem ad_mul_vec_eq_inclusion_mul_ad_mul_projection {k : ℕ} (h : β ≤ k) : bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) (l ^ k)⁻¹ ≤ prime_level_subgroup_1 L l := bounded_linear_family_mono (by positivity) ((inv_pow_antitone h).trans (polynomial_bound_by_sixth_power d le_rfl 3 ⟨2, rfl⟩))
theorem mem_of_determinant_product_equations (e : determinant_product_equations L y g) (m : d.e *ᵥ y = y) : g ∈ smooth_mollifier_commutator_deriv_bound {d.e, w.1} ∧ g ∈ projection_sum_smul_eq_self (d.x - d.e *ᵥ d.x) ∧ g ∈ projection_sum_smul_eq_self d.h' ∧
    (y ∈ wt L d.h 0 → g ∈ projection_sum_smul_eq_self d.h ∧ g ∈ smooth_mollifier_commutator_deriv_bound {δ.1, w.1}) := by
  have k : ad L _ y * (1 - d.e₁) = 0 := by
    rw [mul_sub, ← d.cut.1, ← transport_operator_add d.cut.1, ← m, mulVec_mulVec, d.cut.2.2.1, mul_one, sub_self]
  have bounded_weighted_family_estimate : w.1 * g.1 = g.1 * w.1 := e.2 ▸ commute_nilpotent_exp e.1 (commute_ad_of_fixed d.ww.1 (mem_iff_fixed.2 (by rw [← m, mulVec_mulVec, d.ww.2.1])))
  refine ⟨mem_centralizer_pair_iff.2 (by rintro _ (rfl | rfl); exacts [e.2 ▸ commute_nilpotent_exp e.1 (d.ty.1.clear_denominators_of_polynomial_relation.2.2 y m).1.symm, bounded_weighted_family_estimate]), mem_projection_of_ad_eq_zero e (by
    rw [ad_mul_vec_eq_neg_swap, ← m, mulVec_mulVec, d.ty.1.mem.2.2.2.1, zero_mulVec, neg_zero]), mem_projection_of_ad_eq_zero e (by
      simpa only [← mulVec_mulVec, sub_mulVec, one_mulVec, d.cut.2.2.2.2, sub_zero, zero_mulVec] using congrArg (· *ᵥ d.h') k),
    fun p => ?_⟩
  have f := mem_projection_of_ad_eq_zero e (z := d.h) (by rw [ad_mul_vec_eq_neg_swap, mem_weight_space_iff_ad_mul_vec_eq_smul.1 p, Int.cast_zero, zero_smul, neg_zero])
  exact ⟨f, mem_centralizer_pair_iff.2 (by
    rintro _ (rfl | rfl)
    exacts [mem_centralizer_singleton_iff_1.1 ((d.ww.2.2 g (exp_mem_growth_group e)).1 (matrix_ext_of_eval_eq fun z => (mulVec_mulVec _ _ _).symm.trans
      (mem_iff_fixed.1 (mem_projection_of_ad_eq_zero e (by rw [mulVec_mulVec, k, zero_mulVec])))) f), bounded_weighted_family_estimate])⟩
theorem mem_intersection_of_projection_stabilizers (a : g ∈ G L ℚ_[l]) (m : g ∈ smooth_mollifier_commutator_deriv_bound {δ.1, w.1}) : g ∈ projection_sum_smul_eq_self d.h ⊓ projection_sum_smul_eq_self d.h' :=
  (d.ww.2.2 g a).2.1 (mem_centralizer_singleton_iff_1.2 (mem_centralizer_pair_iff.1 m _ (Or.inl rfl)))
theorem inverse_action_on_weight {i : ℤ} (m : y ∈ wt L d.x i) : d.t₀⁻¹.1 *ᵥ y = (l : ℚ_[l]) ^ (-(a * i)) • y := by
  rw [_root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)), ← mulVec_smul,
    ← d.tt.2.2 i y m, mulVec_mulVec, Units.inv_mul, one_mulVec]
theorem commute_ad : d.e * ad L _ d.x = ad L _ d.x * d.e := by
  have k := d.ty.1.mem.2.2.2.1
  have : d.e * ad L _ (d.x - d.e *ᵥ d.x) = 0 := (isUnit_iff_isUnit_det _ |>.2 (det_filtration_matrix_ne_zero d.ok.1).isUnit).mul_right_eq_zero.1 (by
    rw [← mul_assoc, ← d.ty.1.clear_denominators_of_polynomial_relation.2.1, mul_assoc, ← neg_eq_zero, ← mul_neg, ← transpose_ad_mul_eq_neg_mul_ad, ← mul_assoc, ← transpose_mul, k,
      transpose_zero, zero_mul])
  rw [ad_sub_1, mul_sub, sub_eq_zero] at this
  rw [ad_sub_1, sub_mul, sub_eq_zero] at k
  rw [this, k, (d.ty.1.clear_denominators_of_polynomial_relation.2.2 _ (by rw [mulVec_mulVec, d.ty.1.clear_denominators_of_polynomial_relation.1])).1]
theorem exists_padic_projection_decomposition (parabolic_conjugation_integrality : exists_adjoint_weight_projector) (c : ℕ) : ∃ C : ℕ, ∀ {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}
    (d : LocalMatrixAlgebraData L l c a β B δ w t), ∃ π : ℤ → transform_compatible n ℚ_[l], ∑ k ∈ Icc (-2) 2, π k = 1 ∧ ∀ k, SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (l ^ (C * β)) (π k) ∧ ∀ y,
      π k *ᵥ y ∈ wt L d.x k ∧ (d.e *ᵥ y = y → d.e *ᵥ π k *ᵥ y = π k *ᵥ y) ∧ ∀ i, y ∈ wt L d.h i → π k *ᵥ y ∈ wt L d.h i := by
  obtain ⟨C, parabolic_conjugation_integrality⟩ := parabolic_conjugation_integrality c
  refine ⟨C, fun {n L l _ a β B δ w t} d => ?_⟩
  have z := d.ty.1.conjugate_matrix_action_bound.2.1
  choose π p1 p2 projection_eq_of_bracket_eq_zero using fun k => parabolic_conjugation_integrality _ L _ _ _ d.ok.1 d.x (integral_matrix_realization_mono_2 z (by have := d.ok.1.1; omega)) (d.norm_sq_mul_pow_le_sum_of_squares.1 _ (by simp)) {k}
  refine ⟨π, exists_approx_of_decomposition_invariant z fun i m y q => ?_, fun k => ⟨pow_mul' (l : ℝ) C β ▸ p2 k, fun y => ⟨integral_realization_induction z (π k *ᵥ · ∈ _)
    (by simp) (fun x y p q => mulVec_add (π k) x y ▸ add_mem p q) (fun j _ y q => ?_) y, fun m => by
      rw [mulVec_mulVec, (Algebra.commute_of_mem_adjoin_singleton_of_commute (p1 k) (commute_ad d)).eq, ← mulVec_mulVec, m],
    fun i => mul_vec_mem_weight (Algebra.commute_of_mem_adjoin_singleton_of_commute (p1 k) (sub_eq_zero.1 (by
      rw [← ad_mul_vec_eq_commutator, mem_weight_space_iff_ad_mul_vec_eq_smul.1 d.ty.1.conjugate_matrix_action_bound.2.2.1, Int.cast_zero, zero_smul, ad_zero_2]))).eq.symm⟩⟩⟩
  · rw [sum_mulVec, sum_eq_single i (fun k _ o => (projection_eq_of_bracket_eq_zero k i y q).2 o.symm) fun o => (o (mem_Icc.2 (by simpa using m))).elim,
      (projection_eq_of_bracket_eq_zero i i y q).1 rfl, one_mulVec]
  · by_cases o : j = k
    · rwa [(projection_eq_of_bracket_eq_zero k j y q).1 o, ← o]
    · rw [(projection_eq_of_bracket_eq_zero k j y q).2 o]; exact zero_mem _
theorem exists_uniform_conjugation_bound (quadratic_form_le_of_weight_bound : polynomial_methods_intermediate_field_condition) (c : ℕ) : ∃ C : ℕ, ∀ {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {β : ℕ}, AffineRelationSystem L (exists_homogeneous_polynomial_over_algebra l) c (l ^ β) →
    (∀ y g, ∀ k ∈ G L ℚ_[l], determinant_product_equations L y g → determinant_product_equations L (k⁻¹.1 *ᵥ y) (k⁻¹ * g * k)) ∧
    ∀ y g (j : ℕ), determinant_product_equations L y g → Ari_100 (exists_homogeneous_polynomial_over_algebra l) (l ^ (C * β + j))⁻¹ y → g ∈ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) (l ^ j)⁻¹ := by
  obtain ⟨C, quadratic_form_le_of_weight_bound⟩ := quadratic_form_le_of_weight_bound c
  refine ⟨C, fun {n L l _ β} o => ⟨fun y g k m e => (quadratic_form_le_of_weight_bound _ L _ _ _ o).2.1 y g k⁻¹ e (mem_weight_space_iff.1 (inv_mem m)).1, fun y g j e p => ?_⟩⟩
  have k : ∀ y g, determinant_product_equations L y g → Ari_100 (exists_homogeneous_polynomial_over_algebra l) (l ^ (C * β + j))⁻¹ y → determinant_product_equations L (-y) g⁻¹ ∧ SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (l ^ j)⁻¹ (g.1 - 1) ∧ SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 g.1 :=
    fun y g e p => by
      obtain ⟨g, e', a, b⟩ := (quadratic_form_le_of_weight_bound _ L _ _ _ o).2.2 y e.1
      obtain rfl := exp_ad_and_neg_eq e e'
      have := b _ (by positivity) ((inv_le_one_of_one_le₀ (derivation_finset_prod _)).trans (derivation_finset_prod β)) p
      rw [pow_add, mul_inv, ← pow_mul', mul_inv_cancel_left₀ (one_pos.trans_le (derivation_finset_prod _)).ne'] at this
      exact ⟨a, this, by simpa using (separating_level_coordinates_mono_1 this (inv_le_one_of_one_le₀ (derivation_finset_prod j))).add separating_identity⟩
  exact (mem_congruence_subgroup_iff_1 (by positivity)).2 ⟨exp_mem_growth_group e, ⟨(k y g e p).2.2, (k _ _ (k y g e p).1 (arithmetic_family_neg_3 p)).2.2⟩, (k y g e p).2.1⟩

end finite_scale_index.finitary_prime_condition.PrimeMatrixOrbits
