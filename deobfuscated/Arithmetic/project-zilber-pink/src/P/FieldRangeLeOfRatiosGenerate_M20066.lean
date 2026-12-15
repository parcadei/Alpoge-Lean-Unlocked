import P.NormKroneckerEqMul_M76228
import P.DerivationFinsetProd_M31363
import P.DifferentialHeightData_M94773
import P.DistLeOfRareResidueError_M33054
import P.ExistsExponentialSummability_M08397

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.MatrixEntryBound
open finite_scale_index finite_scale_index.IsHypersurfacePresentation finite_scale_index.L Matrix Finset
open Complex (I ofReal)
variable {n a X k k' : ℕ}

theorem refinement_add (j k x : ℕ) : exists_ring_maps_with_nilpotent_images (j + k) x = exists_ring_maps_with_nilpotent_images j (exists_ring_maps_with_nilpotent_images k x) := by
  induction j with
  | zero => rw [zero_add]; rfl
  | succ j ih => rw [Nat.succ_add, exists_ring_maps_with_nilpotent_images, ih, exists_ring_maps_with_nilpotent_images]
theorem valuation_refinement_mono_1 (k : ℕ) {a b : ℕ} (l : a ≤ b) : exists_ring_maps_with_nilpotent_images k a ≤ exists_ring_maps_with_nilpotent_images k b := k.rec l fun _ => Nat.pow_le_pow_right two_pos
theorem term_le_fibre_bound (k x : ℕ) : x ≤ exists_ring_maps_with_nilpotent_images k x := k.rec le_rfl fun _ h => h.trans Nat.lt_two_pow_self.le
theorem eip_100 (b : ContainsSpecialLinear_1 X) : X ^ 8 ≤ 2 ^ X := by
  have h := @Nat.lt_two_pow_self (X / 16)
  refine (Nat.pow_le_pow_left (show X ≤ 2 ^ (X / 16) * 2 ^ (X / 16) from ?_) 8).trans ?_
  · generalize 2 ^ (X / 16) = y at h
    unfold ContainsSpecialLinear_1 at b
    exact le_trans (by omega : X ≤ 16 * y) (Nat.mul_le_mul_right _ (by omega))
  · rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by omega)
theorem exists_integral_regular_representation (b : ContainsSpecialLinear_1 X) (h : k ≤ k') : X ^ k ≤ X ^ k' := Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) b) h
theorem ana_101 (b : ContainsSpecialLinear_1 X) (h : k ≤ 9 * X ^ 2) : (X : ℝ) ^ k ≤ exists_ring_maps_with_nilpotent_images 2 X := by
  have : X * k ≤ 2 ^ X := le_trans (le_trans (Nat.mul_le_mul_left X (h.trans (Nat.mul_le_mul_right _ (le_trans (by decide) b))))
    ((show _ = X ^ 4 by ring).trans_le (exists_integral_regular_representation b (by decide)))) (eip_100 b)
  exact_mod_cast ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le k).trans_eq (pow_mul ..).symm).trans (Nat.pow_le_pow_right two_pos this)
theorem refinement_bound_le (h : k ≤ 7 * X) : exists_ring_maps_with_nilpotent_images k X ≤ ack 6 X := by
  have t : ∀ k, exists_ring_maps_with_nilpotent_images k X ≤ ack 4 (X + k) := fun k => by
    induction k with
    | zero => exact (lt_ack_right 4 X).le
    | succ k ih =>
      rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, exists_ring_maps_with_nilpotent_images, pow_add]
      have h1 : 2 ^ exists_ring_maps_with_nilpotent_images k X ≤ 2 ^ ack (3 + 1) (X + k) := Nat.pow_le_pow_right two_pos ih
      have h2 := Nat.two_pow_pos (ack (3 + 1) (X + k))
      generalize 2 ^ ack (3 + 1) (X + k) = y at h1 h2 ⊢
      omega
  refine (t k).trans ((ack_mono_right 4 (show _ ≤ ack 3 X from ?_)).trans (ack_ack_lt_ack_max_add_two 4 3 X).le)
  have := @Nat.lt_two_pow_self X
  rw [ack_three, pow_add]
  omega

theorem exi_111 {ι α : Type} [Fintype ι] [Preorder α] (μ : ι → α) {x : ι → ℝ} {C K : ℝ} (k : 1 ≤ K) (c : 0 ≤ C)
    (h : ∀ i M, C ≤ M → (∀ j, μ j < μ i → x j ≤ M) → x i ≤ K * M) (i : ι) : x i ≤ K ^ Fintype.card ι * C := by
  classical
  have : ∀ r i, (univ.filter fun j => μ j < μ i).card < r → x i ≤ K ^ r * C := fun r => by
    induction r with
    | zero => intro i l; omega
    | succ r ih =>
      intro i l
      rw [pow_succ', mul_assoc]
      refine h i _ (le_mul_of_one_le_left c (one_le_pow₀ k)) fun j e =>
        ih j (lt_of_lt_of_le (card_lt_card ((ssubset_iff_of_subset fun p m => ?_).2 ⟨j, by simpa using e, by simp⟩)) (Nat.le_of_lt_succ l))
      simp only [mem_filter, mem_univ, true_and] at m ⊢
      exact m.trans e
  exact this _ i (card_lt_card (filter_ssubset.2 ⟨i, mem_univ _, lt_irrefl _⟩))
theorem cont_diff_at_smul_fderiv_apply {b x : complex_coordinate_condition n ℝ} {S M : ℝ} (h : ∀ j, |b j| ≤ S) (h' : ∀ j, b j ≠ 0 → |x j| ≤ M) (m : 0 ≤ M) : |∑ j, b j * x j| ≤ n * (S * M) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (S * M) fun j _ => ?_).trans_eq (by simp))
  have s := (abs_nonneg _).trans (h j)
  by_cases e : b j = 0
  · rw [e, zero_mul, abs_zero]; positivity
  · rw [abs_mul]; exact mul_le_mul (h j) (h' j e) (abs_nonneg _) s

def has_normalized_inverse_data (X k : ℕ) (M : transform_compatible n ℝ) : Prop := ∀ i j, |M i j| ≤ (X : ℝ) ^ k
def coordinate_scale_bound (X k : ℕ) (v : complex_coordinate_condition n ℝ) : Prop := ∀ i, |v i| ≤ (X : ℝ) ^ k
section
variable {M M' Q : transform_compatible n ℝ} {v v' : complex_coordinate_condition n ℝ}
theorem exists_rescaled_parameter_bounds (b : ContainsSpecialLinear_1 X) : (2 : ℝ) ≤ X := by exact_mod_cast le_trans (by decide) b
theorem thi_100 (b : ContainsSpecialLinear_1 X) (h : k ≤ k') : (X : ℝ) ^ k ≤ X ^ k' := by exact_mod_cast exists_integral_regular_representation b h
theorem dot_singleton_coordinate (l : n ≤ X) (h : coordinate_scale_bound X k v) (h' : coordinate_scale_bound X k' v') : |v ⬝ᵥ v'| ≤ (X : ℝ) ^ (k + k' + 1) :=
  (cont_diff_at_smul_fderiv_apply h (fun j _ => h' j) (by positivity)).trans (by rw [pow_succ', pow_add]; gcongr)
theorem abs_add_abs_le_pow_succ (b : ContainsSpecialLinear_1 X) {x y : ℝ} (h : |x| ≤ (X : ℝ) ^ k) (h' : |y| ≤ (X : ℝ) ^ k) : |x| + |y| ≤ (X : ℝ) ^ (k + 1) := by
  have := mul_le_mul_of_nonneg_left (exists_rescaled_parameter_bounds b) (show 0 ≤ (X : ℝ) ^ k by positivity)
  rw [pow_succ]; linarith
theorem has_normalized_inverse_data.mul (l : n ≤ X) (h : has_normalized_inverse_data X k M) (h' : has_normalized_inverse_data X k' M') : has_normalized_inverse_data X (k + k' + 1) (M * M') := fun i j => dot_singleton_coordinate l (h i) fun r => h' r j
theorem has_normalized_inverse_data.aeval_preserves_congruence (l : n ≤ X) (h : has_normalized_inverse_data X k M) (h' : coordinate_scale_bound X k' v) : coordinate_scale_bound X (k + k' + 1) (M *ᵥ v) := fun i => dot_singleton_coordinate l (h i) h'
theorem has_normalized_inverse_data.trdeg_of_independent_coordinate_polynomials (h : has_normalized_inverse_data X k M) : has_normalized_inverse_data X k Mᵀ := fun i j => h j i
theorem has_normalized_inverse_data.add (b : ContainsSpecialLinear_1 X) (h : has_normalized_inverse_data X k M) (h' : has_normalized_inverse_data X k M') : has_normalized_inverse_data X (k + 1) (M + M') := fun i j => (abs_add_le _ _).trans (abs_add_abs_le_pow_succ b (h i j) (h' i j))
theorem has_normalized_inverse_data.up {Y : ℕ} (h : has_normalized_inverse_data X k M) (l : (X : ℝ) ^ k ≤ Y) : has_normalized_inverse_data Y 1 M := fun i j => (h i j).trans (l.trans_eq (pow_one _).symm)
theorem bilinear_map_mem_of_compatible (h : ‖v‖ ≤ X) : coordinate_scale_bound X 1 v := fun i => (norm_le_pi_norm v i).trans (h.trans_eq (pow_one _).symm)
theorem has_normalized_inverse_data.exi_104 {P : transform_compatible n ℤ} (b : ContainsSpecialLinear_1 X) (l : n ≤ X) (d : P.det ≠ 0) (h : has_normalized_inverse_data X k (SiegelGeometry.real_matrix_of_int P)) : has_normalized_inverse_data X (n + k * n) (SiegelGeometry.real_matrix_of_int P)⁻¹ := fun i j => by
  have d1 : 1 ≤ |(SiegelGeometry.real_matrix_of_int P).det| := by
    rw [show (SiegelGeometry.real_matrix_of_int P).det = P.det from ((Int.castRingHom ℝ).map_det P).symm]
    exact_mod_cast Int.one_le_abs d
  have := det_le (A := (SiegelGeometry.real_matrix_of_int P).updateRow j (Pi.single i 1)) (abv := AbsoluteValue.abs) (x := (X : ℝ) ^ k) fun r s => by
    have := thi_100 b k.zero_le
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [by simpa using this, by simp, h r s]
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, abs_mul, Ring.inverse_eq_inv', abs_inv, adjugate_apply, pow_add, pow_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ d1)).trans (this.trans ?_)
  rw [Fintype.card_fin, nsmul_eq_mul]
  gcongr
  exact_mod_cast (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left l n)
theorem exists_uniform_bound_of_small_sq_integral (h : Q.PosSemidef) (u v : complex_coordinate_condition n ℝ) : (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ (u ⬝ᵥ Q *ᵥ u) * (v ⬝ᵥ Q *ᵥ v) := by
  have s : v ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Q *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Qᵀ = Q from h.1, dotProduct_comm]
  have := discrim_le_zero (a := u ⬝ᵥ Q *ᵥ u) (b := 2 * (u ⬝ᵥ Q *ᵥ v)) (c := v ⬝ᵥ Q *ᵥ v) fun t =>
    (h.dotProduct_mulVec_nonneg (t • u + v)).trans_eq (by
      simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, s, smul_eq_mul]
      ring)
  rw [discrim] at this
  linarith
theorem exists_trace_normalized_projection_data (h : Q.PosSemidef) {i j} {C : ℝ} (p : Q i i ≤ C) (q : Q j j ≤ C) : |Q i j| ≤ C := by
  have := exists_uniform_bound_of_small_sq_integral h (Pi.single i 1) (Pi.single j 1)
  have c := h.diag_nonneg (i := j)
  simp only [mulVec_single_one, single_dotProduct, one_mul, col_apply] at this
  exact abs_le_of_sq_le_sq' (this.trans ((mul_le_mul p q c (c.trans q)).trans_eq (sq C).symm)) (c.trans q) |> abs_le.2
theorem bilinear_vanishes_on_spans (h : Q.PosSemidef) (e : Q * M = 1) (i) : v i ^ 2 ≤ M i i * (v ⬝ᵥ Q *ᵥ v) := by
  have := exists_uniform_bound_of_small_sq_integral h v (M *ᵥ Pi.single i 1)
  rw [mulVec_mulVec, e, one_mulVec] at this
  simpa only [dotProduct_single, mul_one, mulVec_single_one, col_apply, mul_comm] using this

variable (l : Fin n → Fin a → ℤ)
def AbelianUniformizationData_1 (M : transform_compatible n ℝ) : Prop := ∀ r j, ¬ l j < l r → M r j = 0
def coefficient_bound_of_algebraic_independence (m : Fin a) : transform_compatible n ℝ := diagonal fun i => l i m
variable {l}
theorem AbelianUniformizationData_1.add (h : AbelianUniformizationData_1 l M) (h' : AbelianUniformizationData_1 l M') : AbelianUniformizationData_1 l (M + M') := fun r j e => by rw [Matrix.add_apply, h r j e, h' r j e, add_zero]
theorem AbelianUniformizationData_1.fg_adjoin_and_is_transcendence_basis (h : AbelianUniformizationData_1 l M) (h' : AbelianUniformizationData_1 l M') : AbelianUniformizationData_1 l (M - M') := fun r j e => by rw [Matrix.sub_apply, h r j e, h' r j e, sub_zero]
theorem AbelianUniformizationData_1.mul (h : AbelianUniformizationData_1 l M) (h' : AbelianUniformizationData_1 l M') : AbelianUniformizationData_1 l (M * M') := fun r j e => mul_apply.trans <| sum_eq_zero fun s _ => by
  by_cases c : l s < l r
  · rw [h' s j fun c' => e (c'.trans c), mul_zero]
  · rw [h r s c, zero_mul]
theorem AbelianUniformizationData_1.thi_100 (h : AbelianUniformizationData_1 l M) (h' : AbelianUniformizationData_1 l M') (m m') : AbelianUniformizationData_1 l ((coefficient_bound_of_algebraic_independence l m + M) * (coefficient_bound_of_algebraic_independence l m' + M') - diagonal fun i => (l i m : ℝ) * l i m') := by
  rw [show _ - _ = coefficient_bound_of_algebraic_independence l m * M' + M * coefficient_bound_of_algebraic_independence l m' + M * M' by rw [← diagonal_mul_diagonal, coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence]; noncomm_ring]
  exact AbelianUniformizationData_1.add (fun r j e => by simp [coefficient_bound_of_algebraic_independence, h r j e, h' r j e]) (h.mul h')
theorem AbelianUniformizationData_1.trdeg_of_independent_coordinate_polynomials (h : AbelianUniformizationData_1 l M) : M.trace = 0 := sum_eq_zero fun i _ => h i i (lt_irrefl _)
theorem one_le_log_norm_discr_sum {x : ℝ} {z : ℤ} (h : z ≠ 0) : |x| ≤ |z * x| := by
  rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs h)
theorem local_bound_matrix_image (b : ContainsSpecialLinear_1 X) (x : n ≤ X) (T : Fin a → Prop) (h : ∀ m, T m → ∃ B, AbelianUniformizationData_1 l B ∧ has_normalized_inverse_data X 1 B ∧ (coefficient_bound_of_algebraic_independence l m + B) *ᵥ v = 0)
    (h0 : ∀ i, (∀ m, T m → l i m = 0) → |v i| ≤ (X : ℝ) ^ k) : coordinate_scale_bound X (2 * n + k) v := fun i => by
  have shifted_commutator_sandwich_eq_zero : 1 ≤ (X : ℝ) ^ 2 := (pow_zero _).symm.trans_le (thi_100 b (by decide))
  refine (exi_111 l (x := fun i => |v i|) shifted_commutator_sandwich_eq_zero (C := (X : ℝ) ^ k) (by positivity) (fun i M c ih => ?_) i).trans_eq (by rw [Fintype.card_fin]; ring)
  have m0 : 0 ≤ M := le_trans (by positivity) c
  by_cases e : ∀ m, T m → l i m = 0
  · exact ((h0 i e).trans c).trans (le_mul_of_one_le_left m0 shifted_commutator_sandwich_eq_zero)
  push Not at e
  obtain ⟨m, t, e⟩ := e
  obtain ⟨B, s, d, z⟩ := h m t
  have := congrFun z i
  rw [add_mulVec, Pi.add_apply, coefficient_bound_of_algebraic_independence, mulVec_diagonal, Pi.zero_apply, add_eq_zero_iff_eq_neg] at this
  refine (one_le_log_norm_discr_sum e).trans ?_
  rw [this, abs_neg]
  refine (cont_diff_at_smul_fderiv_apply (d i) (fun j u => ih j (not_not.1 fun w => u (s i j w))) m0).trans ?_
  rw [sq, pow_one, mul_assoc]; gcongr
theorem exists_common_exceptional_integer (b : ContainsSpecialLinear_1 X) (x : n ≤ X) {χ : complex_coordinate_condition n ℝ} (c0 : ∀ i, 0 < χ i) (ana_103 : ∀ i j, l i ≤ l j → χ j ≤ χ i)
    (h : ∀ m, ∃ B, AbelianUniformizationData_1 l B ∧ has_normalized_inverse_data X 1 B ∧ (coefficient_bound_of_algebraic_independence l m + B)ᵀ * Q = Q * (coefficient_bound_of_algebraic_independence l m + B))
    (h0 : ∀ i j, l i = l j → |Q i j| ≤ X * χ i) (i j) : |Q i j| ≤ (X : ℝ) ^ (3 * (n * n) + 1) * χ i := by
  have shifted_commutator_sandwich_eq_zero : 1 ≤ (X : ℝ) ^ 3 := (pow_zero _).symm.trans_le (thi_100 b (by decide))
  refine (div_le_iff₀ (c0 i)).1 ((exi_111 (fun p : Fin n × Fin n => -(l p.1 + l p.2)) (x := fun p => |Q p.1 p.2| / χ p.1) shifted_commutator_sandwich_eq_zero (C := X)
    (by positivity) (fun ⟨i, j⟩ M c ih => (div_le_iff₀ (c0 i)).2 ?_) (i, j)).trans_eq (by simp [pow_succ, pow_mul]))
  have m0 : 0 ≤ M * χ i := mul_nonneg (le_trans (by positivity) c) (c0 i).le
  rw [mul_assoc]
  by_cases e : l i = l j
  · exact ((h0 i j e).trans (mul_le_mul_of_nonneg_right c (c0 i).le)).trans (le_mul_of_one_le_left m0 shifted_commutator_sandwich_eq_zero)
  obtain ⟨m, e⟩ := Function.ne_iff.1 e
  obtain ⟨B, s, d, z⟩ := h m
  have := congrFun (congrFun z i) j
  rw [transpose_add, add_mul, mul_add, Matrix.add_apply, Matrix.add_apply, coefficient_bound_of_algebraic_independence, diagonal_transpose, diagonal_mul, mul_diagonal] at this
  have u1 := cont_diff_at_smul_fderiv_apply (x := fun r => Q r j) (d · i) (fun r u => have w := not_not.1 fun w => u (s r i w)
    ((div_le_iff₀ (c0 r)).1 (ih (r, j) (neg_lt_neg (add_lt_add_left w _)))).trans
      (mul_le_mul_of_nonneg_left (ana_103 _ _ w.le) (le_trans (by positivity) c))) m0
  have mem_subfield_of_algebraic_sequence := cont_diff_at_smul_fderiv_apply (x := fun r => Q i r) (d · j) (fun r u =>
    (div_le_iff₀ (c0 i)).1 (ih (i, r) (neg_lt_neg (add_lt_add_right (not_not.1 fun w => u (s r j w)) _)))) m0
  refine (one_le_log_norm_discr_sum (sub_ne_zero.2 e)).trans ?_
  rw [show ((l i m - l j m : ℤ) : ℝ) * Q i j = ∑ r, B r j * Q i r - ∑ r, B r i * Q r j by
    simp only [mul_apply, transpose_apply, mul_comm (Q i _)] at this; push_cast; linarith]
  refine (abs_sub _ _).trans ((add_le_add mem_subfield_of_algebraic_sequence u1).trans ?_)
  rw [← two_mul, pow_one, pow_three, mul_assoc, mul_assoc]
  gcongr
  exact exists_rescaled_parameter_bounds b
end

variable {D : IsHypersurfacePresentation} {x y w w' : complex_coordinate_condition D.n ℝ}
theorem local_parameter {z : ℤ} (h : |z| ≤ X) : |(z : ℝ)| ≤ (X : ℝ) ^ 1 := by rw [pow_one]; exact_mod_cast h
theorem projective_field_condition_mono {Y : ℕ} (s : projective_point_field_condition D.L X) (u : X ≤ Y) : projective_point_field_condition D.L Y := ⟨s.1.trans u, fun i j k => (s.2 i j k).trans (Nat.cast_le.2 u)⟩
theorem reduction_of_canonical_height_hypotheses (s : projective_point_field_condition D.L X) (h : coordinate_scale_bound X k w) : has_normalized_inverse_data X (k + 1 + 1) (ad D.L ℝ w) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact dot_singleton_coordinate s.1 h (v' := fun r => D.L.c r i j) fun r => local_parameter (s.2 r i j)
theorem normalized_inverse_of_filtration (s : projective_point_field_condition D.L X) : has_normalized_inverse_data X 4 (scaled_mul_mem_filtration D.L ℝ) := fun i j => by
  have c : ∀ i, has_normalized_inverse_data X 1 (SiegelGeometry.real_matrix_of_int (D.L.c i)) := fun i j r => local_parameter (s.2 i j r)
  simpa [scaled_mul_mem_filtration, trace, SiegelGeometry.real_matrix_of_int, dotProduct, mul_apply] using
    dot_singleton_coordinate s.1 (k' := 0) (v' := 1) (fun r => (c i).mul s.1 (c j) r r) fun r => by simp

variable (X) (N h : Fin a → complex_coordinate_condition D.n ℝ) (p p' : transform_compatible D.n ℝ) (l : Fin D.n → Fin a → ℤ) (ℓ : Fin a → ℝ)
def U (r : Fin a → ℝ) : complex_coordinate_condition D.n ℝ := ∑ j, r j • N j
def coordinate_comparison (r : Fin a → ℝ) (x y : complex_coordinate_condition D.n ℝ) : Prop := D.PeriodUniformization (I • block_mem_lie_algebra_iff (U N r)) x y
def exi_103 (k j : Fin a) : ℝ := if j ≤ k then 1 else 0
abbrev DifferentialHeightData (h : complex_coordinate_condition D.n ℝ) (c : ℤ) (w : complex_coordinate_condition D.n ℝ) : Prop := ad D.L ℝ h *ᵥ w = (c : ℝ) • w
def q (y : complex_coordinate_condition D.n ℝ) : transform_compatible D.n ℝ := pᵀ * D.exists_exponential_summability y * p
def exists_bounded_projective_scaling (w : complex_coordinate_condition D.n ℝ) : transform_compatible D.n ℝ := p' * ad D.L ℝ w * p
def admissible_polynomial_family_estimate : transform_compatible D.n ℝ := NormedSpace.exp (ad D.L ℝ (∑ m, ℓ m • h m))
def E (i : Fin D.n) : ℝ := Real.exp (∑ m, ℓ m * l i m)
def bounded_lattice_pairs_of_mem (y : complex_coordinate_condition D.n ℝ) : Prop := ∀ i, q p y i i ≤ X * E l ℓ i ^ 2
structure AnalyticParametrization : Prop where
  b : ContainsSpecialLinear_1 X
  sl : projective_point_field_condition D.L X
  e : p * p' = 1
  max_le_norm_shift_add : ∀ m i, DifferentialHeightData (h m) (l i m) (pᵀ i)
  dom : ∀ i k j, 0 < l i k → 0 ≤ l i j
  two : ∀ k, ∀ j ≤ k, DifferentialHeightData (h k) 2 (N j)
  sz : has_normalized_inverse_data X 1 p ∧ has_normalized_inverse_data X 1 p' ∧ has_normalized_inverse_data X 1 (scaled_mul_mem_filtration D.L ℝ)⁻¹ ∧ ∀ k, ‖h k‖ ≤ X
  fl : ∀ x ∈ D.X, ∀ r, (0 ≤ r → ∃ y, coordinate_comparison N r x y) ∧ ∀ y, coordinate_comparison N r x y → ∀ r' y', coordinate_comparison N r' y y' ↔ coordinate_comparison N (r' + r) x y'
  translated_coordinate_estimate : ∀ Y, X ≤ Y → ∀ k, ∀ x ∈ D.X, has_normalized_inverse_data Y 5 (D.exists_exponential_summability x) → ∀ t, 0 ≤ t → ∀ y, coordinate_comparison N (t • exi_103 k) x y → ∀ i, q p y i i * (1 + t) ^ l i k ≤ exists_ring_maps_with_nilpotent_images 6 Y
  hg : ∀ k, ∀ x ∈ D.X, ∃ w₁ w₂, DifferentialHeightData (h k) 1 w₁ ∧ DifferentialHeightData (h k) 2 w₂ ∧ ∀ u y, DifferentialHeightData (h k) 2 u → D.PeriodUniformization (I • block_mem_lie_algebra_iff u) x y → subset_polynomial D.L y (h k + w₁ + w₂)
def PositiveTraceInvolution (k : ℕ) (y : complex_coordinate_condition D.n ℝ) : Prop := y ∈ D.X ∧ (∃ ℓ ≤ 0, (∀ m : Fin a, m < k → ℓ m = 0) ∧ bounded_lattice_pairs_of_mem X p l ℓ y) ∧
  ∀ m : Fin a, k ≤ m → ∃ w, AbelianUniformizationData_1 l (exists_bounded_projective_scaling p p' w) ∧ has_normalized_inverse_data X 1 (exists_bounded_projective_scaling p p' w) ∧ ∀ r : Fin a → ℝ, (∀ j : Fin a, k ≤ j → r j = 0) →
    ∀ y', coordinate_comparison N r y y' → subset_polynomial D.L y' (h m + w)
variable {N X h p p' l ℓ}
theorem isolate_weight_component (b : Fin a → ℤ) (e : ∀ m, ℓ m ≠ 0 → DifferentialHeightData (h m) (b m) w) : admissible_polynomial_family_estimate h ℓ *ᵥ w = Real.exp (∑ m, ℓ m * b m) • w :=
  (finite_scale_index.N.ContinuousMatrix.exp_ad_mul_vec.1 _ _).1 _ _ (by
    rw [ad_sum_1, sum_mulVec, sum_smul]
    refine sum_congr rfl fun m _ => ?_
    by_cases c : ℓ m = 0
    · simp [c, ad_zero_2]
    · rw [ad_smul_of_comm_ring, smul_mulVec, e m c, smul_smul])
theorem coordinate_lift_mul_vec (c : complex_coordinate_condition D.n ℝ) : c ⬝ᵥ q p y *ᵥ c = (p *ᵥ c) ⬝ᵥ D.exists_exponential_summability y *ᵥ p *ᵥ c := by
  rw [q, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem extended_imaginary_part_bound (hy : y ∈ D.X) : (q p y).PosSemidef := (mem_homogeneous_system_1 hy).2.posSemidef.conjTranspose_mul_mul_same p
theorem quadratic_form_eq_neg_trace (w : complex_coordinate_condition D.n ℝ) : w ⬝ᵥ D.exists_exponential_summability y *ᵥ w = -(ad D.L ℝ w * ad D.L ℝ (affine_map_intertwines D.L y *ᵥ w)).trace := by
  rw [← dot_killing_mul_vec_eq_trace_2, mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec]; rfl
theorem common_quadratic_bound (t : ℝ) (r : Fin a → ℝ) : U N (t • r) = t • U N r := by simp only [U, smul_sum, smul_assoc, Pi.smul_apply]
theorem paired_compatibility_data : D.e2 (I • block_mem_lie_algebra_iff (U N 0)) = 1 := by
  rw [show I • block_mem_lie_algebra_iff (U N 0) = 0 from funext fun i => by simp [U, block_mem_lie_algebra_iff]]; simp [e2, ad_zero_2]
theorem adjoint_relation_of_comparison (hx : x ∈ D.X) : coordinate_comparison N 0 x x := ⟨hx, by simp [paired_compatibility_data]⟩
namespace AnalyticParametrization
variable (s : AnalyticParametrization X N h p p' l)
include s
theorem up {Y : ℕ} (u : X ≤ Y) : AnalyticParametrization Y N h p p' l :=
  have c : (X : ℝ) ≤ Y := Nat.cast_le.2 u
  have d := (pow_one _).trans_le c
  { s with
    b := le_trans s.b u, sl := projective_field_condition_mono s.sl u
    sz := ⟨s.sz.1.up d, s.sz.2.1.up d, s.sz.2.2.1.up d, fun k => (s.sz.2.2.2 k).trans c⟩, translated_coordinate_estimate := fun Z z => s.translated_coordinate_estimate Z (u.trans z) }
theorem e' : p' * p = 1 := mul_eq_one_comm.1 s.e
theorem exists_unique_adic_variable_lift : p'ᵀ * pᵀ = 1 := by rw [← transpose_mul, s.e, transpose_one]
theorem valuation_matrix_aeval : exists_bounded_projective_scaling p p' w * exists_bounded_projective_scaling p p' w' = p' * (ad D.L ℝ w * ad D.L ℝ w') * p := by
  simp only [exists_bounded_projective_scaling, Matrix.mul_assoc]; rw [← Matrix.mul_assoc p, s.e, Matrix.one_mul]
theorem trace_projective_scaling_mul : (ad D.L ℝ w * ad D.L ℝ w').trace = (exists_bounded_projective_scaling p p' w * exists_bounded_projective_scaling p p' w').trace := by
  rw [s.valuation_matrix_aeval, trace_mul_cycle p', s.e, Matrix.one_mul]
theorem measure_estimate_of_continuous_graph : exists_bounded_projective_scaling p p' w *ᵥ p' *ᵥ w' = p' *ᵥ ad D.L ℝ w *ᵥ w' := by
  simp only [exists_bounded_projective_scaling, mulVec_mulVec, Matrix.mul_assoc, s.e, Matrix.mul_one]
theorem padic_series_coeff (m) : exists_bounded_projective_scaling p p' (h m + w) = coefficient_bound_of_algebraic_independence l m + exists_bounded_projective_scaling p p' w := by
  have : ad D.L ℝ (h m) * p = p * coefficient_bound_of_algebraic_independence l m := Matrix.ext fun r i => (congrFun (s.max_le_norm_shift_add m i) r).trans (by simp [coefficient_bound_of_algebraic_independence, mul_comm])
  rw [exists_bounded_projective_scaling, ad_add_3, mul_add, add_mul, Matrix.mul_assoc, this, ← Matrix.mul_assoc, s.e', Matrix.one_mul]; rfl
theorem exists_polynomial_circuit_coefficients (m) : exists_bounded_projective_scaling p p' (h m) = coefficient_bound_of_algebraic_independence l m := by simpa [exists_bounded_projective_scaling, ad_zero_2] using s.padic_series_coeff (w := 0) m
theorem wt {m i} {c : ℤ} (e : DifferentialHeightData (h m) c w) (u : (p' *ᵥ w) i ≠ 0) : l i m = c := by
  have := congrFun (s.measure_estimate_of_continuous_graph (w := h m) (w' := w)) i
  rw [s.exists_polynomial_circuit_coefficients, coefficient_bound_of_algebraic_independence, mulVec_diagonal, e, mulVec_smul] at this
  exact_mod_cast mul_right_cancel₀ u this
theorem exists_injective_matrix_extension {m} {c : ℤ} (e : DifferentialHeightData (h m) c w) (c0 : 0 < c) : AbelianUniformizationData_1 l (exists_bounded_projective_scaling p p' w) := fun r j u => by
  have : w = ∑ i, (p' *ᵥ w) i • pᵀ i := by
    rw [← vecMul_eq_sum, vecMul_transpose, mulVec_mulVec, s.e, one_mulVec]
  rw [exists_bounded_projective_scaling, this, ad_sum_1, mul_sum, sum_mul, Matrix.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [ad_smul_of_comm_ring, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun v => not_not.1 fun v' => u ?_)
  have z : ∀ m, l r m = l i m + l j m := fun m =>
    s.wt (w := ad D.L ℝ (pᵀ i) *ᵥ pᵀ j) ((adjoint_bracket_weight_add (s.max_le_norm_shift_add m i) (s.max_le_norm_shift_add m j)).trans (by rw [Int.cast_add])) v'
  have o := c0.trans_eq (s.wt e v).symm
  exact Pi.lt_def.2 ⟨fun m' => (le_add_of_nonneg_left (s.dom _ _ m' o)).trans_eq (z m').symm, m, (lt_add_of_pos_left _ o).trans_eq (z m).symm⟩
theorem sym (hy : y ∈ D.X) (e : subset_polynomial D.L y w) : (exists_bounded_projective_scaling p p' w)ᵀ * q p y = q p y * exists_bounded_projective_scaling p p' w := by
  have : (ad D.L ℝ w)ᵀ * D.exists_exponential_summability y = D.exists_exponential_summability y * ad D.L ℝ w := subset_polynomial.sym (mem_homogeneous_system_1 hy) e
  simp only [exists_bounded_projective_scaling, q, transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc p'ᵀ, s.exists_unique_adic_variable_lift, Matrix.one_mul, ← Matrix.mul_assoc p, s.e, Matrix.one_mul, ← Matrix.mul_assoc _ (D.exists_exponential_summability y), this, Matrix.mul_assoc]
theorem adjoint_commutator_estimate (hy : y ∈ D.X) {m m'} (e : subset_polynomial D.L y (h m + w)) (e' : subset_polynomial D.L y (h m' + w')) (u : AbelianUniformizationData_1 l (exists_bounded_projective_scaling p p' w)) (u' : AbelianUniformizationData_1 l (exists_bounded_projective_scaling p p' w')) :
    (coefficient_bound_of_algebraic_independence l m + exists_bounded_projective_scaling p p' w) *ᵥ p' *ᵥ (h m' + w') = 0 := by
  rw [← s.padic_series_coeff, s.measure_estimate_of_continuous_graph, show ad D.L ℝ _ *ᵥ _ = 0 from not_not.1 fun z => ((mem_homogeneous_system_1 hy).2.dotProduct_mulVec_pos z).ne' ?_, mulVec_zero]
  have v : AbelianUniformizationData_1 l (exists_bounded_projective_scaling p p' (ad D.L ℝ (h m + w) *ᵥ (h m' + w'))) := by
    rw [exists_bounded_projective_scaling, ad_mul_vec_eq_commutator, mul_sub, sub_mul, ← s.valuation_matrix_aeval, ← s.valuation_matrix_aeval, s.padic_series_coeff, s.padic_series_coeff]
    simpa [mul_comm] using (u.thi_100 u' m m').fg_adjoin_and_is_transcendence_basis (u'.thi_100 u m' m)
  refine (quadratic_form_eq_neg_trace (ad D.L ℝ _ *ᵥ _)).trans ?_
  rw [(parabolic_lie_automorphism_affine (mem_homogeneous_system_1 hy).1).exists_integral_commutator_expansion, e, e', ad_neg_2, neg_mulVec, mulVec_neg, neg_neg, s.trace_projective_scaling_mul, (v.mul v).trdeg_of_independent_coordinate_polynomials, neg_zero]
theorem normalized_inverse_of_scaling (u : coordinate_scale_bound X k w) : has_normalized_inverse_data X (k + 6) (exists_bounded_projective_scaling p p' w) := fun i j =>
  ((s.sz.2.1.mul s.sl.1 (reduction_of_canonical_height_hypotheses s.sl u)).mul s.sl.1 s.sz.1 i j).trans (thi_100 s.b (by omega))
theorem exists_ring_realization_of_stabilizer {m} (e : subset_polynomial D.L y (h m + w)) (u : AbelianUniformizationData_1 l (exists_bounded_projective_scaling p p' w)) : (h m + w) ⬝ᵥ D.exists_exponential_summability y *ᵥ (h m + w) ≤ (X : ℝ) ^ 15 := by
  have v : coordinate_scale_bound X 7 fun i => l i m := fun i => by simpa [s.exists_polynomial_circuit_coefficients, coefficient_bound_of_algebraic_independence] using s.normalized_inverse_of_scaling (bilinear_map_mem_of_compatible (s.sz.2.2.2 m)) i i
  rw [quadratic_form_eq_neg_trace, e, ad_neg_2, mul_neg, trace_neg, neg_neg, s.trace_projective_scaling_mul, s.padic_series_coeff, sub_eq_zero.1 ((trace_sub _ _).symm.trans (u.thi_100 u m m).trdeg_of_independent_coordinate_polynomials), trace_diagonal]
  exact (le_abs_self _).trans (dot_singleton_coordinate s.sl.1 v v)
theorem aeval_preserves_congruence (ℓ) (y : complex_coordinate_condition D.n ℝ) : q p y = diagonal (E l ℓ) * q p (admissible_polynomial_family_estimate h ℓ *ᵥ y) * diagonal (E l ℓ) := by
  have g : SurjectiveParabolicLieEndomorphism D.L (admissible_polynomial_family_estimate h ℓ) := map_exp_ad_eq_conj _
  have i : admissible_polynomial_family_estimate h ℓ * _ = 1 := exp_mul_exp_neg _
  have e : admissible_polynomial_family_estimate h ℓ * p = p * diagonal (E l ℓ) := Matrix.ext fun r i => (congrFun (isolate_weight_component (l i) fun m _ => s.max_le_norm_shift_add m i) r).trans (by simp [E, mul_comm])
  have m : D.exists_exponential_summability y = (admissible_polynomial_family_estimate h ℓ)ᵀ * D.exists_exponential_summability (admissible_polynomial_family_estimate h ℓ *ᵥ y) * admissible_polynomial_family_estimate h ℓ := by
    show -(_ * affine_map_intertwines D.L y) = _ * -(_ * affine_map_intertwines D.L _) * _
    rw [g.affine_map_intertwines i, mul_neg, neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, g.scaled_mul_mem_filtration i, Matrix.mul_assoc,
      mul_eq_one_comm.1 i, Matrix.mul_one]
  rw [q, m, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, e, transpose_mul, diagonal_transpose]
  simp only [q, Matrix.mul_assoc]
theorem diagonal_form_transform (ℓ) (y : complex_coordinate_condition D.n ℝ) (i) : q p y i i = q p (admissible_polynomial_family_estimate h ℓ *ᵥ y) i i * E l ℓ i ^ 2 := by
  rw [s.aeval_preserves_congruence ℓ y, mul_diagonal, diagonal_mul]; ring
theorem field_range_le_of_ratios_generate (hy : y ∈ D.X) (u : bounded_lattice_pairs_of_mem X p l ℓ y) : has_normalized_inverse_data X 5 (D.exists_exponential_summability (admissible_polynomial_family_estimate h ℓ *ᵥ y)) := by
  have v : ∀ i, q p (admissible_polynomial_family_estimate h ℓ *ᵥ y) i i ≤ X ^ 1 := fun i =>
    le_of_mul_le_mul_right (((s.diagonal_form_transform ℓ y i).symm.trans_le (u i)).trans_eq (by rw [pow_one])) (pow_pos (Real.exp_pos _) 2)
  have := (s.sz.2.1.trdeg_of_independent_coordinate_polynomials.mul s.sl.1 (fun i j => exists_trace_normalized_projection_data (extended_imaginary_part_bound (exp_ad_mem _ hy)) (v i) (v j))).mul s.sl.1 s.sz.2.1
  rwa [q, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s.exists_unique_adic_variable_lift, Matrix.one_mul, Matrix.mul_assoc, s.e, Matrix.mul_one] at this
theorem low (hy : y ∈ D.X) (u : bounded_lattice_pairs_of_mem X p l ℓ y) (c : complex_coordinate_condition D.n ℝ) (i) : E l ℓ i ^ 2 * c i ^ 2 ≤ (X : ℝ) ^ 13 * (c ⬝ᵥ q p y *ᵥ c) := by
  have z : admissible_polynomial_family_estimate h ℓ *ᵥ y ∈ D.X := exp_ad_mem _ hy
  have n := s.sl.1
  have κ := s.sz.2.2.1
  have B := s.sz.2.1.mul n (((κ.mul n (s.field_range_le_of_ratios_generate hy u)).mul n κ).mul n s.sz.2.1.trdeg_of_independent_coordinate_polynomials) i i
  have d : IsUnit (scaled_mul_mem_filtration D.L ℝ).det := (killing_det_ne_zero D.mem).isUnit
  have := bilinear_vanishes_on_spans (v := diagonal (E l ℓ) *ᵥ c) (extended_imaginary_part_bound (p := p) z) (M := p' * ((scaled_mul_mem_filtration D.L ℝ)⁻¹ * D.exists_exponential_summability (admissible_polynomial_family_estimate h ℓ *ᵥ y) * (scaled_mul_mem_filtration D.L ℝ)⁻¹ * p'ᵀ)) (by
    show _ * -(_ * affine_map_intertwines D.L _) * _ * (_ * (_ * -(_ * affine_map_intertwines D.L _) * _ * _)) = _
    simp only [mul_neg, neg_mul, neg_neg, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ d]
    rw [← Matrix.mul_assoc p, s.e, Matrix.one_mul, ← Matrix.mul_assoc (affine_map_intertwines _ _), intertwiner_mul_self (mem_homogeneous_system_1 z).1, Matrix.one_mul,
      mul_nonsing_inv_cancel_left _ _ d, mul_eq_one_comm.1 s.exists_unique_adic_variable_lift]) i
  rw [mulVec_diagonal, mul_pow] at this
  rw [s.aeval_preserves_congruence ℓ y, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec c, ← mulVec_transpose, diagonal_transpose]
  exact this.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans B) ((extended_imaginary_part_bound z).dotProduct_mulVec_nonneg (diagonal (E l ℓ) *ᵥ c)))
theorem differential_height_of_truncation {m} {r : Fin a → ℝ} (z : ∀ j, m < j → r j = 0) : DifferentialHeightData (h m) 2 (U N r) := by
  rw [DifferentialHeightData, U, mulVec_sum, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rcases le_or_gt j m with c | c
  · rw [mulVec_smul, s.two m j c, smul_comm]
  · simp [z j c]
theorem exists_uniform_cone_exponent (k : Fin a) (hx : x ∈ D.X) (z : ∀ m : Fin a, m < k.1 + 1 → ℓ m = 0) (u : bounded_lattice_pairs_of_mem X p l ℓ x) {t : ℝ} (t0 : 0 ≤ t)
    (tr : coordinate_comparison N (t • exi_103 k) x y) : ∃ c ≤ 0, bounded_lattice_pairs_of_mem (exists_ring_maps_with_nilpotent_images 6 X) p l (ℓ + Pi.single k c) y := by
  have mv : D.PeriodUniformization (I • block_mem_lie_algebra_iff (admissible_polynomial_family_estimate h ℓ *ᵥ _)) (admissible_polynomial_family_estimate h ℓ *ᵥ x) (admissible_polynomial_family_estimate h ℓ *ᵥ y) := finite_scale_index.N.monodromy_comparison_condition.eventually_analytic_orbit_relation _ _ _ _ tr
  rw [common_quadratic_bound, mulVec_smul, isolate_weight_component (h := h) (w := U N (exi_103 k)) (fun _ => 2) fun m c => s.differential_height_of_truncation fun j v => ite_eq_right fun v' => c (z m (by omega)), smul_smul, ← common_quadratic_bound] at mv
  generalize e : t * _ = t' at mv
  have t1 : 0 ≤ t' := e ▸ mul_nonneg t0 (Real.exp_pos _).le
  refine ⟨-Real.log (1 + t') / 2, by have := Real.log_nonneg (le_add_of_nonneg_right t1); linarith, fun i => ?_⟩
  have S' := s.translated_coordinate_estimate X le_rfl k _ (exp_ad_mem _ hx) (s.field_range_le_of_ratios_generate hx u) t' t1 _ mv i
  rw [← Real.rpow_intCast,
    Real.rpow_def_of_pos (by positivity), ← le_mul_inv_iff₀ (Real.exp_pos _), ← Real.exp_neg] at S'
  rw [s.diagonal_form_transform ℓ y]
  refine (mul_le_mul_of_nonneg_right S' (sq_nonneg _)).trans_eq ?_
  simp only [E, Pi.add_apply, add_mul, sum_add_distrib, Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, sq,
    mul_assoc, ← Real.exp_add]
  congr 2; ring
theorem coordinate_tail_subset (k : Fin a) (v : PositiveTraceInvolution X N h p p' l (k + 1) x) : ∃ w, AbelianUniformizationData_1 l (exists_bounded_projective_scaling p p' w) ∧ has_normalized_inverse_data (exists_ring_maps_with_nilpotent_images 2 X) 1 (exists_bounded_projective_scaling p p' w) ∧
    ∀ r : Fin a → ℝ, (∀ j : Fin a, k.1 + 1 ≤ j → r j = 0) → ∀ y', coordinate_comparison N r x y' → subset_polynomial D.L y' (h k + w) := by
  obtain ⟨hx, ⟨ℓ, -, z, u⟩, v⟩ := v
  obtain ⟨w₁, w₂, a1, a2, H⟩ := s.hg k x hx
  have exists_injective_matrix_extension : AbelianUniformizationData_1 l (exists_bounded_projective_scaling p p' (w₁ + w₂)) := by
    rw [exists_bounded_projective_scaling, ad_add_3, mul_add, add_mul]; exact (s.exists_injective_matrix_extension a1 one_pos).add (s.exists_injective_matrix_extension a2 two_pos)
  rw [add_assoc] at H
  generalize w₁ + w₂ = w at exists_injective_matrix_extension H
  have P := fun (r : Fin a → ℝ) (c : ∀ j : Fin a, k.1 + 1 ≤ j → r j = 0) y' (t : coordinate_comparison N r x y') =>
    H _ y' (s.differential_height_of_truncation c) t
  have P0 := P 0 (fun _ _ => rfl) x (adjoint_relation_of_comparison hx)
  have e : p *ᵥ p' *ᵥ (h k + w) = h k + w := by rw [mulVec_mulVec, s.e, one_mulVec]
  have n := s.sl.1
  have B := s.sz.1.aeval_preserves_congruence n (local_bound_matrix_image (k := 14) (v := p' *ᵥ (h k + w)) s.b n (k.1 + 1 ≤ ·) (fun m c => let ⟨w', a, b, c⟩ := v m c
    ⟨_, a, b, s.adjoint_commutator_estimate hx (c 0 (fun _ _ => rfl) x (adjoint_relation_of_comparison hx)) P0 a exists_injective_matrix_extension⟩) fun i c => abs_le_of_sq_le_sq (by
      have := s.low hx u (p' *ᵥ (h k + w)) i
      rw [E, sum_eq_zero fun m _ => by rcases lt_or_ge m.1 (k + 1) with d | d <;> simp [z m, c m, d], Real.exp_zero, one_pow, one_mul, coordinate_lift_mul_vec, e] at this
      exact this.trans ((mul_le_mul_of_nonneg_left (s.exists_ring_realization_of_stabilizer P0 exists_injective_matrix_extension) (by positivity)).trans_eq (by ring))) (by positivity))
  rw [e] at B
  refine ⟨w, exists_injective_matrix_extension, (s.normalized_inverse_of_scaling (k := 1 + (2 * D.n + 14) + 1 + 1) fun i => ?_).up (ana_101 s.b ?_), P⟩
  · rw [show w i = (h k + w) i - h k i by simp]
    exact (abs_sub _ _).trans (abs_add_abs_le_pow_succ s.b (B i) ((bilinear_map_mem_of_compatible (s.sz.2.2.2 k) i).trans (thi_100 s.b (by omega))))
  · have : 65536 ≤ X := s.b
    nlinarith
theorem optional_place_transition (k : Fin a) (v : PositiveTraceInvolution X N h p p' l (k + 1) x) {t : ℝ} (t0 : 0 ≤ t)
    (tr : coordinate_comparison N (t • exi_103 k) x y) : PositiveTraceInvolution (exists_ring_maps_with_nilpotent_images 6 X) N h p p' l k y := by
  have W : ∀ m : Fin a, k.1 ≤ m → ∃ w, AbelianUniformizationData_1 l (exists_bounded_projective_scaling p p' w) ∧ has_normalized_inverse_data (exists_ring_maps_with_nilpotent_images 6 X) 1 (exists_bounded_projective_scaling p p' w) ∧ _ := fun m c =>
    (eq_or_lt_of_le c).elim (fun e => Fin.ext e ▸ (s.coordinate_tail_subset k v).imp fun _ => .imp_right (.imp_left fun b => b.up (by
      rw [pow_one, refinement_add 4 2]; exact_mod_cast term_le_fibre_bound 4 _)))
    fun e => (v.2.2 m e).imp fun _ => .imp_right (.imp_left fun b => b.up (by rw [pow_one]; exact_mod_cast term_le_fibre_bound 6 _))
  obtain ⟨hx, ⟨ℓ, analytic_at_of_local_condition, z, u⟩, -⟩ := v
  obtain ⟨c, c0, u'⟩ := s.exists_uniform_cone_exponent k hx z u t0 tr
  refine ⟨tr.1, ⟨_, add_nonpos analytic_at_of_local_condition (Pi.single_nonpos.2 c0), fun m e => ?_, u'⟩, fun m c => (W m c).imp fun w => .imp_right (.imp_right
    fun P r tendsto_inv_pow_at_top_zero y' t' => P (r + t • exi_103 k) (fun j e => ?_) y' (((s.fl x hx _).2 y tr _ _).1 t'))⟩
  · rw [Pi.add_apply, z m (by omega), Pi.single_eq_of_ne (by omega), add_zero]
  · simp [tendsto_inv_pow_at_top_zero j (by omega), exi_103, show ¬ j ≤ k by omega]
theorem fin (v : PositiveTraceInvolution X N h p p' l 0 y) {Y : ℕ} (c : exists_ring_maps_with_nilpotent_images 2 X ≤ Y) : ∃ χ, SiegelGeometry.DifferentialHeightData (1 / Y) (q p y) χ := by
  obtain ⟨hy, ⟨ℓ, analytic_at_of_local_condition, -, u⟩, v⟩ := v
  have n := s.sl.1
  have b : 65536 ≤ X := s.b
  have c' : ∀ k ≤ 9 * X ^ 2, (X : ℝ) ^ k ≤ Y := fun k e => (ana_101 s.b e).trans (Nat.cast_le.2 c)
  have frame_residual : (0 : ℝ) < Y := (pow_pos (two_pos.trans_le (MatrixEntryBound.exists_rescaled_parameter_bounds s.b)) 0).trans_le (c' 0 (Nat.zero_le _))
  have c0 : ∀ i, 0 < E l ℓ i ^ 2 := fun i => pow_pos (Real.exp_pos _) 2
  refine ⟨_, (extended_imaginary_part_bound hy).1, c0, fun i j => ?_, fun m => ?_⟩ <;> rw [one_div, inv_mul_le_iff₀ frame_residual]
  · refine (exists_common_exceptional_integer s.b n c0 (fun i j e => pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (sum_le_sum fun m _ =>
      mul_le_mul_of_nonpos_left (Int.cast_le.2 (e m)) (analytic_at_of_local_condition m))) 2) (fun m => ?_) (fun i j e => exists_trace_normalized_projection_data (extended_imaginary_part_bound hy) (u i)
        ((u j).trans_eq (by rw [E, E, e]))) i j).trans (mul_le_mul_of_nonneg_right (c' _ (by nlinarith)) (c0 i).le)
    obtain ⟨w, a, b, c⟩ := v m (Nat.zero_le _)
    exact ⟨_, a, b, s.padic_series_coeff m ▸ s.sym hy (c 0 (fun _ _ => rfl) y (adjoint_relation_of_comparison hy))⟩
  · refine (sum_le_card_nsmul _ _ _ fun i _ => s.low hy u m i).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (c' 14 (by nlinarith))) ((extended_imaginary_part_bound hy).dotProduct_mulVec_nonneg m)
    rw [pow_succ' _ 13]; gcongr
theorem all (hx : x ∈ D.X) (b : has_normalized_inverse_data X 1 (q p x)) {T : ℕ → ℝ} (ana_103 : Antitone T) (z : ∀ k, a ≤ k → T k = 0)
    (j : ℕ) : ∀ k, k + j = a → ∀ y, coordinate_comparison N (fun i => T (max i k)) x y → PositiveTraceInvolution (exists_ring_maps_with_nilpotent_images (6 * j) X) N h p p' l k y := by
  have adjoint_relation_of_local_coordinates : ∀ k, 0 ≤ T k := fun k => (z _ (le_max_left a k)).symm.trans_le (ana_103 (le_max_right a k))
  induction j with
  | zero =>
    rintro k rfl y t
    rw [show (fun i : Fin (k + 0) => T (max i k)) = 0 from funext fun i => z _ (le_max_right _ _)] at t
    obtain rfl : y = x := (((zilber_pink_height_bound_holds_2 D).2.2 x hx).2.2.2 _ x (paired_compatibility_data (N := N) ▸ ⟨by simp, by simp⟩) (adjoint_relation_of_comparison hx)).1 y t
    exact ⟨hx, ⟨0, le_rfl, fun _ _ => rfl, fun i => by simpa [E, exists_ring_maps_with_nilpotent_images] using (le_abs_self _).trans (b i i)⟩, fun m c => by omega⟩
  | succ j ih =>
    intro k e y t
    obtain ⟨y₁, t₁⟩ := (s.fl x hx fun i => T (max i (k + 1))).1 fun i => adjoint_relation_of_local_coordinates _
    rw [mul_add, add_comm, refinement_add]
    refine (s.up (term_le_fibre_bound _ X)).optional_place_transition ⟨k, by omega⟩ (ih (k + 1) (by omega) _ t₁) (sub_nonneg.2 (ana_103 k.le_succ)) (((s.fl x hx _).2 _ t₁ _ _).2 ?_)
    convert t using 1
    ext i
    rcases le_or_gt i.1 k with c | c
    · simp [exi_103, Fin.le_def, c, max_eq_right (c.trans k.le_succ)]
    · simp [exi_103, Fin.le_def, c, c.le]
end AnalyticParametrization


end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.MatrixEntryBound
