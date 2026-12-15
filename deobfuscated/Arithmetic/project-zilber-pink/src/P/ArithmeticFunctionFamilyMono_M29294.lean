import Mathlib
import P.SquareCornerBounds_M61624
import P.ValuationIntCastLeOne_M82089
import P.ValuationNatCastLeOne_M78181

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix

section
variable {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] (v : Val K)

theorem valuation_nat_cast_le_one_8 (a : ℕ) : v.ν (a : K) ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) v.nonarchimedean_sum_le_one_mul

theorem valuation_int_cast_le_one_2 (a : ℤ) : v.ν (a : K) ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · simp only [Int.cast_natCast]; exact valuation_nat_cast_le_one_8 v m
  · simp only [Int.cast_neg, Int.cast_natCast, AbsoluteValue.map_neg]; exact valuation_nat_cast_le_one_8 v m

theorem det_filtration_matrix_cast (L : IntegralLieBracket n) : (scaled_mul_mem_filtration L K).det = (((scaled_mul_mem_filtration L ℤ).det : ℤ) : K) := (Int.cast_det (scaled_mul_mem_filtration L ℤ)).symm

theorem one_le_relation_bound {c : ℕ} {b : ℝ} (h : AffineRelationSystem L v c b) : 1 ≤ b := by
  have h1 := h.2
  have h2 : v.ν ((2 * c).factorial * (scaled_mul_mem_filtration L K).det) ≤ 1 := by
    rw [det_filtration_matrix_cast]; exact_mod_cast valuation_int_cast_le_one_2 v (((2 * c).factorial : ℤ) * (scaled_mul_mem_filtration L ℤ).det)
  have h3 := v.ν.nonneg ((2 * c).factorial * (scaled_mul_mem_filtration L K).det)
  rcases le_or_gt b 0 with hb | hb
  · nlinarith
  · nlinarith

theorem valuation_inv_of_dvd_factorial {c : ℕ} {b : ℝ} (h : AffineRelationSystem L v c b) {a : ℕ} (ha : a ∣ (2 * c).factorial) : v.ν ((a : K)⁻¹) ≤ b := by
  obtain ⟨q, hq⟩ := ha
  have h1 := h.2
  rw [hq, det_filtration_matrix_cast, Nat.cast_mul, map_mul, map_mul] at h1
  have e1 := valuation_nat_cast_le_one_8 v (K := K) q
  have e2 := valuation_int_cast_le_one_2 v (K := K) (scaled_mul_mem_filtration L ℤ).det
  have p0 := v.ν.nonneg (a : K)
  have p1 := v.ν.nonneg (q : K)
  have p2 := v.ν.nonneg (((scaled_mul_mem_filtration L ℤ).det : ℤ) : K)
  have hb := one_le_relation_bound L v h
  have harnack_imaginary_part : 1 ≤ b * v.ν (a : K) := by
    calc 1 ≤ b * (v.ν (a : K) * v.ν (q : K) * v.ν (((scaled_mul_mem_filtration L ℤ).det : ℤ) : K)) := h1
      _ ≤ b * (v.ν (a : K) * 1 * 1) := by gcongr
      _ = b * v.ν (a : K) := by ring
  have hpos : 0 < v.ν (a : K) := by
    rcases p0.lt_or_eq with p | p
    · exact p
    · rw [← p] at harnack_imaginary_part; simp at harnack_imaginary_part; linarith
  rw [map_inv₀, inv_le_iff_one_le_mul₀ hpos]
  linarith [mul_comm b (v.ν (a : K))]

theorem valuation_inv_factorial_le {c : ℕ} {b : ℝ} (h : AffineRelationSystem L v c b) {i : ℕ} (hi : i ≤ 2 * c) : v.ν ((i.factorial : K)⁻¹) ≤ b :=
  valuation_inv_of_dvd_factorial L v h (Nat.factorial_dvd_factorial hi)

theorem valuation_inv_int_le_of_abs_le {c : ℕ} {b : ℝ} (h : AffineRelationSystem L v c b) {j : ℤ} (h0 : j ≠ 0) (hj : |j| ≤ c) : v.ν ((j : K)⁻¹) ≤ b := by
  have e0 : (j.natAbs : ℤ) = |j| := Int.natCast_natAbs j
  have hd : j.natAbs ∣ (2 * c).factorial := Nat.dvd_factorial (Int.natAbs_pos.2 h0) (by omega)
  have := valuation_inv_of_dvd_factorial L v h hd
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · simpa using this
  · simpa [inv_neg, AbsoluteValue.map_neg] using this
end

section
variable {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K]

theorem smul_matrix_mul_vec_2 (a : K) (M : transform_compatible n K) (x : complex_coordinate_condition n K) : (a • M) *ᵥ x = a • (M *ᵥ x) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem mem_wt_iff_ad_mul_vec_eq_smul {H y : complex_coordinate_condition n K} {i : ℤ} : y ∈ wt L H i ↔ ad L K H *ᵥ y = (i : K) • y := by
  simp [wt, Module.End.mem_eigenspace_iff]

theorem ad_mem_weight_add {H x y : complex_coordinate_condition n K} {i j : ℤ} (hx : x ∈ wt L H i) (hy : y ∈ wt L H j) :
    ad L K x *ᵥ y ∈ wt L H (i + j) := by
  rw [mem_wt_iff_ad_mul_vec_eq_smul] at *
  rw [finite_scale_index.L.exists_section_derivative_matrix (L := L), hx, hy, finite_scale_index.L.ad_smul_of_comm_ring, smul_matrix_mul_vec_2, mulVec_smul, ← add_smul]
  push_cast; rfl

theorem lower_bound_mono (H : complex_coordinate_condition n K) {i j : ℤ} (h : i ≤ j) : lo L H i ≤ lo L H j :=
  iSup₂_mono' fun k hk => ⟨k, hk.trans h, le_rfl⟩

theorem weight_le_lower_order (H : complex_coordinate_condition n K) (i : ℤ) : wt L H i ≤ lo L H i := le_iSup₂_of_le i le_rfl le_rfl

def coordinate_endomorphism_3 (y : complex_coordinate_condition n K) : complex_coordinate_condition n K →ₗ[K] complex_coordinate_condition n K where
  toFun x := ad L K x *ᵥ y
  map_add' a b := by simp [finite_scale_index.L.ad_add_3, add_mulVec]
  map_smul' a b := by simp [finite_scale_index.L.ad_smul_of_comm_ring, smul_matrix_mul_vec_2]

theorem bracket_mem_lower_weight_add {H x y : complex_coordinate_condition n K} {i j : ℤ} (hx : x ∈ lo L H i) (hy : y ∈ lo L H j) :
    ad L K x *ᵥ y ∈ lo L H (i + j) := by
  have key : ∀ k ≤ i, ∀ x ∈ wt L H k, ad L K x *ᵥ y ∈ lo L H (i + j) := by
    intro k hk x hx
    have : lo L H j ≤ (lo L H (i + j)).comap ((ad L K x).mulVecLin) := by
      refine iSup₂_le fun l hl => ?_
      intro z hz
      exact lower_bound_mono L H (by omega : k + l ≤ i + j) (weight_le_lower_order L H _ (ad_mem_weight_add L hx hz))
    exact this hy
  have : lo L H i ≤ (lo L H (i + j)).comap (coordinate_endomorphism_3 L y) := iSup₂_le fun k hk z hz => key k hk z hz
  exact this hx

theorem weight_space_neg (H : complex_coordinate_condition n K) (i : ℤ) : wt L (-H) i = wt L H (-i) := by
  ext y
  rw [mem_wt_iff_ad_mul_vec_eq_smul, mem_wt_iff_ad_mul_vec_eq_smul, finite_scale_index.L.ad_neg_2, Matrix.neg_mulVec, Int.cast_neg, neg_smul, neg_eq_iff_eq_neg]

theorem integral_matrix_realization_neg_1 {c : ℕ} {H : complex_coordinate_condition n K} (h : IntegralMatrixRealization L c H) : IntegralMatrixRealization L c (-H) := by
  refine eq_top_iff.2 (h.symm.le.trans (iSup₂_le fun i hi => ?_))
  have : wt L H i = wt L (-H) (-i) := by rw [weight_space_neg, neg_neg]
  rw [this]
  exact le_iSup₂_of_le (-i) (by simp only [Set.mem_Icc] at hi ⊢; omega) le_rfl

theorem matrix_eq_of_mul_vec_eq_3 {A B : transform_compatible n K} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun x => by simpa using h x)

variable [CharZero K]

theorem weight_spaces_independent (H : complex_coordinate_condition n K) : iSupIndep (wt L H) :=
  (Module.End.eigenspaces_iSupIndep (ad L K H).mulVecLin).comp Int.cast_injective

theorem weight_inter_lower_filtration_eq_zero {H x : complex_coordinate_condition n K} {i : ℤ} (h1 : x ∈ wt L H i) (h2 : x ∈ lo L H (i - 1)) : x = 0 := by
  have d := (weight_spaces_independent L H).disjoint_biSup (x := i) (y := {j | j ≤ i - 1}) (by simp)
  exact (Submodule.disjoint_def.1 d) x h1 h2

theorem weight_eq_bot_outside_interval {c : ℕ} {H : complex_coordinate_condition n K} (hz : IntegralMatrixRealization L c H) {k : ℤ} (hk : k ∉ Set.Icc (-c : ℤ) c) : wt L H k = ⊥ := by
  have d := (weight_spaces_independent L H).disjoint_biSup hk
  rw [show (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L H i) = ⊤ from hz, disjoint_top] at d
  exact d

theorem lower_filtration_eq_bot {c : ℕ} {H : complex_coordinate_condition n K} (hz : IntegralMatrixRealization L c H) {j : ℤ} (hj : j < -c) : lo L H j = ⊥ := by
  refine eq_bot_iff.2 (iSup₂_le fun k hk => ?_)
  rw [weight_eq_bot_outside_interval L hz (by simp only [Set.mem_Icc]; omega)]

theorem lower_filtration_eq_top_at_bound {c : ℕ} {H : complex_coordinate_condition n K} (hz : IntegralMatrixRealization L c H) : lo L H c = ⊤ :=
  eq_top_iff.2 (hz.symm.le.trans (iSup₂_le fun i hi => le_iSup₂_of_le i hi.2 le_rfl))

theorem ad_pow_lowers_filtration {H y : complex_coordinate_condition n K} (hy : y ∈ lo L H (-1)) (k : ℕ) {x : complex_coordinate_condition n K} {l : ℤ} (hx : x ∈ lo L H l) :
    (ad L K y ^ k) *ᵥ x ∈ lo L H (l - k) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    have := bracket_mem_lower_weight_add L hy ih
    convert this using 2; push_cast; ring

theorem ad_pow_eq_zero_of_lower_weight {c : ℕ} {H y : complex_coordinate_condition n K} (hz : IntegralMatrixRealization L c H) (hy : y ∈ lo L H (-1)) : ad L K y ^ (2 * c + 1) = 0 := by
  refine matrix_eq_of_mul_vec_eq_3 fun x => ?_
  have hx : x ∈ lo L H c := by rw [lower_filtration_eq_top_at_bound L hz]; trivial
  have := ad_pow_lowers_filtration L hy (2 * c + 1) hx
  rw [lower_filtration_eq_bot L hz (by push_cast; omega)] at this
  simpa using this
end

section
variable {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem rat_smul_mul_vec (q : ℚ) (M : transform_compatible n K) (x : complex_coordinate_condition n K) : (q • M) *ᵥ x = (q : K) • (M *ᵥ x) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Rat.smul_def, mul_assoc]

theorem sum_mul_vec {ι : Type} (s : Finset ι) (M : ι → transform_compatible n K) (x : complex_coordinate_condition n K) :
    (∑ i ∈ s, M i) *ᵥ x = ∑ i ∈ s, M i *ᵥ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, ih]

theorem exp_sub_one_eq_sum {A : transform_compatible n K} {N : ℕ} (hN : A ^ N = 0) (h1 : 1 ≤ N) :
    IsNilpotent.exp A - 1 = ∑ i ∈ Finset.range (N - 1), ((i + 1).factorial : ℚ)⁻¹ • A ^ (i + 1) := by
  rw [IsNilpotent.exp_eq_sum hN]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ', Nat.add_sub_cancel]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, add_sub_cancel_right]

theorem exp_sub_one_mul_vec_mem {A : transform_compatible n K} {N : ℕ} (hN : A ^ N = 0) (h1 : 1 ≤ N) {W W' : Submodule K (complex_coordinate_condition n K)}
    (hW : ∀ i : ℕ, ∀ x ∈ W, A ^ (i + 1) *ᵥ x ∈ W') {x : complex_coordinate_condition n K} (hx : x ∈ W) : (IsNilpotent.exp A - 1) *ᵥ x ∈ W' := by
  rw [exp_sub_one_eq_sum hN h1, sum_mul_vec]
  exact Submodule.sum_mem _ fun i _ => by rw [rat_smul_mul_vec]; exact W'.smul_mem _ (hW i x hx)

omit [CharZero K] in
theorem separating_level_coordinates_mono {ι κ : Type} {A : Matrix ι κ K} {r s : ℝ} (h : SeparatingLevelCoordinates v r A) (hs : r ≤ s) : SeparatingLevelCoordinates v s A :=
  fun i j => (h i j).trans hs

omit [CharZero K] in
theorem arithmetic_function_family_mono {ι : Type} {x : ι → K} {r s : ℝ} (h : Ari_100 v r x) (hs : r ≤ s) : Ari_100 v s x :=
  fun i => (h i).trans hs

omit [CharZero K] in
theorem separating_level_coordinates_pow {A : transform_compatible n K} {R : ℝ} (h : SeparatingLevelCoordinates v R A) (h0 : 0 ≤ R) (i : ℕ) : SeparatingLevelCoordinates v (R ^ i) (A ^ i) := by
  induction i with
  | zero => simpa using (separating_identity : SeparatingLevelCoordinates v 1 (1 : transform_compatible n K))
  | succ i ih => rw [pow_succ, pow_succ]; exact ih.mul h (pow_nonneg h0 i) h0

theorem truncated_exponential_coordinate_bound {A : transform_compatible n K} {N : ℕ} (hN : A ^ N = 0) (h1 : 1 ≤ N) {R B b : ℝ} (hA : SeparatingLevelCoordinates v R A) (h0 : 0 ≤ R)
    (h_loc_13832 : R ≤ B) (hB : 1 ≤ B) (hb : 0 ≤ b) (hf : ∀ i, i < N → v.ν ((i.factorial : K)⁻¹) ≤ b) :
    SeparatingLevelCoordinates v (b * B ^ N * R) (IsNilpotent.exp A - 1) := by
  rw [exp_sub_one_eq_sum hN h1]
  intro j k
  rw [Matrix.sum_apply]
  refine log_sum_le_weighted_fibre_sum _ (mul_nonneg (mul_nonneg hb (pow_nonneg (by linarith) _)) h0) fun i hi => ?_
  have hi' : i + 1 < N := by simp at hi; omega
  rw [Matrix.smul_apply, Rat.smul_def, map_mul]
  have e1 : v.ν (((((i + 1).factorial : ℚ)⁻¹ : ℚ) : K)) ≤ b := by push_cast; exact hf _ hi'
  have e2 := separating_level_coordinates_pow v hA h0 (i + 1) j k
  have spe_100 : R ^ (i + 1) ≤ B ^ N * R := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ h0 h_loc_13832 i).trans (pow_le_pow_right₀ hB (by omega))) h0
  calc _ ≤ b * R ^ (i + 1) := mul_le_mul e1 e2 (v.ν.nonneg _) hb
    _ ≤ b * (B ^ N * R) := by gcongr
    _ = _ := by ring

omit [CharZero K] in
theorem adjoint_coordinate_bound {y : complex_coordinate_condition n K} {R : ℝ} (h : Ari_100 v R y) (h0 : 0 ≤ R) : SeparatingLevelCoordinates v R (ad L K y) := by
  intro j k
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  refine log_sum_le_weighted_fibre_sum _ h0 fun i _ => ?_
  rw [map_mul]
  calc _ ≤ R * 1 := mul_le_mul (h i) (valuation_int_cast_le_one_2 v _) (v.ν.nonneg _) h0
    _ = R := mul_one R
end

section
variable {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem ad_pow_mem_lie_submodule {V : Submodule K (complex_coordinate_condition n K)} (hV : Lie.Sub L V) {y : complex_coordinate_condition n K} (hy : y ∈ V) (k : ℕ) {x : complex_coordinate_condition n K}
    (hx : x ∈ V) : (ad L K y ^ k) *ᵥ x ∈ V := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact hV y hy _ ih

theorem mul_vec_eq_add_deviation (g : GL (Fin n) K) (x : complex_coordinate_condition n K) : g.1 *ᵥ x = x + (g.1 - 1) *ᵥ x := by
  rw [sub_mulVec, one_mulVec, add_sub_cancel]

theorem action_preserves_subspace {c : ℕ} {V : Submodule K (complex_coordinate_condition n K)} (hV : Lie.Sub L V) {H y : complex_coordinate_condition n K} (hz : IntegralMatrixRealization L c H)
    (hy : y ∈ V ⊓ lo L H (-1)) {g : GL (Fin n) K} (hg : determinant_product_equations L y g) {x : complex_coordinate_condition n K} (hx : x ∈ V) : g.1 *ᵥ x ∈ V := by
  rw [mul_vec_eq_add_deviation, hg.2]
  exact V.add_mem hx (exp_sub_one_mul_vec_mem (ad_pow_eq_zero_of_lower_weight L hz hy.2) (by omega) (fun i x hx => ad_pow_mem_lie_submodule L hV hy.1 _ hx) hx)

theorem action_sub_id_lowers_filtration {c : ℕ} {H y : complex_coordinate_condition n K} (hz : IntegralMatrixRealization L c H) (hy : y ∈ lo L H (-1)) {g : GL (Fin n) K} (hg : determinant_product_equations L y g)
    {i : ℤ} {x : complex_coordinate_condition n K} (hx : x ∈ lo L H i) : g.1 *ᵥ x - x ∈ lo L H (i - 1) := by
  rw [mul_vec_eq_add_deviation, add_sub_cancel_left, hg.2]
  refine exp_sub_one_mul_vec_mem (ad_pow_eq_zero_of_lower_weight L hz hy) (by omega) (W := lo L H i) (fun k x hx => ?_) hx
  exact lower_bound_mono L H (by push_cast; omega) (ad_pow_lowers_filtration L hy (k + 1) hx)

theorem group_action_preserves_lower_filtration {c : ℕ} {H y : complex_coordinate_condition n K} (hz : IntegralMatrixRealization L c H) (hy : y ∈ lo L H (-1)) {g : GL (Fin n) K} (hg : determinant_product_equations L y g)
    {i : ℤ} {x : complex_coordinate_condition n K} (hx : x ∈ lo L H i) : g.1 *ᵥ x ∈ lo L H i := by
  have := lower_bound_mono L H (by omega : i - 1 ≤ i) (action_sub_id_lowers_filtration L hz hy hg hx)
  simpa using (lo L H i).add_mem hx this

theorem determinant_equations_neg_inv {y : complex_coordinate_condition n K} {g : GL (Fin n) K} (hg : determinant_product_equations L y g) : determinant_product_equations L (-y) g⁻¹ := by
  have hn : IsNilpotent (ad L K (-y)) := by rw [finite_scale_index.L.ad_neg_2]; exact hg.1.neg
  refine ⟨hn, Units.inv_eq_of_mul_eq_one_right ?_⟩
  rw [hg.2, finite_scale_index.L.ad_neg_2, ← IsNilpotent.exp_add_of_commute (Commute.neg_right (Commute.refl _)) hg.1 hg.1.neg,
    add_neg_cancel, IsNilpotent.exp_zero]

variable (c : ℕ) (V : Submodule K (complex_coordinate_condition n K)) (H : complex_coordinate_condition n K)
def matrix_list_bound (r : ℝ) (s : List (GL (Fin n) K)) : Prop := ∀ g ∈ s, ∃ y ∈ V ⊓ lo L H (-1), Ari_100 v r y ∧ determinant_product_equations L y g
variable {c V H}

theorem list_prod_mul_vec_mem (hV : Lie.Sub L V) (hz : IntegralMatrixRealization L c H) {r : ℝ} {s : List (GL (Fin n) K)} (hs : matrix_list_bound L v V H r s)
    {x : complex_coordinate_condition n K} (hx : x ∈ V) : s.prod.1 *ᵥ x ∈ V := by
  induction s generalizing x with
  | nil => simpa using hx
  | cons g s ih =>
    obtain ⟨y, hy, -, hg⟩ := hs g (by simp)
    rw [List.prod_cons, Units.val_mul, ← mulVec_mulVec]
    exact action_preserves_subspace L hV hz hy hg (ih (fun g' h' => hs g' (by simp [h'])) hx)

theorem product_sub_self_mem_lower_filtration (hz : IntegralMatrixRealization L c H) {r : ℝ} {s : List (GL (Fin n) K)} (hs : matrix_list_bound L v V H r s) {i : ℤ}
    {x : complex_coordinate_condition n K} (hx : x ∈ lo L H i) : s.prod.1 *ᵥ x - x ∈ lo L H (i - 1) := by
  induction s with
  | nil => simp
  | cons g s ih =>
    obtain ⟨y, hy, -, hg⟩ := hs g (by simp)
    have ih' := ih (fun g' h' => hs g' (by simp [h']))
    rw [List.prod_cons, Units.val_mul, ← mulVec_mulVec]
    have e : g.1 *ᵥ (s.prod.1 *ᵥ x) - x = g.1 *ᵥ (s.prod.1 *ᵥ x - x) + (g.1 *ᵥ x - x) := by
      rw [mulVec_sub]; abel
    rw [e]
    exact (lo L H (i - 1)).add_mem (group_action_preserves_lower_filtration L hz hy.2 hg ih') (action_sub_id_lowers_filtration L hz hy.2 hg hx)

theorem list_prod_mem_arithmetic_subgroup {r : ℝ} {s : List (GL (Fin n) K)} (hs : matrix_list_bound L v V H r s) : s.prod ∈ arithmetic_matrix_subgroup L K :=
  (arithmetic_matrix_subgroup L K).list_prod_mem fun g hg => Subgroup.subset_closure (by
    obtain ⟨y, -, -, e⟩ := hs g hg; exact ⟨y, e⟩)

theorem admissible_list_reverse_inv {r : ℝ} {s : List (GL (Fin n) K)} (hs : matrix_list_bound L v V H r s) :
    matrix_list_bound L v V H r (s.map (·⁻¹)).reverse := by
  intro g hg
  simp only [List.mem_reverse, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  obtain ⟨y, hy, hl, he⟩ := hs g' hg'
  refine ⟨-y, ⟨V.neg_mem hy.1, (lo L H (-1)).neg_mem hy.2⟩, fun i => ?_, determinant_equations_neg_inv L he⟩
  simpa [AbsoluteValue.map_neg] using hl i

theorem product_sub_one_coordinate_bound (hz : IntegralMatrixRealization L c H) {b r : ℝ} (h_loc_2816 : AffineRelationSystem L v c b) (h0 : 0 ≤ r) (hr : r ≤ b) {s : List (GL (Fin n) K)}
    (hs : matrix_list_bound L v V H r s) : SeparatingLevelCoordinates v (b ^ ((2 * c + 3) * s.length) * r) (s.prod.1 - 1) := by
  have hb := one_le_relation_bound L v h_loc_2816
  induction s with
  | nil => intro i j; simpa using h0
  | cons g s ih =>
    obtain ⟨y, hy, hl, hg⟩ := hs g (by simp)
    have ih' := ih (fun g' h' => hs g' (by simp [h']))
    have e1 : SeparatingLevelCoordinates v (b * b ^ (2 * c + 1) * r) (g.1 - 1) := by
      rw [hg.2]
      exact truncated_exponential_coordinate_bound v (ad_pow_eq_zero_of_lower_weight L hz hy.2) (by omega) (adjoint_coordinate_bound L v hl h0) h0 hr hb (by linarith)
        (fun i hi => valuation_inv_factorial_le L v h_loc_2816 (by omega))
    have e2 : SeparatingLevelCoordinates v (b ^ (2 * c + 3)) g.1 := by
      have : g.1 = (g.1 - 1) + 1 := by abel
      rw [this]
      refine SeparatingLevelCoordinates.add (separating_level_coordinates_mono v e1 ?_) (separating_level_coordinates_mono v separating_identity ?_)
      · calc b * b ^ (2 * c + 1) * r ≤ b * b ^ (2 * c + 1) * b := by gcongr
          _ = b ^ (2 * c + 3) := by ring
      · exact one_le_pow₀ hb
    rw [List.prod_cons, Units.val_mul, List.length_cons]
    have e : g.1 * s.prod.1 - 1 = g.1 * (s.prod.1 - 1) + (g.1 - 1) := by noncomm_ring
    rw [e]
    have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
    refine SeparatingLevelCoordinates.add (separating_level_coordinates_mono v (e2.mul ih' (by linarith [hp (2 * c + 3)]) (mul_nonneg (pow_nonneg (by linarith) _) h0)) ?_)
      (separating_level_coordinates_mono v e1 ?_)
    · apply le_of_eq; rw [show (2 * c + 3) * (s.length + 1) = (2 * c + 3) + (2 * c + 3) * s.length by ring, pow_add]; ring
    · rw [show b * b ^ (2 * c + 1) = b ^ (2 * c + 2) by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by have := Nat.zero_le s.length; nlinarith)) h0

theorem eq_one_of_fixes_grading_and_lowers {c : ℕ} {H : complex_coordinate_condition n K} (hz : IntegralMatrixRealization L c H) {w : GL (Fin n) K} (hm : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L w.1) (hH : w.1 *ᵥ H = H)
    (hl : ∀ i x, x ∈ lo L H i → w.1 *ᵥ x - x ∈ lo L H (i - 1)) : w = 1 := by
  have key : ∀ i, wt L H i ≤ LinearMap.ker (w.1.mulVecLin - LinearMap.id) := by
    intro i x hx
    have h1 : w.1 *ᵥ x ∈ wt L H i := by
      rw [mem_wt_iff_ad_mul_vec_eq_smul] at hx ⊢
      have := congrArg (· *ᵥ x) (hm H)
      simp only [← mulVec_mulVec, hH] at this
      rw [← this, hx, mulVec_smul]
    have h2 := weight_inter_lower_filtration_eq_zero L ((wt L H i).sub_mem h1 hx) (hl i x (weight_le_lower_order L H i hx))
    simpa [sub_eq_zero] using h2
  have : (⊤ : Submodule K (complex_coordinate_condition n K)) ≤ LinearMap.ker (w.1.mulVecLin - LinearMap.id) :=
    hz.symm.le.trans (iSup₂_le fun i _ => key i)
  refine Units.ext (matrix_eq_of_mul_vec_eq_3 fun x => ?_)
  have := this (Submodule.mem_top (x := x))
  simpa [sub_eq_zero] using this
end

section
variable {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem ad_pow_mem_shifted_filtration {H y : complex_coordinate_condition n K} {j : ℤ} (hy : y ∈ lo L H j) (k : ℕ) {x : complex_coordinate_condition n K} {l : ℤ} (hx : x ∈ lo L H l) :
    (ad L K y ^ k) *ᵥ x ∈ lo L H (l + k * j) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    have := bracket_mem_lower_weight_add L hy ih
    convert this using 2; push_cast; ring

theorem nilpotent_exp_sub_one_mul_vec {A : transform_compatible n K} {N : ℕ} (hN : A ^ N = 0) (h2 : 2 ≤ N) {x z : complex_coordinate_condition n K} (h1 : A *ᵥ x = z)
    (hz : A *ᵥ z = 0) : (IsNilpotent.exp A - 1) *ᵥ x = z := by
  rw [exp_sub_one_eq_sum hN (by omega), sum_mul_vec]
  obtain ⟨M, hM⟩ : ∃ M, N - 1 = M + 1 := ⟨N - 2, by omega⟩
  rw [hM, Finset.sum_range_succ']
  have : ∀ i ∈ Finset.range M, (((i + 1 + 1).factorial : ℚ)⁻¹ • A ^ (i + 1 + 1)) *ᵥ x = 0 := by
    intro i _
    rw [rat_smul_mul_vec, pow_succ, ← mulVec_mulVec, h1, pow_succ, ← mulVec_mulVec, hz, mulVec_zero, smul_zero]
  rw [Finset.sum_eq_zero this, zero_add, rat_smul_mul_vec]
  simp [h1]

theorem projection_mem_weight_and_remainder_lower {H : complex_coordinate_condition n K} {π : transform_compatible n K} {j : ℤ}
    (hπ : ∀ i, ∀ y ∈ wt L H i, (i ∈ ({j} : Set ℤ) → π *ᵥ y = y) ∧ (i ∉ ({j} : Set ℤ) → π *ᵥ y = 0))
    {e : complex_coordinate_condition n K} (he : e ∈ lo L H j) : π *ᵥ e ∈ wt L H j ∧ e - π *ᵥ e ∈ lo L H (j - 1) := by
  let W : Submodule K (complex_coordinate_condition n K) := (wt L H j).comap π.mulVecLin ⊓ (lo L H (j - 1)).comap (1 - π).mulVecLin
  have key : lo L H j ≤ W := by
    refine iSup₂_le fun l hl x hx => ?_
    simp only [W, Submodule.mem_inf, Submodule.mem_comap, Matrix.mulVecLin_apply, sub_mulVec, one_mulVec]
    rcases hl.lt_or_eq with hl | hl
    · rw [(hπ l x hx).2 (by simp; omega)]
      exact ⟨Submodule.zero_mem _, by simpa using lower_bound_mono L H (by omega) (weight_le_lower_order L H l hx)⟩
    · subst hl
      rw [(hπ l x hx).1 (Set.mem_singleton _)]; exact ⟨hx, by simp⟩
  have := key he
  simp only [W, Submodule.mem_inf, Submodule.mem_comap, Matrix.mulVecLin_apply, sub_mulVec, one_mulVec] at this
  exact this

theorem mul_vec_mem_of_mem_adjoin_2 {V : Submodule K (complex_coordinate_condition n K)} {A π : transform_compatible n K} (hA : ∀ x ∈ V, A *ᵥ x ∈ V)
    (hπ : π ∈ Algebra.adjoin ℚ {A}) {x : complex_coordinate_condition n K} (hx : x ∈ V) : π *ᵥ x ∈ V := by
  induction hπ using Algebra.adjoin_induction generalizing x with
  | mem a ha => rw [Set.mem_singleton_iff.1 ha]; exact hA x hx
  | algebraMap q => rw [Algebra.algebraMap_eq_smul_one, rat_smul_mul_vec, one_mulVec]; exact V.smul_mem _ hx
  | add a b _ _ iha ihb => rw [add_mulVec]; exact V.add_mem (iha hx) (ihb hx)
  | mul a b _ _ iha ihb => rw [← mulVec_mulVec]; exact iha (ihb hx)

omit [CharZero K] in
theorem arithmetic_family_neg_1 {x : complex_coordinate_condition n K} {r : ℝ} (h : Ari_100 v r x) : Ari_100 v r (-x) := fun i => by
  simpa [AbsoluteValue.map_neg] using h i

omit [CharZero K] in
theorem bounded_family_sub {x y : complex_coordinate_condition n K} {r : ℝ} (hx : Ari_100 v r x) (hy : Ari_100 v r y) : Ari_100 v r (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add (arithmetic_family_neg_1 v hy)

omit [CharZero K] in
theorem valuation_bound_smul {a : K} {x : complex_coordinate_condition n K} {s r : ℝ} (ha : v.ν a ≤ s) (h : Ari_100 v r x) (hs : 0 ≤ s) :
    Ari_100 v (s * r) (a • x) := fun i => by
  rw [Pi.smul_apply, smul_eq_mul, map_mul]; exact mul_le_mul ha (h i) (v.ν.nonneg _) hs

theorem radius_condition_mono {V : Submodule K (complex_coordinate_condition n K)} {H : complex_coordinate_condition n K} {r r' : ℝ} {s : List (GL (Fin n) K)}
    (hs : matrix_list_bound L v V H r s) (h : r ≤ r') : matrix_list_bound L v V H r' s := fun g hg => by
  obtain ⟨y, hy, hl, he⟩ := hs g hg; exact ⟨y, hy, arithmetic_function_family_mono v hl h, he⟩

def affine_iteration_step (c prime_weight_condition_4 d : ℕ) : ℕ := 3 + (2 + prime_weight_condition_4 + d) * (2 * c + 1) + prime_weight_condition_4 + 2 * d
def prime_weight_threshold (c prime_weight_condition_4 k : ℕ) : ℕ := (affine_iteration_step c prime_weight_condition_4)^[k] 0
end

section
variable {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem stable_subspace_filtration_estimate {c prime_weight_condition_4 : ℕ} {b r : ℝ} (h_loc_2816 : AffineRelationSystem L v c b) {V : Submodule K (complex_coordinate_condition n K)} (hV : Lie.Sub L V)
    {h : complex_coordinate_condition n K} (hz : IntegralMatrixRealization L c (-h)) (analytic_polynomial_condition_94 : ∀ x ∈ V, ad L K (-h) *ᵥ x ∈ V)
    (h_loc_11927 : ∀ S : Set ℤ, ∃ π ∈ Algebra.adjoin ℚ {ad L K (-h)}, SeparatingLevelCoordinates v (b ^ prime_weight_condition_4) π ∧
      ∀ i, ∀ y ∈ wt L (-h) i, (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = 0))
    (h0 : 0 ≤ r) (hr : r ≤ b) {m : complex_coordinate_condition n K} (hm : m ∈ V ⊓ lo L (-h) (-1)) (h_loc_16964 : Ari_100 v r m) :
    ∃ s : List (GL (Fin n) K), s.length = c ∧ matrix_list_bound L v V (-h) (b ^ (1 + prime_weight_condition_4 + prime_weight_threshold c prime_weight_condition_4 c) * r) s ∧
      s.prod.1 *ᵥ h = h + m := by
  have hb := one_le_relation_bound L v h_loc_2816
  have hc : 2 ≤ c := by have := h_loc_2816.1; omega
  have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
  have hp0 : ∀ k : ℕ, 0 ≤ b ^ k := fun k => by linarith [hp k]
  have hF : ∀ d, d ≤ affine_iteration_step c prime_weight_condition_4 d := fun d => by unfold affine_iteration_step; omega
  have hDs : ∀ k, prime_weight_threshold c prime_weight_condition_4 (k + 1) = affine_iteration_step c prime_weight_condition_4 (prime_weight_threshold c prime_weight_condition_4 k) := fun k => by
    simp only [prime_weight_threshold, Function.iterate_succ_apply']
  have h_loc_21879 : ∀ k ≤ c, prime_weight_threshold c prime_weight_condition_4 k ≤ prime_weight_threshold c prime_weight_condition_4 c := fun k hk =>
    (monotone_nat_of_le_succ fun k => by rw [hDs]; exact hF _) hk
  have inv : ∀ k, k ≤ c → ∃ s : List (GL (Fin n) K), ∃ e, s.length = k ∧
      matrix_list_bound L v V (-h) (b ^ (1 + prime_weight_condition_4 + prime_weight_threshold c prime_weight_condition_4 c) * r) s ∧ e ∈ V ∧ e ∈ lo L (-h) (-(k : ℤ) - 1) ∧
      Ari_100 v (b ^ prime_weight_threshold c prime_weight_condition_4 k * r) e ∧ s.prod.1 *ᵥ h = h + m - e := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], m, rfl, fun g hg => by simp at hg, hm.1, by simpa using hm.2, by simpa [prime_weight_threshold] using h_loc_16964, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨s, e, hs1, det_eq_weight_two_minor, he1, intertwine_transformed_operator, h_loc_4200, h_lt_1240⟩ := ih (by omega)
      set j : ℤ := -(k : ℤ) - 1 with hj
      obtain ⟨π, h_loc_6046, h_loc_19987, h_arg_4514⟩ := h_loc_11927 {j}
      have h_loc_17970 : π *ᵥ e ∈ V := mul_vec_mem_of_mem_adjoin_2 analytic_polynomial_condition_94 h_loc_6046 he1
      obtain ⟨hlo_148, mat_106⟩ := projection_mem_weight_and_remainder_lower L h_arg_4514 intertwine_transformed_operator
      have mul_map_div_of_fixed : Ari_100 v (b ^ prime_weight_condition_4 * (b ^ prime_weight_threshold c prime_weight_condition_4 k * r)) (π *ᵥ e) :=
        h_loc_19987.exi_110 h_loc_4200 (hp0 _) (mul_nonneg (hp0 _) h0)
      have hj0 : j ≠ 0 := by omega
      have h_loc_19761 : v.ν ((j : K)⁻¹) ≤ b := valuation_inv_int_le_of_abs_le L v h_loc_2816 hj0 (abs_le.2 ⟨by omega, by omega⟩)
      set p := π *ᵥ e with h_loc_5588
      set y : complex_coordinate_condition n K := (j : K)⁻¹ • p with h_arg_2900
      have h_loc_17870 : (j : K) ≠ 0 := Int.cast_ne_zero.2 hj0
      have h_loc_10244 : (j : K) • y = p := by rw [h_arg_2900, smul_smul, mul_inv_cancel₀ h_loc_17870, one_smul]
      have hyw : y ∈ wt L (-h) j := (wt L (-h) j).smul_mem _ hlo_148
      have hyv : y ∈ V := V.smul_mem _ h_loc_17970
      have uniform_points_of_field_descent : y ∈ lo L (-h) (-1) := lower_bound_mono L (-h) (by omega) (weight_le_lower_order L (-h) j hyw)
      set bidegree_component_1 := prime_weight_threshold c prime_weight_condition_4 k
      set derivation_place_bound_1 : ℝ := b ^ (1 + prime_weight_condition_4 + bidegree_component_1) * r with h_le_1430
      have h_loc_8379 : Ari_100 v derivation_place_bound_1 y := by
        have := valuation_bound_smul v h_loc_19761 mul_map_div_of_fixed (by linarith)
        refine arithmetic_function_family_mono v this (le_of_eq ?_)
        rw [h_le_1430, pow_add, pow_add, pow_one]; ring
      have hN := ad_pow_eq_zero_of_lower_weight L hz uniform_points_of_field_descent
      let g : GL (Fin n) K := (IsNilpotent.isUnit_exp ⟨2 * c + 1, hN⟩).unit
      have hg : determinant_product_equations L y g := ⟨⟨2 * c + 1, hN⟩, IsUnit.unit_spec _⟩
      have hyh : ad L K y *ᵥ h = p := by
        rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap, ← Matrix.neg_mulVec, ← finite_scale_index.L.ad_neg_2, (mem_wt_iff_ad_mul_vec_eq_smul L).1 hyw, h_loc_10244]
      have hyp : ad L K y *ᵥ p = 0 := by rw [← h_loc_10244, mulVec_smul, finite_scale_index.L.ad_mul_vec_self_1, smul_zero]
      have hgh : (g.1 - 1) *ᵥ h = p := by rw [hg.2]; exact nilpotent_exp_sub_one_mul_vec hN (by omega) hyh hyp
      have h_loc_1208 : m - e ∈ lo L (-h) (-1) :=
        (lo L (-h) (-1)).sub_mem hm.2 (lower_bound_mono L (-h) (by omega) intertwine_transformed_operator)
      have hX : (g.1 - 1) *ᵥ (m - e) ∈ lo L (-h) (j - 1) := by
        rw [hg.2]
        refine exp_sub_one_mul_vec_mem hN (by omega) (W := lo L (-h) (-1)) (fun i x hx => ?_) h_loc_1208
        refine lower_bound_mono L (-h) ?_ (ad_pow_mem_shifted_filtration L (weight_le_lower_order L (-h) j hyw) (i + 1) hx)
        push_cast
        have : (0 : ℤ) ≤ i := by positivity
        nlinarith
      have h_loc_5661 : (g.1 - 1) *ᵥ (m - e) ∈ V := by
        rw [sub_mulVec, one_mulVec]
        have h_loc_23123 : m - e ∈ V := V.sub_mem hm.1 he1
        exact V.sub_mem (action_preserves_subspace L hV hz ⟨hyv, uniform_points_of_field_descent⟩ hg h_loc_23123) h_loc_23123
      set B : ℝ := b ^ (2 + prime_weight_condition_4 + bidegree_component_1) with hB
      have h_loc_13832 : derivation_place_bound_1 ≤ B := by
        rw [h_le_1430, hB, show 2 + prime_weight_condition_4 + bidegree_component_1 = (1 + prime_weight_condition_4 + bidegree_component_1) + 1 by ring, pow_succ]
        exact mul_le_mul_of_nonneg_left (by linarith) (hp0 _)
      have hgb : SeparatingLevelCoordinates v (b * B ^ (2 * c + 1) * derivation_place_bound_1) (g.1 - 1) := by
        rw [hg.2]
        exact truncated_exponential_coordinate_bound v hN (by omega) (adjoint_coordinate_bound L v h_loc_8379 (mul_nonneg (hp0 _) h0)) (mul_nonneg (hp0 _) h0)
          h_loc_13832 (hp _) (by linarith) (fun i hi => valuation_inv_factorial_le L v h_loc_2816 (by omega))
      have h_loc_9405 : Ari_100 v (b ^ bidegree_component_1 * r) (m - e) :=
        bounded_family_sub v (arithmetic_function_family_mono v h_loc_16964 (by nlinarith [hp bidegree_component_1])) h_loc_4200
      have h_le_6741 := hgb.exi_110 h_loc_9405 (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by rw [hB]; exact hp0 _) _))
        (mul_nonneg (hp0 _) h0)) (mul_nonneg (hp0 _) h0)
      set F := affine_iteration_step c prime_weight_condition_4 bidegree_component_1 with h_loc_13165
      have evr_100 : b ^ bidegree_component_1 * r ≤ b ^ F * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (hF _)) h0
      have blm_100 : b ^ prime_weight_condition_4 * (b ^ bidegree_component_1 * r) ≤ b ^ F * r := by
        rw [← mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by rw [h_loc_13165]; unfold affine_iteration_step; omega)) h0
      have def_100 : b * B ^ (2 * c + 1) * derivation_place_bound_1 * (b ^ bidegree_component_1 * r) ≤ b ^ F * r := by
        have : b * B ^ (2 * c + 1) * derivation_place_bound_1 * (b ^ bidegree_component_1 * r) ≤ b * B ^ (2 * c + 1) * derivation_place_bound_1 * (b ^ bidegree_component_1 * b) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (hp0 _))
            (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by rw [hB]; exact hp0 _) _)) (mul_nonneg (hp0 _) h0))
        refine this.trans (le_of_eq ?_)
        rw [hB, h_le_1430, h_loc_13165]; unfold affine_iteration_step
        rw [← pow_mul]
        ring
      refine ⟨g :: s, e - p - (g.1 - 1) *ᵥ (m - e), by simp [hs1], ?_, ?_, ?_, ?_, ?_⟩
      · intro g' hg'
        rcases List.mem_cons.1 hg' with rfl | hg'
        · exact ⟨y, ⟨hyv, uniform_points_of_field_descent⟩, arithmetic_function_family_mono v h_loc_8379 (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hb (by have := h_loc_21879 k (by omega); omega)) h0), hg⟩
        · exact det_eq_weight_two_minor g' hg'
      · exact V.sub_mem (V.sub_mem he1 h_loc_17970) h_loc_5661
      · have e0 : (-((k + 1 : ℕ) : ℤ) - 1) = j - 1 := by rw [hj]; push_cast; ring
        rw [e0]
        exact (lo L (-h) (j - 1)).sub_mem mat_106 hX
      · rw [hDs]
        exact bounded_family_sub v (bounded_family_sub v (arithmetic_function_family_mono v h_loc_4200 evr_100) (arithmetic_function_family_mono v mul_map_div_of_fixed blm_100)) (arithmetic_function_family_mono v h_le_6741 def_100)
      · rw [List.prod_cons, Units.val_mul, ← mulVec_mulVec, h_lt_1240, mul_vec_eq_add_deviation,
          show h + m - e = h + (m - e) by abel, mulVec_add, hgh]
        abel
  obtain ⟨s, e, hs1, det_eq_weight_two_minor, -, intertwine_transformed_operator, -, h_lt_1240⟩ := inv c le_rfl
  rw [lower_filtration_eq_bot L hz (by omega : -(c : ℤ) - 1 < -c), Submodule.mem_bot] at intertwine_transformed_operator
  exact ⟨s, hs1, det_eq_weight_two_minor, by rw [h_lt_1240, intertwine_transformed_operator, sub_zero]⟩
end

theorem number_field_extension_of_intermediate_field (hG : exists_adjoint_weight_projector) (hE : polynomial_methods_intermediate_field_condition) : polynomial_scale_condition_1 := by
  intro c
  obtain ⟨prime_weight_condition_4, h_le_7729⟩ := hG c
  obtain ⟨extend_local_section, hCE⟩ := hE c
  refine ⟨max (1 + prime_weight_condition_4 + prime_weight_threshold c prime_weight_condition_4 c) ((2 * c + 3) * c), ?_⟩
  intro n L K _ _ v b h_loc_2816 V h r hz hh hV h_loc_5717 h0 hr
  have hb := one_le_relation_bound L v h_loc_2816
  have hz' := integral_matrix_realization_neg_1 L hz
  have analytic_polynomial_condition_94 : ∀ x ∈ V, ad L K (-h) *ᵥ x ∈ V := fun x hx => by
    rw [finite_scale_index.L.ad_neg_2, Matrix.neg_mulVec]; exact V.neg_mem (hV h h_loc_5717 x hx)
  have h_loc_11927 := h_le_7729 n L K v b h_loc_2816 (-h) hz' (arithmetic_family_neg_1 v hh)
  obtain ⟨h_loc_17460, -, -⟩ := hCE n L K v b h_loc_2816
  refine ⟨fun m hm h_loc_16964 => ?_, fun u hu => ?_⟩
  · obtain ⟨s, hs1, det_eq_weight_two_minor, h_le_7763⟩ := stable_subspace_filtration_estimate L v h_loc_2816 hV hz' analytic_polynomial_condition_94 h_loc_11927 h0 hr hm h_loc_16964
    exact ⟨s.prod, ⟨s, hs1.le, rfl, radius_condition_mono L v det_eq_weight_two_minor
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (le_max_left _ _)) h0)⟩, h_le_7763⟩
  obtain ⟨s, hs1, rfl, det_eq_weight_two_minor⟩ := hu
  have h_loc_2198 : matrix_list_bound L v V (-h) r s := det_eq_weight_two_minor
  have hinv : matrix_list_bound L v V (-h) r (s.map (·⁻¹)).reverse := admissible_list_reverse_inv L v h_loc_2198
  have hpi : s.prod⁻¹ = ((s.map (·⁻¹)).reverse).prod := List.prod_inv_reverse s
  refine ⟨list_prod_mem_arithmetic_subgroup L v h_loc_2198, ?_, ⟨(s.map (·⁻¹)).reverse, by simpa using hs1, hpi, hinv⟩, ?_,
    fun i y hy => product_sub_self_mem_lower_filtration L v hz' h_loc_2198 hy, ?_⟩
  · refine separating_level_coordinates_mono v (product_sub_one_coordinate_bound L v hz' h_loc_2816 h0 hr h_loc_2198) (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hb ((Nat.mul_le_mul_left _ hs1).trans (le_max_right _ _))) h0)
  · refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => list_prod_mul_vec_mem L v hV hz' h_loc_2198 hx) fun x hx => ?_
    refine Submodule.mem_map.2 ⟨(s.prod⁻¹).1 *ᵥ x, ?_, ?_⟩
    · rw [hpi]; exact list_prod_mul_vec_mem L v hV hz' hinv hx
    · rw [Matrix.mulVecLin_apply, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  · intro r' u' hu' he
    obtain ⟨s', -, rfl, hs'⟩ := hu'
    have hs'' : matrix_list_bound L v V (-h) r' s' := hs'
    have hw : s.prod⁻¹ * s'.prod = 1 := by
      have hmem : s.prod⁻¹ * s'.prod ∈ arithmetic_matrix_subgroup L K :=
        (arithmetic_matrix_subgroup L K).mul_mem ((arithmetic_matrix_subgroup L K).inv_mem (list_prod_mem_arithmetic_subgroup L v h_loc_2198)) (list_prod_mem_arithmetic_subgroup L v hs'')
      have hm : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L (s.prod⁻¹ * s'.prod).1 := ((Submonoid.mem_units_iff _ _).1 (h_loc_17460 hmem).1).1
      refine eq_one_of_fixes_grading_and_lowers L hz' hm ?_ ?_
      · rw [Matrix.mulVec_neg, Units.val_mul, ← mulVec_mulVec, ← he, mulVec_mulVec, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_mulVec]
      · intro i x hx
        have h1 := product_sub_self_mem_lower_filtration L v hz' hs'' hx
        have h2 : (s.prod⁻¹).1 *ᵥ x - x ∈ lo L (-h) (i - 1) := by rw [hpi]; exact product_sub_self_mem_lower_filtration L v hz' hinv hx
        have h3 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1) := by
          have h4 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) - (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1 - 1) := by
            rw [hpi]; exact product_sub_self_mem_lower_filtration L v hz' hinv h1
          have := (lo L (-h) (i - 1)).add_mem h1 (lower_bound_mono L (-h) (by omega) h4)
          simpa using this
        have e : (s.prod⁻¹ * s'.prod).1 *ᵥ x - x = (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) + ((s.prod⁻¹).1 *ᵥ x - x) := by
          rw [Units.val_mul, ← mulVec_mulVec, mulVec_sub]; abel
        rw [e]
        exact (lo L (-h) (i - 1)).add_mem h3 h2
    exact (inv_mul_eq_one.1 hw)

theorem number_field_subextension_criterion_1 : polynomial_scale_condition_1 := number_field_extension_of_intermediate_field number_field_extension_condition_holds_7 determinant_product_equations_of_nilpotent_ad

end finite_scale_index.finitary_prime_condition
