import Mathlib
import P.WittCoordinateLift_M25747
import P.MemCentralizerIffForallAdMulVecEqZero_M88245
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1
open Matrix

section
variable {n : ℕ} (L : IntegralLieBracket n) {R : Type} [Field R] [CharZero R]

theorem ad_neg (x : complex_coordinate_condition n R) : ad L R (-x) = -ad L R x := by
  simp only [ad, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

theorem ad_derivation_1 (y a b : complex_coordinate_condition n R) : ad L R y *ᵥ (ad L R a *ᵥ b) =
    ad L R a *ᵥ (ad L R y *ᵥ b) + ad L R (ad L R y *ᵥ a) *ᵥ b := by
  rw [ad_bracket_1, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel

theorem ad_sq_bracket_expansion (y : complex_coordinate_condition n R) (p q : complex_coordinate_condition n R)
    (hp : ad L R y *ᵥ (ad L R y *ᵥ p) = -p) (hq : ad L R y *ᵥ (ad L R y *ᵥ q) = -q) :
    ad L R y *ᵥ (ad L R y *ᵥ (ad L R p *ᵥ q)) =
      (-2 : R) • (ad L R p *ᵥ q) + (2 : R) • (ad L R (ad L R y *ᵥ p) *ᵥ (ad L R y *ᵥ q)) := by
  have d : ∀ a b, ad L R y *ᵥ (ad L R a *ᵥ b) = ad L R a *ᵥ (ad L R y *ᵥ b) + ad L R (ad L R y *ᵥ a) *ᵥ b :=
    fun a b => ad_derivation_1 L y a b
  rw [d p q, Matrix.mulVec_add, d p (ad L R y *ᵥ q), d (ad L R y *ᵥ p) q, hp, hq, ad_neg, Matrix.neg_mulVec,
    Matrix.mulVec_neg]
  module

theorem bracket_ad_eq_bracket (y : complex_coordinate_condition n R) (h3 : ad L R y ^ 3 = -ad L R y) (p q : complex_coordinate_condition n R)
    (hp : ad L R y *ᵥ (ad L R y *ᵥ p) = -p) (hq : ad L R y *ᵥ (ad L R y *ᵥ q) = -q) :
    ad L R (ad L R y *ᵥ p) *ᵥ (ad L R y *ᵥ q) = ad L R p *ᵥ q := by
  set A := ad L R y with hA
  set w := ad L R p *ᵥ q with hw
  have d : ∀ a b, A *ᵥ (ad L R a *ᵥ b) = ad L R a *ᵥ (A *ᵥ b) + ad L R (A *ᵥ a) *ᵥ b := fun a b => ad_derivation_1 L y a b
  have h1 : A *ᵥ w = ad L R p *ᵥ (A *ᵥ q) + ad L R (A *ᵥ p) *ᵥ q := d p q
  have h2 : A *ᵥ (A *ᵥ w) = (-2 : R) • w + (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q)) := by
    rw [h1, Matrix.mulVec_add, d p (A *ᵥ q), d (A *ᵥ p) q, hp, hq, ad_neg, Matrix.neg_mulVec, Matrix.mulVec_neg]
    module
  have h_loc_24669 : A *ᵥ (A *ᵥ (A *ᵥ w)) = -(A *ᵥ w) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show A * A * A = A ^ 3 by rw [pow_succ, pow_two], h3, Matrix.neg_mulVec]
  have h4 : A *ᵥ (A *ᵥ (A *ᵥ w)) = (-4 : R) • (A *ᵥ w) := by
    rw [h2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, d (A *ᵥ p) (A *ᵥ q), hp, hq, ad_neg,
      Matrix.neg_mulVec, Matrix.mulVec_neg, h1]
    module
  have h5 : A *ᵥ w = 0 := by
    have : (3 : R) • (A *ᵥ w) = 0 := by
      have e := h_loc_24669.symm.trans h4
      calc (3 : R) • (A *ᵥ w) = -(A *ᵥ w) - (-4 : R) • (A *ᵥ w) := by module
        _ = 0 := by rw [e, sub_self]
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have abv_100 : A *ᵥ (A *ᵥ w) = 0 := by rw [h5, Matrix.mulVec_zero]
  rw [abv_100] at h2
  have : (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q) - w) = 0 := by
    rw [smul_sub]
    calc (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q)) - (2 : R) • w = (-2 : R) • w + (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q)) := by module
      _ = 0 := h2.symm
  exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left (by norm_num))

theorem ad_reflection_preserves_bracket (y : complex_coordinate_condition n R) (h3 : ad L R y ^ 3 = -ad L R y) (u v : complex_coordinate_condition n R) :
    (1 + (2 : R) • ad L R y ^ 2) *ᵥ (ad L R u *ᵥ v) =
      ad L R ((1 + (2 : R) • ad L R y ^ 2) *ᵥ u) *ᵥ ((1 + (2 : R) • ad L R y ^ 2) *ᵥ v) := by
  set A := ad L R y with hA
  have exists_rational_intertwiner_of_weight_vanishing : ∀ x, (1 + (2 : R) • A ^ 2) *ᵥ x = x + (2 : R) • (A *ᵥ (A *ᵥ x)) := by
    intro x
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]
  have a3 : ∀ x, A *ᵥ (A *ᵥ (A *ᵥ x)) = -(A *ᵥ x) := by
    intro x
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show A * A * A = A ^ 3 by rw [pow_succ, pow_two], h3, Matrix.neg_mulVec]
  have d : ∀ a b, A *ᵥ (ad L R a *ᵥ b) = ad L R a *ᵥ (A *ᵥ b) + ad L R (A *ᵥ a) *ᵥ b := fun a b => ad_derivation_1 L y a b
  set u0 := u + A *ᵥ (A *ᵥ u)
  set u1 := -(A *ᵥ (A *ᵥ u))
  set v0 := v + A *ᵥ (A *ᵥ v)
  set v1 := -(A *ᵥ (A *ᵥ v))
  have hu : u = u0 + u1 := by simp [u0, u1]
  have wed_100 : v = v0 + v1 := by simp [v0, v1]
  have hu0 : A *ᵥ u0 = 0 := by simp only [u0, Matrix.mulVec_add, a3, add_neg_cancel]
  have height_cons_one_le_sum : A *ᵥ v0 = 0 := by simp only [v0, Matrix.mulVec_add, a3, add_neg_cancel]
  have hu1 : A *ᵥ (A *ᵥ u1) = -u1 := by simp only [u1, Matrix.mulVec_neg, a3, neg_neg]
  have hv1 : A *ᵥ (A *ᵥ v1) = -v1 := by simp only [v1, Matrix.mulVec_neg, a3, neg_neg]
  have local_condition_of_not_dvd : (1 + (2 : R) • A ^ 2) *ᵥ u = u0 - u1 := by rw [exists_rational_intertwiner_of_weight_vanishing]; simp only [u0, u1]; module
  have valuation_bound_weighted_family : (1 + (2 : R) • A ^ 2) *ᵥ v = v0 - v1 := by rw [exists_rational_intertwiner_of_weight_vanishing]; simp only [v0, v1]; module
  have k := bracket_ad_eq_bracket L y h3 u1 v1 hu1 hv1
  have z0 : ad L R (0 : complex_coordinate_condition n R) = 0 := by simp [ad]
  have symplectic_entry_eq_dot_product : A *ᵥ (A *ᵥ (ad L R u0 *ᵥ v0)) = 0 := by rw [d u0 v0, hu0, height_cons_one_le_sum, z0, Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero, Matrix.mulVec_zero]
  have h_loc_17818 : A *ᵥ (A *ᵥ (ad L R u0 *ᵥ v1)) = -(ad L R u0 *ᵥ v1) := by
    rw [d u0 v1, hu0, z0, Matrix.zero_mulVec, add_zero, d u0 (A *ᵥ v1), hu0, z0, Matrix.zero_mulVec, add_zero, hv1,
      Matrix.mulVec_neg]
  have frame_sub_ne_zero : A *ᵥ (A *ᵥ (ad L R u1 *ᵥ v0)) = -(ad L R u1 *ᵥ v0) := by
    rw [d u1 v0, height_cons_one_le_sum, Matrix.mulVec_zero, zero_add, d (A *ᵥ u1) v0, height_cons_one_le_sum, Matrix.mulVec_zero, zero_add, hu1, ad_neg,
      Matrix.neg_mulVec]
  have h_loc_8636 : A *ᵥ (A *ᵥ (ad L R u1 *ᵥ v1)) = 0 := by
    have e := ad_sq_bracket_expansion L y u1 v1 hu1 hv1
    rw [k] at e
    rw [e]
    module
  have h_loc_19016 : ∀ a b c e : complex_coordinate_condition n R, ad L R (a + b) *ᵥ (c + e) =
      ad L R a *ᵥ c + ad L R a *ᵥ e + ad L R b *ᵥ c + ad L R b *ᵥ e := by
    intro a b c e
    rw [ad_add_8, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add]
    abel
  have hbs : ∀ a b c e : complex_coordinate_condition n R, ad L R (a - b) *ᵥ (c - e) =
      ad L R a *ᵥ c - ad L R a *ᵥ e - ad L R b *ᵥ c + ad L R b *ᵥ e := by
    intro a b c e
    rw [sub_eq_add_neg, sub_eq_add_neg, h_loc_19016, ad_neg, Matrix.neg_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg,
      Matrix.mulVec_neg]
    abel
  have L1 : ad L R u *ᵥ v = ad L R u0 *ᵥ v0 + ad L R u0 *ᵥ v1 + ad L R u1 *ᵥ v0 + ad L R u1 *ᵥ v1 := by
    rw [← h_loc_19016, ← hu, ← wed_100]
  rw [local_condition_of_not_dvd, valuation_bound_weighted_family, hbs, exists_rational_intertwiner_of_weight_vanishing, L1]
  simp only [Matrix.mulVec_add]
  rw [symplectic_entry_eq_dot_product, h_loc_17818, frame_sub_ne_zero, h_loc_8636]
  module
end

theorem trace_mul_commutator_eq_zero {n : ℕ} (X U sequence_index_bound translation_domain_condition : transform_compatible n ℂ) (h_le_5808 : X * U = U * X) (h_loc_12064 : X * sequence_index_bound = sequence_index_bound * X) (h_loc_12483 : U * translation_domain_condition = translation_domain_condition * U) :
    ((X * translation_domain_condition - translation_domain_condition * X) * (U * sequence_index_bound - sequence_index_bound * U)).trace = 0 := by
  have e1 : (X * translation_domain_condition * sequence_index_bound * U).trace = (X * translation_domain_condition * U * sequence_index_bound).trace := by
    rw [Matrix.trace_mul_comm (X * translation_domain_condition * sequence_index_bound) U]
    rw [show U * (X * translation_domain_condition * sequence_index_bound) = X * translation_domain_condition * U * sequence_index_bound by
      rw [← mul_assoc, ← mul_assoc, ← h_le_5808, mul_assoc X U translation_domain_condition, h_loc_12483, ← mul_assoc]]
  have e2 : (translation_domain_condition * X * sequence_index_bound * U).trace = (translation_domain_condition * X * U * sequence_index_bound).trace := by
    rw [Matrix.trace_mul_comm (translation_domain_condition * X * sequence_index_bound) U]
    rw [show U * (translation_domain_condition * X * sequence_index_bound) = translation_domain_condition * X * U * sequence_index_bound by
      rw [← mul_assoc, ← mul_assoc, h_loc_12483, mul_assoc translation_domain_condition U X, ← h_le_5808, ← mul_assoc]]
  simp only [mul_sub, sub_mul, Matrix.trace_sub, ← mul_assoc]
  rw [e1, e2]
  ring

section
variable (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ)

theorem ad_complexification_eq_map (x : complex_coordinate_condition D.n ℝ) : ad D.L ℂ (block_mem_lie_algebra_iff x) = (ad D.L ℝ x).map Complex.ofRealHom := by
  ext i j
  simp [ad, block_mem_lie_algebra_iff, Matrix.sum_apply]

theorem complex_filtration_eq_map_real : scaled_mul_mem_filtration D.L ℂ = (scaled_mul_mem_filtration D.L ℝ).map Complex.ofRealHom := by
  ext i j
  simp [scaled_mul_mem_filtration]

theorem ad_complexification_cube_eq_neg (hy : y ∈ D.X) : ad D.L ℂ (block_mem_lie_algebra_iff y) ^ 3 = -ad D.L ℂ (block_mem_lie_algebra_iff y) := by
  obtain ⟨h3, -⟩ : y ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ hy
  rw [ad_complexification_eq_map, ← Matrix.map_pow, h3, Matrix.map_neg _ (map_neg Complex.ofRealHom)]

def complex_transformation_matrix : transform_compatible D.n ℂ := 1 + (2 : ℂ) • ad D.L ℂ (block_mem_lie_algebra_iff y) ^ 2

def complex_coordinate_transform (x : complex_coordinate_condition D.n ℂ) : complex_coordinate_condition D.n ℂ := -(complex_transformation_matrix D y *ᵥ star x)

theorem real_ad_square_complexification : complex_transformation_matrix D y = (1 + (2 : ℝ) • ad D.L ℝ y ^ 2).map Complex.ofRealHom := by
  unfold complex_transformation_matrix
  rw [ad_complexification_eq_map]
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h, pow_two, Matrix.mul_apply]

theorem star_real_matrix_mul_vec_1 (M : transform_compatible D.n ℝ) (x : complex_coordinate_condition D.n ℂ) :
    star (M.map Complex.ofRealHom *ᵥ x) = M.map Complex.ofRealHom *ᵥ star x := by
  ext i
  simp [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]

theorem star_ad_mul_vec (x z : complex_coordinate_condition D.n ℂ) : star (ad D.L ℂ x *ᵥ z) = ad D.L ℂ (star x) *ᵥ star z := by
  ext k
  simp [Matrix.mulVec, dotProduct, ad_apply_1, Pi.star_apply, star_sum, star_mul', Complex.star_def]

theorem complex_ad_square_action (x : complex_coordinate_condition D.n ℂ) :
    complex_transformation_matrix D y *ᵥ x = x + (2 : ℂ) • (ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ (ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ x)) := by
  unfold complex_transformation_matrix
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]

theorem star_ad_eq_neg (hy : y ∈ D.X) (x : complex_coordinate_condition D.n ℂ) :
    ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ (ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ (ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ x)) = -(ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    show ad D.L ℂ (block_mem_lie_algebra_iff y) * ad D.L ℂ (block_mem_lie_algebra_iff y) * ad D.L ℂ (block_mem_lie_algebra_iff y) = ad D.L ℂ (block_mem_lie_algebra_iff y) ^ 3 by rw [pow_succ, pow_two],
    ad_complexification_cube_eq_neg D y hy, Matrix.neg_mulVec]

theorem matrix_transform_involutive (hy : y ∈ D.X) (x : complex_coordinate_condition D.n ℂ) : complex_transformation_matrix D y *ᵥ (complex_transformation_matrix D y *ᵥ x) = x := by
  rw [complex_ad_square_action D y x, complex_ad_square_action, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    star_ad_eq_neg D y hy (ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ x)]
  module

theorem coordinate_transform_involutive_2 (hy : y ∈ D.X) (x : complex_coordinate_condition D.n ℂ) : complex_coordinate_transform D y (complex_coordinate_transform D y x) = x := by
  unfold complex_coordinate_transform
  rw [star_neg, real_ad_square_complexification, star_real_matrix_mul_vec_1, star_star, ← real_ad_square_complexification, Matrix.mulVec_neg, neg_neg, matrix_transform_involutive D y hy]

theorem coordinate_transform_preserves_bracket (hy : y ∈ D.X) (x z : complex_coordinate_condition D.n ℂ) :
    complex_coordinate_transform D y (ad D.L ℂ x *ᵥ z) = ad D.L ℂ (complex_coordinate_transform D y z) *ᵥ complex_coordinate_transform D y x := by
  unfold complex_coordinate_transform
  rw [star_ad_mul_vec]
  unfold complex_transformation_matrix
  rw [ad_reflection_preserves_bracket D.L (block_mem_lie_algebra_iff y) (ad_complexification_cube_eq_neg D y hy), ad_neg, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]
  conv_rhs => rw [ad_mul_vec_skew_1]

theorem hermitian_form_eq_real_add_imaginary (P : transform_compatible D.n ℝ) (x : complex_coordinate_condition D.n ℂ) : (x ⬝ᵥ P.map Complex.ofRealHom *ᵥ star x).re =
    (fun i => (x i).re) ⬝ᵥ P *ᵥ (fun i => (x i).re) + (fun i => (x i).im) ⬝ᵥ P *ᵥ (fun i => (x i).im) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, Pi.star_apply, Complex.star_def]
  try ring

theorem filtration_mul_transform_ne_zero (hy : y ∈ D.X) (x : complex_coordinate_condition D.n ℂ) (hx : x ≠ 0) : x ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ complex_coordinate_transform D y x ≠ 0 := by
  obtain ⟨-, hpd⟩ : y ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ hy
  set P := -(scaled_mul_mem_filtration D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)) with hP
  have e : x ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ complex_coordinate_transform D y x = x ⬝ᵥ P.map Complex.ofRealHom *ᵥ star x := by
    unfold complex_coordinate_transform
    rw [real_ad_square_complexification, complex_filtration_eq_map_real, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.map_mul, hP, Matrix.map_neg _ (map_neg Complex.ofRealHom),
      Matrix.neg_mulVec]
  rw [e]
  intro h0
  have twisted_real_part_cosine_bound := congrArg Complex.re h0
  rw [hermitian_form_eq_real_add_imaginary, Complex.zero_re] at twisted_real_part_cosine_bound
  have q : ∀ v : complex_coordinate_condition D.n ℝ, 0 ≤ v ⬝ᵥ P *ᵥ v := by
    intro v
    by_cases wed_100 : v = 0
    · simp [wed_100]
    · have := hpd.dotProduct_mulVec_pos wed_100
      rw [star_trivial] at this
      exact this.le
  have hab : (fun i => (x i).re) ≠ 0 ∨ (fun i => (x i).im) ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hx
    funext i
    exact Complex.ext (by simpa using congrFun hc.1 i) (by simpa using congrFun hc.2 i)
  rcases hab with ha | hb
  · have := hpd.dotProduct_mulVec_pos ha
    rw [star_trivial] at this
    linarith [q (fun i => (x i).im)]
  · have := hpd.dotProduct_mulVec_pos hb
    rw [star_trivial] at this
    linarith [q (fun i => (x i).re)]

theorem complexification_ad_mul_vec_1 (x : complex_coordinate_condition D.n ℝ) : ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ block_mem_lie_algebra_iff x = block_mem_lie_algebra_iff (ad D.L ℝ y *ᵥ x) := by
  ext k
  simp [block_mem_lie_algebra_iff, Matrix.mulVec, dotProduct, ad_apply_1]

theorem complexification_mem_span_1 (V : RootCorootAxioms D.n) : ∀ x ∈ derivation_residue_set V, block_mem_lie_algebra_iff x ∈ exists_uniform_bound_of_small_sq_integral V := by
  intro x hx
  unfold derivation_residue_set at hx
  induction hx using Submodule.span_induction with
  | mem w hw => obtain ⟨v, wed_100, rfl⟩ := hw; exact Submodule.subset_span ⟨v, wed_100, rfl⟩
  | zero => rw [show block_mem_lie_algebra_iff (0 : complex_coordinate_condition D.n ℝ) = 0 by ext; simp [block_mem_lie_algebra_iff]]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [show block_mem_lie_algebra_iff (a + b) = block_mem_lie_algebra_iff a + block_mem_lie_algebra_iff b by ext; simp [block_mem_lie_algebra_iff]]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [show block_mem_lie_algebra_iff (r • a) = (r : ℂ) • block_mem_lie_algebra_iff a by ext; simp [block_mem_lie_algebra_iff]]; exact Submodule.smul_mem _ _ ha

theorem coordinate_transform_mem_span (hy : y ∈ D.X) (V : RootCorootAxioms D.n) (hV : ∀ x ∈ derivation_residue_set V, ad D.L ℝ y *ᵥ x ∈ derivation_residue_set V) :
    ∀ w ∈ exists_uniform_bound_of_small_sq_integral V, complex_coordinate_transform D y w ∈ exists_uniform_bound_of_small_sq_integral V := by
  have hA : ∀ w ∈ exists_uniform_bound_of_small_sq_integral V, ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ w ∈ exists_uniform_bound_of_small_sq_integral V := by
    intro w hw
    unfold exists_uniform_bound_of_small_sq_integral at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, wed_100, rfl⟩ := hw
      rw [complexification_ad_mul_vec_1]
      exact complexification_mem_span_1 D V _ (hV _ (Submodule.subset_span ⟨v, wed_100, rfl⟩))
    | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c ha
  have hs : ∀ w ∈ exists_uniform_bound_of_small_sq_integral V, star w ∈ exists_uniform_bound_of_small_sq_integral V := by
    intro w hw
    unfold exists_uniform_bound_of_small_sq_integral at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, wed_100, rfl⟩ := hw
      rw [show star (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field v)) = block_mem_lie_algebra_iff (cartier_operator_of_perfect_field v) by ext; simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]]
      exact Submodule.subset_span ⟨v, wed_100, rfl⟩
    | zero => rw [star_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [star_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [star_smul]; exact Submodule.smul_mem _ _ ha
  intro w hw
  unfold complex_coordinate_transform
  rw [complex_ad_square_action]
  exact Submodule.neg_mem _ (Submodule.add_mem _ (hs w hw) (Submodule.smul_mem _ _ (hA _ (hA _ (hs w hw)))))

theorem exists_bracket_in_span (V : RootCorootAxioms D.n) (hp : V ≤ D.aev_100 V) :
    exists_uniform_bound_of_small_sq_integral V ≤ Submodule.span ℂ {z | ∃ b ∈ exists_uniform_bound_of_small_sq_integral V, ∃ b' ∈ exists_uniform_bound_of_small_sq_integral V, z = ad D.L ℂ b *ᵥ b'} := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v, wed_100, rfl⟩
  have h := hp wed_100
  clear wed_100
  unfold IsHypersurfacePresentation.aev_100 at h
  induction h using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, hx, x', hx', rfl⟩ := hw
    exact Submodule.subset_span ⟨_, Submodule.subset_span ⟨x, hx, rfl⟩, _, Submodule.subset_span ⟨x', hx', rfl⟩,
      (complexification_ad_mul_vec D.L x x').symm⟩
  | zero =>
    show block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (0 : complex_coordinate_condition D.n ℚ)) ∈ _
    rw [show block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (0 : complex_coordinate_condition D.n ℚ)) = 0 by ext; simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field]]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    show block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (a + b)) ∈ _
    rw [show block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (a + b)) = block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a) + block_mem_lie_algebra_iff (cartier_operator_of_perfect_field b) by ext; simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field]]; exact Submodule.add_mem _ ha hb
  | smul q a _ ha =>
    show block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (q • a)) ∈ _
    rw [show block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (q • a)) = (q : ℂ) • block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a) by ext; simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field]]; exact Submodule.smul_mem _ _ ha
end

theorem matrix_independence_criterion_4 : invariant_subspace_vanishing_of_ad_stable := by
  intro D y hy V hsub hst h_loc_14232 _ I hI local_valuation_transfer_of_variable_family hab
  have z0 : ad D.L ℂ (0 : complex_coordinate_condition D.n ℂ) = 0 := by simp [ad]
  have open_subset_ball := coordinate_transform_mem_span D y hy V hst
  have h_mem_2498 : ∀ c ∈ exists_uniform_bound_of_small_sq_integral V, ∀ b ∈ I, ad D.L ℂ c *ᵥ b ∈ I := fun c hc b hb => local_valuation_transfer_of_variable_family c hc b hb
  have norm_bound_operator_action : ∀ a ∈ I, ∀ b ∈ I, ad D.L ℂ a *ᵥ b = 0 := fun a ha b hb => hab a ha b hb
  have pos : ∀ x, x ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ complex_coordinate_transform D y x = 0 → x = 0 := fun x h => by
    by_contra hx
    exact filtration_mul_transform_ne_zero D y hy x hx h
  have comm : ∀ a b : complex_coordinate_condition D.n ℂ, ad D.L ℂ a *ᵥ b = 0 → ad D.L ℂ a * ad D.L ℂ b = ad D.L ℂ b * ad D.L ℂ a := by
    intro a b h
    have := congrArg (ad D.L ℂ) h
    rw [ad_bracket_1, z0] at this
    exact sub_eq_zero.mp this
  have s1 : ∀ a ∈ I, ad D.L ℂ a *ᵥ complex_coordinate_transform D y a = 0 := by
    intro a ha
    have hz : ad D.L ℂ a *ᵥ complex_coordinate_transform D y a ∈ I := by
      rw [ad_mul_vec_skew_1]
      exact I.neg_mem (h_mem_2498 _ (open_subset_ball a (hI ha)) a ha)
    have h_loc_19604 : complex_coordinate_transform D y (ad D.L ℂ a *ᵥ complex_coordinate_transform D y a) = ad D.L ℂ a *ᵥ complex_coordinate_transform D y a := by
      rw [coordinate_transform_preserves_bracket D y hy, coordinate_transform_involutive_2 D y hy]
    apply pos
    rw [h_loc_19604, killing_form_invariant, norm_bound_operator_action _ hz a ha]
    simp
  have s2 : ∀ a ∈ I, ∀ b ∈ exists_uniform_bound_of_small_sq_integral V, ad D.L ℂ b *ᵥ a = 0 := by
    intro a ha b hb
    have hu : ad D.L ℂ b *ᵥ a ∈ I := h_mem_2498 b hb a ha
    generalize hu' : ad D.L ℂ b *ᵥ a = u at hu
    have hW : ad D.L ℂ a *ᵥ complex_coordinate_transform D y u = 0 := by
      apply pos
      rw [coordinate_transform_preserves_bracket D y hy a (complex_coordinate_transform D y u), coordinate_transform_involutive_2 D y hy u, killing_form_eq_trace_1, ad_bracket_1, ad_bracket_1]
      exact trace_mul_commutator_eq_zero _ _ _ _ (comm _ _ (norm_bound_operator_action a ha _ hu)) (comm _ _ (s1 a ha)) (comm _ _ (s1 _ hu))
    apply pos
    rw [← hu', ← killing_form_invariant, hu', hW]
    simp
  have mul_vec_eq_zero_of_det_ne_zero : ∀ a ∈ I, a = 0 := by
    intro a ha
    have hc : ∀ b' ∈ exists_uniform_bound_of_small_sq_integral V, ad D.L ℂ b' *ᵥ complex_coordinate_transform D y a = 0 := by
      intro b' hb'
      have h1 : complex_coordinate_transform D y (ad D.L ℂ b' *ᵥ complex_coordinate_transform D y a) = 0 := by
        rw [coordinate_transform_preserves_bracket D y hy, coordinate_transform_involutive_2 D y hy, ad_mul_vec_skew_1, s2 a ha _ (open_subset_ball b' hb'), neg_zero]
      have := congrArg (complex_coordinate_transform D y) h1
      rwa [coordinate_transform_involutive_2 D y hy, show complex_coordinate_transform D y 0 = 0 by simp [complex_coordinate_transform]] at this
    have key : ∀ w ∈ Submodule.span ℂ {z | ∃ b ∈ exists_uniform_bound_of_small_sq_integral V, ∃ b' ∈ exists_uniform_bound_of_small_sq_integral V, z = ad D.L ℂ b *ᵥ b'},
        w ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ complex_coordinate_transform D y a = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨b, hb, b', hb', rfl⟩ := hw
        rw [← killing_form_invariant, hc b' hb']
        simp
      | zero => simp
      | add u v _ _ hu wed_100 => rw [add_dotProduct, hu, wed_100, add_zero]
      | smul c u _ hu => rw [smul_dotProduct, hu, smul_zero]
    exact pos a (key a (exists_bracket_in_span D V h_loc_14232 (hI ha)))
  rw [eq_bot_iff]
  intro a ha
  exact (Submodule.mem_bot ℂ).mpr (mul_vec_eq_zero_of_det_ne_zero a ha)

theorem analytic_matrix_of_linear_independence (hz : span_of_bounded_integral_adjoint_realizations) (he : linear_representation_condition) : analytic_matrix_condition_2 := analytic_matrix_of_independence hz he matrix_independence_criterion_4

end finite_scale_index.BinaryPolynomial_1
