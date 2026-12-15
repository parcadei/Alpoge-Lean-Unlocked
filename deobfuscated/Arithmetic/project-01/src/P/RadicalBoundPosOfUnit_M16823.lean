import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.ExistsEmbeddingTensorRetraction_M89577
import P.WeightedNormMulLe_M65134
import P.RadicalBoundPosOfUnit_M47531

noncomputable section

open Metric

namespace w_arith.Hyperbolic_1.PolynomialCones

open MultivariatePolynomialMeasure PolynomialSpaceCoordinates

variable {N n R : ℕ}

private theorem norm_sq_eq_re_star_dot (v : Space_1 n) : exists_bounded_radical_certificate v = (star v ⬝ᵥ v).re := by
  simp only [exists_bounded_radical_certificate, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem star_dot_self_eq (v : Space_1 N) : star v ⬝ᵥ v = (exists_bounded_radical_certificate v : ℂ) := by
  simp only [exists_bounded_radical_certificate, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem radical_bound_pos_of_unit {y : Space_1 N} (hy : y ≠ 0) : 0 < exists_bounded_radical_certificate y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

private theorem norm_sq_mul_vec_eq_gram (M : Matrix (Fin n) (Fin n) ℂ) (w : Space_1 n) :
    exists_bounded_radical_certificate (M.mulVec w) = exists_hermitian_quadratic_potential (M.conjTranspose * M) w := by
  rw [norm_sq_eq_re_star_dot, exists_hermitian_quadratic_potential, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star w) M.conjTranspose,
    ← Matrix.star_mulVec]

private theorem hermitian_potential_congruence (s : Matrix (Fin R) (Fin n) ℂ) (c : Matrix (Fin R) (Fin R) ℂ)
    (w : Space_1 n) : exists_hermitian_quadratic_potential (s.conjTranspose * c * s) w = exists_hermitian_quadratic_potential c (s.mulVec w) := by
  simp only [exists_hermitian_quadratic_potential]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star w) s.conjTranspose,
    ← Matrix.star_mulVec]

private theorem orthogonal_projection_coord (y V : Space_1 N) (l : Fin N) :
    coordinate_transform_2 y l ⬝ᵥ V = V l - y l * ((star y ⬝ᵥ V) / (exists_bounded_radical_certificate y : ℂ)) := by
  simp only [coordinate_transform_2, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.star_apply, Finset.mul_sum, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem coordinate_transform_dot_self {y : Space_1 N} (hy : y ≠ 0) (l : Fin N) : coordinate_transform_2 y l ⬝ᵥ y = 0 := by
  have hm : (exists_bounded_radical_certificate y : ℂ) ≠ 0 := by exact_mod_cast (radical_bound_pos_of_unit hy).ne'
  rw [orthogonal_projection_coord, star_dot_self_eq, div_self hm, mul_one, sub_self]

private theorem fiber_integral_sum_eq_norm_sq {y : Space_1 N} (hy : y ≠ 0) (V : Space_1 N) :
    measurable_fiber_integral_sum y V = (∑ l, ‖coordinate_transform_2 y l ⬝ᵥ V‖ ^ 2) / exists_bounded_radical_certificate y := by
  have hm := radical_bound_pos_of_unit hy
  have parabolic_automorphism_and_mul_inv : (exists_bounded_radical_certificate y : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have key : ((∑ l, ‖coordinate_transform_2 y l ⬝ᵥ V‖ ^ 2 : ℝ) : ℂ) =
      (exists_bounded_radical_certificate V : ℂ) - (‖star y ⬝ᵥ V‖ ^ 2 : ℝ) / (exists_bounded_radical_certificate y : ℂ) := by
    rw [← star_dot_self_eq V]
    push_cast
    simp_rw [orthogonal_projection_coord, ← Complex.conj_mul', map_sub, map_mul, map_div₀, Complex.conj_ofReal]
    set p := star y ⬝ᵥ V
    have hp : ∑ l, starRingEnd ℂ (y l) * V l = p := rfl
    have hp' : ∑ l, starRingEnd ℂ (V l) * y l = starRingEnd ℂ p := by
      simp [p, dotProduct, map_sum, mul_comm]
    have hy2 : ∑ l, starRingEnd ℂ (y l) * y l = (exists_bounded_radical_certificate y : ℂ) := star_dot_self_eq y
    have e1 : ∀ l, (starRingEnd ℂ (V l) - starRingEnd ℂ (y l) * (starRingEnd ℂ p / (exists_bounded_radical_certificate y : ℂ))) *
        (V l - y l * (p / (exists_bounded_radical_certificate y : ℂ))) = starRingEnd ℂ (V l) * V l
          - (starRingEnd ℂ p / (exists_bounded_radical_certificate y : ℂ)) * (starRingEnd ℂ (y l) * V l)
          - (p / (exists_bounded_radical_certificate y : ℂ)) * (starRingEnd ℂ (V l) * y l)
          + (starRingEnd ℂ p / (exists_bounded_radical_certificate y : ℂ)) * (p / (exists_bounded_radical_certificate y : ℂ)) * (starRingEnd ℂ (y l) * y l) := fun l => by ring
    simp_rw [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, hp', hy2]
    have intermediate_field_valuation_condition_holds_3 : ∑ l, starRingEnd ℂ (V l) * V l = star V ⬝ᵥ V := rfl
    rw [intermediate_field_valuation_condition_holds_3]
    field_simp
    ring
  have commutator_of_weight_vector : (∑ l, ‖coordinate_transform_2 y l ⬝ᵥ V‖ ^ 2 : ℝ) = exists_bounded_radical_certificate V - ‖star y ⬝ᵥ V‖ ^ 2 / exists_bounded_radical_certificate y := by
    exact_mod_cast key
  rw [commutator_of_weight_vector, measurable_fiber_integral_sum]
  field_simp

private theorem cone_opposite_map_estimate (h_loc_18719 : analytic_section_differentiability_condition) {C : Cone N n} {X : ℂ → Space_1 N} {B : ℂ → Fin n → Space_1 N}
    {L : ℂ → Fin (n + 1) → Space_1 N} (hX : C.rational_derivation_coordinate_condition_1 X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    {V : Space_1 N} (hV : C.HomogeneousOppositeMap (X z) V) :
    V = ∑ a, (L z a ⬝ᵥ V) • (Fin.cons (X z) (B z) : Fin (n + 1) → Space_1 N) a := by
  obtain ⟨hF, h_loc_16134⟩ := hX z hz
  have hlo_136 := ((h_loc_18719 N n C).2.2 (X z) hF.1).2.2.1 _ hF V hV
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hlo_136
  have hL : ∀ a, L z a ⬝ᵥ V = μ a := by
    intro a
    rw [← hμ, dotProduct_sum]
    simp_rw [dotProduct_smul, h_loc_16134, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  simp_rw [hL]
  exact hμ.symm

private theorem analytic_frame_of_local_data (h_loc_18719 : analytic_section_differentiability_condition) {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ i, C.HomogeneousOppositeMap y fun l => MvPolynomial.eval y (σ i l))
    {X : ℂ → Space_1 N} {B : ℂ → Fin n → Space_1 N} {L : ℂ → Fin (n + 1) → Space_1 N} (hX : C.rational_derivation_coordinate_condition_1 X B L)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {ξ : Space_1 N} (hξ : ξ ⬝ᵥ X z = 0) :
    (fun i => ξ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) =
      (exists_embedding_tensor_retraction σ L X z).mulVec fun a => ξ ⬝ᵥ B z a := by
  funext i
  show _ = ∑ a, exists_embedding_tensor_retraction σ L X z i a * (ξ ⬝ᵥ B z a)
  conv_lhs => rw [cone_opposite_map_estimate h_loc_18719 hX hz (hσ _ (hX z hz).1.1 i)]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, exists_embedding_tensor_retraction, Matrix.of_apply]
  rw [dotProduct_add, dotProduct_smul, hξ, smul_zero, zero_add, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

private theorem dot_frame_eq_matrix_mul_vec (U : ℂ → Fin n → Fin n → ℂ) (B : ℂ → Fin n → Space_1 N) (z : ℂ) (ξ : Space_1 N) :
    (fun j => ξ ⬝ᵥ frame_index_map U B z j) = (Matrix.of (U z)).mulVec fun a => ξ ⬝ᵥ B z a := by
  funext j
  show _ = ∑ a, U z j a * (ξ ⬝ᵥ B z a)
  simp only [frame_index_map, dotProduct_sum, dotProduct_smul, smul_eq_mul]

private theorem coordinate_matrix_norm_estimate {X : ℂ → Space_1 N} {z : ℂ} (h_loc_24386 : X z ≠ 0) (U : ℂ → Fin n → Fin n → ℂ)
    (B : ℂ → Fin n → Space_1 N) :
    ∑ j, measurable_fiber_integral_sum (X z) (frame_index_map U B z j) =
      (∑ l, exists_bounded_radical_certificate ((Matrix.of (U z)).mulVec fun a => coordinate_transform_2 (X z) l ⬝ᵥ B z a)) / exists_bounded_radical_certificate (X z) := by
  simp_rw [fiber_integral_sum_eq_norm_sq h_loc_24386, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← dot_frame_eq_matrix_mul_vec]
  rfl

private theorem cone_polynomial_frame_analytic (h_loc_18719 : analytic_section_differentiability_condition) {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (hσ : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ i, C.HomogeneousOppositeMap y fun l => MvPolynomial.eval y (σ i l))
    {X : ℂ → Space_1 N} {B : ℂ → Fin n → Space_1 N} {L : ℂ → Fin (n + 1) → Space_1 N} (hX : C.rational_derivation_coordinate_condition_1 X B L)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (l : Fin N) :
    exists_hermitian_quadratic_potential (Matrix.of (polynomial_pairing_matrix σ c L X z)) (fun a => coordinate_transform_2 (X z) l ⬝ᵥ B z a) =
      exists_hermitian_quadratic_potential (eval_polynomial_matrix c (X z)) fun i => coordinate_transform_2 (X z) l ⬝ᵥ fun k => MvPolynomial.eval (X z) (σ i k) := by
  rw [analytic_frame_of_local_data h_loc_18719 hσ hX hz (coordinate_transform_dot_self (hX z hz).1.1.1 l)]
  exact hermitian_potential_congruence _ _ _

theorem cone_polynomial_coordinate_estimate {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (hσ : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ i, C.HomogeneousOppositeMap y fun l => MvPolynomial.eval y (σ i l))
    (h_loc_18719 : analytic_section_differentiability_condition) {X : ℂ → Space_1 N} {B : ℂ → Fin n → Space_1 N} {L : ℂ → Fin (n + 1) → Space_1 N}
    (hX : C.rational_derivation_coordinate_condition_1 X B L) {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {β : ℕ}
    (hle : ∀ w, exists_bounded_radical_certificate (X z) ^ β * exists_hermitian_quadratic_potential (Matrix.of (polynomial_pairing_matrix σ c L X z)) w ≤
      exists_bounded_radical_certificate ((Matrix.of (U z)).mulVec w)) :
    exists_bounded_radical_certificate (X z) ^ β * weighted_norm_mul_le σ c (X z) ≤ ∑ j, measurable_fiber_integral_sum (X z) (frame_index_map U B z j) := by
  have h_loc_24386 := (hX z hz).1.1.1
  rw [coordinate_matrix_norm_estimate h_loc_24386, weighted_norm_mul_le, mul_div_assoc', Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun l _ => ?_) (radical_bound_pos_of_unit h_loc_24386).le
  rw [← cone_polynomial_frame_analytic h_loc_18719 c hσ hX hz l]
  exact hle _

theorem cone_tangent_frame_analytic {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (hσ : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ i, C.HomogeneousOppositeMap y fun l => MvPolynomial.eval y (σ i l))
    (h_loc_18719 : analytic_section_differentiability_condition) {X : ℂ → Space_1 N} {B : ℂ → Fin n → Space_1 N} {L : ℂ → Fin (n + 1) → Space_1 N}
    (hX : C.rational_derivation_coordinate_condition_1 X B L) {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (h_subset_144 : (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (polynomial_pairing_matrix σ c L X z)) :
    ∑ j, measurable_fiber_integral_sum (X z) (frame_index_map U B z j) = weighted_norm_mul_le σ c (X z) := by
  rw [coordinate_matrix_norm_estimate (hX z hz).1.1.1, weighted_norm_mul_le]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [norm_sq_mul_vec_eq_gram, h_subset_144, cone_polynomial_frame_analytic h_loc_18719 c hσ hX hz l]

private theorem continuous_at_weighted_norm (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : Space_1 N} (hy : y ≠ 0) :
    ContinuousAt (weighted_norm_mul_le σ c) y := by
  have hm : exists_bounded_radical_certificate y ≠ 0 := (radical_bound_pos_of_unit hy).ne'
  have h_loc_16538 : Continuous fun y : Space_1 N => exists_bounded_radical_certificate y := by unfold exists_bounded_radical_certificate; fun_prop
  have h_loc_16015 : ∀ i j, ContinuousAt (fun y : Space_1 N => eval_polynomial_matrix c y i j) y := by
    intro i j
    have h := ((PolynomialMeasure_6.cont_diff_on_eval_polynomial_matrix c).continuousOn.continuousAt
      (isOpen_compl_singleton.mem_nhds hy))
    exact (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp h)
  have exi_115 : ∀ i k, Continuous fun y : Space_1 N => MvPolynomial.eval y (σ i k) :=
    fun i k => MvPolynomial.continuous_eval _
  have height_bihomogeneous_le : ∀ l k, ContinuousAt (fun y : Space_1 N => coordinate_transform_2 y l k) y := by
    intro l k
    unfold coordinate_transform_2
    have : ContinuousAt (fun y : Space_1 N => ((exists_bounded_radical_certificate y : ℝ) : ℂ)) y :=
      (Complex.continuous_ofReal.comp h_loc_16538).continuousAt
    refine continuousAt_const.sub (ContinuousAt.div (by fun_prop) this (by exact_mod_cast hm))
  unfold weighted_norm_mul_le exists_hermitian_quadratic_potential
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine ContinuousAt.div ?_ h_loc_16538.continuousAt hm
  fun_prop (disch := assumption)

theorem weighted_norm_unit_bound (h_loc_18719 : analytic_section_differentiability_condition) (C : Cone N n) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) :
    ∃ A, ∀ y ∈ C.homogeneous_system_of_integral_extension, exists_bounded_radical_certificate y = 1 → weighted_norm_mul_le σ c y ≤ A := by
  obtain ⟨A, hA⟩ := ((h_loc_18719 N n C).1.bddAbove_image (f := weighted_norm_mul_le σ c)
    fun y hy => (continuous_at_weighted_norm σ c hy.1.1).continuousWithinAt)
  exact ⟨A, fun y hy h1 => hA ⟨y, ⟨hy, h1⟩, rfl⟩⟩

end w_arith.Hyperbolic_1.PolynomialCones
