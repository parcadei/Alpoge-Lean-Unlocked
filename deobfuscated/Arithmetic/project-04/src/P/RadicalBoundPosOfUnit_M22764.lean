import P.ExistsEmbeddingTensorRetraction_M73876
import P.WeightedNormMulLe_M65134

noncomputable section

open Metric

namespace w_arith.Hyperbolic_1.Log_1.PolynomialVariables_4

open w_arith.Hyperbolic_1.PolynomialSpaceCoordinates w_arith.Hyperbolic_1.Log_1.HyperbolicPolynomials

variable {N n R P : ℕ}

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

theorem norm_sq_mul_vec_eq_gram (M : Matrix (Fin n) (Fin n) ℂ) (w : Space_1 n) :
    exists_bounded_radical_certificate (M.mulVec w) = exists_hermitian_quadratic_potential (M.conjTranspose * M) w := by
  rw [norm_sq_eq_re_star_dot, exists_hermitian_quadratic_potential, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star w) M.conjTranspose,
    ← Matrix.star_mulVec]

theorem hermitian_potential_congruence (s : Matrix (Fin R) (Fin n) ℂ) (h : Matrix (Fin R) (Fin R) ℂ)
    (w : Space_1 n) : exists_hermitian_quadratic_potential (s.conjTranspose * h * s) w = exists_hermitian_quadratic_potential h (s.mulVec w) := by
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

theorem coordinate_representation_sum_smul {K : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space_1 N) (u : Fin K → ℂ)
    (b : Fin K → Space_1 R) : coordinate_representation_binop σ y (∑ a, u a • b a) = ∑ a, u a • coordinate_representation_binop σ y (b a) := by
  funext l
  simp only [coordinate_representation_binop, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

theorem coordinate_single_one (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space_1 N) (i : Fin R) :
    coordinate_representation_binop σ y (Pi.single i 1) = fun l => MvPolynomial.eval y (σ i l) := by
  funext l
  simp [coordinate_representation_binop, Pi.single_apply]

theorem linear_independent_of_dual_derivations_1 {k m : ℕ} {v : Fin k → Space_1 m} {L : Fin k → Space_1 m}
    (h : ∀ a b, L a ⬝ᵥ v b = if a = b then 1 else 0) : LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have := congrArg (fun w => L a ⬝ᵥ w) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

theorem dual_tangent_family_of_closed_ball {C : Pair N n} {T : ℝ} {X : ℂ → Space_1 N} {c : ℂ → Fin n → Space_1 C.R}
    {L : ℂ → Fin (n + 1) → Space_1 C.P} (hX : C.complex_coordinate_family_condition_1 T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    C.Dua_100 (X z) (c z) :=
  ⟨(hX.1 z hz).1, linear_independent_of_dual_derivations_1 (hX.1 z hz).2⟩

theorem exists_local_analytic_coefficient (hPL : analytic_derivative_condition_3) {C : Pair N n} {T : ℝ} {X : ℂ → Space_1 N} {c : ℂ → Fin n → Space_1 C.R}
    {L : ℂ → Fin (n + 1) → Space_1 C.P} (hX : C.complex_coordinate_family_condition_1 T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (i : Fin C.R) : ∃ a₀ : ℂ, (fun a => MvPolynomial.eval (X z) (C.value i a)) =
      a₀ • C.specialization_at_marked_point (X z) (c z) 0 + ∑ k, exists_embedding_tensor_retraction C.value L X z i k • coordinate_representation_binop C.value (X z) (c z k) ∧
      (fun l => MvPolynomial.eval (X z) (C.field i l)) =
      a₀ • X z + ∑ k, exists_embedding_tensor_retraction C.value L X z i k • coordinate_representation_binop C.field (X z) (c z k) := by
  have h_loc_16134 := (hX.1 z hz).2
  obtain ⟨a₀, a, wed_100, hf⟩ := ((hPL N n C (X z) (hX.1 z hz).1).2.1 (c z) (dual_tangent_family_of_closed_ball hX hz)).1
    (Pi.single i 1)
  have ha : ∀ k, a k = exists_embedding_tensor_retraction C.value L X z i k := by
    intro k
    have h1 := congrArg (fun v => L z k.succ ⬝ᵥ v) wed_100
    have h2 : ∀ j, L z k.succ ⬝ᵥ coordinate_representation_binop C.value (X z) (c z j) = if k = j then 1 else 0 := fun j => by
      simpa [Pair.specialization_at_marked_point, Fin.succ_inj] using h_loc_16134 k.succ j.succ
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sum, h2, h_loc_16134 k.succ 0, coordinate_single_one] at h1
    simpa [exists_embedding_tensor_retraction, Fin.succ_ne_zero] using h1.symm
  refine ⟨a₀, ?_, ?_⟩
  · rw [← coordinate_single_one, wed_100]
    simp only [ha]
  · rw [← coordinate_single_one, hf]
    simp only [ha]

theorem orthogonal_coordinate_estimate (hPL : analytic_derivative_condition_3) {C : Pair N n} {T : ℝ} {X : ℂ → Space_1 N}
    {c : ℂ → Fin n → Space_1 C.R} {L : ℂ → Fin (n + 1) → Space_1 C.P} (hX : C.complex_coordinate_family_condition_1 T X c L) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) {ζ : Space_1 N} (hζ : ζ ⬝ᵥ X z = 0) :
    (fun i => ζ ⬝ᵥ fun l => MvPolynomial.eval (X z) (C.field i l)) =
      (exists_embedding_tensor_retraction C.value L X z).mulVec fun k => ζ ⬝ᵥ coordinate_representation_binop C.field (X z) (c z k) := by
  funext i
  obtain ⟨a₀, -, hf⟩ := exists_local_analytic_coefficient hPL hX hz i
  show _ = ∑ k, exists_embedding_tensor_retraction C.value L X z i k * (ζ ⬝ᵥ coordinate_representation_binop C.field (X z) (c z k))
  rw [hf, dotProduct_add, dotProduct_smul, hζ, smul_zero, zero_add, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

theorem dual_coordinate_estimate (hPL : analytic_derivative_condition_3) {C : Pair N n} {T : ℝ} {X : ℂ → Space_1 N}
    {c : ℂ → Fin n → Space_1 C.R} {L : ℂ → Fin (n + 1) → Space_1 C.P} (hX : C.complex_coordinate_family_condition_1 T X c L) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) {ξ : Space_1 C.P}
    (hξ : (ξ ⬝ᵥ fun a => MvPolynomial.eval (X z) (C.euler a)) = 0) :
    (fun i => ξ ⬝ᵥ fun a => MvPolynomial.eval (X z) (C.value i a)) =
      (exists_embedding_tensor_retraction C.value L X z).mulVec fun k => ξ ⬝ᵥ coordinate_representation_binop C.value (X z) (c z k) := by
  funext i
  obtain ⟨a₀, wed_100, -⟩ := exists_local_analytic_coefficient hPL hX hz i
  show _ = ∑ k, exists_embedding_tensor_retraction C.value L X z i k * (ξ ⬝ᵥ coordinate_representation_binop C.value (X z) (c z k))
  have h0 : C.specialization_at_marked_point (X z) (c z) 0 = fun a => MvPolynomial.eval (X z) (C.euler a) := rfl
  rw [wed_100, dotProduct_add, dotProduct_smul, h0, hξ, smul_zero, zero_add, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

theorem tangent_coordinate_matrix_identity {C : Pair N n} (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → Space_1 C.R) (z : ℂ)
    (y ζ : Space_1 N) : (fun j => ζ ⬝ᵥ coordinate_representation_binop C.field y (transform_section_component U c z j)) =
      (Matrix.of (U z)).mulVec fun a => ζ ⬝ᵥ coordinate_representation_binop C.field y (c z a) := by
  funext j
  show _ = ∑ a, U z j a * (ζ ⬝ᵥ coordinate_representation_binop C.field y (c z a))
  simp only [transform_section_component, coordinate_representation_sum_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]

private theorem sum_components_eq_matrix_contraction {C : Pair N n} {X : ℂ → Space_1 N} {z : ℂ} (h_loc_24386 : X z ≠ 0)
    (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → Space_1 C.R) :
    ∑ j, measurable_fiber_integral_sum (X z) (coordinate_representation_binop C.field (X z) (transform_section_component U c z j)) =
      (∑ l, exists_bounded_radical_certificate ((Matrix.of (U z)).mulVec fun a => coordinate_transform_2 (X z) l ⬝ᵥ coordinate_representation_binop C.field (X z) (c z a))) /
        exists_bounded_radical_certificate (X z) := by
  simp_rw [fiber_integral_sum_eq_norm_sq h_loc_24386, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← tangent_coordinate_matrix_identity]
  rfl

private theorem cone_polynomial_frame_analytic (hPL : analytic_derivative_condition_3) {C : Pair N n} {T : ℝ}
    (h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ) {X : ℂ → Space_1 N} {c : ℂ → Fin n → Space_1 C.R}
    {L : ℂ → Fin (n + 1) → Space_1 C.P} (hX : C.complex_coordinate_family_condition_1 T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (l : Fin N) :
    exists_hermitian_quadratic_potential (Matrix.of (polynomial_pairing_matrix C.value h L X z)) (fun a => coordinate_transform_2 (X z) l ⬝ᵥ coordinate_representation_binop C.field (X z) (c z a)) =
      exists_hermitian_quadratic_potential (MultivariatePolynomialMeasure.eval_polynomial_matrix h (X z)) fun i => coordinate_transform_2 (X z) l ⬝ᵥ fun k =>
        MvPolynomial.eval (X z) (C.field i k) := by
  rw [orthogonal_coordinate_estimate hPL hX hz (coordinate_transform_dot_self (hX.1 z hz).1.1 l)]
  exact hermitian_potential_congruence _ _ _

theorem cone_polynomial_coordinate_estimate (hPL : analytic_derivative_condition_3) {C : Pair N n} {T : ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ}
    {X : ℂ → Space_1 N} {c : ℂ → Fin n → Space_1 C.R} {L : ℂ → Fin (n + 1) → Space_1 C.P} (hX : C.complex_coordinate_family_condition_1 T X c L)
    {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {β : ℕ}
    (hle : ∀ w, exists_bounded_radical_certificate (X z) ^ β * exists_hermitian_quadratic_potential (Matrix.of (polynomial_pairing_matrix C.value h L X z)) w ≤
      exists_bounded_radical_certificate ((Matrix.of (U z)).mulVec w)) :
    exists_bounded_radical_certificate (X z) ^ β * weighted_norm_mul_le C.field h (X z) ≤ ∑ j, measurable_fiber_integral_sum (X z) (coordinate_representation_binop C.field (X z) (transform_section_component U c z j)) := by
  have h_loc_24386 := (hX.1 z hz).1.1
  rw [sum_components_eq_matrix_contraction h_loc_24386, weighted_norm_mul_le, mul_div_assoc', Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun l _ => ?_) (radical_bound_pos_of_unit h_loc_24386).le
  rw [← cone_polynomial_frame_analytic hPL h hX hz l]
  exact hle _

theorem cone_tangent_frame_analytic (hPL : analytic_derivative_condition_3) {C : Pair N n} {T : ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ}
    {X : ℂ → Space_1 N} {c : ℂ → Fin n → Space_1 C.R} {L : ℂ → Fin (n + 1) → Space_1 C.P} (hX : C.complex_coordinate_family_condition_1 T X c L)
    {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (h_subset_144 : (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (polynomial_pairing_matrix C.value h L X z)) :
    ∑ j, measurable_fiber_integral_sum (X z) (coordinate_representation_binop C.field (X z) (transform_section_component U c z j)) = weighted_norm_mul_le C.field h (X z) := by
  rw [sum_components_eq_matrix_contraction (hX.1 z hz).1.1, weighted_norm_mul_le]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [norm_sq_mul_vec_eq_gram, h_subset_144, cone_polynomial_frame_analytic hPL h hX hz l]

end w_arith.Hyperbolic_1.Log_1.PolynomialVariables_4
