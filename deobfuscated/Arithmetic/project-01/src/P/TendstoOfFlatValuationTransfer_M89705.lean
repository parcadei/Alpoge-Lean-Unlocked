import P.FgAdjoinAndIsTranscendenceBasis_M44862
import P.CoefficientNormEstimate_M19542

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.Bou_100
open Matrix finite_scale_index finite_scale_index.WeightedAutomorphyFactor.ProjectivePolynomial finite_scale_index.fib_100.bounded_integral_flat_relation Polynomial
open MatrixSubmoduleGeometry (pairing_condition_of_abs_det_le)

abbrev projective_line_zero_count {ι : Type} (a : Matrix ι ι ℤ) : Matrix ι ι ℝ := a.map Int.cast

theorem local_bound_matrix_image {n R : ℕ} (g : PolynomialMatrix_4.ContainsSpecialLinear_1 R) (l : n ≤ R) : ∃ c ≤ PolynomialMatrix_4.E 1 R, is_admissible_complex_vector n c := by
  obtain ⟨c, lc, H⟩ := MatrixSubmoduleGeometry.Z.matrix_field_condition_holds_1 (Fin n) R g ((Fintype.card_fin n).trans_le l)
  refine ⟨c, lc, fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : transform_compatible n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ MatrixSubmoduleGeometry.coordinate_eq_zero_of_single_mem_span _ from fun _ => MatrixSubmoduleGeometry.Z.trace_mul_eq_zero_of_mem_span (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (pairing_condition_of_abs_det_le z) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩

def ArithmeticProjectorData (m x : ℕ) (t : ℝ) : Prop := ∃ (q : ℤ[X]) (τ : Fin m → ℂ), (q.Monic ∧ q.natDegree ≤ 1 + m) ∧ (∀ μ : ℂ, aeval μ q = 0 → μ.re = 0 ∧ ‖μ‖ ≤ (m * x : ℕ)) ∧
  (∀ k, aeval (τ k) q = 0) ∧ ∑ k, τ k = Complex.I / 2 * t

theorem exists_dense_bounded_degree_sequence {m x : ℕ} {J Q : transform_compatible m ℝ} {B : transform_compatible m ℤ} (j : J * J = -1) (c : J * projective_line_zero_count B = projective_line_zero_count B * J) (p : Q.PosDef) (s : (projective_line_zero_count B)ᵀ * Q = -(Q * projective_line_zero_count B))
    (b : ∀ i j, |B i j| ≤ x) : ArithmeticProjectorData m x (J * projective_line_zero_count B).trace := by
  let f : transform_compatible m ℝ →+* transform_compatible m ℂ := Complex.ofRealHom.mapMatrix
  have e : f (projective_line_zero_count B) = B.map (algebraMap ℤ ℂ) := Matrix.ext fun _ _ => by simp [f]
  have aeval_mem_span_of_quotient_span : ∀ A, (f A).trace = (A.trace : ℝ) := fun A => by simp [f, trace]
  have j' : f J * f J = -1 := by rw [← map_mul, j, map_neg, map_one]
  have c' : Commute (f J) (f (projective_line_zero_count B)) := Commute.map c f
  obtain ⟨τ, t1, t2⟩ := eval_eq_sum_of_degree_cover (e := (1 / 2 : ℂ) • (1 + Complex.I • f J)) (B := f (projective_line_zero_count B)) (by
    have : Complex.I • f J * Complex.I • f J = 1 := by rw [smul_mul_smul_comm, j', Complex.I_mul_I, neg_smul_neg, one_smul]
    generalize Complex.I • f J = K at this
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, this]
    module) (((Commute.one_left _).add_left (c'.smul_left _)).smul_left _)
  have r : ∀ μ : ℂ, aeval μ (X * B.charpoly) = 0 → μ.re = 0 ∧ ‖μ‖ ≤ (m * x : ℕ) := fun μ z => by
    simp only [map_mul, aeval_X, mul_eq_zero, ← evaluation_via_optional_variable] at z
    rcases z with rfl | z
    exacts [⟨rfl, norm_zero.trans_le (Nat.cast_nonneg _)⟩, ⟨real_part_eigenvalue_eq_zero p s (show IntegralMatrixHypotheses (f (projective_line_zero_count B)) μ from e ▸ z), absolute_value_comparison_of_extension_tests b z⟩]
  have z : ∀ k, aeval (τ k) (X * B.charpoly) = 0 := fun k => by
    simp only [map_mul, aeval_X, mul_eq_zero, ← evaluation_via_optional_variable, ← e]
    exact t2 k
  refine ⟨_, τ, ⟨monic_X.mul (charpoly_monic _), natDegree_mul_le.trans (add_le_add natDegree_X_le (by simp))⟩, r, z, Complex.ext ?_ ?_⟩
  · simp [fun k => (r _ (z k)).1]
  · rw [← t1, smul_mul_assoc, add_mul, one_mul, smul_mul_assoc, ← map_mul, trace_smul, trace_add, trace_smul, aeval_mem_span_of_quotient_span, aeval_mem_span_of_quotient_span]
    simp

variable {ι : Type}
theorem tendsto_of_flat_valuation_transfer [Fintype ι] [DecidableEq ι] {m x : ℕ} (e : Fin m ≃ ι) {J Q : Matrix ι ι ℝ} {B : Matrix ι ι ℤ} (j : J * J = -1) (c : J * projective_line_zero_count B = projective_line_zero_count B * J) (p : Q.PosDef)
    (s : (projective_line_zero_count B)ᵀ * Q = -(Q * projective_line_zero_count B)) (b : ∀ i j, |B i j| ≤ x) : ArithmeticProjectorData m x (J * projective_line_zero_count B).trace := by
  have z : projective_line_zero_count (B.submatrix e e) = (projective_line_zero_count B).submatrix e e := rfl
  have := exists_dense_bounded_degree_sequence (J := J.submatrix e e) (Q := Q.submatrix e e) (B := B.submatrix e e) (by rw [submatrix_mul_equiv, j, ← submatrix_one_equiv e]; rfl)
    (by rw [z, submatrix_mul_equiv, submatrix_mul_equiv, c]) (p.submatrix e.injective)
    (by rw [z, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, s]; rfl) fun i j => b _ _
  rw [z, submatrix_mul_equiv] at this
  rwa [show ((J * projective_line_zero_count B).submatrix e e).trace = (J * projective_line_zero_count B).trace from e.sum_comp (J * projective_line_zero_count B).diag] at this

def homogeneous_relation_matrix {n : ℕ} (ε : ι × ι ≃ Fin n) : complex_coordinate_condition n ℚ →ₗ[ℚ] Matrix ι ι ℚ := ⟨⟨fun v => of fun a b => v (ε (a, b)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem homogeneous_relation_matrix_apply {n : ℕ} (ε : ι × ι ≃ Fin n) (v : complex_coordinate_condition n ℚ) (a b : ι) : homogeneous_relation_matrix ε v a b = v (ε (a, b)) := rfl

theorem frobenius_semilinear_generation {n x : ℕ} (ε : ι × ι ≃ Fin n) {V : Submodule ℚ (Matrix ι ι ℚ)} (h : MatrixSubmoduleGeometry.projective_point_field_condition (V : Set (Matrix ι ι ℚ)) x) : fib_100.finite_index_span_condition (V.comap (homogeneous_relation_matrix ε)) x := fun v wed_100 => by
  obtain ⟨w, hw, e⟩ := (Submodule.span_le (p := (Submodule.span ℚ {v ∈ V.comap (homogeneous_relation_matrix ε) | ∃ a, v = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∧ ∀ i, |a i| ≤ x}).map (homogeneous_relation_matrix ε))).2 (by
    rintro _ ⟨m, z, rfl, b⟩
    have e : homogeneous_relation_matrix ε (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero fun k => z (ε.symm k).1 (ε.symm k).2) = pairing_condition_of_abs_det_le z := Matrix.ext fun a b => by simp [homogeneous_relation_matrix_apply, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, pairing_condition_of_abs_det_le]
    exact ⟨_, Submodule.subset_span ⟨Submodule.mem_comap.2 (e ▸ m), _, rfl, fun i => by exact_mod_cast b _ _⟩, e⟩) (h wed_100)
  rwa [show v = w from funext fun k => by obtain ⟨⟨a, b⟩, rfl⟩ := ε.surjective k; exact (congrFun (congrFun e a) b).symm]

theorem analytic_bound_of_arithmetic_data {n x y : ℕ} (ε : ι × ι ≃ Fin n) {V : Submodule ℚ (Matrix ι ι ℚ)} (h : fib_100.finite_index_span_condition (V.comap (homogeneous_relation_matrix ε)) x) (l : x ≤ y) : MatrixSubmoduleGeometry.projective_point_field_condition (V : Set (Matrix ι ι ℚ)) y := fun z hz => by
  obtain ⟨v, rfl⟩ : ∃ v, homogeneous_relation_matrix ε v = z := ⟨fun k => z (ε.symm k).1 (ε.symm k).2, Matrix.ext fun a b => by simp [homogeneous_relation_matrix_apply]⟩
  refine Submodule.mem_comap.1 (algebraic_independent_of_adjoin_eq_top h (fun a m b => ?_) hz)
  exact Submodule.subset_span ⟨m, of fun i j => a (ε (i, j)), rfl, fun i j => by exact_mod_cast (b _).trans (Int.ofNat_le.2 l)⟩

theorem exists_exponential_counting_parameters (n m c x : ℕ) : n * (((1 + m) ^ (n * m) * (m * (m * x)) ^ 2 + 2) ^ c * x) ≤ (x + 2) ^ (n + (((1 + m) ^ (n * m) * m ^ 4 + 2) * c + 1)) := by
  have a : ∀ k, k < (x + 2) ^ k := fun k => Nat.lt_pow_self (by omega)
  rw [pow_add (x + 2), pow_succ (x + 2), pow_mul (x + 2)]
  refine Nat.mul_le_mul (a n).le (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ c) (by omega))
  rw [show (1 + m) ^ (n * m) * (m * (m * x)) ^ 2 = (1 + m) ^ (n * m) * m ^ 4 * x ^ 2 by ring, pow_add (x + 2)]
  generalize (1 + m) ^ (n * m) * m ^ 4 = K
  exact le_trans (show _ ≤ (K + 1) * (x + 2) ^ 2 by nlinarith [Nat.zero_le (K * x), Nat.zero_le (x ^ 2)]) (Nat.mul_le_mul_right ((x + 2) ^ 2) (a K))

open SiegelGeometry PolynomialMatrix_4 in
theorem prime_specialization_of_uniformizer (h R x : ℕ) (τ : WittCoordinateLift h) (U : Submodule ℚ (upper_half_plane_relation h ℚ)) (exi_138 : PolynomialMatrix_4.ContainsSpecialLinear_1 R) (hR : 4 * h ≤ R) (hτ : τ ∈ exi_130 h)
    (hU : ∀ z ∈ U, PlaceSpecialization z ∧ complex_of_rooted_direction_system τ * toR z = toR z * complex_of_rooted_direction_system τ) (hs : MatrixSubmoduleGeometry.projective_point_field_condition (U : Set (upper_half_plane_relation h ℚ)) x) :
    MatrixSubmoduleGeometry.projective_point_field_condition {z | z ∈ U ∧ (complex_of_rooted_direction_system τ * toR z).trace = 0} ((x + 2) ^ E 5 R : ℕ) := by
  obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, -⟩ := (coefficient_norm_estimate h).1 τ hτ
  obtain ⟨m, hm, ⟨e⟩⟩ : ∃ m ≤ R, Nonempty (Fin m ≃ power_series_order_ideal h) := ⟨h + h, by omega, ⟨finSumFinEquiv.symm⟩⟩
  let ε : power_series_order_ideal h × power_series_order_ideal h ≃ Fin (m * m) := (e.prodCongr e).symm.trans finProdFinEquiv
  obtain ⟨c, lc, dot_product_ad_eq⟩ := local_bound_matrix_image (n := m * m) (exi_138.E 1) (valuation_comparison_of_relations exi_138 (.mul (.measure_singleton_eq_zero hm) (.measure_singleton_eq_zero hm)))
  rw [exp_iterate_add] at lc
  obtain ⟨A, a1, a2, a3⟩ := pro_100 (frobenius_semilinear_generation ε hs)
  let l : upper_half_plane_relation h ℚ →ₗ[ℚ] ℝ := AddMonoidHom.toRatLinearMap (AddMonoidHom.mk' (fun z => (complex_of_rooted_direction_system τ * toR z).trace) fun a b => by
    rw [← trace_add, ← mul_add]; congr 2; ext; simp [toR])
  have r : ∀ j, ArithmeticProjectorData m x (l (homogeneous_relation_matrix ε (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A j)))) := fun j => by
    have z : toR (homogeneous_relation_matrix ε (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A j))) = projective_line_zero_count (of fun a b => A j (ε (a, b))) := Matrix.ext fun a b => by simp [toR, homogeneous_relation_matrix_apply, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
    obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := hU _ (a2 j)
    have triple_sub_one_mul_eq_zero : PlaceSpecialization (toR (homogeneous_relation_matrix ε (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A j)))) := by
      have := congrArg (Rat.castHom ℝ).mapMatrix u1
      rw [map_add, map_mul, map_mul, map_zero, show (Rat.castHom ℝ).mapMatrix (J (Fin h) ℚ) = J (Fin h) ℝ by simp [J, fromBlocks_map, Matrix.map_neg]] at this
      exact this
    change ArithmeticProjectorData m x (complex_of_rooted_direction_system τ * toR _).trace
    rw [z] at mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero ⊢
    refine tendsto_of_flat_valuation_transfer e derivation_coordinate_eq_sum mem_subfield_of_algebraic_sequence tensor_valuation_bound ?_ fun _ _ => a1 _ _
    rw [PlaceSpecialization] at triple_sub_one_mul_eq_zero
    rw [SiegelGeometry.finite_type_of_open_fiber_point]
    linear_combination (norm := noncomm_ring) -(triple_sub_one_mul_eq_zero * complex_of_rooted_direction_system τ) - J (Fin h) ℝ * mem_subfield_of_algebraic_sequence
  choose q t bracket_quadratic_form_le definable_formula_exists_arrays eva_104 definable_exists_finite_coefficient_data using r
  obtain ⟨G, g1, g2⟩ := finite_scale_index.WeightedAutomorphyFactor.ProjectivePolynomial.rel q bracket_quadratic_form_le definable_formula_exists_arrays (fun p => t p.1 p.2) fun p => eva_104 p.1 p.2
  rw [Fintype.card_fin] at g1
  have hm' := hm.trans (le_expansion 2 R)
  refine analytic_bound_of_arithmetic_data (V := U ⊓ LinearMap.ker l) ε (finite_scale_index.WeightedAutomorphyFactor.ProjectivePolynomial.fg_adjoin_and_is_transcendence_basis dot_product_ad_eq _ A G x _ a1 g1 (fun v wed_100 => (a3 v).1 wed_100.1) fun s => ?_) ((exists_exponential_counting_parameters _ m c x).trans
    (Nat.pow_le_pow_right (by omega) (up (con_101 (k := 2) exi_138 (.add (.mul (.measure_singleton_eq_zero hm') (.measure_singleton_eq_zero hm')) (.add (.mul (.add (.mul (.pow (.add .exists_exponential_counting_parameters (.measure_singleton_eq_zero hm'))
      (.mul (.mul (.measure_singleton_eq_zero hm') (.measure_singleton_eq_zero hm')) (.measure_singleton_eq_zero hm'))) (.pow (.measure_singleton_eq_zero hm') .exists_exponential_counting_parameters)) .exists_exponential_counting_parameters) (.measure_singleton_eq_zero lc)) .exists_exponential_counting_parameters))))))
  rw [← g2]
  have : ∑ j, s j • ∑ k, t j k = Complex.I / 2 * (l (homogeneous_relation_matrix ε (s ᵥ* MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le A)) : ℝ) := by
    simp only [homogeneous_eval_ne_zero_and_place, map_sum, map_smul, definable_exists_finite_coefficient_data, Rat.smul_def]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, mul_eq_zero, or_iff_right (by simp), Complex.ofReal_eq_zero]
  exact and_iff_right ((a3 _).2 ⟨s, rfl⟩)

end TorsionPoints_1.P.Bou_100
