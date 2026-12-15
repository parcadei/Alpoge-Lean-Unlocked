import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.ExistsEmbeddingTensorRetraction_M89577

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.AnalyticMeasure

open MultivariatePolynomialMeasure Matrix

variable {N n : ℕ}

private theorem homogeneous_linear_combination_1 {C : Cone N n} {y : Space_1 N} {k : ℕ} {W : Fin k → Space_1 N} (u : Fin k → ℂ)
    (hW : ∀ a, C.HomogeneousOppositeMap y (W a)) : C.HomogeneousOppositeMap y (∑ a, u a • W a) := by
  intro j
  rw [dotProduct_sum]
  exact Finset.sum_eq_zero fun a _ => by rw [dotProduct_smul, hW a j, smul_zero]

private theorem frame_index_eq_mul_vec (ξ : Space_1 N) (U : ℂ → Fin n → Fin n → ℂ) (B : ℂ → Fin n → Space_1 N) (z : ℂ)
    (j : Fin n) : ξ ⬝ᵥ frame_index_map U B z j = (Matrix.of (U z) *ᵥ fun a => ξ ⬝ᵥ B z a) j := by
  simp only [frame_index_map, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  rfl

private theorem re_star_dot_self {k : ℕ} (v : Space_1 k) : (star v ⬝ᵥ v).re = exists_bounded_radical_certificate v := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, exists_bounded_radical_certificate]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem linear_independent_cons_transformed_frame {y : Space_1 N} {B : Fin n → Space_1 N} {U : Matrix (Fin n) (Fin n) ℂ}
    (hB : LinearIndependent ℂ (Fin.cons y B : Fin (n + 1) → Space_1 N)) (hU : U.det ≠ 0) :
    LinearIndependent ℂ (Fin.cons y (fun j => ∑ a, U j a • B a) : Fin (n + 1) → Space_1 N) := by
  rw [Fintype.linearIndependent_iff] at hB ⊢
  intro g hg
  rw [Fin.sum_univ_succ] at hg
  simp only [Fin.cons_zero, Fin.cons_succ, Finset.smul_sum, smul_smul] at hg
  rw [Finset.sum_comm] at hg
  simp_rw [← Finset.sum_smul] at hg
  have h := hB (Fin.cons (g 0) fun a => ∑ j, g j.succ * U j a)
    (by rw [Fin.sum_univ_succ]; simpa only [Fin.cons_zero, Fin.cons_succ] using hg)
  have h0 : g 0 = 0 := by simpa using h 0
  have wed_100 : (fun j => g j.succ) ᵥ* U = 0 := by
    ext a
    simpa [Matrix.vecMul, dotProduct] using h a.succ
  have hz := Matrix.eq_zero_of_vecMul_eq_zero hU wed_100
  intro i
  refine Fin.cases h0 (fun j => ?_) i
  exact congrFun hz j

theorem analytic_cone_estimate_3 (h_loc_18719 : analytic_section_differentiability_condition) {C : ConeMatrixWitness N n} {δ : ℝ} {φ : Space_1 N → ℝ} {R e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.polynomial_cocycle_condition δ φ e σ c) {T : ℝ} {X : ℂ → Space_1 N}
    {B : ℂ → Fin n → Space_1 N} {L : ℂ → Fin (n + 1) → Space_1 N} {U : ℂ → Fin n → Fin n → ℂ}
    (hX : C.analytic_frame_condition T X B L) : (∀ z ∈ sphere (0 : ℂ) 1, exists_bounded_radical_certificate (X z) = 1) → AnalyticOnNhd ℂ U (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0) →
      (∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (polynomial_pairing_matrix σ c L X z)) →
    (∀ z ∈ closedBall (0 : ℂ) 1, C.IntegralDifferentialBasis (X z) (Fin.cons (X z) (frame_index_map U B z))) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.gram_form_eq_quadratic_of_sum δ φ (X z) (frame_index_map U B z j) ≤ n ∧
        Real.exp (-φ (X z)) ≤ sum_100 (Fin.cons (X z) (frame_index_map U B z) : Fin (n + 1) → Space_1 N) := by
  intro h1 _ dif_105 h_subset_144
  have hframe : ∀ z ∈ closedBall (0 : ℂ) 1, C.IntegralDifferentialBasis (X z) (Fin.cons (X z) (frame_index_map U B z)) := by
    intro z hz
    obtain ⟨⟨h_mem_1423, htan, hind⟩, _⟩ := hX.1 z hz
    refine ⟨h_mem_1423, fun a => ?_, linear_independent_cons_transformed_frame hind (dif_105 z hz)⟩
    refine Fin.cases ?_ (fun j => ?_) a
    · simpa using htan 0
    · simp only [Fin.cons_succ, frame_index_map]
      exact homogeneous_linear_combination_1 _ fun b => by simpa using htan b.succ
  refine ⟨hframe, fun z hz => ?_⟩
  have bounded_integral_weighted_coeff : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  obtain ⟨⟨h_mem_1423, htan, hind⟩, h_loc_16134⟩ := hX.1 z bounded_integral_weighted_coeff
  obtain ⟨h_arg_3014, -, -, h_loc_16015⟩ := hc.2 (X z) h_mem_1423 (h1 z hz)
  apply h_loc_16015 _ (hframe z bounded_integral_weighted_coeff)
  intro ξ hξ
  have hlo_136 := ((h_loc_18719 N n C.toCone).2.2 (X z) h_mem_1423).2.2.1 _ ⟨h_mem_1423, htan, hind⟩
  have hσ : ∀ i, (ξ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) =
      (exists_embedding_tensor_retraction σ L X z *ᵥ fun a => ξ ⬝ᵥ B z a) i := by
    intro i
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hlo_136 _ (h_arg_3014 i))
    have h_mem_2490 : ∀ a, (L z a ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) = g a := by
      intro a
      rw [← hg, dotProduct_sum]
      simp only [dotProduct_smul, h_loc_16134, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    simp only [Matrix.mulVec, exists_embedding_tensor_retraction, Matrix.of_apply, h_mem_2490]
    rw [← hg, dotProduct_sum, Fin.sum_univ_succ]
    simp only [dotProduct_smul, Fin.cons_zero, Fin.cons_succ, hξ, smul_eq_mul, mul_zero, zero_add]
    rfl
  have hw : (fun i => ξ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) =
      exists_embedding_tensor_retraction σ L X z *ᵥ fun a => ξ ⬝ᵥ B z a := funext hσ
  have h_loc_22728 : (Matrix.of fun i j => MvPolynomial.eval (fun p => X z p.1 * star (X z p.2)) (c i j)) =
      eval_polynomial_matrix c (X z) := by
    ext i j
    simp [eval_polynomial_matrix, h1 z hz]
  have hH : Matrix.of (polynomial_pairing_matrix σ c L X z) =
      (exists_embedding_tensor_retraction σ L X z).conjTranspose * eval_polynomial_matrix c (X z) * exists_embedding_tensor_retraction σ L X z := by
    ext a b
    rfl
  have key : exists_bounded_radical_certificate (fun j => ξ ⬝ᵥ frame_index_map U B z j) = exists_bounded_radical_certificate (Matrix.of (U z) *ᵥ fun a => ξ ⬝ᵥ B z a) := by
    congr 1
    funext j
    exact frame_index_eq_mul_vec ξ U B z j
  have e1 : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ),
      star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ (Mᴴ * M) *ᵥ v := by
    intro M v
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have e2 : ∀ (s : Matrix (Fin R) (Fin n) ℂ) (M : Matrix (Fin R) (Fin R) ℂ) (v : Fin n → ℂ),
      star (s *ᵥ v) ⬝ᵥ (M *ᵥ (s *ᵥ v)) = star v ⬝ᵥ (sᴴ * M * s) *ᵥ v := by
    intro s M v
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  rw [hw, h_loc_22728, key, exists_hermitian_quadratic_potential, ← re_star_dot_self, e1, e2, h_subset_144 z hz, hH]


end w_arith.Hyperbolic_1.AnalyticMeasure
