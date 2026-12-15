import P.FieldRangeLeOfRatiosGenerate_M17013

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix Polynomial Topology
section
variable {A : Type} [Ring A] {j i K Y Z : A} (c : i * j = j * i)
include c
theorem corrected_complex_structure_sq (tensor_valuation_bound : j * j * j = -j) (ite_101 : i * i = -1) : (j + (1 + j * j) * i) * (j + (1 + j * j) * i) = -1 := by
  linear_combination (norm := noncomm_ring) (1 + j * j) * c + (1 + j * j) * (c * j + j * c) * i + 2 * tensor_valuation_bound * i +
    (1 + j * j) * (1 + j * j) * ite_101 - tensor_valuation_bound * j
omit c in
theorem commutator_eq_twice_1 (k : K * j = j * K) (k' : i * K = K * i) (z : i * Z = Z * i) (h1 : j * Y = Z) (h2 : Y * j = -Z)
    (h3 : j * Z = -Y) (h4 : Z * j = Y) : (j + (1 + j * j) * i) * (K - Z) - (K - Z) * (j + (1 + j * j) * i) = Y + Y ∧
      (K + Z) * (j + (1 + j * j) * i) = (j + (1 + j * j) * i) * (K - Z) := by
  have a : Z * (j + (1 + j * j) * i) = Y := by linear_combination (norm := noncomm_ring) h4 + h4 * j * i + h2 * i
  have b : (j + (1 + j * j) * i) * Z = -Y := by
    linear_combination (norm := noncomm_ring) h3 + (1 + j * j) * z + j * h3 * i - h1 * i
  have d : K * (j + (1 + j * j) * i) = (j + (1 + j * j) * i) * K := by
    linear_combination (norm := noncomm_ring) k + (k * j + j * k) * i - (1 + j * j) * k'
  rw [mul_sub, sub_mul, add_mul K, a, b, d]
  constructor <;> abel
end
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem commute_odd_polynomial {x h : Matrix ι ι ℝ} (c : x * h = h * x) (r : ℝ[X]) :
    x * (h * aeval (h * h) r) = h * aeval (h * h) r * x :=
  Commute.mul_right c (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (aeval_mem_adjoin_singleton ℝ _)
    (by rintro _ rfl; exact Commute.mul_right c c))
theorem corrected_matrix_skew_adjoint {S h i : Matrix ι ι ℝ} (a : hᵀ * S + S * h = 0) (b : iᵀ * S + S * i = 0) (c : i * h = h * i) (r : ℝ[X])
    {j : Matrix ι ι ℝ} (e : j = h * aeval (h * h) r) : (j + (1 + j * j) * i)ᵀ * S + S * (j + (1 + j * j) * i) = 0 := by
  have a2 : (h * h)ᵀ * S = S * (h * h) := by
    rw [transpose_mul]; linear_combination (norm := noncomm_ring) hᵀ * a - a * h
  have a3 : (aeval (h * h) r)ᵀ * S = S * aeval (h * h) r := by
    clear e
    induction r using Polynomial.induction_on with
    | C a => simp [Algebra.algebraMap_eq_smul_one]
    | add p q a b => rw [map_add, transpose_add, add_mul, mul_add, a, b]
    | monomial n a ih =>
      conv_lhs => rw [pow_succ, ← mul_assoc, map_mul, aeval_X, transpose_mul, mul_assoc, ih, ← mul_assoc, a2]
      rw [pow_succ, ← mul_assoc (C a), mul_comm _ X, map_mul _ X, aeval_X, mul_assoc]
  have le_one_sub_inv_mul : aeval (h * h) r * h = h * aeval (h * h) r := (Algebra.commute_of_mem_adjoin_of_forall_mem_commute
    (aeval_mem_adjoin_singleton ℝ _) (by rintro _ rfl; exact (Commute.refl h).mul_right (.refl h))).symm
  have iterate_two_pow_le_ack : jᵀ * S + S * j = 0 := by
    rw [e, transpose_mul]
    linear_combination (norm := noncomm_ring) (aeval (h * h) r)ᵀ * a - a3 * h - S * le_one_sub_inv_mul
  have iterate_ack_le_higher_ack := commute_odd_polynomial c r
  rw [← e] at iterate_ack_le_higher_ack
  simp only [transpose_add, transpose_mul, transpose_one]
  linear_combination (norm := noncomm_ring) iterate_two_pow_le_ack + iᵀ * (jᵀ * iterate_two_pow_le_ack - iterate_two_pow_le_ack * j) + b * (1 + j * j) - S * (iterate_ack_le_higher_ack * j + j * iterate_ack_le_higher_ack)
theorem cont_diff_and_polynomial_of_linear_generators {J H : Matrix ι ι ℝ} (𝒢 : Set (Matrix ι ι ℚ)) (p : H.PosDef) (deriv_eq_sub_base_value : J * J = -1) (s : Jᵀ * H + H * J = 0)
    (h : ∀ g ∈ 𝒢, (map_mod_principal ℝ g)ᵀ * (H * J) + H * J * map_mod_principal ℝ g = 0)
    (cl : ∀ S : Matrix ι ι ℚ, (∀ g ∈ 𝒢, gᵀ * S + S * g = 0) → Jᵀ * map_mod_principal ℝ S + map_mod_principal ℝ S * J = 0) :
    ∃ S S' : Matrix ι ι ℚ, satisfies_polynomial_system_1 S ∧ Sᵀ = -S ∧ S' * S = 1 ∧ (∀ g ∈ 𝒢, gᵀ * S + S * g = 0) ∧ (-(map_mod_principal ℝ S * J)).PosDef := by
  have matrix_reduction_of_auxiliary_bounds : Continuous fun t : ι × ι → ℝ => -(Matrix.of (fun a b => t (a, b)) * J) :=
    Continuous.neg (Continuous.matrix_mul (A := fun t : ι × ι → ℝ => Matrix.of fun a b => t (a, b))
      (continuous_pi fun a => continuous_pi fun b => continuous_apply (a, b)) continuous_const)
  have e : -(H * J * J) = H := by rw [mul_assoc, deriv_eq_sub_base_value, mul_neg, mul_one, neg_neg]
  obtain ⟨φ, k⟩ := level_presentation_criterion (fun q : ι × ι => (H * J) q.1 q.2) (matrix_reduction_of_auxiliary_bounds.continuousAt.eventually (symmetric_nearby_matrices_pos_def (e.symm ▸ p : (-(H * J * J)).PosDef)))
  have s0 : (H * J)ᵀ = -(H * J) := by rw [transpose_mul, show Hᵀ = H from p.1, eq_neg_of_add_eq_zero_left s]
  generalize H * J = T at h k s0
  replace k : (-(map_mod_principal ℝ (T.map φ) * J))ᵀ = -(map_mod_principal ℝ (T.map φ) * J) → (-(map_mod_principal ℝ (T.map φ) * J)).PosDef := k
  have s1 : (T.map φ)ᵀ = -T.map φ := Matrix.ext fun a b => (congrArg φ (congrFun (congrFun s0 a) b)).trans (φ.map_neg _)
  have s2 : ∀ g ∈ 𝒢, gᵀ * T.map φ + T.map φ * g = 0 := fun g m => Matrix.ext fun a b => by
    simpa [mul_apply, mul_comm (T _ _), mul_comm (φ _), ← Rat.smul_def] using congrArg φ (congrFun (congrFun (h g m) a) b)
  generalize T.map φ = S at k s1 s2
  replace k := k (by
    rw [transpose_neg, transpose_mul, ← transpose_map, s1, Matrix.map_neg _ Rat.cast_neg, mul_neg, neg_neg,
      eq_neg_of_add_eq_zero_left (cl S s2)])
  obtain ⟨n, n0, z⟩ := exists_nat_smul_matrix S
  have k' : (-(map_mod_principal ℝ ((n : ℚ) • S) * J)).PosDef := by
    rw [show map_mod_principal ℝ ((n : ℚ) • S) = (n : ℝ) • map_mod_principal ℝ S by ext; simp, smul_mul_assoc, ← smul_neg]
    exact k.smul (Nat.cast_pos.2 n0)
  refine ⟨_, _, z, by rw [transpose_smul, s1, smul_neg], nonsing_inv_mul _ (Ne.isUnit fun o => k'.det_pos.ne' ?_),
    fun g m => by rw [mul_smul_comm, smul_mul_assoc, ← smul_add, s2 g m, smul_zero], k'⟩
  rw [← mul_neg, det_mul, show (map_mod_principal ℝ ((n : ℚ) • S)).det = _ from ((Rat.castHom ℝ).map_det _).symm, o, map_zero, zero_mul]

end finite_scale_index.ClosedProjectiveEmbedding
