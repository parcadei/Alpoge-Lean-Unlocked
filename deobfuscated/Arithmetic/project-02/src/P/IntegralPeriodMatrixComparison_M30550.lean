module
public import P.ApproximationBoundAevalAeval_M00066
public import P.SizeModByMonicLe_M31713
public import P.PlaneInterpolationBound_M82382
import all P.ExistsFilteredSectionPair_M05987

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1
open w_arith.V.EffectiveForm_1 NumberField Polynomial
open scoped Polynomial.Bivariate
open Matrix

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K}
  {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ} {E : F[X][Y]}
  (hE : PlaneFunctionFieldPresentation x y E) (h_mem_2178 : (field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.size E ≤ G^[i] b)
include hG hE h_mem_2178

theorem PlaneFunctionFieldPresentation.integral_period_matrix_comparison {ι : Type*} [Fintype ι] {u : ι → K} (hι : Nat.card ι ≤ G^[i] b)
    (hu : ∀ a, algebraic_approximation_bound F J x y (G^[i] b) (u a)) :
    ∃ (N : ℕ) (M : Matrix (Fin N × Fin N) ι F), (∀ k l, (field_weight_filtration F J).size (M k l) ≤ G^[i + 14] b) ∧
      ∀ c : ι → F, ∑ a, c a • u a = 0 ↔ M *ᵥ c = 0 := by
  classical
  obtain ⟨P, Q, hP, -, h_ne_zero_368, hPQ⟩ := algebraic_approximation_bound.exists_common_denominator_of_log_height hG hι hu
  let R : ι → F[X][Y] := fun a => P a %ₘ E
  have hRs : ∀ a, (field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.size (R a) ≤ G^[i + 10] b := fun a =>
    (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size_mod_by_monic_le hG (hP a) (hG.up h_mem_2178 (by omega))
  obtain ⟨B, hB⟩ := exists_box_of_factorial_bound_ne R
  refine ⟨B, Matrix.of fun p a => ((R a).coeff p.1).coeff p.2, fun p a => ?_, fun c => ?_⟩
  · exact hG.up ((field_weight_filtration F J).exp_bound_of_scale_separation hG ((field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.exp_bound_of_scale_separation hG (hRs a) p.1) p.2) (by omega)
  have exi_115 : ∀ a, u a * aevalAeval x y Q = aevalAeval x y (R a) := fun a => by
    rw [hPQ a]
    conv_lhs => rw [← modByMonic_add_div (P a) E]
    rw [map_add, map_mul, hE.aeval_eq_zero, zero_mul, add_zero]
  set S := ∑ a, c a • R a with h_loc_17124
  have hS : (∑ a, c a • u a) * aevalAeval x y Q = aevalAeval x y S := by
    simp only [S, Finset.sum_mul, smul_mul_assoc, exi_115, map_sum, map_smul]
  have exists_weighted_homogeneous_monic_relation : S.degree < E.natDegree := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun a _ => ?_)
    refine (degree_smul_le _ _).trans_lt ?_
    rw [← degree_eq_natDegree hE.monic.ne_zero]
    exact degree_modByMonic_lt _ hE.monic
  have h1 : ∑ a, c a • u a = 0 ↔ S = 0 := by
    constructor
    · intro h0
      exact hE.eq_zero_of_degree_lt_and_eval_zero exists_weighted_homogeneous_monic_relation (by rw [← hS, h0, zero_mul])
    · intro h0
      have h2 : (∑ a, c a • u a) * aevalAeval x y Q = 0 := by rw [hS, h0, map_zero]
      exact (mul_eq_zero.1 h2).resolve_right h_ne_zero_368
  have hc : ∀ j k, (S.coeff j).coeff k = ∑ a, ((R a).coeff j).coeff k * c a := fun j k => by
    simp [S, finsetSum_coeff, mul_comm]
  rw [h1]
  constructor
  · intro h0
    funext p
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← hc, h0]
    simp
  · intro h0
    ext j k
    rw [hc]
    simp only [coeff_zero]
    by_cases hjk : j < B ∧ k < B
    · simpa [Matrix.mulVec, dotProduct] using congrFun h0 (⟨j, hjk.1⟩, ⟨k, hjk.2⟩)
    · refine Finset.sum_eq_zero fun a _ => ?_
      rw [show ((R a).coeff j).coeff k = 0 from by_contra fun eva_108 => hjk (hB _ _ _ eva_108)]
      simp

end w_arith.scalar_extension_condition_1
