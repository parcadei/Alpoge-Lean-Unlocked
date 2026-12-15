module

public import P.ModelPairSubobject_M62985
public import P.PeriodDiscriminantNeZero_M45787
public import P.LocalModelCoordinateEstimate_M76972

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial

namespace IntegralNodeData

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

def prime_polynomial_subspace (ℓ : Nat.Primes) (𝔟 : SaturatedSiegelFamilyData A.M) (b i : ℕ) : (A.pl ℓ).T.Sub (Fin b × Fin k) :=
  int_102.Sub.wei_100 fun v => (A.disjoint_average_norm_dist_bounds ℓ (𝔟.exists_glued_residue_data (F.E.g v) b)).map (rectangular_polynomial_matrix (((F.indexed_int_polynomial v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)

theorem local_degree_quadratic_estimate (ℓ : Nat.Primes) {𝔟 : SaturatedSiegelFamilyData A.M} (h_loc_701 : 𝔟.polynomial_measure_principle) {b i : ℕ} (hb : 1 ≤ b) (pri_105 : b ≤ i)
    (hi : i ≤ 2 * F.local_pair_relation) {ε : ℝ} (hε : 0 < ε) : ∃ e : ℕ,
      ENNReal.ofReal (𝔟.exi_111 * (i * b - (b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.scaled_ball_mean_le_integral v) : ℝ)) ≤
        (A.pl ℓ).T.rel ((A.disjoint_average_norm_dist_bounds ℓ (𝔟.b e)).map (F.block_integer_matrix b e)) (F.prime_polynomial_subspace ℓ 𝔟 b i) +
          ENNReal.ofReal (∑ v, F.prime_coordinate_weight_2 ℓ v * com_125.valuation_pow_degree_le_of_total_degree_le ℓ 𝔟 (F.node v : ZMod ℓ) b) + ENNReal.ofReal ε := by
  obtain ⟨e, he⟩ := PrimePolynomial_1.local_model_coordinate_estimate F ℓ h_loc_701 hb pri_105 hi hε
  refine ⟨e, ?_⟩
  have hU := PrimePolynomial_1.local_relation_coefficient_map F ℓ 𝔟 b i
  have h_loc_16003 := RelativeSubmoduleMeasure.rel_triangle_1 (A.pl ℓ).T.toRelativeSubmoduleMeasure
    (int_102.Sub.wei_100 fun v => A.disjoint_average_norm_dist_bounds ℓ (𝔟.exists_glued_residue_data (F.E.g v) b))
    ((A.disjoint_average_norm_dist_bounds ℓ (𝔟.b e)).map (F.block_integer_matrix b e) ⊔ F.prime_polynomial_subspace ℓ 𝔟 b i) (F.prime_polynomial_subspace ℓ 𝔟 b i)
  rw [RelativeSubmoduleMeasure.rel_sup_right_1] at h_loc_16003
  unfold prime_polynomial_subspace at h_loc_16003 ⊢
  rw [hU] at h_loc_16003
  set s : ℝ := ∑ v, (padicValInt ℓ (F.scaled_ball_mean_le_integral v) : ℝ) with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  have h_loc_8312 : (b : ℝ) ≤ i := by exact_mod_cast pri_105
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hq : 0 ≤ (i * b - (b : ℝ) ^ 2 / 2) := by nlinarith
  rcases lt_or_ge 𝔟.exi_111 0 with hr | hr
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hr.le hq) hs0)]
    exact zero_le
  · have hy : 0 ≤ 𝔟.exi_111 * ((b : ℝ) ^ 2 / 2) * s := by positivity
    have hx : 0 ≤ 𝔟.exi_111 * (i * b - (b : ℝ) ^ 2 / 2) * s := by positivity
    have hsum : 𝔟.exi_111 * (i * b) * s = 𝔟.exi_111 * (i * b - (b : ℝ) ^ 2 / 2) * s + 𝔟.exi_111 * ((b : ℝ) ^ 2 / 2) * s := by
      ring
    rw [hsum, ENNReal.ofReal_add hx hy] at h_loc_16003
    have h2 := h_loc_16003.trans (add_le_add he le_rfl)
    have hfin : ENNReal.ofReal (𝔟.exi_111 * ((b : ℝ) ^ 2 / 2) * s) ≠ ⊤ := ENNReal.ofReal_ne_top
    refine (ENNReal.add_le_add_iff_right hfin).1 ?_
    calc ENNReal.ofReal (𝔟.exi_111 * (i * b - (b : ℝ) ^ 2 / 2) * s) + ENNReal.ofReal (𝔟.exi_111 * ((b : ℝ) ^ 2 / 2) * s)
        ≤ _ := h2
      _ = _ := by ring

end IntegralNodeData

end ExtendedRiemannHypothesis_1.AdicLiftingConditions
