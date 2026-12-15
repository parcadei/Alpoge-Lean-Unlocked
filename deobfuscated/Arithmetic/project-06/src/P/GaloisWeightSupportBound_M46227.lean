module

public import P.DataReindexShift_M26028
public import P.MemPullIff_M29656
import P.InfStepLeSumStep_M77897

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone
namespace weighted_atlas_transform
namespace NumberFieldGenerationBounds
variable {K : Type} [Field K] {M : Fin_101.{0} K} {k q : ℕ}

theorem filtration_eq_inf_local (D : Data_1 M k) (e : ℕ) :
    D.map_111 e = ⨅ v, exists_unimodular_of_eval_independent (D.g v) (fun j => (D.z v).step (D.R v - j)) e := rfl

theorem backward_orbit_matrix_condition (Λ : ThresholdIndexedPath K) : polynomial_matrix_condition_over_field K Λ.q := by
  refine ⟨Λ.q_pos, fun α β => ?_⟩
  simp only [map_add, map_mul, expand_C, expand_X]
  rcases eq_or_ne α 0 with rfl | h
  · simp [Λ.q_pos.ne']
  · have : C α * X + C β = C α * (X - C (-β / α)) := by
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ h, C_neg, sub_neg_eq_add]
    rw [this, mul_pow, Λ.poly, ← C_pow, mul_sub, ← C_mul, ← Λ.residue_field_map_factorization_1, ← Λ.residue_field_map_factorization_1, ← map_mul, mul_div_cancel₀ _ h, map_neg,
      C_neg, sub_neg_eq_add]

theorem prime_power_matrix_condition (P i : ℕ) [Fact P.Prime] [CharP K P] : polynomial_matrix_condition_over_field K (P ^ i) := by
  refine ⟨pow_pos (Fact.out : P.Prime).pos i, fun α β => ?_⟩
  simp only [map_add, map_mul, expand_C, expand_X, add_pow_char_pow, mul_pow, ← C_pow]

theorem scaled_step_sub_eq (hq : 0 < q) {z : M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) (j : ℕ) :
    ((q : ℝ≥0) • z).step ((q * R : ℕ) - j) = z.step (R - (j / q : ℕ)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hj : (j : ℝ) = q * (j / q : ℕ) + (j % q : ℕ) := by exact_mod_cast (Nat.div_add_mod j q).symm
  have hr : ((j % q : ℕ) : ℝ) < q := by exact_mod_cast Nat.mod_lt j hq
  have hr' : (0 : ℝ) ≤ (j % q : ℕ) := Nat.cast_nonneg _
  rw [Mri_100.smul_step_bounds (by exact_mod_cast hq.ne'), hz.1]
  have : ⌈(((q * R : ℕ) : ℝ) - j) / ((q : ℝ≥0) : ℝ)⌉ = (R : ℤ) - (j / q : ℕ) := by
    rw [Int.ceil_eq_iff, NNReal.coe_natCast, lt_div_iff₀ hq', div_le_iff₀ hq', Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast, Nat.cast_mul]
    constructor <;> linarith
  rw [this, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

theorem pull_degree_filtration (hq : polynomial_matrix_condition_over_field K q) (D D' : Data_1 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) (e : ℕ) :
    D'.map_111 e = Inv_100.pull q D.map_111 e := by
  have node : ∀ v, exists_unimodular_of_eval_independent (D'.g v) (fun j => (D'.z v).step (D'.R v - j)) e =
      Inv_100.pull q (exists_unimodular_of_eval_independent (D.g v) fun j => (D.z v).step (D.R v - j)) e := fun v => by
    rw [← reindexed_degree_bound hq.1 (D.det v) (D'.det v) (by rw [matrix_row_polynomial, matrix_row_polynomial, hg, hg, hq.2])
      fun i j h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)]
    simp only [hz, hR, scaled_step_sub_eq hq.1 (D.int v)]
  have comap : ∀ (n : ℕ) (t : Matrix (Fin n) (Fin e) K) (B : Fin k → M.Sub (Fin n)),
      (⨅ v, B v).exi_108 t = ⨅ v, (B v).exi_108 t := fun n t B =>
    GaloisConnection.u_iInf (l := int_102.Sub.map t) (u := int_102.Sub.exi_108 t) fun _ _ => int_102.Sub.map_le_iff_le_comap_2
  simp only [filtration_eq_inf_local, node, Inv_100.pull, comap]
  exact iInf_comm

theorem galois_weight_support_bound (hq : 0 < q) (D D' : Data_1 M k) (hR : D'.arithmetic_compatibility_of_three_comparisons = q * D.arithmetic_compatibility_of_three_comparisons) (a : ℝ) : D'.exists_common_coordinate_indexing a ≤ q * D.exists_common_coordinate_indexing (a / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h₁ : (q : ℤ) * (⌈a / q⌉ - 1) < ⌈a⌉ := by
    have := Int.ceil_lt_add_one (a / q)
    rw [Int.lt_ceil]
    push_cast
    rw [← lt_div_iff₀' hq']
    linarith
  have h₂ : (q : ℤ) * ((D.arithmetic_compatibility_of_three_comparisons : ℤ) - ⌈a / q⌉ + 1) ≤ q * D.exists_common_coordinate_indexing (a / q) :=
    mul_le_mul_of_nonneg_left (Int.self_le_toNat _) (Nat.cast_nonneg q)
  rw [Data_1.exists_common_coordinate_indexing, Int.toNat_le, hR]
  push_cast
  linarith

variable [Infinite K]
theorem scaled_filtration_identity (hq : polynomial_matrix_condition_over_field K q) (D D' : Data_1 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) {p : K × K} (hp : p ≠ 0) :
    D'.exi_107.exi_113 p = (q : ℝ≥0) • D.exi_107.exi_113 (p.1 ^ q, p.2 ^ q) := by
  have hp' : (p.1 ^ q, p.2 ^ q) ≠ 0 := fun h0 => hp (by
    rw [Prod.ext_iff] at h0 ⊢
    exact ⟨pow_eq_zero_iff hq.1.ne' |>.1 h0.1, pow_eq_zero_iff hq.1.ne' |>.1 h0.2⟩)
  refine Mri_100.eq_of_step_and_mass_bounds (fun a => ?_) ?_
  · rw [Mri_100.smul_step_bounds (by exact_mod_cast hq.1.ne'), Data_1.binary_monomial_pushforward, Data_1.binary_monomial_pushforward, NNReal.coe_natCast]
    have idx := galois_weight_support_bound hq.1 D D' (by simp only [Data_1.arithmetic_compatibility_of_three_comparisons, hR, Finset.mul_sum]) a
    let 𝔟 : SaturatedSiegelFamilyData M := ⟨Inv_100.pull q (D.map_product_le_add_degree_1 (D.exists_common_coordinate_indexing (a / q))), pull_is_saturated hq (D.degree_filtration_saturated _) (D.degree_filtration_saturated _).mul⟩
    have le : D'.model_at_level (D'.exists_common_coordinate_indexing a) ≤ 𝔟 := by
      refine D'.model_at_level_le ((pull_degree_filtration hq D D' hg hz hR _).trans_le (pull_le_of_pointwise fun r hr => D.degree_piece_le_of_le ?_))
      exact Nat.le_of_lt_succ (Nat.lt_of_not_le fun h => by have := (lt_div_iff_mul_add_lt hr _ _).1 h; omega)
    exact (SaturatedSiegelFamilyData.fiber_bound_mono le p).trans (iSup_le fun e => map_pull_monomial_le_1 hq.1 p e fun n =>
      le_iSup (fun n => ((D.model_at_level (D.exists_common_coordinate_indexing (a / q))).b n).map (binary_monomial_row (p.1 ^ q, p.2 ^ q) n)) n)
  · simp only [Mri_100.residue_weight_eq_succ, D.projection_weight_eq_sum_1 hp', D'.projection_weight_eq_sum_1 hp, hz, Finset.mul_sum, le_refl]

theorem projective_value_pow (hq : polynomial_matrix_condition_over_field K q) (D D' : Data_1 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) {p : K × K} (hp : p ≠ 0) :
    D'.exi_107.exi_113 p = (q : ℝ≥0) • D.exi_107.exi_113 (p.1 ^ q, p.2 ^ q) := by
  let E : Data_1 M k := ⟨D'.g, D'.det, D'.exists_uniform_weight_relation, D'.z, fun v => q * D.R v, fun v => hz v ▸ (D.int v).smul q⟩
  have := data_reindex_shift E D' (Function.Embedding.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp [E])
    (fun w hw => absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
  rw [← scaled_filtration_identity hq D E hg hz (fun _ => rfl) hp]
  simpa using this

end NumberFieldGenerationBounds
end weighted_atlas_transform
end Ari_102
