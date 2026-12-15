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
  have hn : (-β) ^ Λ.q = -β ^ Λ.q := by
    simpa [Λ.residue_field_map_factorization_1, zero_pow Λ.q_pos.ne'] using congrArg (eval 0) (Λ.poly β)
  have h := congrArg (aeval (C α * X)) (Λ.poly (-β))
  rw [map_pow, map_sub, map_sub, map_pow, aeval_X, aeval_C, aeval_C, Λ.residue_field_map_factorization_1, hn] at h
  simp only [algebraMap_eq, map_neg, sub_neg_eq_add, mul_pow] at h
  simp only [h, map_add, map_mul, map_pow, expand_C, expand_X]

theorem prime_power_matrix_condition (P i : ℕ) [Fact P.Prime] [CharP K P] : polynomial_matrix_condition_over_field K (P ^ i) := by
  refine ⟨pow_pos (Fact.out : P.Prime).pos i, fun α β => ?_⟩
  rw [add_pow_char_pow, mul_pow, ← C_pow, ← C_pow]
  simp

theorem scaled_step_sub_eq (hq : 0 < q) {z : M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) (j : ℕ) :
    ((q : ℝ≥0) • z).step ((q * R : ℕ) - j) = z.step (R - (j / q : ℕ)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Mri_100.smul_step_bounds (by exact_mod_cast hq.ne'), hz.1, NNReal.coe_natCast]
  congr 1
  have e1 : ((q * R : ℕ) - j : ℝ) / q = (R : ℤ) + -((j : ℝ) / q) := by
    rw [Nat.cast_mul, sub_div, mul_div_cancel_left₀ _ hq'.ne', Int.cast_natCast, sub_eq_add_neg]
  rw [e1, Int.ceil_intCast_add, Int.ceil_neg, Int.floor_div_natCast, Int.floor_natCast,
      ← Int.natCast_div]
  simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, sub_eq_add_neg]

theorem pull_degree_filtration (hq : polynomial_matrix_condition_over_field K q) (D D' : Data_1 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) (e : ℕ) :
    D'.map_111 e = Inv_100.pull q D.map_111 e := by
  calc D'.map_111 e = ⨅ v, exists_unimodular_of_eval_independent (D'.g v) (fun j => (D.z v).step (D.R v - (j / q : ℕ))) e := by
        have hs := fun v j => scaled_step_sub_eq (M := M) hq.1 (D.int v) j
        simp only [filtration_eq_inf_local, hz, hR, hs]
    _ = ⨅ v, Inv_100.pull q (exists_unimodular_of_eval_independent (D.g v) fun j => (D.z v).step (D.R v - j)) e := iInf_congr fun v =>
        reindexed_degree_bound (g := D.g v) (g' := D'.g v) (A := fun j => (D.z v).step (D.R v - j)) hq.1
            (D.det v) (D'.det v)
          (by rw [matrix_row_polynomial, matrix_row_polynomial, hq.2, hg, hg])
          (fun i j h => (D.z v).anti (by simp only [sub_le_sub_iff_left, Nat.cast_le]; exact h)) e
    _ = Inv_100.pull q D.map_111 e :=
        by simp only [Inv_100.pull, Data_1.map_111, exists_unimodular_of_eval_independent, Fin_101.comap_finite_infimum]; exact iInf_comm

theorem galois_weight_support_bound (hq : 0 < q) (D D' : Data_1 M k) (hR : D'.arithmetic_compatibility_of_three_comparisons = q * D.arithmetic_compatibility_of_three_comparisons) (a : ℝ) : D'.exists_common_coordinate_indexing a ≤
    q * D.exists_common_coordinate_indexing (a / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h2 : (((q : ℤ) * (⌈a / q⌉ - 1) : ℤ) : ℝ) < (⌈a⌉ : ℤ) := by
    push_cast; exact
        ((lt_div_iff₀' hq').1 (by linarith [Int.ceil_lt_add_one (a / q)])).trans_le (Int.le_ceil a)
  have h3 := mul_le_mul_of_nonneg_left (Int.self_le_toNat ((D.arithmetic_compatibility_of_three_comparisons : ℤ) - ⌈a / q⌉ + 1))
      (Int.natCast_nonneg q)
  simp only [Data_1.exists_common_coordinate_indexing, hR, Int.toNat_le, Nat.cast_mul]
  linarith [Int.cast_lt.1 h2]

variable [Infinite K]
theorem scaled_filtration_identity (hq : polynomial_matrix_condition_over_field K q) (D D' : Data_1 M k)
    (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) {p : K × K} (hp : p ≠ 0) :
    D'.exi_107.exi_113 p = (q : ℝ≥0) • D.exi_107.exi_113 (p.1 ^ q, p.2 ^ q) := by
  have h_loc_4634 : D'.arithmetic_compatibility_of_three_comparisons = q * D.arithmetic_compatibility_of_three_comparisons := by simp only [Data_1.arithmetic_compatibility_of_three_comparisons, hR, ← Finset.mul_sum]
  have hp' : (p.1 ^ q, p.2 ^ q) ≠ 0 := by simpa [Prod.ext_iff, pow_eq_zero_iff hq.1.ne'] using hp
  refine Mri_100.eq_of_step_and_mass_bounds (fun a => ?_) (le_of_eq ?_)
  · rw [Mri_100.smul_step_bounds
      (by exact_mod_cast hq.1.ne'), D.binary_monomial_pushforward, D'.binary_monomial_pushforward, NNReal.coe_natCast]
    have hi := galois_weight_support_bound hq.1 D D' h_loc_4634 a
    generalize D.exists_common_coordinate_indexing (a / q) = e0, D'.exists_common_coordinate_indexing a = e at hi ⊢
    let 𝔟 : SaturatedSiegelFamilyData M := ⟨Inv_100.pull q (D.map_product_le_add_degree_1 e0), pull_is_saturated hq (D.degree_filtration_saturated e0) (D.degree_filtration_saturated e0).mul⟩
    have hle : D'.model_at_level e ≤ 𝔟 := D'.model_at_level_le <| by
      rw [pull_degree_filtration hq D D' hg hz hR]
      refine pull_le_of_pointwise fun r hr => D.degree_piece_le_of_le ?_
      exact Nat.lt_succ_iff.1
          ((Nat.div_lt_iff_lt_mul hq.1).2 (by rw [Nat.succ_mul, mul_comm]; omega))
    unfold SaturatedSiegelFamilyData.exi_113
    refine iSup_le fun n => (int_102.Sub.map_monomial_1 _ (SaturatedSiegelFamilyData.le_iff_pointwise.1 hle n)).trans ?_
    exact map_pull_monomial_le_1 hq.1 p n fun m => le_iSup (fun m => (D.map_product_le_add_degree_1 e0 m).map (binary_monomial_row _ m)) m
  · rw [Mri_100.residue_weight_eq_succ, D.projection_weight_eq_sum_1 hp', D'.projection_weight_eq_sum_1 hp, Finset.mul_sum]
    simp only [hz, Mri_100.residue_weight_eq_succ]

omit [Infinite K] in
private theorem bounded_filtration_smul_3 (hq : 0 < q) {z : M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) :
    is_bounded_integral_filtration ((q : ℝ≥0) • z) (q * R) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : ∀ a, ((q : ℝ≥0) • z).step a = z.step ⌈a / q⌉ := fun a => by
    rw [Mri_100.smul_step_bounds (by exact_mod_cast hq.ne'), NNReal.coe_natCast, hz.1]
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have key : ∀ x : ℝ, ⌈x / q⌉ = -(⌊-x⌋ / q) := fun x => by
      rw [← Int.floor_div_natCast, neg_div, Int.floor_neg, neg_neg]
    rw [hs, hs, key, key, Int.floor_neg, Int.floor_neg, Int.ceil_intCast]
  · have : -((q * R : ℕ) : ℝ) / q = ((-R : ℤ) : ℝ) := by
      rw [Nat.cast_mul, neg_div, mul_div_cancel_left₀ _ hq'.ne']; simp
    rw [hs, this, Int.ceil_intCast]
    exact_mod_cast hz.2.1
  · have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have : ⌈((q * R : ℕ) + 1 : ℝ)     / q⌉ = ((R + 1 : ℕ) : ℤ) := Int.ceil_eq_iff.2
      ⟨by push_cast; rw [lt_div_iff₀  hq']; nlinarith, by push_cast; rw [div_le_iff₀ hq']; nlinarith⟩
    rw [hs, this]
    exact_mod_cast hz.2.2

theorem projective_value_pow (hq : polynomial_matrix_condition_over_field K q) (D D' : Data_1 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) {p : K × K} (hp : p ≠ 0) :
    D'.exi_107.exi_113 p = (q : ℝ≥0) • D.exi_107.exi_113 (p.1 ^ q, p.2 ^ q) := by
  let D'' : Data_1 M k :=
    { D' with R := fun v => q * D.R v, int :=
        fun v => by rw [hz]; exact bounded_filtration_smul_3 hq.1 (D.int v) }
  have h := data_reindex_shift D'' D' (Function.Embedding.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩)
    (fun v => by simp [D'']) (fun w hw => (hw ⟨w, rfl⟩).elim) p 1 one_ne_zero
  simp only [one_smul, Pi.zero_apply, Finset.sum_const_zero, Int.cast_zero, Mri_100.scalar_action_zero] at h
  rw [h]
  exact scaled_filtration_identity hq D D'' hg hz (fun v => rfl) hp

end NumberFieldGenerationBounds
end weighted_atlas_transform
end Ari_102
