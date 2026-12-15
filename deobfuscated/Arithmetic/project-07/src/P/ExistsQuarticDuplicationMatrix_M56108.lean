module
public import P.PowSubPowFactor_M59017

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1

namespace FiniteIndexSets

def large_parameter_bound_add {ι : Type*} (k : ℕ) (a : ℝ) (complex_transform_relation base_point_free_affine_embedding_principle : Finset ι) (c : ι → ℝ) (p d : ι → ℕ) (s t : ℝ) : ℝ :=
  a * s ^ 2 * t ^ k + ∑ i ∈ complex_transform_relation, c i * t ^ d i + ∑ i ∈ base_point_free_affine_embedding_principle, c i * s ^ p i * t ^ d i

theorem exponent_le_sum_exponent_of_injective {σ Y : ℝ} (hσ : 0 < σ) (hY : 1 ≤ Y) (h_loc_23827 : σ ≤ Y) {k p j : ℕ} (hp : 1 ≤ p)
    (hpj : p + j ≤ k + 1) (eva_108 : ¬ (p = 1 ∧ j = k)) :
    Y * ((2 * σ) ^ p * Y ^ j) ≤ 2 ^ p * (σ * (1 + σ)) * Y ^ k := by
  have h_loc_6230 : 0 ≤ Y ^ k := by positivity
  rcases Nat.lt_or_ge p 2 with h | h
  · obtain rfl : p = 1 := by omega
    have hj : j + 1 ≤ k := by omega
    have h1 : Y ^ (j + 1) ≤ Y ^ k := pow_le_pow_right₀ hY hj
    calc Y * ((2 * σ) ^ 1 * Y ^ j) = 2 * σ * Y ^ (j + 1) := by ring
      _ ≤ 2 * σ * Y ^ k := by gcongr
      _ ≤ 2 ^ 1 * (σ * (1 + σ)) * Y ^ k := by
        have h3 : 0 ≤ σ ^ 2 * Y ^ k := by positivity
        nlinarith [h3]
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    have hj : q + j + 1 ≤ k := by omega
    have h1 : σ ^ q ≤ Y ^ q := pow_le_pow_left₀ hσ.le h_loc_23827 q
    have h2 : Y ^ (q + j + 1) ≤ Y ^ k := pow_le_pow_right₀ hY hj
    calc Y * ((2 * σ) ^ (q + 2) * Y ^ j) = 2 ^ (q + 2) * σ ^ 2 * (σ ^ q * Y ^ (j + 1)) := by ring
      _ ≤ 2 ^ (q + 2) * σ ^ 2 * (Y ^ q * Y ^ (j + 1)) := by gcongr
      _ = 2 ^ (q + 2) * σ ^ 2 * Y ^ (q + j + 1) := by ring
      _ ≤ 2 ^ (q + 2) * σ ^ 2 * Y ^ k := by gcongr
      _ ≤ 2 ^ (q + 2) * (σ * (1 + σ)) * Y ^ k := by gcongr; nlinarith

theorem exists_quartic_duplication_matrix {ι : Type*} (k : ℕ) (a : ℝ) (ha : a ≠ 0) (complex_transform_relation base_point_free_affine_embedding_principle : Finset ι) (c : ι → ℝ) (p d : ι → ℕ)
    (hSA : ∀ i ∈ complex_transform_relation, c i ≠ 0) (hinj : Set.InjOn d complex_transform_relation)
    (hSR : ∀ i ∈ base_point_free_affine_embedding_principle, 1 ≤ p i ∧ p i + d i ≤ k + 1 ∧ ¬ (p i = 1 ∧ d i = k)) {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (B σ G : ℝ) (s t : Fin 2 → ℝ), C ≤ B → C ≤ σ * B → σ ≤ B →
      G ≤ σ ^ 2 * B ^ k → 0 < s 0 * s 1 → 0 < t 0 * t 1 → (∀ i, σ ≤ |s i| ∧ |s i| ≤ 2 * σ ∧
        e * B ≤ |t i| ∧ e * |t i| ≤ B ∧ |large_parameter_bound_add k a complex_transform_relation base_point_free_affine_embedding_principle c p d (s i) (t i)| ≤ G) →
      |s 0 - s 1| ≤ C * (G / (σ * B ^ k) + |t 0 - t 1| * σ / B) := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ x : ℝ, x = e ^ 2 := ⟨_, rfl⟩
  have h_lt_505 : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨exists_subgroup_matrix_decomposition, root_coroot_compatibility_3, hA⟩ := eventual_pair_growth_sum complex_transform_relation c d h_lt_505 hSA hinj
  obtain ⟨zilber_pink_height_conjecture, h_loc_5254⟩ : ∃ x : ℝ, x = ∑ i ∈ base_point_free_affine_embedding_principle, |c i| * 2 ^ p i := ⟨_, rfl⟩
  obtain ⟨h_arg_9132, hKP⟩ : ∃ x : ℝ, x = ∑ i ∈ base_point_free_affine_embedding_principle, |c i| * p i * 2 ^ p i := ⟨_, rfl⟩
  obtain ⟨h_arg_8143, h_le_3709⟩ : ∃ x : ℝ, x = ∑ i ∈ base_point_free_affine_embedding_principle, |c i| * d i * 2 ^ p i := ⟨_, rfl⟩
  obtain ⟨h_arg_11687, h_le_4909⟩ : ∃ x : ℝ, x = 4 * k * |a| + max exists_subgroup_matrix_decomposition 0 * (1 + 4 * |a| + zilber_pink_height_conjecture) + h_arg_8143 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ x : ℝ, x = |a| * ρ ^ k := ⟨_, rfl⟩
  have ha0 : 0 < |a| := abs_pos.mpr ha
  have h_lt_325 : 0 < L := by rw [hL]; positivity
  have h_le_8830 : 0 ≤ zilber_pink_height_conjecture := by rw [h_loc_5254]; exact Finset.sum_nonneg fun i _ => by positivity
  have h_le_4812 : 0 ≤ h_arg_9132 := by rw [hKP]; exact Finset.sum_nonneg fun i _ => by positivity
  have h_le_175 : 0 ≤ h_arg_8143 := by rw [h_le_3709]; exact Finset.sum_nonneg fun i _ => by positivity
  have h_le_2845 : 0 ≤ max exists_subgroup_matrix_decomposition 0 := le_max_right _ _
  have h_le_7052 : 0 ≤ h_arg_11687 := by rw [h_le_4909]; positivity
  have tan_101 : 0 ≤ (h_arg_9132 + 2 + h_arg_11687) / L := by positivity
  refine ⟨2 + |root_coroot_compatibility_3| + (h_arg_9132 + 2 + h_arg_11687) / L, by linarith [abs_nonneg root_coroot_compatibility_3], ?_⟩
  intro B σ G s t hB h_ne_zero_707 hσ hG hs _ht h_mem_1423
  obtain ⟨C, hC⟩ : ∃ x : ℝ, x = 2 + |root_coroot_compatibility_3| + (h_arg_9132 + 2 + h_arg_11687) / L := ⟨_, rfl⟩
  rw [← hC] at hB h_ne_zero_707 ⊢
  have intermediate_field_matrix_2 : h_arg_9132 + 2 + h_arg_11687 ≤ C * L := by
    have h1 : (h_arg_9132 + 2 + h_arg_11687) / L * L = h_arg_9132 + 2 + h_arg_11687 := div_mul_cancel₀ _ h_lt_325.ne'
    have h2 : 0 ≤ (2 + |root_coroot_compatibility_3|) * L := by positivity
    rw [hC, add_mul, h1]; linarith
  have finite_group_eq : 2 ≤ C := by rw [hC]; linarith [abs_nonneg root_coroot_compatibility_3]
  have h_le_3236 : root_coroot_compatibility_3 ≤ C := by rw [hC]; linarith [le_abs_self root_coroot_compatibility_3]
  obtain ⟨h_arg_1025, h_arg_13002, h_arg_3396, h_arg_3083, height_cons_one_le_sum⟩ := h_mem_1423 0
  obtain ⟨h_arg_12891, h_arg_9596, h_loc_1822, h_arg_3127, hv1⟩ := h_mem_1423 1
  have hB0 : 0 < B := by linarith
  have h_le_6533 : 0 < σ := by
    by_contra hn
    rw [not_lt] at hn
    linarith [mul_le_mul_of_nonneg_right hn hB0.le]
  have he1 : e ≤ 1 := by
    have h1 : e * (e * B) ≤ B := le_trans (mul_le_mul_of_nonneg_left h_arg_3396 he.le) h_arg_3083
    by_contra hn
    rw [not_le] at hn
    have h3 : 1 < e * e := one_lt_mul_of_lt_of_le hn hn.le
    have h4 : B < (e * e) * B := lt_mul_of_one_lt_left hB0 h3
    rw [mul_assoc] at h4
    linarith
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = B / e := ⟨_, rfl⟩
  have scale_eq : B ≤ Y := by rw [hY, le_div_iff₀ he]; exact mul_le_of_le_one_right hB0.le he1
  have h_mem_1528 : 0 < Y := by linarith
  have h_le_6454 : 1 ≤ Y := by linarith
  have h_loc_23827 : σ ≤ Y := by linarith
  have htY : ∀ i, |t i| ≤ Y := fun i => by
    rw [hY, le_div_iff₀ he]; linarith [(h_mem_1423 i).2.2.2.1]
  have h_le_5517 : ∀ i, ρ * Y ≤ |t i| := fun i => by
    have h1 : ρ * Y = e * B := by rw [hρ, hY]; field_simp
    rw [h1]; exact (h_mem_1423 i).2.2.1
  have h_le_8162 : C ≤ σ * Y := le_trans h_ne_zero_707 (mul_le_mul_of_nonneg_left scale_eq h_le_6533.le)
  have h_le_2627 : C ≤ Y := le_trans hB scale_eq
  have h_le_8010 : 1 + σ ≤ σ * Y := by
    have h2 : σ * 2 ≤ σ * Y := mul_le_mul_of_nonneg_left (by linarith) h_le_6533.le
    linarith
  have h_le_4088 : (1 + σ) * C ≤ 2 * (σ * Y) := by
    have h2 : σ * C ≤ σ * Y := mul_le_mul_of_nonneg_left h_le_2627 h_le_6533.le
    have h3 : (1 + σ) * C = C + σ * C := by ring
    linarith
  have hne_106 : 0 ≤ G := le_trans (abs_nonneg _) height_cons_one_le_sum
  have h_loc_23661 : G ≤ σ ^ 2 * Y ^ k :=
    le_trans hG (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0.le scale_eq k) (by positivity))
  have hw1 : ∀ i ∈ base_point_free_affine_embedding_principle, Y * ((2 * σ) ^ p i * Y ^ d i) ≤ 2 ^ p i * (σ * (1 + σ)) * Y ^ k :=
    fun i hi => exponent_le_sum_exponent_of_injective h_le_6533 h_le_6454 h_loc_23827 (hSR i hi).1 (hSR i hi).2.1 (hSR i hi).2.2
  have exists_norm_reduction : ∀ i ∈ base_point_free_affine_embedding_principle, (2 * σ) ^ p i * Y ^ d i ≤ 2 ^ p i * σ ^ 2 * Y ^ k := fun i hi => by
    have h3 : 2 ^ p i * (σ * (1 + σ)) * Y ^ k ≤ Y * (2 ^ p i * σ ^ 2 * Y ^ k) := by
      have h4 : 0 ≤ (2 : ℝ) ^ p i * σ * Y ^ k := by positivity
      calc 2 ^ p i * (σ * (1 + σ)) * Y ^ k = (2 ^ p i * σ * Y ^ k) * (1 + σ) := by ring
        _ ≤ (2 ^ p i * σ * Y ^ k) * (σ * Y) := mul_le_mul_of_nonneg_left h_le_8010 h4
        _ = Y * (2 ^ p i * σ ^ 2 * Y ^ k) := by ring
    exact le_of_mul_le_mul_left (le_trans (hw1 i hi) h3) h_mem_1528
  have commuting_matrix_polynomial_relation : ∀ i, ∀ n : ℕ, |s i| ^ n ≤ (2 * σ) ^ n := fun i n =>
    pow_le_pow_left₀ (abs_nonneg _) (h_mem_1423 i).2.1 n
  have htp : ∀ i, ∀ n : ℕ, |t i| ^ n ≤ Y ^ n := fun i n => pow_le_pow_left₀ (abs_nonneg _) (htY i) n
  obtain ⟨analytic_family_algebra, hPR⟩ : ∃ x : ℝ, x = ∑ i ∈ base_point_free_affine_embedding_principle, c i * pair_growth_term (s 0) (s 1) (p i) * t 0 ^ d i := ⟨_, rfl⟩
  obtain ⟨RationalGradedStabilizer, h_le_4957⟩ : ∃ x : ℝ, x = ∑ i ∈ complex_transform_relation, c i * pair_growth_term (t 0) (t 1) (d i) := ⟨_, rfl⟩
  obtain ⟨is_conjugate_at_level, hQR⟩ : ∃ x : ℝ, x = ∑ i ∈ base_point_free_affine_embedding_principle, c i * s 1 ^ p i * pair_growth_term (t 0) (t 1) (d i) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ x : ℝ, x = a * (s 0 + s 1) * t 0 ^ k + analytic_family_algebra := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ x : ℝ, x = a * s 1 ^ 2 * pair_growth_term (t 0) (t 1) k + RationalGradedStabilizer + is_conjugate_at_level := ⟨_, rfl⟩
  have local_valuation_transfer_of_variable_family : large_parameter_bound_add k a complex_transform_relation base_point_free_affine_embedding_principle c p d (s 0) (t 0) - large_parameter_bound_add k a complex_transform_relation base_point_free_affine_embedding_principle c p d (s 1) (t 1) =
      (s 0 - s 1) * P + (t 0 - t 1) * Q := by
    have eA : ∑ i ∈ complex_transform_relation, c i * t 0 ^ d i - ∑ i ∈ complex_transform_relation, c i * t 1 ^ d i = (t 0 - t 1) * RationalGradedStabilizer := by
      rw [← Finset.sum_sub_distrib, h_le_4957, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (c i) * pow_sub_pow_factor (t 0) (t 1) (d i)
    have projection_relations_vanish : ∑ i ∈ base_point_free_affine_embedding_principle, c i * s 0 ^ p i * t 0 ^ d i - ∑ i ∈ base_point_free_affine_embedding_principle, c i * s 1 ^ p i * t 1 ^ d i =
        (s 0 - s 1) * analytic_family_algebra + (t 0 - t 1) * is_conjugate_at_level := by
      rw [← Finset.sum_sub_distrib, hPR, hQR, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (c i * t 0 ^ d i) * pow_sub_pow_factor (s 0) (s 1) (p i) +
        (c i * s 1 ^ p i) * pow_sub_pow_factor (t 0) (t 1) (d i)
    have leibniz_defect_le_1 := pow_sub_pow_factor (t 0) (t 1) k
    simp only [large_parameter_bound_add]
    rw [hP, hQ]
    linear_combination eA + projection_relations_vanish + (a * s 1 ^ 2) * leibniz_defect_le_1
  have h_le_8019 : 2 * σ * Y * |analytic_family_algebra| ≤ h_arg_9132 * (σ * (1 + σ)) * Y ^ k := by
    have h1 : 2 * σ * Y * |analytic_family_algebra| ≤
        ∑ i ∈ base_point_free_affine_embedding_principle, 2 * σ * Y * (|c i| * |pair_growth_term (s 0) (s 1) (p i)| * |t 0| ^ d i) := by
      rw [← Finset.mul_sum, hPR]
      refine mul_le_mul_of_nonneg_left
        (le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)) (by positivity)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_mul, abs_mul, abs_pow]
    refine le_trans h1 ?_
    rw [hKP, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hq := mul_abs_pair_growth_le (h_mem_1423 0).2.1 (h_mem_1423 1).2.1 (p i)
    calc 2 * σ * Y * (|c i| * |pair_growth_term (s 0) (s 1) (p i)| * |t 0| ^ d i)
        = |c i| * ((2 * σ) * |pair_growth_term (s 0) (s 1) (p i)|) * (Y * |t 0| ^ d i) := by ring
      _ ≤ |c i| * (p i * (2 * σ) ^ p i) * (Y * Y ^ d i) := by
          gcongr
          exact htY 0
      _ = |c i| * p i * (Y * ((2 * σ) ^ p i * Y ^ d i)) := by ring
      _ ≤ |c i| * p i * (2 ^ p i * (σ * (1 + σ)) * Y ^ k) :=
          mul_le_mul_of_nonneg_left (hw1 i hi) (by positivity)
      _ = |c i| * p i * 2 ^ p i * (σ * (1 + σ)) * Y ^ k := by ring
  have h_le_3749 : |analytic_family_algebra| ≤ L * σ * Y ^ k := by
    have hpos : 0 < 2 * σ * Y := by positivity
    have h_loc_6230 : 0 ≤ Y ^ k := by positivity
    have h1 : 2 * σ * Y * (C * |analytic_family_algebra|) ≤ 2 * σ * Y * (h_arg_9132 * σ * Y ^ k) := by
      calc 2 * σ * Y * (C * |analytic_family_algebra|) = C * (2 * σ * Y * |analytic_family_algebra|) := by ring
        _ ≤ C * (h_arg_9132 * (σ * (1 + σ)) * Y ^ k) := by gcongr
        _ = (h_arg_9132 * σ * Y ^ k) * ((1 + σ) * C) := by ring
        _ ≤ (h_arg_9132 * σ * Y ^ k) * (2 * (σ * Y)) := by gcongr
        _ = 2 * σ * Y * (h_arg_9132 * σ * Y ^ k) := by ring
    have h2 : C * |analytic_family_algebra| ≤ h_arg_9132 * σ * Y ^ k := le_of_mul_le_mul_left h1 hpos
    have h3 : h_arg_9132 * σ * Y ^ k ≤ (C * L) * σ * Y ^ k := by gcongr; linarith
    have h4 : C * |analytic_family_algebra| ≤ C * (L * σ * Y ^ k) := by linarith
    exact le_of_mul_le_mul_left h4 (by linarith)
  have hsub : ∀ x y : ℝ, |x - y| ≤ |x| + |y| := fun x y => by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  have hsum : |s 0 + s 1| = |s 0| + |s 1| := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos h1, abs_of_pos h2, abs_of_pos (by linarith)]
    · rw [abs_of_neg h1, abs_of_neg h2, abs_of_neg (by linarith)]; ring
  have h_loc_3471 : 2 * (L * σ * Y ^ k) ≤ |a * (s 0 + s 1) * t 0 ^ k| := by
    rw [abs_mul, abs_mul, abs_pow, hsum, hL]
    have h1 : (ρ * Y) ^ k ≤ |t 0| ^ k := pow_le_pow_left₀ (by positivity) (h_le_5517 0) k
    have h2 : 2 * σ ≤ |s 0| + |s 1| := by linarith
    calc 2 * (|a| * ρ ^ k * σ * Y ^ k) = |a| * (2 * σ) * (ρ * Y) ^ k := by ring
      _ ≤ |a| * (|s 0| + |s 1|) * |t 0| ^ k := by gcongr
  have hPb : L * σ * Y ^ k ≤ |P| := by
    have h1 := abs_add_le P (-analytic_family_algebra)
    rw [abs_neg, show P + -analytic_family_algebra = a * (s 0 + s 1) * t 0 ^ k by rw [hP]; ring] at h1
    linarith
  have hA1 : |∑ i ∈ complex_transform_relation, c i * t 1 ^ d i| ≤ (1 + 4 * |a| + zilber_pink_height_conjecture) * (σ ^ 2 * Y ^ k) := by
    have hR1 : |∑ i ∈ base_point_free_affine_embedding_principle, c i * s 1 ^ p i * t 1 ^ d i| ≤ zilber_pink_height_conjecture * (σ ^ 2 * Y ^ k) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      rw [h_loc_5254, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_mul, abs_pow, abs_pow]
      calc |c i| * |s 1| ^ p i * |t 1| ^ d i ≤ |c i| * ((2 * σ) ^ p i * Y ^ d i) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (commuting_matrix_polynomial_relation 1 (p i)) (htp 1 (d i)) (by positivity)
              (by positivity)) (abs_nonneg _)
        _ ≤ |c i| * (2 ^ p i * σ ^ 2 * Y ^ k) := mul_le_mul_of_nonneg_left (exists_norm_reduction i hi) (abs_nonneg _)
        _ = |c i| * 2 ^ p i * (σ ^ 2 * Y ^ k) := by ring
    have hM1 : |a * s 1 ^ 2 * t 1 ^ k| ≤ 4 * |a| * (σ ^ 2 * Y ^ k) := by
      rw [abs_mul, abs_mul, abs_pow, abs_pow]
      calc |a| * |s 1| ^ 2 * |t 1| ^ k ≤ |a| * (2 * σ) ^ 2 * Y ^ k :=
            mul_le_mul (mul_le_mul_of_nonneg_left (commuting_matrix_polynomial_relation 1 2) (abs_nonneg _)) (htp 1 k)
              (by positivity) (by positivity)
        _ = 4 * |a| * (σ ^ 2 * Y ^ k) := by ring
    have e1 : ∑ i ∈ complex_transform_relation, c i * t 1 ^ d i =
        large_parameter_bound_add k a complex_transform_relation base_point_free_affine_embedding_principle c p d (s 1) (t 1) - a * s 1 ^ 2 * t 1 ^ k -
        ∑ i ∈ base_point_free_affine_embedding_principle, c i * s 1 ^ p i * t 1 ^ d i := by
      simp only [large_parameter_bound_add]; ring
    rw [e1]
    have h4 := hsub (large_parameter_bound_add k a complex_transform_relation base_point_free_affine_embedding_principle c p d (s 1) (t 1) - a * s 1 ^ 2 * t 1 ^ k)
      (∑ i ∈ base_point_free_affine_embedding_principle, c i * s 1 ^ p i * t 1 ^ d i)
    have h5 := hsub (large_parameter_bound_add k a complex_transform_relation base_point_free_affine_embedding_principle c p d (s 1) (t 1)) (a * s 1 ^ 2 * t 1 ^ k)
    linarith
  have hQb : Y * |Q| ≤ h_arg_11687 * (σ ^ 2 * Y ^ k) := by
    have tangent_size_one_of_height_axioms : Y * |a * s 1 ^ 2 * pair_growth_term (t 0) (t 1) k| ≤ 4 * k * |a| * (σ ^ 2 * Y ^ k) := by
      rw [abs_mul, abs_mul, abs_pow]
      have hq := mul_abs_pair_growth_le (htY 0) (htY 1) k
      calc Y * (|a| * |s 1| ^ 2 * |pair_growth_term (t 0) (t 1) k|)
          = |a| * |s 1| ^ 2 * (Y * |pair_growth_term (t 0) (t 1) k|) := by ring
        _ ≤ |a| * (2 * σ) ^ 2 * (k * Y ^ k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (commuting_matrix_polynomial_relation 1 2) (abs_nonneg _)) hq (by positivity)
              (by positivity)
        _ = 4 * k * |a| * (σ ^ 2 * Y ^ k) := by ring
    have rat_norm_inv_two_le_one : Y * |RationalGradedStabilizer| ≤ max exists_subgroup_matrix_decomposition 0 * ((1 + 4 * |a| + zilber_pink_height_conjecture) * (σ ^ 2 * Y ^ k)) := by
      have h1 := hA Y (t 0) (t 1) (by linarith) (htY 0) (htY 1) (h_le_5517 1)
      rw [← h_le_4957] at h1
      calc Y * |RationalGradedStabilizer| ≤ exists_subgroup_matrix_decomposition * |∑ i ∈ complex_transform_relation, c i * t 1 ^ d i| := h1
        _ ≤ max exists_subgroup_matrix_decomposition 0 * |∑ i ∈ complex_transform_relation, c i * t 1 ^ d i| :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
        _ ≤ max exists_subgroup_matrix_decomposition 0 * ((1 + 4 * |a| + zilber_pink_height_conjecture) * (σ ^ 2 * Y ^ k)) := mul_le_mul_of_nonneg_left hA1 h_le_2845
    have hq3 : Y * |is_conjugate_at_level| ≤ h_arg_8143 * (σ ^ 2 * Y ^ k) := by
      rw [hQR, h_le_3709, Finset.sum_mul]
      refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) h_mem_1528.le) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_mul, abs_pow]
      have hq := mul_abs_pair_growth_le (htY 0) (htY 1) (d i)
      calc Y * (|c i| * |s 1| ^ p i * |pair_growth_term (t 0) (t 1) (d i)|)
          = |c i| * |s 1| ^ p i * (Y * |pair_growth_term (t 0) (t 1) (d i)|) := by ring
        _ ≤ |c i| * (2 * σ) ^ p i * (d i * Y ^ d i) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (commuting_matrix_polynomial_relation 1 (p i)) (abs_nonneg _)) hq (by positivity)
              (by positivity)
        _ = |c i| * d i * ((2 * σ) ^ p i * Y ^ d i) := by ring
        _ ≤ |c i| * d i * (2 ^ p i * σ ^ 2 * Y ^ k) :=
            mul_le_mul_of_nonneg_left (exists_norm_reduction i hi) (by positivity)
        _ = |c i| * d i * 2 ^ p i * (σ ^ 2 * Y ^ k) := by ring
    have h4 : |Q| ≤ |a * s 1 ^ 2 * pair_growth_term (t 0) (t 1) k| + |RationalGradedStabilizer| + |is_conjugate_at_level| := by
      rw [hQ]
      linarith [abs_add_le (a * s 1 ^ 2 * pair_growth_term (t 0) (t 1) k) RationalGradedStabilizer,
        abs_add_le (a * s 1 ^ 2 * pair_growth_term (t 0) (t 1) k + RationalGradedStabilizer) is_conjugate_at_level]
    have h5 := mul_le_mul_of_nonneg_left h4 h_mem_1528.le
    rw [h_le_4909]
    linarith
  have h_loc_4573 : |s 0 - s 1| * |P| ≤ 2 * G + |t 0 - t 1| * |Q| := by
    have h1 : (s 0 - s 1) * P =
        (large_parameter_bound_add k a complex_transform_relation base_point_free_affine_embedding_principle c p d (s 0) (t 0) - large_parameter_bound_add k a complex_transform_relation base_point_free_affine_embedding_principle c p d (s 1) (t 1)) -
        (t 0 - t 1) * Q := by rw [local_valuation_transfer_of_variable_family]; ring
    rw [← abs_mul, h1]
    have h2 := hsub (large_parameter_bound_add k a complex_transform_relation base_point_free_affine_embedding_principle c p d (s 0) (t 0) - large_parameter_bound_add k a complex_transform_relation base_point_free_affine_embedding_principle c p d (s 1) (t 1))
      ((t 0 - t 1) * Q)
    have h3 := hsub (large_parameter_bound_add k a complex_transform_relation base_point_free_affine_embedding_principle c p d (s 0) (t 0)) (large_parameter_bound_add k a complex_transform_relation base_point_free_affine_embedding_principle c p d (s 1) (t 1))
    rw [abs_mul] at h2
    linarith
  have h_loc_16987 : |s 0 - s 1| * (L * σ * Y ^ (k + 1)) ≤
      2 * G * Y + h_arg_11687 * |t 0 - t 1| * (σ ^ 2 * Y ^ k) := by
    have h1 : |s 0 - s 1| * (L * σ * Y ^ k) ≤ |s 0 - s 1| * |P| :=
      mul_le_mul_of_nonneg_left hPb (abs_nonneg _)
    have h2 : |t 0 - t 1| * (Y * |Q|) ≤ |t 0 - t 1| * (h_arg_11687 * (σ ^ 2 * Y ^ k)) :=
      mul_le_mul_of_nonneg_left hQb (abs_nonneg _)
    have h3 : |s 0 - s 1| * (L * σ * Y ^ (k + 1)) = Y * (|s 0 - s 1| * (L * σ * Y ^ k)) := by ring
    have h4 := mul_le_mul_of_nonneg_left (le_trans h1 h_loc_4573) h_mem_1528.le
    rw [h3]
    linarith
  have hW : |s 0 - s 1| ≤ C * (G / (σ * Y ^ k) + |t 0 - t 1| * σ / Y) := by
    have hpos : 0 < L * σ * Y ^ (k + 1) := by positivity
    refine le_of_mul_le_mul_right ?_ hpos
    have e1 : C * (G / (σ * Y ^ k) + |t 0 - t 1| * σ / Y) * (L * σ * Y ^ (k + 1)) =
        (C * L) * (G * Y + |t 0 - t 1| * (σ ^ 2 * Y ^ k)) := by
      have h_loc_5199 := h_le_6533.ne'
      have h_loc_13118 := h_mem_1528.ne'
      field_simp
      ring
    rw [e1]
    have h1 : 0 ≤ G * Y := by positivity
    have h2 : 0 ≤ |t 0 - t 1| * (σ ^ 2 * Y ^ k) := by positivity
    have h3 : 2 * (G * Y) ≤ (C * L) * (G * Y) := mul_le_mul_of_nonneg_right (by linarith) h1
    have h4 : h_arg_11687 * (|t 0 - t 1| * (σ ^ 2 * Y ^ k)) ≤ (C * L) * (|t 0 - t 1| * (σ ^ 2 * Y ^ k)) :=
      mul_le_mul_of_nonneg_right (by linarith) h2
    linarith
  refine le_trans hW (mul_le_mul_of_nonneg_left ?_ (by linarith))
  gcongr

end FiniteIndexSets

end w_arith.Deduction_1.BinaryValues_1
