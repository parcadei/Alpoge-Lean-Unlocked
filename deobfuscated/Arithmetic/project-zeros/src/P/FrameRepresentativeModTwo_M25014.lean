module
public import P.EnergyGapLePerturbedNormSq_M25398
import P.ApplyProjectiveRepresentative_M99356

@[expose] public section

open scoped NNReal BigOperators OnePoint
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
namespace matrix_polynomial_condition
open MetricCone weighted_atlas_transform Classical
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K}

abbrev integral_block_form (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞}

section h_arg_11298
variable {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem integrality_invariant_under_modification (γ : GL (Fin 2) K) {N : Finset (OnePoint K)} (hN : N.image (γ • ·) = N)
    {z w : OnePoint K → M.F} (h : ∀ v ∈ N, w (γ • v) = z v) (s : OnePoint K) :
    isi_100 (finite_point_modification p N w s) = isi_100 (finite_point_modification p N z s) := by
  have wed_100 : ∀ v ∈ N, w v = z (γ⁻¹ • v) := by
    intro v wed_100
    rw [← hN] at wed_100
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 wed_100
    rw [inv_smul_smul, h u hu]
  have e := finite_point_modification_smul p N z s γ
  rw [hN] at e
  rw [finite_modification_basepoint_independent p N w s (γ • s), finite_point_modification_congr p N w _ _ wed_100, e]

variable {z w : OnePoint K → M.F}

theorem finite_modification_norm_bound (h₀ : w (1 : K) = z (0 : K)) (h₁ : w (0 : K) = z (1 : K)) (h : w ∞ = z ∞) (s : OnePoint K) :
    isi_100 (finite_point_modification p (integral_block_form K) w s) = isi_100 (finite_point_modification p (integral_block_form K) z s) := by
  obtain ⟨γ, h0, h1, hi⟩ : ∃ γ : GL (Fin 2) K, γ • ((0 : K) : OnePoint K) = ((1 : K) : OnePoint K) ∧
      γ • ((1 : K) : OnePoint K) = ((0 : K) : OnePoint K) ∧ γ • (∞ : OnePoint K) = ∞ :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp [Matrix.det_fin_two]),
      by simp [OnePoint.smul_some_eq_ite], by simp [OnePoint.smul_some_eq_ite],
      by simp [OnePoint.smul_infty_eq_ite]⟩
  refine integrality_invariant_under_modification γ ?_ ?_ s
  · simp only [integral_block_form, Finset.image_insert, Finset.image_singleton, h0, h1, hi]
    exact Finset.insert_comm _ _ _
  · intro v wed_100
    simp only [integral_block_form, Finset.mem_insert, Finset.mem_singleton] at wed_100
    rcases wed_100 with rfl | rfl | rfl <;> simp only [h0, h1, hi, h₀, h₁, h]

theorem finite_modification_norm_comparison (h₀ : w (0 : K) = z (0 : K)) (h₁ : w ∞ = z (1 : K)) (h : w (1 : K) = z ∞) (s : OnePoint K) :
    isi_100 (finite_point_modification p (integral_block_form K) w s) = isi_100 (finite_point_modification p (integral_block_form K) z s) := by
  obtain ⟨γ, h0, h1, hi⟩ : ∃ γ : GL (Fin 2) K, γ • ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) ∧
      γ • ((1 : K) : OnePoint K) = ∞ ∧ γ • (∞ : OnePoint K) = ((1 : K) : OnePoint K) :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, -1] (by simp [Matrix.det_fin_two]),
      by simp [OnePoint.smul_some_eq_ite], by simp [OnePoint.smul_some_eq_ite],
      by simp [OnePoint.smul_infty_eq_ite]⟩
  refine integrality_invariant_under_modification γ ?_ ?_ s
  · ext v
    simp only [integral_block_form, Finset.image_insert, Finset.image_singleton, h0, h1, hi, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  · intro v wed_100
    simp only [integral_block_form, Finset.mem_insert, Finset.mem_singleton] at wed_100
    rcases wed_100 with rfl | rfl | rfl <;> simp only [h0, h1, hi, h₀, h₁, h]
end h_arg_11298

section Two
variable [Algebra (ZMod 2) K]

omit [Infinite K] in
theorem frame_representative_mod_two : exists_intermediate_field_with_indep_generators 2 ((0 : ZMod 2) : OnePoint (ZMod 2)) = ((0 : K) : OnePoint K) ∧
    exists_intermediate_field_with_indep_generators 2 ((1 : ZMod 2) : OnePoint (ZMod 2)) = ((1 : K) : OnePoint K) ∧ exists_intermediate_field_with_indep_generators (K := K) 2 ∞ = ∞ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [exists_intermediate_field_with_indep_generators]

omit [Infinite K] in
theorem binary_projective_points_eq : prime_field_projective_points 2 K = integral_block_form K := by
  obtain ⟨e0, e1, embed_doubled_index⟩ := frame_representative_mod_two (K := K)
  ext v
  simp only [prime_field_projective_points, integral_block_form, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    induction t using OnePoint.rec with
    | infty => exact Or.inr (Or.inr embed_doubled_index)
    | coe a =>
      obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
      exacts [Or.inl e0, Or.inr (Or.inl e1)]
  · rintro (rfl | rfl | rfl)
    exacts [⟨_, e0⟩, ⟨_, e1⟩, ⟨_, embed_doubled_index⟩]

variable [CharP K 2] [PerfectRing K 2]

theorem binary_projective_modification_eq {y : OnePoint (ZMod 2) → M.F} {w : OnePoint K → M.F} (h₀ : w (0 : K) = y (0 : ZMod 2))
    (h₁ : w (1 : K) = y (1 : ZMod 2)) (h : w ∞ = y ∞) (s : OnePoint K) :
    finite_point_modification 2 (prime_field_projective_points 2 K) (lift_projective_values 2 y) s = finite_point_modification 2 (integral_block_form K) w s := by
  obtain ⟨e0, e1, embed_doubled_index⟩ := frame_representative_mod_two (K := K)
  rw [binary_projective_points_eq]
  refine finite_point_modification_congr 2 _ _ _ s fun v wed_100 => ?_
  simp only [integral_block_form, Finset.mem_insert, Finset.mem_singleton] at wed_100
  rcases wed_100 with rfl | rfl | rfl
  exacts [by rw [h₀, ← e0, apply_projective_representative], by rw [h₁, ← e1, apply_projective_representative], by rw [h, ← embed_doubled_index, apply_projective_representative]]

theorem projective_residue_eq_sum (z : OnePoint (ZMod 2) → ZMod 2 → M.F) (j : OnePoint (ZMod 2)) (s : OnePoint K) :
    finite_point_modification 2 (prime_field_projective_points 2 K) (projective_residue_function 0 z j) s = z j 0 ⊞₂ z j 1 := by
  obtain ⟨e0, e1, embed_doubled_index⟩ := frame_representative_mod_two (K := K)
  have scaled_pair_sum (t : OnePoint (ZMod 2)) : projective_residue_function (K := K) 0 z j (exists_intermediate_field_with_indep_generators 2 t) = t.elim 0 (z j) := apply_projective_representative _ t
  have hei_103 : ((0 : K) : OnePoint K) ≠ ((1 : K) : OnePoint K) := by simp
  rw [binary_projective_points_eq, finite_point_modification_stable 2 _ s (N := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K)}), finite_modification_pair 2 _ s hei_103,
    ← e0, ← e1, scaled_pair_sum, scaled_pair_sum]
  · rfl
  · intro v
    simp only [integral_block_form, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · intro v wed_100 hv'
    simp only [integral_block_form, Finset.mem_insert, Finset.mem_singleton] at wed_100 hv'
    obtain rfl : v = ∞ := by tauto
    rw [← embed_doubled_index, scaled_pair_sum]
    rfl

theorem sum_sq_binary_add (T : M.F → M.F → M.F → M.F)
    (hT : ∀ x y u, ∃ w : OnePoint K → M.F, w (0 : K) = x ∧ w (1 : K) = y ∧ w ∞ = u ∧ T x y u = finite_point_modification 2 (integral_block_form K) w ∞)
    (z : OnePoint (ZMod 2) → ZMod 2 → M.F) :
    ∑ j, isi_100 (z j 0 ⊞₂ z j 1) ^ 2 + ∑ a, ∑ b, isi_100 (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) ^ 2 -
        2 * ∑ j, ∑ a, isi_100 (z j a) ^ 2 ≤
      isi_100 (T (z (0 : ZMod 2) 0 ⊞₂ z (0 : ZMod 2) 1) (z (1 : ZMod 2) 0 ⊞₂ z (1 : ZMod 2) 1) (z ∞ 0 ⊞₂ z ∞ 1)) ^ 2 := by
  have key (y : OnePoint (ZMod 2) → M.F) :
      finite_point_modification 2 (prime_field_projective_points 2 K) (lift_projective_values 2 y) ∞ = T (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞) := by
    obtain ⟨w, h0, h1, hi, hw⟩ := hT (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞)
    rw [hw, binary_projective_modification_eq h0 h1 hi]
  obtain ⟨c, hc, hc'⟩ : ∃ c : CoreHypotheses M, c.z = 0 ∧ c.z' = 0 := ⟨⟨0, 0, 0, box_zero_eq_top 0, is_bounded_integral_filtration.exists_bounded_local_ideal_expansion⟩, rfl, rfl⟩
  have hp := energy_gap_le_perturbed_norm_sq 0 c z ∞
  simp only [hc, hc', MetricCone.smul_zero_1] at hp
  have star (j : OnePoint (ZMod 2)) : (linear_relation_space 2 (prime_field_projective_points 2 K) (projective_residue_function 0 z j)).matrix_action_value 0 ∞ c = z j 0 ⊞₂ z j 1 := by
    rw [TranscendentalParameter.matrix_action_eq_coordinate_value (hz := hc), finite_fiber_map_eq_modification, projective_residue_eq_sum]
  simp only [star, finite_modification_invariant _ _ _ ∞, projective_residue_eq_sum, box_zero_eq_top, prime_local_map_zero] at hp
  rw [key] at hp
  have off (a b : ZMod 2) : isi_100 (finite_point_modification 2 (prime_field_projective_points 2 K) (residue_point_family z a b) ∞) =
      isi_100 (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) := by
    rw [residue_point_family, key]
    simp
  simp only [off] at hp
  simpa using hp
end Two

end matrix_polynomial_condition
end Ari_102.PrimeLocalAnalysis
