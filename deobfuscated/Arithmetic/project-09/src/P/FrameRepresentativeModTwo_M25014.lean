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
  rw [← finite_point_modification_smul p N z s γ, finite_modification_basepoint_independent p N w s (γ • s), hN]
  refine congrArg isi_100 (finite_point_modification_congr p N _ _ _ fun v wed_100 => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (hN.symm ▸ wed_100)
  rw [inv_smul_smul, h u hu]

variable {z w : OnePoint K → M.F}

theorem finite_modification_norm_bound (h₀ : w (1 : K) = z (0 : K)) (h₁ : w (0 : K) = z (1 : K)) (h : w ∞ = z ∞) (s : OnePoint K) :
    isi_100 (finite_point_modification p (integral_block_form K) w s) = isi_100 (finite_point_modification p (integral_block_form K) z s) := by
  let γ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)
  have e₀ : γ • ((0 : K) : OnePoint K) = (1 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : K) : OnePoint K) = (0 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint K) = ∞ := by simp [γ, OnePoint.smul_infty_eq_ite]
  refine integrality_invariant_under_modification γ ?_ ?_ s
  · simp only [Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    exact Finset.insert_comm ..
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, e₀, e₁, e, h₀, h₁, h, and_self]

theorem finite_modification_norm_comparison (h₀ : w (0 : K) = z (0 : K)) (h₁ : w ∞ = z (1 : K)) (h : w (1 : K) = z ∞) (s : OnePoint K) :
    isi_100 (finite_point_modification p (integral_block_form K) w s) = isi_100 (finite_point_modification p (integral_block_form K) z s) := by
  let γ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, -1] (by simp)
  have e₀ : γ • ((0 : K) : OnePoint K) = (0 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : K) : OnePoint K) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint K) = (1 : K) := by simp [γ, OnePoint.smul_infty_eq_ite]
  refine integrality_invariant_under_modification γ ?_ ?_ s
  · simp only [Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    rw [Finset.pair_comm]
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, e₀, e₁, e, h₀, h₁, h, and_self]
end h_arg_11298

section Two
variable [Algebra (ZMod 2) K]

omit [Infinite K] in
theorem frame_representative_mod_two : exists_intermediate_field_with_indep_generators 2 ((0 : ZMod 2) : OnePoint (ZMod 2)) = ((0 : K) : OnePoint K) ∧
    exists_intermediate_field_with_indep_generators 2 ((1 : ZMod 2) : OnePoint (ZMod 2)) = ((1 : K) : OnePoint K) ∧ exists_intermediate_field_with_indep_generators (K := K) 2 ∞ = ∞ :=
  ⟨congrArg _ (map_zero _), congrArg _ (map_one _), rfl⟩

omit [Infinite K] in
theorem binary_projective_points_eq : prime_field_projective_points 2 K = integral_block_form K := by
  have univ : (Finset.univ : Finset (OnePoint (ZMod 2))) =
      {((0 : ZMod 2) : OnePoint _), ((1 : ZMod 2) : OnePoint _), ∞} := by
    have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    ext t
    cases t with
    | infty => simp
    | coe a => simpa using two a
  rw [prime_field_projective_points, univ, Finset.map_insert, Finset.map_insert, Finset.map_singleton, frame_representative_mod_two.1, frame_representative_mod_two.2.1, frame_representative_mod_two.2.2]

variable [CharP K 2] [PerfectRing K 2]

theorem binary_projective_modification_eq {y : OnePoint (ZMod 2) → M.F} {w : OnePoint K → M.F} (h₀ : w (0 : K) = y (0 : ZMod 2))
    (h₁ : w (1 : K) = y (1 : ZMod 2)) (h : w ∞ = y ∞) (s : OnePoint K) :
    finite_point_modification 2 (prime_field_projective_points 2 K) (lift_projective_values 2 y) s = finite_point_modification 2 (integral_block_form K) w s := by
  rw [binary_projective_points_eq]
  refine finite_point_modification_congr 2 _ _ _ s ?_
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, h₀, h₁, h]
  exact ⟨frame_representative_mod_two (K := K).1 ▸ apply_projective_representative y _, frame_representative_mod_two (K := K).2.1 ▸ apply_projective_representative y _, apply_projective_representative y ∞⟩

theorem projective_residue_eq_sum (z : OnePoint (ZMod 2) → ZMod 2 → M.F) (j : OnePoint (ZMod 2)) (s : OnePoint K) :
    finite_point_modification 2 (prime_field_projective_points 2 K) (projective_residue_function 0 z j) s = z j 0 ⊞₂ z j 1 := by
  have ne : ((0 : K) : OnePoint K) ≠ (1 : K) := by simp
  rw [projective_residue_function, binary_projective_modification_eq (w := fun v => v.elim 0 fun a => if a = 0 then z j 0 else z j 1) (by simp) (by simp) rfl,
    finite_point_modification_stable 2 _ s (N := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K)}) (by simp [Finset.subset_iff])
      (by simp), finite_modification_pair 2 _ s ne]
  simp

theorem sum_sq_binary_add (T : M.F → M.F → M.F → M.F)
    (hT : ∀ x y u, ∃ w : OnePoint K → M.F, w (0 : K) = x ∧ w (1 : K) = y ∧ w ∞ = u ∧ T x y u = finite_point_modification 2 (integral_block_form K) w ∞)
    (z : OnePoint (ZMod 2) → ZMod 2 → M.F) :
    ∑ j, isi_100 (z j 0 ⊞₂ z j 1) ^ 2 + ∑ a, ∑ b, isi_100 (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) ^ 2 -
        2 * ∑ j, ∑ a, isi_100 (z j a) ^ 2 ≤
      isi_100 (T (z (0 : ZMod 2) 0 ⊞₂ z (0 : ZMod 2) 1) (z (1 : ZMod 2) 0 ⊞₂ z (1 : ZMod 2) 1) (z ∞ 0 ⊞₂ z ∞ 1)) ^ 2 := by
  have three : ∀ y : OnePoint (ZMod 2) → M.F,
      finite_point_modification 2 (prime_field_projective_points 2 K) (lift_projective_values 2 y) ∞ = T (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞) := fun y => by
    obtain ⟨w, h₀, h₁, h, e⟩ := hT (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞)
    rw [e, binary_projective_modification_eq h₀ h₁ h]
  let c : CoreHypotheses M := ⟨0, 0, 0, box_zero_eq_top 0, is_bounded_integral_filtration.exists_bounded_local_ideal_expansion⟩
  have count := energy_gap_le_perturbed_norm_sq (p := 2) 0 c z ∞
  simp only [c, MetricCone.smul_zero_1, box_zero_eq_top, prime_local_map_zero, TranscendentalParameter.matrix_action_eq_coordinate_value _ _ _ c rfl, finite_fiber_map_eq_modification, finite_modification_invariant 2 _ _ ∞, projective_residue_eq_sum,
    residue_point_family, three] at count
  simpa using count
end Two

end matrix_polynomial_condition
end Ari_102.PrimeLocalAnalysis
