import Mathlib
import P.CubicSplittingHeightData_M33870
import P.ExistsAevalCompatibleSpecialization_M00242
import P.PeriodicIdealThetaContinuity_M19948
import P.PhaseMulSelf_M82348
import P.SummableAbsNormNegRpow_M86112
import P.ExistsCompletedFunction_M58652
import P.RealPlaceProductMulSelf_M67164
import P.ContinuousOnWeightedTheta_M81346

namespace Deduction_1

namespace graded_family_bound_2

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma summable_mixed_embedding (S : FractionalIdeal (𝓞 K)⁰ K) (W : K → ℂ) (B : ℝ)
    (hW : ∀ b, ‖W b‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : s.re = 3 / 2)
    (hsum : Summable (fun a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K} ↦ (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)))) :
    ‖weighted_dirichlet_series (S : Set K) (fun b ↦ W b * real_place_product A b) s‖ ≤
      B * ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K}, (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K},
      ‖W a * real_place_product A a * ((|Algebra.norm ℚ (a : K)| : ℝ) : ℂ) ^ (-s)‖ ≤
        B * (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro a
    have hpos : 0 < (|Algebra.norm ℚ (a : K)| : ℝ) := by
      have h1 := mixedEmbedding.fundamentalCone.norm_pos_of_mem a.2.2
      rw [mixedEmbedding.norm_eq_norm] at h1
      exact_mod_cast h1
    have h_loc_25190 : ‖real_place_product A (a : K)‖ = 1 := by
      unfold real_place_product
      rw [norm_prod]
      apply Finset.prod_eq_one
      intro v _
      unfold complex_phase_2
      split_ifs <;> simp
    rw [norm_mul, norm_mul, h_loc_25190, mul_one, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp only [neg_re, hs]
    exact mul_le_mul_of_nonneg_right (hW a) (by positivity)
  have h_loc_395 := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) exists_ad_nilpotent_eigenvector_of_row_pairings (hsum.mul_left B)
  unfold weighted_dirichlet_series
  calc _ ≤ _ := norm_tsum_le_tsum_norm h_loc_395
    _ ≤ _ := h_loc_395.tsum_le_tsum exists_ad_nilpotent_eigenvector_of_row_pairings (hsum.mul_left B)
    _ = _ := tsum_mul_left

open scoped Classical in
theorem exists_periodic_lattice_constants (K : Type*) [Field K] [NumberField K] : ∃ ρ ρ' : ℂ,
    ∀ (Λ M : FractionalIdeal (𝓞 K)⁰ K) (A : Finset {v : InfinitePlace K // v.IsReal})
      (w : K → ℂ) (B : ℝ), Λ ≠ 0 → M ≠ 0 → M ≤ Λ →
      (∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) → (∀ a, ‖w a‖ ≤ B) →
      (∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * real_place_product A ((ε : 𝓞 K) : K) = w a) →
      ∃ E Ê : ℂ → ℂ, Differentiable ℂ E ∧ Differentiable ℂ Ê ∧
        (∀ s : ℂ, 1 < s.re →
          E s = s * (s - 1) * real_place_factor_3 A s * weighted_dirichlet_series (Λ : Set K) (fun a ↦ w a * real_place_product A a) s) ∧
        (∀ s : ℂ, 1 < s.re →
          Ê s = s * (s - 1) * real_place_factor_3 A s * weighted_dirichlet_series (curve_integrality_corollary (M : Set K))
            (fun b ↦ weighted_lattice_coset_sum (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w b * real_place_product A b) s) ∧
        (∃ u : ℂ, u ^ 4 = 1 ∧ (A = ∅ → u = 1) ∧ ∀ s : ℂ,
          E s = u / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
            ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * Ê (1 - s)) ∧
        E 0 = (if A = ∅ then ρ * w 0 else 0) ∧
        Ê 0 = (if A = ∅ then ρ' * weighted_lattice_coset_sum (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w 0 else 0) ∧
        (∃ C : ℝ, ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) ∧
        (∃ C : ℝ, ∀ s : ℂ, s.re = 3 / 2 → ‖weighted_dirichlet_series (curve_integrality_corollary (M : Set K))
            (fun b ↦ weighted_lattice_coset_sum (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w b * real_place_product A b) s‖ ≤ C) := by
  classical
  set ρ : ℂ := (((2 : ℝ) ^ (NumberField.Units.rank K + 1) *
    (MeasureTheory.volume (log_space_region K)).toReal : ℝ) : ℂ) with hρ
  refine ⟨ρ, ρ, ?_⟩
  intro Λ M A w B hΛ hM h_le_1348 hper hw hunit
  obtain ⟨M', h_ne_zero_979, hM'⟩ := exists_transformed_fractional_ideal M hM
  set ŵ := weighted_lattice_coset_sum (Λ : Submodule (𝓞 K) K).toAddSubgroup
    (M : Submodule (𝓞 K) K).toAddSubgroup w with h_arg_7283
  have h_le_4234 : ∀ b, ‖ŵ b‖ ≤ B := weighted_lattice_norm_le Λ M w B hw
  have h_loc_10837 : ∀ (ε : (𝓞 K)ˣ), ∀ b ∈ M', ŵ ((ε : K) * b) * real_place_product A ((ε : 𝓞 K) : K) = ŵ b := by
    intro ε b hb
    have hb' : b ∈ curve_integrality_corollary (M : Set K) := by rw [← hM']; exact hb
    exact lattice_unit_weight_estimate Λ M hM h_le_1348 A w hper hunit ε b hb'
  obtain ⟨P, hPf, h_le_6047, h_loc_6280, hPε, h_arg_13042, h_arg_1614⟩ :=
    periodic_ideal_theta_continuity Λ M hΛ hM h_le_1348 A w B hper hw hunit
  have hn : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hn' : (Module.finrank ℚ K : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have transformed_vector_eigenvalue : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.f t - P.f₀‖ ≤ C * Real.exp (-c * t) := by
    rw [hPf, h_arg_13042]; exact theta_limit_error_le Λ hΛ w B hw A
  have con_105 : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.g t - P.g₀‖ ≤ C * Real.exp (-c * t) := by
    rw [h_le_6047, h_arg_1614, ← hM']; exact theta_limit_error_le M' h_ne_zero_979 ŵ B h_le_4234 A
  have hk : P.k = (Module.finrank ℚ K : ℕ) / 2 + (A.card : ℕ) := by
    rw [h_loc_6280]; simp [real_place_weight]
  have h0 : A.card ≠ 0 → P.f₀ = 0 ∧ P.g₀ = 0 := by
    intro hA
    have hA' : A ≠ ∅ := fun h ↦ hA (by simp [h])
    rw [h_arg_13042, h_arg_1614]; simp [real_place_factor_1, hA']
  obtain ⟨E, Ê, hE, h_loc_23810, h_mem_2178, h_arg_709, hFE, h_loc_1940, h_loc_16739, C, hC⟩ :=
    x_loc_3.exists_completed_function P (Module.finrank ℚ K) hn A.card hk h0 transformed_vector_eigenvalue con_105
  set C1 : ℂ := ((Module.finrank ℚ K * 2 ^ NumberField.Units.rank K : ℝ) : ℂ) with h_arg_10041
  have integral_finset : C1 ≠ 0 := by
    rw [h_arg_10041]; exact_mod_cast (by positivity : (0 : ℝ) < Module.finrank ℚ K * 2 ^ NumberField.Units.rank K).ne'
  refine ⟨fun s ↦ C1 * E s, fun s ↦ C1 * Ê s, hE.const_mul _, h_loc_23810.const_mul _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨-, hm⟩ := unit_equivariant_sum_formula Λ hΛ w B hw A (fun ε a _ ↦ hunit ε a) s hs
    simp only
    rw [h_mem_2178 s hs, hPf, h_arg_13042]
    have : ((Module.finrank ℚ K : ℕ) : ℂ) * s / 2 + ((A.card : ℕ) : ℂ) / 2 = real_place_factor_2 K A s := rfl
    rw [this, hm]
    have h2 : ((↑(Module.finrank ℚ K) * 2 ^ NumberField.Units.rank K : ℝ) : ℂ) = C1 := rfl
    rw [h2]
    field_simp
  · intro s hs
    obtain ⟨-, hm⟩ := unit_equivariant_sum_formula M' h_ne_zero_979 ŵ B h_le_4234 A h_loc_10837 s hs
    simp only
    rw [h_arg_709 s hs, h_le_6047, h_arg_1614, ← hM']
    have : ((Module.finrank ℚ K : ℕ) : ℂ) * s / 2 + ((A.card : ℕ) : ℂ) / 2 = real_place_factor_2 K A s := rfl
    rw [this, hm]
    have h2 : ((↑(Module.finrank ℚ K) * 2 ^ NumberField.Units.rank K : ℝ) : ℂ) = C1 := rfl
    rw [h2]
    field_simp
  · refine ⟨(-I) ^ A.card, ?_, ?_, ?_⟩
    · have h_loc_9696 : (-I : ℂ) ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; simp
      rw [← pow_mul, mul_comm, pow_mul, h_loc_9696, one_pow]
    · intro hA; simp [hA]
    · intro s
      simp only
      rw [hFE s, hPε]
      ring
  · simp only
    rw [h_loc_1940, h_arg_13042]
    by_cases hA : A = ∅
    · simp only [real_place_factor_1, hA, ite_true, hρ, h_arg_10041]
      push_cast
      field_simp [hn']
      rw [pow_succ]
      try rw [h_arg_7283]
      ring
    · simp [real_place_factor_1, hA]
  · simp only
    rw [h_loc_16739, h_arg_1614]
    by_cases hA : A = ∅
    · simp only [real_place_factor_1, hA, ite_true, hρ, h_arg_10041]
      push_cast
      field_simp [hn']
      rw [pow_succ]
      try rw [h_arg_7283]
      ring
    · simp [real_place_factor_1, hA]
  · refine ⟨(‖C1‖ + 1) * (|C| + 1), fun s ↦ ?_⟩
    have h1 := hC s
    have hx : 0 ≤ ‖s‖ ^ (3 / 2 : ℝ) := by positivity
    have h_le_5179 : C ≤ (‖C1‖ + 1) * (|C| + 1) := by
      nlinarith [le_abs_self C, norm_nonneg C1, abs_nonneg C]
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) ≤
        Real.exp ((‖C1‖ + 1) * (|C| + 1) * ‖s‖ ^ (3 / 2 : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h_le_5179 hx)
    have h_loc_1323 : ‖E s‖ ≤ |C| * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    calc ‖C1 * E s‖ = ‖C1‖ * ‖E s‖ := norm_mul _ _
      _ ≤ ‖C1‖ * (|C| * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h_loc_1323 (norm_nonneg _)
      _ ≤ (‖C1‖ + 1) * ((|C| + 1) * Real.exp ((‖C1‖ + 1) * (|C| + 1) * ‖s‖ ^ (3 / 2 : ℝ))) := by
          gcongr <;> linarith [norm_nonneg C1, abs_nonneg C]
      _ = (‖C1‖ + 1) * (|C| + 1) * Real.exp ((‖C1‖ + 1) * (|C| + 1) * ‖s‖ ^ (3 / 2 : ℝ)) := by ring
  · have hsum := summable_norm_fundamental_cone M' h_ne_zero_979 (3 / 2) (by norm_num)
    refine ⟨B * ∑' a : {x : K // x ∈ (M' : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K}, (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)), ?_⟩
    intro s hs
    rw [← hM']
    exact summable_mixed_embedding M' ŵ B h_le_4234 A s hs hsum

end graded_family_bound_2

end Deduction_1
