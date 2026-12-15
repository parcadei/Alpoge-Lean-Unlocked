module

public import P.LocalReconstructionWeight_M55670
import P.MulMemWeightFiltrationAdd_M90869
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2

private theorem arithmetic_weight_mul_le (x y : ℤ) : w_arith.derivation_finset_prod (x * y) ≤ w_arith.derivation_finset_prod x + w_arith.derivation_finset_prod y := by
  unfold w_arith.derivation_finset_prod
  have h1 : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  have h3 : |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
  have h4 : |(y : ℝ)| ≤ max 1 |(y : ℝ)| := le_max_right _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (by nlinarith) (mul_le_mul h3 h4 (abs_nonneg _) (by linarith))

private theorem jacobian_level_mono_2 {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : JacobianSystem ι} {s s' : ℕ} (h : V.jacobian_level_condition s) (hs : s ≤ s') : V.jacobian_level_condition s' := by
  have hz : (s : ℤ) ≤ s' := by exact_mod_cast hs
  exact ⟨h.1.trans hs, fun i => ⟨(h.2.1 i).1.trans hs, fun a => ((h.2.1 i).2 a).trans hz⟩,
    h.2.2.1.trans hs, fun a => (h.2.2.2 a).trans hz⟩

theorem witt_polynomial_criterion : multivariate_polynomial_condition_65 := by
  intro extended_automorphy_subgroup J₀ hT hL ι κ _ _ _ ρ D N k n hρ h_le_7129 h_arg_14778 hk h_loc_21313 J z τ u γ M blo_104 hz h_loc_24495 hzu hγ hM
    h_loc_17611 h_loc_21204 H
  have hDz : eval z D ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at h_loc_17611
    exact hM h_loc_17611
  obtain ⟨V, hVs, h_loc_21031, h_ne_zero_400, h_arg_11499⟩ := hT ι κ ρ D N hρ h_le_7129 h_arg_14778 z h_loc_24495 hDz
  set s := extended_automorphy_subgroup N with hs
  have h_loc_14718 : V.jacobian_level_condition (s + N + 1) := jacobian_level_mono_2 hVs (by omega)
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have h_le_2507 : (automorphy_index_bound extended_automorphy_subgroup J₀ N n : ℝ) = J₀ (s + N + 1) n + 8 * ((s : ℝ) + 1) ^ 2 := by
    simp [automorphy_index_bound, hs]
  have h_ne_220 : (0 : ℝ) ≤ J₀ (s + N + 1) n := Nat.cast_nonneg _
  have hJ₀ : (J₀ (s + N + 1) n : ℝ) ≤ J := by
    have : (0 : ℝ) ≤ 8 * ((s : ℝ) + 1) ^ 2 := by positivity
    linarith
  have h_loc_275 : 8 * ((s : ℝ) + 1) ^ 2 ≤ J := by linarith
  have h_loc_16021 : 0 ≤ J := le_trans (by positivity) h_loc_275
  have hzJ : ∀ l, w_arith.derivation_finset_prod (z l) ≤ J / 8 := fun l => by
    have := mul_le_mul_of_nonneg_right (hz l).2.2 h_loc_16021
    linarith [(hz l).1]
  have h_le_6381 : w_arith.derivation_finset_prod (eval z V.Δ) ≤ s * J := by
    have h := RealPolynomialFamily.polynomial_evaluation_growth_bound V.Δ z (J / 8) (by linarith) hzJ
    have exh_100 := RealPolynomialFamily.log_coeff_sum_le V.Δ s hVs.1 hVs.2.2.1 hVs.2.2.2
    have exists_weighted_homogeneous_monic_relation : (V.Δ.totalDegree : ℝ) ≤ s := by exact_mod_cast hVs.2.2.1
    have e1 : (V.Δ.totalDegree : ℝ) * (J / 8) ≤ s * (J / 8) :=
      mul_le_mul_of_nonneg_right exists_weighted_homogeneous_monic_relation (by linarith)
    have e2 : (s : ℝ) * (s + 1) ≤ s * (J / 8) := by
      apply mul_le_mul_of_nonneg_left _ hs0
      nlinarith
    nlinarith
  set k' := k + s with hk'
  set M' := M * eval z V.Δ with hM'
  have h_loc_16587 : (k' : ℝ) = k + s := by rw [hk']; push_cast; ring
  have h_le_8443 : w_arith.derivation_finset_prod M' ≤ (k' : ℝ) * J := by
    have := arithmetic_weight_mul_le M (eval z V.Δ)
    rw [h_loc_16587]
    nlinarith
  have hτ : ∀ l, w_arith.derivation_finset_prod (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l =>
    ⟨(hz l).1, (hz l).2.1, (hz l).2.2.trans (by norm_num)⟩
  refine hL ι V (s + N + 1) k' n h_loc_14718 (by omega) (by omega) J z τ u γ M' hJ₀ hτ h_loc_21031 hzu hγ
    (mul_ne_zero hM h_ne_zero_400) (dvd_mul_left _ _) h_le_8443 ?_
  intro p _ hp h_loc_15814
  have hkp : k < p := lt_of_le_of_lt (by omega) hp
  have h_loc_18412 : ¬ (p : ℤ) ∣ M := fun h => h_loc_15814 (Dvd.dvd.mul_right h _)
  obtain ⟨P, R, hP1, hR1, h_loc_6642, hPz, hPR⟩ := H p hkp h_loc_18412
  have h_le_515 : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  refine ⟨P, R, RealPolynomialFamily.mem_weight_filtration_mono_2 h_le_515 hP1, RealPolynomialFamily.mem_weight_filtration_mono_2 h_le_515 hR1, h_loc_6642, hPz,
    ?_⟩
  intro S _ _ x hx
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective p
  obtain ⟨h_loc_24338, hxu⟩ := hx
  have h_loc_20653 : IsUnit (aeval x V.Δ) := WittVector.isUnit_of_coeff_zero_ne_zero _ hxu.ne_zero
  obtain ⟨h_loc_25062, hne_103⟩ := h_arg_11499 (WittVector p S) x h_loc_24338 h_loc_20653
  exact hPR S x h_loc_25062 (hne_103.map (WittVector.constantCoeff (p := p) (R := S)))

end w_arith.AbelianHeights_1
