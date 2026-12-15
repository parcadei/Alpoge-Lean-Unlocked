module
public import P.PeriodUniformization_M74610
public import P.PeriodicFamilyOfInjectiveResidues_M38030
public import P.SupportLowerUpperBounds_M78575
public import P.ExistsDerivationOverAlgebraicExtension_M42796

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem prime_power_scale_estimate_1 (w : FlatUltrafilterModel L) (P : Nat.Primes) (hP : P ∈ w.GermExpressionBound) (h7 : 7 ≤ (P : ℕ)) {n : ℕ}
    {T pair_indexed_matrix e₁ e : ℝ} (hT : 1 ≤ T) (hn : n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (scaled_pair_sum : L ≃ₐ[ℚ] L)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, nonnegative_function_family_bound n (b i)) (h_loc_391 : 1 ≤ pair_indexed_matrix)
    (weight_le : ∀ i m μ, (b i m μ : ℝ) ≤ pair_indexed_matrix) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ))
    (hint : ∀ m μ, b (some (.inr j), scaled_pair_sum) m μ ≤ b (none, scaled_pair_sum) m μ ∧
      b (none, scaled_pair_sum) (m + 1) μ ≤ b (some (.inr j), scaled_pair_sum) m μ) {k : ℕ} (hk : 3 ≤ k)
    (weight_difference_bound : ∀ m μ, (b (none, scaled_pair_sum) m μ : ℝ) - b (some (.inr j), scaled_pair_sum) m μ ≠ 0 → μ ≤ pair_indexed_matrix ∧
      2 * μ / k ≤ (b (none, scaled_pair_sum) m μ : ℝ) - b (some (.inr j), scaled_pair_sum) m μ ∧
      (b (none, scaled_pair_sum) m μ : ℝ) - b (some (.inr j), scaled_pair_sum) m μ ≤ μ)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)) (hE : siegel_uniformization_1 fun o i => E i o)
    (c : Fin k → ℤ) (hc : Function.Injective fun v => (c v : ZMod P)) (z : Fin k → w.W.M.F)
    (outside_exceptional_primes : ∀ v, dist (w.dist_le_of_rare_residue_error P (z v))
      (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b (row_transvection E (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (s : ℤ) (x : w.W.M.F)
    (hx : dist (w.dist_le_of_rare_residue_error P x)
      (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b (row_transvection E (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum) (s : ZMod ((P : ℕ) ^ n)))) ≤ e) :
    dist (int_109 (P : ℕ) c (fun v => w.dist_le_of_rare_residue_error P (z v)) s) (w.dist_le_of_rare_residue_error P ((k : ℝ≥0) • x)) ≤ k * e₁ + 2 * pair_indexed_matrix * T + k * e := by
  classical
  have := (w.core P).dense
  have matrix_comparison_of_local_data : 0 < k := by omega
  have hij : ((none, scaled_pair_sum) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), scaled_pair_sum) := by simp
  set x' : ℤ → (w.core P).W'.M.F := residue_pair_measure_1 (w.sys P h7) n b E (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum) with hx'
  set N : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with hN
  have hNcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hc (OnePoint.coe_injective h))]
    simp
  have h_loc_20540 : OnePoint.infty ∉ N := by
    simp [hN]
  have h_le_3142 : 0 < pair_indexed_matrix := by linarith
  have hw := support_lower_upper_bounds (w.sys P h7) b N w.exists_int_of_linear_tests hT hn hij hcard hb weight_le hsupp hint h_loc_20540 (hNcard ▸ hk)
    (fun m μ hd => ⟨(weight_difference_bound m μ hd).1, by rw [hNcard]; exact (weight_difference_bound m μ hd).2.1, (weight_difference_bound m μ hd).2.2⟩) h_le_3142 E hE
  dsimp only at hw
  obtain ⟨hcong, -, -, h_arg_3281⟩ := hw
  have h_inj_110 : Function.Injective fun i => (c i : AlgebraicClosure (ZMod P)) := by
    intro a a' h
    apply hc
    apply (algebraMap (ZMod P) (AlgebraicClosure (ZMod P))).injective
    simpa [map_intCast] using h
  have h_loc_6740 : ∀ t : ℤ, w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b (row_transvection E (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum) (t : ZMod ((P : ℕ) ^ n))) =
      (w.core P).exi_102 (x' t) := by
    intro t
    rw [com_125.FlatUltrafilterModel.prime_filtration_constant_bound w.exists_derivation_over_algebraic_extension P h7]
    rfl
  have he₁ : 0 ≤ e₁ := le_trans dist_nonneg (outside_exceptional_primes ⟨0, matrix_comparison_of_local_data⟩)
  have e1 : dist (int_109 (P : ℕ) c (fun v => w.dist_le_of_rare_residue_error P (z v)) s)
      (int_109 (P : ℕ) c (fun v => (w.core P).exi_102 (x' (c v))) s) ≤ k * e₁ := by
    unfold int_109
    refine (dist_finite_modification_le _ _ _ _ _).trans ?_
    calc _ ≤ ∑ _v ∈ Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) :
            OnePoint (AlgebraicClosure (ZMod P)))), e₁ := by
          apply Finset.sum_le_sum
          intro v wed_100
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 wed_100
          have hex : ∃ i', ((c i' : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) =
              ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) := ⟨i, rfl⟩
          rw [dite_cond_eq_true (eq_true hex), dite_cond_eq_true (eq_true hex)]
          dsimp only
          rw [← h_loc_6740]
          exact outside_exceptional_primes _
      _ = (Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) :
            OnePoint (AlgebraicClosure (ZMod P))))).card * e₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * e₁ := by
          apply mul_le_mul_of_nonneg_right _ he₁
          exact_mod_cast (Finset.card_image_le.trans (by simp))
  have e2 : dist (int_109 (P : ℕ) c (fun v => (w.core P).exi_102 (x' (c v))) s)
      ((w.core P).exi_102 ((k : ℝ≥0) • x' s)) ≤ 2 * pair_indexed_matrix * T := by
    rw [← map_interpolate_filtration_at_int (w.core P) c h_inj_110, (w.core P).coordinate_map_isometry.dist_eq,
      periodic_family_of_injective_residues c hc (fun v => x' (c v)) x' hcong (fun v => rfl) s]
    have h := h_arg_3281 s
    rwa [hNcard] at h
  have spe_100 : dist ((w.core P).exi_102 ((k : ℝ≥0) • x' s)) (w.dist_le_of_rare_residue_error P ((k : ℝ≥0) • x)) ≤ k * e := by
    have hi : (w.core P).exi_102 ((k : ℝ≥0) • x' s) = (k : ℝ≥0) • (w.core P).exi_102 (x' s) := by
      simp only [Core.exi_102]
      exact Fin_101.map_cone_smul _ _ _ _
    rw [hi, FlatUltrafilterModel.residue_algebra_map_mul, MetricCone.dist_smul_smul, dist_comm, ← h_loc_6740]
    push_cast
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  calc _ ≤ dist (int_109 (P : ℕ) c (fun v => w.dist_le_of_rare_residue_error P (z v)) s) (int_109 (P : ℕ) c (fun v => (w.core P).exi_102 (x' (c v))) s) +
        dist (int_109 (P : ℕ) c (fun v => (w.core P).exi_102 (x' (c v))) s) ((w.core P).exi_102 ((k : ℝ≥0) • x' s)) +
        dist ((w.core P).exi_102 ((k : ℝ≥0) • x' s)) (w.dist_le_of_rare_residue_error P ((k : ℝ≥0) • x)) := dist_triangle4 _ _ _ _
    _ ≤ k * e₁ + 2 * pair_indexed_matrix * T + k * e := by linarith

end com_125.Field.Quantitative_1
