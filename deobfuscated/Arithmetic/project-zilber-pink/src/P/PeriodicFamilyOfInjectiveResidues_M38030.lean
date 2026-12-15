module

public import P.PrimeFiltrationConstantBound_M68164
public import P.SiegelUniformizationUnitShear_M54430
public import P.GaloisRowUpdate_M42384

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

open Classical in
theorem periodic_family_of_injective_residues {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {k : ℕ} (c : Fin k → ℤ)
    (hc : Function.Injective fun v => (c v : ZMod p)) (z : Fin k → W.M.F) (x : ℤ → W.M.F)
    (hx : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') (hz : ∀ v, z v = x (c v)) (u : ℤ) :
    int_109 p c z u = real_place_factor p (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))) (projective_weighted_value x)
      ((u : ZMod p) : OnePoint (ZMod p)) := by
  have h_inj_110 : Function.Injective (algebraMap (ZMod p) (padic_matrix_set_transform p)) := (algebraMap (ZMod p) (padic_matrix_set_transform p)).injective
  have hcast : ∀ n : ℤ, exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((n : ZMod p) : OnePoint (ZMod p)) = ((n : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := by
    intro n
    simp [exists_intermediate_field_with_indep_generators, map_intCast]
  unfold int_109 real_place_factor
  rw [hcast u]
  have hN : (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))).map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) =
      Finset.univ.image fun v => ((c v : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  rw [hN]
  apply finite_point_modification_congr
  intro v wed_100
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 wed_100
  have hex : ∃ i', ((c i' : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = ((c i : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := ⟨i, rfl⟩
  rw [dite_cond_eq_true (eq_true hex)]
  have hi : hex.choose = i := by
    apply hc
    have h2 : ((c hex.choose : padic_matrix_set_transform p)) = (c i : padic_matrix_set_transform p) := OnePoint.coe_injective hex.choose_spec
    apply h_inj_110
    simpa [map_intCast] using h2
  rw [hi, hz i]
  have hinv : Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) ((c i : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) =
      ((c i : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hcast (c i)]
    exact Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p).injective _
  simp only [hinv, projective_weighted_value, OnePoint.elim_some]
  apply hx
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]

theorem prime_coordinate_card_bound (w : FlatUltrafilterModel) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {T pair_indexed_matrix e₁ e : ℝ} (hT : 1 ≤ T)
    (hn : n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
    (j : σ₁) (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0)
    (hb : ∀ α, nonnegative_function_family_bound n (b α)) (h_loc_391 : 1 ≤ pair_indexed_matrix) (weight_le : ∀ α m μ, (b α m μ : ℝ) ≤ pair_indexed_matrix)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) {k : ℕ}
    (hk : 3 ≤ k) (weight_difference_bound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → μ ≤ pair_indexed_matrix ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ n)) (hE : siegel_uniformization_1 fun ω α => E α ω) (c : Fin k → ℤ)
    (hc : Function.Injective fun v => (c v : ZMod P)) (z : Fin k → w.A.M.F)
    (outside_exceptional_primes : ∀ v, dist (w.A.map_105 P (z v)) (w.homogeneous_mem_span_of_degree_gt P n b (row_transvection E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (u : ℤ) (x : w.A.M.F)
    (hx : dist (w.A.map_105 P x) (w.homogeneous_mem_span_of_degree_gt P n b (row_transvection E none (some (.inr j)) (u : ZMod ((P : ℕ) ^ n)))) ≤ e) :
    dist (int_109 (P : ℕ) c (fun v => w.A.map_105 P (z v)) u) (w.A.map_105 P ((k : ℝ≥0) • x)) ≤ k * e₁ + 2 * pair_indexed_matrix * T + k * e := by
  classical
  have := (w.core P).dense
  have matrix_comparison_of_local_data : 0 < k := by omega
  set x' : ℤ → (w.core P).W'.M.F := residue_pair_measure_1 (w.sys P h7) n b E none (some (.inr j)) with hx'
  set N : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with hN
  have hNcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hc (OnePoint.coe_injective h))]
    simp
  have h_loc_20540 : OnePoint.infty ∉ N := by
    simp [hN]
  have h_le_4626 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → 1 ≤ μ := by
    intro m μ hd
    by_cases h0 : b none m μ = 0
    · have h1 : b (some (.inr j)) m μ ≠ 0 := by
        intro h1
        apply hd
        simp [h0, h1]
      exact (hsupp _ m μ h1).1.le
    · exact (hsupp _ m μ h0).1.le
  have hw := support_interval (w.sys P h7) j b N w.exists_int_of_linear_tests hT hn hcard hb weight_le hsupp hint h_loc_20540 (hNcard ▸ hk)
    (lo := 1) (hi := pair_indexed_matrix) (fun m μ hd => ⟨⟨h_le_4626 m μ hd, (weight_difference_bound m μ hd).1⟩, by rw [hNcard]; exact (weight_difference_bound m μ hd).2.1,
      (weight_difference_bound m μ hd).2.2⟩) one_pos h_loc_391 le_rfl E hE
  dsimp only at hw
  obtain ⟨hcong, -, -, h_arg_3281⟩ := hw
  have h_inj_110 : Function.Injective fun i => (c i : AlgebraicClosure (ZMod P)) := by
    intro a a' h
    apply hc
    apply (algebraMap (ZMod P) (AlgebraicClosure (ZMod P))).injective
    simpa [map_intCast] using h
  have h_loc_6740 : ∀ s : ℤ, w.homogeneous_mem_span_of_degree_gt P n b (row_transvection E none (some (.inr j)) (s : ZMod ((P : ℕ) ^ n))) =
      (w.core P).exi_102 (x' s) := by
    intro s
    rw [FlatUltrafilterModel.prime_filtration_constant_bound w P h7]
    rfl
  have he₁ : 0 ≤ e₁ := le_trans dist_nonneg (outside_exceptional_primes ⟨0, matrix_comparison_of_local_data⟩)
  have e1 : dist (int_109 (P : ℕ) c (fun v => w.A.map_105 P (z v)) u)
      (int_109 (P : ℕ) c (fun v => (w.core P).exi_102 (x' (c v))) u) ≤ k * e₁ := by
    unfold int_109
    refine (dist_finite_modification_le _ _ _ _ _).trans ?_
    calc _ ≤ ∑ _v ∈ Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P)))), e₁ := by
          apply Finset.sum_le_sum
          intro v wed_100
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 wed_100
          have hex : ∃ i', ((c i' : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) =
              ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) := ⟨i, rfl⟩
          rw [dite_cond_eq_true (eq_true hex), dite_cond_eq_true (eq_true hex)]
          dsimp only
          rw [← h_loc_6740]
          exact outside_exceptional_primes _
      _ = (Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))))).card * e₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * e₁ := by
          apply mul_le_mul_of_nonneg_right _ he₁
          exact_mod_cast (Finset.card_image_le.trans (by simp))
  have e2 : dist (int_109 (P : ℕ) c (fun v => (w.core P).exi_102 (x' (c v))) u)
      ((w.core P).exi_102 ((k : ℝ≥0) • x' u)) ≤ 2 * pair_indexed_matrix * T := by
    rw [← map_interpolate_filtration_at_int (w.core P) c h_inj_110, (w.core P).coordinate_map_isometry.dist_eq,
      periodic_family_of_injective_residues c hc (fun v => x' (c v)) x' hcong (fun v => rfl) u]
    have h := h_arg_3281 u
    rwa [hNcard] at h
  have spe_100 : dist ((w.core P).exi_102 ((k : ℝ≥0) • x' u)) (w.A.map_105 P ((k : ℝ≥0) • x)) ≤ k * e := by
    have hi : (w.core P).exi_102 ((k : ℝ≥0) • x' u) = (k : ℝ≥0) • (w.core P).exi_102 (x' u) := by
      simp only [Core.exi_102]
      exact Fin_101.map_cone_smul _ _ _ _
    rw [hi, DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul, dist_comm, ← h_loc_6740]
    push_cast
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  calc _ ≤ dist (int_109 (P : ℕ) c (fun v => w.A.map_105 P (z v)) u) (int_109 (P : ℕ) c (fun v => (w.core P).exi_102 (x' (c v))) u) +
        dist (int_109 (P : ℕ) c (fun v => (w.core P).exi_102 (x' (c v))) u) ((w.core P).exi_102 ((k : ℝ≥0) • x' u)) +
        dist ((w.core P).exi_102 ((k : ℝ≥0) • x' u)) (w.A.map_105 P ((k : ℝ≥0) • x)) := dist_triangle4 _ _ _ _
    _ ≤ k * e₁ + 2 * pair_indexed_matrix * T + k * e := by linarith

end com_125
