module
public import P.PeriodUniformization_M74610
public import P.ExistsIntermediateFieldWithIndepGenera_M67832
public import P.FinitePointModificationCongr_M12300
public import P.SupportLowerUpperBounds_M78575
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.PrimeFiltrationConstantBound_M68164
public import P.UniformizationRowSum_M01645
public import P.ConeOfNonnegativeFamily_M90789
public import P.SumCharacterMap_M52599
public import P.FinsetSumCharacterCongr_M50030

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1.GaloisInvariants
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem finite_modification_of_image {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {k : ℕ} (c : Fin k → ℤ)
    (hc : Function.Injective fun v => (c v : ZMod p)) (x : ℤ → W.M.F)
    (hx : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') :
    finite_point_modification p (Finset.univ.image fun v => ((c v : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)))
        (fun s => if h : ∃ v, ((c v : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = s then x (c h.choose) else 0) OnePoint.infty =
      real_place_factor p (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))) (projective_weighted_value x) OnePoint.infty := by
  have h_inj_110 : Function.Injective (algebraMap (ZMod p) (padic_matrix_set_transform p)) := (algebraMap (ZMod p) (padic_matrix_set_transform p)).injective
  have hcast : ∀ n : ℤ, exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((n : ZMod p) : OnePoint (ZMod p)) = ((n : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := by
    intro n
    simp [exists_intermediate_field_with_indep_generators, map_intCast]
  have hinf : exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty := rfl
  unfold real_place_factor
  rw [hinf]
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
  rw [hi]
  have hinv : Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) ((c i : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) =
      ((c i : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hcast (c i)]
    exact Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p).injective _
  simp only [hinv, projective_weighted_value, OnePoint.elim_some]
  apply hx
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]

theorem even_theta_reindex {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}
    (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D) {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, nonnegative_function_family_bound n (a k)) {F : characteristic_locus → κ → ZMod (p ^ n)} (hF : siegel_uniformization_1 F) :
    Cone.homogeneous_mem_span_of_degree_gt S n (fun i => a (e i)) (fun ω i => F ω (e i)) = Cone.homogeneous_mem_span_of_degree_gt S n a F := by
  have hU := (joint_iff_marginals_and_independence (E := fun k ω => F ω k)).1 hF
  obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_pairing_cone_subset_polar hU.2 (x := fun k => sum_filtration_increments S n (a k) fun ω => F ω k) fun k =>
    ⟨(Cone.equivariant_sum_filtration_increments S (ha k)).preserved_under_nonneg_shift _ (hU.1 k), (Cone.equivariant_sum_filtration_increments S (ha k)).eqv.exists_base_coordinates_of_galois_stable_line (hU.1 k)⟩
  have h := h_loc_5357.sum_character_map e.toEmbedding (t := Finset.univ) (u := fun k => sum_filtration_increments S n (a k) fun ω => F ω k)
    fun i _ => hmem _
  rw [Finset.map_univ_equiv] at h
  exact h.symm

open Classical in
theorem galois_prime_family_estimate (w : FlatUltrafilterModel L) (P : Nat.Primes) (hP : P ∈ w.GermExpressionBound) (h7 : 7 ≤ (P : ℕ)) {n : ℕ}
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
    (x : w.W.M.F)
    (hx : dist (w.dist_le_of_rare_residue_error P x) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (b ∘ Equiv.swap (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum)) E) ≤ e) :
    dist (finite_point_modification (P : ℕ) (Finset.univ.image fun v => ((c v : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)))
        (fun s => if h : ∃ v, ((c v : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) = s then w.dist_le_of_rare_residue_error P (z h.choose) else 0)
        OnePoint.infty)
      (w.dist_le_of_rare_residue_error P ((k : ℝ≥0) • x)) ≤ k * e₁ + 2 * pair_indexed_matrix * T + k * e := by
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
  have prime_measure_eq_4 : 3 ≤ N.card := hNcard ▸ hk
  have h_loc_10854 : ∀ m μ, (b (none, scaled_pair_sum) m μ : ℝ) - b (some (.inr j), scaled_pair_sum) m μ ≠ 0 → μ ≤ pair_indexed_matrix ∧
      2 * μ / N.card ≤ (b (none, scaled_pair_sum) m μ : ℝ) - b (some (.inr j), scaled_pair_sum) m μ ∧
      (b (none, scaled_pair_sum) m μ : ℝ) - b (some (.inr j), scaled_pair_sum) m μ ≤ μ := by
    intro m μ hd
    rw [hNcard]
    exact weight_difference_bound m μ hd
  have h_le_3142 : 0 < pair_indexed_matrix := by linarith
  have hw := support_lower_upper_bounds (w.sys P h7) b N w.exists_int_of_linear_tests hT hn hij hcard hb weight_le hsupp hint h_loc_20540 prime_measure_eq_4 h_loc_10854 h_le_3142 E hE
  have hinf := supported_transvection_estimate (w.sys P h7) b N w.exists_int_of_linear_tests hT hn hij hcard hb weight_le hsupp hint h_loc_20540 prime_measure_eq_4 h_loc_10854
    h_le_3142 E hE
  dsimp only at hw
  obtain ⟨hcong, -, -, -⟩ := hw
  rw [hNcard] at hinf
  have h_loc_6740 : ∀ s : ℤ, w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b (row_transvection E (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum) (s : ZMod ((P : ℕ) ^ n))) =
      (w.core P).exi_102 (x' s) := by
    intro s
    rw [com_125.FlatUltrafilterModel.prime_filtration_constant_bound w.exists_derivation_over_algebraic_extension P h7]
    rfl
  set N' : Finset (OnePoint (prime_field_alg_closure P)) := Finset.univ.image fun v => ((c v : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) with hN'
  set y : OnePoint (prime_field_alg_closure P) → (w.core P).W'.M.F :=
    fun s => if h : ∃ v, ((c v : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) = s then x' (c h.choose) else 0 with hy
  set M₀ : (w.core P).W'.M.F := Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) n b
    (fun ω α => E (Equiv.swap (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum) α) ω) with h_loc_3537
  have he₁ : 0 ≤ e₁ := le_trans dist_nonneg (outside_exceptional_primes ⟨0, matrix_comparison_of_local_data⟩)
  have e1 : dist (finite_point_modification (P : ℕ) N'
      (fun s => if h : ∃ v, ((c v : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) = s then w.dist_le_of_rare_residue_error P (z h.choose) else 0)
      OnePoint.infty) (finite_point_modification (P : ℕ) N' (fun s => (w.core P).exi_102 (y s)) OnePoint.infty) ≤ k * e₁ := by
    refine (dist_finite_modification_le _ _ _ _ _).trans ?_
    calc _ ≤ ∑ _v ∈ N', e₁ := by
          apply Finset.sum_le_sum
          intro v wed_100
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 wed_100
          have hex : ∃ i', ((c i' : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) = ((c i : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) := ⟨i, rfl⟩
          simp only [hy]
          rw [dite_cond_eq_true (eq_true hex), dite_cond_eq_true (eq_true hex)]
          rw [← h_loc_6740]
          exact outside_exceptional_primes _
      _ = N'.card * e₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * e₁ := by
          apply mul_le_mul_of_nonneg_right _ he₁
          exact_mod_cast (Finset.card_image_le.trans (by simp))
  have e2 : dist (finite_point_modification (P : ℕ) N' (fun s => (w.core P).exi_102 (y s)) OnePoint.infty)
      ((w.core P).exi_102 ((k : ℝ≥0) • M₀)) ≤ 2 * pair_indexed_matrix * T := by
    have hh : finite_point_modification (P : ℕ) N' (fun s => (w.core P).exi_102 (y s)) OnePoint.infty =
        (w.core P).exi_102 (finite_point_modification (P : ℕ) N' y OnePoint.infty) :=
      measure_hom_of_singleton_bounds (P : ℕ) N' y OnePoint.infty (w.core P).φ ((w.core P).eta_100 Unit)
    have hR' : finite_point_modification (P : ℕ) N' y OnePoint.infty = real_place_factor (P : ℕ) N (projective_weighted_value x') OnePoint.infty :=
      finite_modification_of_image c hc x' hcong
    rw [hh, (w.core P).coordinate_map_isometry.dist_eq, hR']
    exact hinf
  have spe_100 : dist ((w.core P).exi_102 ((k : ℝ≥0) • M₀)) (w.dist_le_of_rare_residue_error P ((k : ℝ≥0) • x)) ≤ k * e := by
    have hi : (w.core P).exi_102 ((k : ℝ≥0) • M₀) = (k : ℝ≥0) • (w.core P).exi_102 M₀ := by
      simp only [Core.exi_102]
      exact Fin_101.map_cone_smul _ _ _ _
    have twisted_real_part_cosine_bound := even_theta_reindex (w.sys P h7) (Equiv.swap (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum))
      (a := b ∘ Equiv.swap (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum)) (fun _ => hb _) hE
    simp only [Function.comp_apply, Equiv.swap_apply_self] at twisted_real_part_cosine_bound
    have hM : (w.core P).exi_102 M₀ = w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (b ∘ Equiv.swap (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum)) E := by
      rw [com_125.FlatUltrafilterModel.prime_filtration_constant_bound w.exists_derivation_over_algebraic_extension P h7, h_loc_3537, twisted_real_part_cosine_bound]
      rfl
    rw [hi, w.residue_algebra_map_mul P, MetricCone.dist_smul_smul, dist_comm, hM]
    push_cast
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  calc _ ≤ _ := dist_triangle4 _ (finite_point_modification (P : ℕ) N' (fun s => (w.core P).exi_102 (y s)) OnePoint.infty)
        ((w.core P).exi_102 ((k : ℝ≥0) • M₀)) _
    _ ≤ k * e₁ + 2 * pair_indexed_matrix * T + k * e := by linarith

end com_125.Field.Quantitative_1.GaloisInvariants
