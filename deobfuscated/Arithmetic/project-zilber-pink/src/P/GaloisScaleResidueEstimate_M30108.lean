module
public import P.GaloisScaleData_M64671
public import P.OnePointFactorNeZero_M98421
import P.EqualProfileCharacterEstimate_M59993
import P.BoundedFamilySupportEstimate_M43906
import P.PrimePowerSumEqSumComponents_M87564
import P.SupportedPairWeightBound_M92071
import P.SupportLowerUpperBounds_M78575
import P.ExistsMaximalIdealOfValuation_M25131
import P.FinitePointModificationZero_M91008
import P.HomogeneousSpanEqCoreRelation_M00286
import P.IncidenceIntegerBound_M95894

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1.GaloisDistributions
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {T pair_indexed_matrix h_le_7469 τ h_arg_6757 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {scaled_pair_sum : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → characteristic_locus → 𝓞 L}
  {cN : Fin k → ℤ} {D : weighted_atlas_transform.Data_1 w.W.M k}

open Classical in
theorem galois_scale_residue_estimate (hI : GaloisScaleData w ω n T pair_indexed_matrix h_le_7469 τ h_arg_6757 ε e₁ R B j scaled_pair_sum b k V cN D) (h3 : 3 * τ ≤ h_arg_6757)
    {P : Nat.Primes} (h_loc_14536 : P ∈ ω.S) (h_loc_18442 : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n))
    (h_loc_13119 : w.prime_power_approximation_1 P n τ h_loc_18442 V) (hinj : Function.Injective fun v => (cN v : ZMod (P : ℕ)))
    (h_arg_8653 : ∀ v, dist (w.dist_le_of_rare_residue_error P (D.z v)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b
      (row_transvection h_loc_18442 (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (u : 𝓞 L) (hu : ∀ v, w.pow_100 P 1 (scaled_pair_sum • u - ((cN v : ℤ) : 𝓞 L)) ≠ 0)
    {t : ℝ} (mem_base_of_mem_dvr_localizations : 1 ≤ t) (ht : t ≤ pair_indexed_matrix) {Θ : Type} [Fintype Θ] (Z : characteristic_locus → Θ) (int_109 : siegel_uniformization_1 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : thi_100 (fun o => κ (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ h_arg_6757 / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (h_inj_43 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, observable_relation (V (some γ)) Z)
    (E₁ : w.IntegralUnimodularLifts (k + 1)) (h_arg_12029 : ∀ v : Fin k, E₁.exists_factorial_unit_threshold_of_std v.castSucc = weighted_incidence_operator ((cN v : ℤ) : 𝓞 L))
    (h_arg_12466 : E₁.exists_factorial_unit_threshold_of_std (Fin.last k) = weighted_incidence_operator (scaled_pair_sum • u)) (h_arg_14420 : ∀ v : Fin k, E₁.z v.castSucc = D.z v)
    (hy : dist (w.dist_le_of_rare_residue_error P (E₁.z (Fin.last k))) (t.toNNReal • witt_lift_matrix_condition (w.A.res P) Z) ≤ 3)
    (hei_109 : ∀ hP : P ∈ w.GermExpressionBound, ∀ nd : Fin (k + 1) → OnePoint (prime_field_alg_closure P), Function.Injective nd →
      (∀ v, matrix_pair_value (w.ι P hP) (E₁.exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0) → ∀ (z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.dist_le_of_rare_residue_error P (E₁.z v)) → ∀ (s : OnePoint (prime_field_alg_closure P)) (p : L × L), p ≠ 0 →
        isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ isi_100 ((E₁.h w.W.mass).exi_113 p) ^ 2 + 1) :
    2 * k * galois_weight_sum n b j scaled_pair_sum A₀ t - residue_count_bound pair_indexed_matrix T h_arg_6757 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      isi_100 ((E₁.h w.W.mass).exi_113 (0, 1)) ^ 2 - isi_100 (D.exi_107.exi_113 (0, 1)) ^ 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 : 7 ≤ (P : ℕ) := ω.seven_le_mem P h_loc_14536
  have hP : P ∈ w.GermExpressionBound := hI.hω (Finset.mem_coe.2 h_loc_14536)
  have hk := hI.hk
  have hT := hI.hT
  have matrix_comparison_of_local_data : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_4907 := hI.hτ
  have tau_le := hI.tau_le
  have h_le_3142 : 0 ≤ pair_indexed_matrix := by linarith only [hI.hundred_le_matrix_index]
  have adj_101 : 0 ≤ T := by linarith only [hT]
  have h_mem_1318 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    have : 0 < Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
    exact_mod_cast this
  have h_loc_21967 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    have h1 : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      rw [← Nat.card_eq_fintype_card]
      exact IsGalois.card_aut_eq_finrank ℚ L
    rw [h1, Module.finrank_eq_card_basis w.b]
  have h_mem_2316 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    rw [Fintype.card_prod]
    push_cast
    rw [h_loc_21967, mul_comm]
    exact hI.hcard
  have h_loc_1127 : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) :=
    fun α m μ h => ⟨(hI.hsupp α m μ h).1, lt_of_lt_of_le (hI.hsupp α m μ h).2 (hI.prime_lower_bound P h_loc_14536)⟩
  have he₀ : 0 ≤ e₁ := le_trans dist_nonneg (h_arg_8653 ⟨0, by omega⟩)
  obtain ⟨κ', hκ'⟩ : ∃ κ' : σ₀ ⊕ σ₁ → Θ → 𝓞 L, ∀ γ ∈ A₀, ∀ o, V (some γ) o = κ' γ (Z o) :=
    ⟨fun γ θ => if h : ∃ o, Z o = θ then V (some γ) h.choose else 0, fun γ hγ o => by
      have h : ∃ o', Z o' = Z o := ⟨o, rfl⟩
      simp only [dif_pos h]
      exact hA γ hγ _ _ h.choose_spec.symm⟩
  obtain ⟨s, hs, E', h_arg_5548, -, -, h_arg_4774, h_loc_22129, h_loc_23979, h_ne_zero_861⟩ :=
    option_galois_coordinate_estimate w hP h7 n j scaled_pair_sum b hI.heq hI.hb V h_loc_18442 h_loc_13119 u Z κ (τ' := h_arg_6757 / 3) hκ A₀ κ' hκ'
  obtain ⟨finite_sequence_average, h_loc_13112, h_arg_13571⟩ : ∃ finite_sequence_average : ℤ, ((finite_sequence_average : ℤ) : ZMod ((P : ℕ) ^ 1)) = w.pow_100 P 1 (scaled_pair_sum • u) ∧
      thi_100 (fun o => combine_residue_coordinates E' ((none : Option (σ₀ ⊕ σ₁)), scaled_pair_sum) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_pair_sum)
        (some finite_sequence_average) o ≠ w.pow_100 P n (scaled_pair_sum • κ (Z o))) ≤ 2 * τ + h_arg_6757 / 3 := by
    rcases Nat.eq_zero_or_pos n with form_nonneg_of_mem | hn1
    · subst form_nonneg_of_mem
      refine ⟨((w.pow_100 P 1 (scaled_pair_sum • u)).val : ℤ), ?_, ?_⟩
      · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      · have hsub : Subsingleton (ZMod ((P : ℕ) ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero _)
        have hz : ∀ o, ¬ (combine_residue_coordinates E' ((none : Option (σ₀ ⊕ σ₁)), scaled_pair_sum) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_pair_sum)
            (some (((w.pow_100 P 1 (scaled_pair_sum • u)).val : ℕ) : ℤ)) o ≠ w.pow_100 P 0 (scaled_pair_sum • κ (Z o))) :=
          fun o h => h (Subsingleton.elim _ _)
        have h0 : thi_100 (fun o => combine_residue_coordinates E' ((none : Option (σ₀ ⊕ σ₁)), scaled_pair_sum)
            ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_pair_sum) (some (((w.pow_100 P 1 (scaled_pair_sum • u)).val : ℕ) : ℤ)) o ≠
              w.pow_100 P 0 (scaled_pair_sum • κ (Z o))) = 0 := by
          unfold thi_100
          simp only [hz, Set.setOf_false, MeasureTheory.measureReal_empty]
        rw [h0]
        linarith only [h_le_4907, tau_le]
    · refine ⟨s, ?_, h_loc_22129⟩
      rw [← w.power_basis_bound_compatibility hP (j := 1) (n := n) hn1 (scaled_pair_sum • u), ← hs, map_intCast]
  have intermediate_field_valuation_condition_holds_3 : ∀ v, ((finite_sequence_average : ℤ) : ZMod (P : ℕ)) ≠ ((cN v : ℤ) : ZMod (P : ℕ)) := by
    intro v h
    apply hu v
    rw [map_sub, ← h_loc_13112, w.residue_map_int_cast hP 1 (cN v), ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, pow_one]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (finite_sequence_average - cN v) (P : ℕ)).1 (by push_cast; rw [h, sub_self])
  set Non_101 : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with h_loc_1758
  have h_inj_67 : Function.Injective fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a a' h => hinj (OnePoint.coe_injective h)
  have hNcard : Non_101.card = k := by
    rw [h_loc_1758, Finset.card_image_of_injective _ h_inj_67]
    simp
  have h_loc_20540 : (OnePoint.infty : OnePoint (ZMod (P : ℕ))) ∉ Non_101 := by simp [h_loc_1758]
  have h_loc_165 : reduce_projective_integer (P : ℕ) (some finite_sequence_average) = ((finite_sequence_average : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := rfl
  have h_loc_7289 : ∀ v, ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ≠ reduce_projective_integer (P : ℕ) (some finite_sequence_average) := by
    intro v h
    rw [h_loc_165] at h
    exact intermediate_field_valuation_condition_holds_3 v (OnePoint.coe_injective h).symm
  have h_loc_7083 : reduce_projective_integer (P : ℕ) (some finite_sequence_average) ∉ Non_101 := by
    rw [h_loc_1758, Finset.mem_image]
    rintro ⟨v, -, h⟩
    exact h_loc_7289 v h
  have h_loc_1265 : ((none : Option (σ₀ ⊕ σ₁)), scaled_pair_sum) ∉ indexed_conjugates A₀ scaled_pair_sum := by simp [indexed_conjugates]
  have h_loc_12670 : ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_pair_sum) ∉ indexed_conjugates A₀ scaled_pair_sum := by simp [indexed_conjugates, h_inj_43]
  have h_lt_665 : 2 * τ + h_arg_6757 / 3 ≤ h_arg_6757 := by linarith only [h3]
  have h_mem_2343 : ∀ α ∈ indexed_conjugates A₀ scaled_pair_sum, thi_100 (fun o => E' α o ≠ (fun (α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) θ =>
      α.1.elim (w.pow_100 P n (α.2 • κ θ)) fun γ => w.pow_100 P n (α.2 • κ' γ θ)) α (Z o)) ≤ h_arg_6757 := by
    rintro ⟨h_loc_8021, h_loc_8104⟩ hα
    simp only [indexed_conjugates, Finset.mem_union, Finset.mem_product, Finset.mem_image, Finset.mem_univ, and_true,
      Finset.mem_filter, true_and, Prod.mk.injEq] at hα
    rcases hα with ⟨γ, hγ, rfl⟩ | ⟨τ'', h_loc_20515, rfl, rfl⟩
    · exact (h_ne_zero_861 γ hγ h_loc_8104).trans tau_le
    · exact (h_loc_23979 τ'' h_loc_20515).trans h_lt_665
  obtain ⟨hcong, hnorm, -, -⟩ := support_lower_upper_bounds (w.sys P h7) b Non_101 (i := ((none : Option (σ₀ ⊕ σ₁)), scaled_pair_sum))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_pair_sum)) w.exists_int_of_linear_tests (by linarith only [hT]) (hI.hn P h_loc_14536)
    (by simp) h_mem_2316 hI.hb hI.weight_le h_loc_1127 hI.hint h_loc_20540 (by rw [hNcard]; exact hk)
    (by rw [hNcard]; exact hI.weight_difference_bound) (by linarith only [hI.hundred_le_matrix_index]) E' h_arg_5548
  set x := residue_pair_measure_1 (w.sys P h7) n b E' ((none : Option (σ₀ ⊕ σ₁)), scaled_pair_sum)
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_pair_sum) with h_arg_1444
  have h_loc_13771 := supported_pair_weight_bound (w.sys P h7) b Non_101 (i := ((none : Option (σ₀ ⊕ σ₁)), scaled_pair_sum))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_pair_sum)) w.exists_int_of_linear_tests (by linarith only [hT]) (hI.hn P h_loc_14536) (by simp) h_mem_2316
    hI.hb hI.weight_le h_loc_1127 hI.hint h_loc_20540 (by rw [hNcard]; exact hk) (by rw [hNcard]; exact hI.weight_difference_bound)
    (le_trans h_le_4907 tau_le) hI.galois_error_le_half E' h_arg_5548 (some finite_sequence_average) h_loc_7083 Z int_109 hΘ (indexed_conjugates A₀ scaled_pair_sum) h_loc_1265 h_loc_12670
    (fun θ => w.pow_100 P n (scaled_pair_sum • κ θ)) (fun α θ => α.1.elim (w.pow_100 P n (α.2 • κ θ)) fun γ => w.pow_100 P n (α.2 • κ' γ θ))
    (h_arg_13571.trans h_lt_665) h_mem_2343 t.toNNReal (by rw [Real.coe_toNNReal _ (by linarith only [mem_base_of_mem_dvr_localizations])]; exact ht)
  have max_le_norm_shift_add := h_loc_13771 OnePoint.infty
  rw [hNcard, bounded_family_support_estimate w.exists_int_of_linear_tests b j scaled_pair_sum hI.hb h_loc_1127 hI.heq (fun m μ => (hI.hint m μ).1) A₀
    (by linarith only [mem_base_of_mem_dvr_localizations] : (0 : ℝ) ≤ t)] at max_le_norm_shift_add
  have hx0 : isi_100 (x 0) ≤ pair_indexed_matrix * T := by
    have hF : (fun o α => row_transvection E' ((none : Option (σ₀ ⊕ σ₁)), scaled_pair_sum)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_pair_sum) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => E' α o := by
      funext o α
      simp [row_transvection]
    have h1 := Cone.uniform_family_integral_bound (w.sys P h7) hI.hb (ϱ := pair_indexed_matrix.toNNReal) (F := fun o α => E' α o)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le h_le_3142).2 (hI.weight_le α 0 μ)) h_arg_5548
    have h_loc_24277 : x 0 = Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) n b fun o α => E' α o := by
      rw [h_arg_1444, residue_pair_measure_1, hF]
    rw [h_loc_24277]
    refine h1.trans ?_
    rw [Real.coe_toNNReal _ h_le_3142]
    refine mul_le_mul_of_nonneg_left ?_ h_le_3142
    have h_le_110 : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    calc √((Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * n * Real.log ((P : ℕ) : ℝ)) ≤ √(T * T) := by
          apply Real.sqrt_le_sqrt
          rw [mul_assoc]
          exact mul_le_mul h_mem_2316 (hI.hn P h_loc_14536) h_le_110 adj_101
      _ = T := Real.sqrt_mul_self adj_101
  have hxs : ∀ s, isi_100 (x s) ≤ pair_indexed_matrix * T := by
    intro s
    have e : isi_100 (x s) = isi_100 (x 0) :=
      (pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 (by rw [hnorm s, hnorm 0])
    rw [e]
    exact hx0
  have h_le_4219 : ∀ u, isi_100 (projective_weighted_value x u) ≤ pair_indexed_matrix * T := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [projective_weighted_value, OnePoint.elim_infty]; rw [isi_100, dist_self]; positivity
    | coe a => exact hxs _
  let ρ : OnePoint (ZMod (P : ℕ)) ↪ OnePoint (prime_field_alg_closure P) := Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)
  let nd : Fin k → OnePoint (prime_field_alg_closure P) := fun v => ρ ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
  let h_loc_25115 : Fin (k + 1) → OnePoint (prime_field_alg_closure P) := fun v => Fin.lastCases (ρ (reduce_projective_integer (P : ℕ) (some finite_sequence_average))) nd v
  have hnd : Function.Injective nd := ρ.injective.comp h_inj_67
  have h_ne_51 : ∀ v, nd v ≠ ρ (reduce_projective_integer (P : ℕ) (some finite_sequence_average)) := fun v h => h_loc_7289 v (ρ.injective h)
  have h_inj_28 : Function.Injective h_loc_25115 := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' => simp only [h_loc_25115, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h.symm (h_ne_51 u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last => simp only [h_loc_25115, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h (h_ne_51 u)
      | cast u' => simp only [h_loc_25115, Fin.lastCases_castSucc] at h; rw [hnd h]
  have hN : Finset.univ.image nd = Non_101.map ρ := by
    rw [h_loc_1758, Finset.map_eq_image, Finset.image_image]
    rfl
  have h_loc_24907 : Finset.univ.image h_loc_25115 = (insert (reduce_projective_integer (P : ℕ) (some finite_sequence_average)) Non_101).map ρ := by
    rw [Finset.map_insert, ← hN]
    ext r
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ', h_loc_25115,
      Fin.lastCases_castSucc, Fin.lastCases_last]
    tauto
  have h_loc_22033 : ∀ c : ℤ, matrix_pair_value (w.ι P hP) (weighted_incidence_operator ((c : ℤ) : 𝓞 L))
      (weighted_atlas_transform.field_range_le_of_ratios_generate (ρ ((c : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) = 0 := by
    intro c
    simp [ρ, Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators, matrix_pair_value, weighted_atlas_transform.field_range_le_of_ratios_generate, weighted_incidence_operator]
  have hPK : ((P : ℕ) : prime_field_alg_closure P) = 0 := by
    rw [← map_natCast (algebraMap (ZMod (P : ℕ)) (prime_field_alg_closure P)), ZMod.natCast_self, map_zero]
  have hι : w.ι P hP (scaled_pair_sum • u) = ((finite_sequence_average : ℤ) : prime_field_alg_closure P) := by
    rw [w.residue_embedding_eq_cast_1 P hP, ← w.prime_power_sum_eq_sum_components hP 1 (scaled_pair_sum • u), ← h_loc_13112, ← Int.cast_natCast, ZMod.val_intCast, Int.emod_def]
    push_cast
    simp [hPK]
  have h_loc_10008 : matrix_pair_value (w.ι P hP) (weighted_incidence_operator (scaled_pair_sum • u)) (weighted_atlas_transform.field_range_le_of_ratios_generate (ρ (reduce_projective_integer (P : ℕ) (some finite_sequence_average)))) = 0 := by
    simp [ρ, Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators, matrix_pair_value, weighted_atlas_transform.field_range_le_of_ratios_generate, weighted_incidence_operator, reduce_projective_integer, hι]
  set IntegralFieldExtensions_4 := GaloisFixedField.integral_unimodular_lifts_1 w cN D hI.hg hI.hfin (by omega) with h_arg_12186
  have h_loc_2272 : ∀ v, matrix_pair_value (w.ι P hP) (IntegralFieldExtensions_4.exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0 := fun v => h_loc_22033 (cN v)
  have h_loc_8683 : ∀ v, matrix_pair_value (w.ι P hP) (E₁.exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (h_loc_25115 v)) = 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => rw [h_arg_12466]; simp only [h_loc_25115, Fin.lastCases_last]; exact h_loc_10008
    | cast v => rw [h_arg_12029 v]; simp only [h_loc_25115, Fin.lastCases_castSucc]; exact h_loc_22033 (cN v)
  let sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F := Function.extend nd (fun v => w.dist_le_of_rare_residue_error P (D.z v)) 0
  have h_loc_5154 : ∀ v, sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport (nd v) = w.dist_le_of_rare_residue_error P (IntegralFieldExtensions_4.z v) := fun v => hnd.extend_apply _ _ _
  let h_le_963 : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F := Function.extend h_loc_25115 (fun v => w.dist_le_of_rare_residue_error P (E₁.z v)) 0
  have h_loc_8389 : ∀ v, h_le_963 (h_loc_25115 v) = w.dist_le_of_rare_residue_error P (E₁.z v) := fun v => h_inj_28.extend_apply _ _ _
  have h_le_5932 : isi_100 (D.exi_107.exi_113 (0, 1)) ^ 2 ≤ isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image nd) sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport (ρ OnePoint.infty)) ^ 2 :=
    (vanishing_of_ratio_condition w ω hI.hω IntegralFieldExtensions_4).1 P hP nd hnd h_loc_2272 sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport h_loc_5154 (ρ OnePoint.infty) (0, 1) (by simp)
  have h_loc_4908 := hei_109 hP h_loc_25115 h_inj_28 h_loc_8683 h_le_963 h_loc_8389 (ρ OnePoint.infty) (0, 1) (by simp)
  set F₁ := t.toNNReal • witt_lift_matrix_condition (w.core P).W' Z with h_arg_8554
  let witt_linear_map : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F := fun r => (w.core P).exi_102 (projective_weighted_value x (Function.invFun ρ r))
  let h_loc_16450 : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F := fun r =>
    (w.core P).exi_102 (Function.update (projective_weighted_value x) (reduce_projective_integer (P : ℕ) (some finite_sequence_average)) F₁ (Function.invFun ρ r))
  have h_loc_4206 : ∀ v, witt_linear_map (nd v) = (w.core P).exi_102 (x (cN v)) := by
    intro v
    simp only [witt_linear_map, nd]
    rw [Function.leftInverse_invFun ρ.injective]
    show (w.core P).exi_102 (x (((cN v : ZMod (P : ℕ)).val : ℕ) : ℤ)) = _
    rw [hcong _ (cN v) ((ZMod.intCast_eq_intCast_iff _ _ _).1 (by simp))]
  have h_loc_24752 : ∀ v, dist (w.dist_le_of_rare_residue_error P (D.z v)) (witt_linear_map (nd v)) ≤ e₁ := by
    intro v
    have e : (w.core P).exi_102 (x (cN v)) = w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b (row_transvection E' ((none : Option (σ₀ ⊕ σ₁)), scaled_pair_sum)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_pair_sum) (cN v : ZMod ((P : ℕ) ^ n))) := by
      rw [com_125.FlatUltrafilterModel.homogeneous_span_eq_core_relation w.exists_derivation_over_algebraic_extension P h7]
      rfl
    rw [h_loc_4206, e, h_arg_4774]
    exact h_arg_8653 v
  have h_loc_25178 : ∀ v, h_loc_16450 (h_loc_25115 v.castSucc) = witt_linear_map (nd v) := by
    intro v
    simp only [h_loc_16450, witt_linear_map, h_loc_25115, Fin.lastCases_castSucc, nd]
    rw [Function.leftInverse_invFun ρ.injective, Function.update_of_ne (h_loc_7289 v)]
  have hF₁ : (w.core P).exi_102 F₁ = t.toNNReal • witt_lift_matrix_condition (w.A.res P) Z := by
    rw [h_arg_8554, Core.map_nnreal_smul, Core.map_valuation_matrix_of_loc _ int_109.1]
  have h_loc_15222 : dist (finite_point_modification (P : ℕ) (Finset.univ.image nd) sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport (ρ OnePoint.infty))
      (finite_point_modification (P : ℕ) (Finset.univ.image nd) witt_linear_map (ρ OnePoint.infty)) ≤ k * e₁ := by
    refine (dist_finite_modification_le _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => hnd h]
    calc ∑ v, dist (sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport (nd v)) (witt_linear_map (nd v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [h_loc_5154]; exact h_loc_24752 v
      _ = k * e₁ := by simp
  have h_le_1245 : dist (finite_point_modification (P : ℕ) (Finset.univ.image h_loc_25115) h_le_963 (ρ OnePoint.infty))
      (finite_point_modification (P : ℕ) (Finset.univ.image h_loc_25115) h_loc_16450 (ρ OnePoint.infty)) ≤ k * e₁ + 3 := by
    refine (dist_finite_modification_le _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => h_inj_28 h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (h_le_963 (h_loc_25115 v.castSucc)) (h_loc_16450 (h_loc_25115 v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [h_loc_8389, h_loc_25178, h_arg_14420]; exact h_loc_24752 v
        _ = k * e₁ := by simp
    · rw [h_loc_8389]
      simp only [h_loc_16450, h_loc_25115, Fin.lastCases_last]
      rw [Function.leftInverse_invFun ρ.injective, Function.update_self, hF₁]
      exact hy
  have h_loc_24726 : isi_100 (real_place_factor (P : ℕ) Non_101 (projective_weighted_value x) OnePoint.infty) =
      isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image nd) witt_linear_map (ρ OnePoint.infty)) := by
    rw [hN]
    have hhom : finite_point_modification (P : ℕ) (Non_101.map ρ) witt_linear_map (ρ OnePoint.infty) = (w.core P).exi_102
        (finite_point_modification (P : ℕ) (Non_101.map ρ) (fun r => projective_weighted_value x (Function.invFun ρ r)) (ρ OnePoint.infty)) :=
      measure_hom_of_singleton_bounds (P : ℕ) (Non_101.map ρ) _ (ρ OnePoint.infty) (w.core P).φ ((w.core P).eta_100 Unit)
    rw [hhom, ((w.core P).preserves_pairing_and_invariant _ 0).2]
    rfl
  have h_loc_12833 : isi_100 (real_place_factor (P : ℕ) (insert (reduce_projective_integer (P : ℕ) (some finite_sequence_average)) Non_101)
      (Function.update (projective_weighted_value x) (reduce_projective_integer (P : ℕ) (some finite_sequence_average)) F₁) OnePoint.infty) =
      isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image h_loc_25115) h_loc_16450 (ρ OnePoint.infty)) := by
    rw [h_loc_24907]
    have hhom : finite_point_modification (P : ℕ) ((insert (reduce_projective_integer (P : ℕ) (some finite_sequence_average)) Non_101).map ρ) h_loc_16450 (ρ OnePoint.infty) =
        (w.core P).exi_102 (finite_point_modification (P : ℕ) ((insert (reduce_projective_integer (P : ℕ) (some finite_sequence_average)) Non_101).map ρ)
          (fun r => Function.update (projective_weighted_value x) (reduce_projective_integer (P : ℕ) (some finite_sequence_average)) F₁ (Function.invFun ρ r))
          (ρ OnePoint.infty)) :=
      measure_hom_of_singleton_bounds (P : ℕ) _ _ (ρ OnePoint.infty) (w.core P).φ ((w.core P).eta_100 Unit)
    rw [hhom, ((w.core P).preserves_pairing_and_invariant _ 0).2]
    rfl
  have h_mem_1333 : Ari_102.PrimeLocalAnalysis.H Z ≤ 2 * T := by
    refine (entropy_le_log_card_of_loc int_109.1).trans ?_
    rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith only [hT]
    · exact (Real.log_le_log (by exact_mod_cast h0) hΘ).trans (by rw [Real.log_exp])
  have h_loc_23778 : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left (by linarith only [hT])]; nlinarith only [hT]
  have h_le_7317 : isi_100 F₁ ≤ t * T := by
    rw [h_arg_8554, gauss_valuation_smul, Real.coe_toNNReal _ (by linarith only [mem_base_of_mem_dvr_localizations])]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith only [mem_base_of_mem_dvr_localizations])
    calc isi_100 (witt_lift_matrix_condition (w.core P).W' Z) = √(isi_100 (witt_lift_matrix_condition (w.core P).W' Z) ^ 2) := (Real.sqrt_sq (matrix_norm_nonneg _)).symm
      _ = √(Ari_102.PrimeLocalAnalysis.H Z) := by rw [local_value_sq_eq int_109.1]
      _ ≤ √(2 * T) := Real.sqrt_le_sqrt h_mem_1333
      _ ≤ T := h_loc_23778
  have h_le_5894 : isi_100 (real_place_factor (P : ℕ) Non_101 (projective_weighted_value x) OnePoint.infty) ≤ k * (pair_indexed_matrix * T) := by
    refine (PrimeResidues_8.real_place_factor_le_sum _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => h_le_4219 u).trans ?_
    rw [hNcard, nsmul_eq_mul]
  have h_le_5743 : isi_100 (real_place_factor (P : ℕ) (insert (reduce_projective_integer (P : ℕ) (some finite_sequence_average)) Non_101)
      (Function.update (projective_weighted_value x) (reduce_projective_integer (P : ℕ) (some finite_sequence_average)) F₁) OnePoint.infty) ≤ k * (pair_indexed_matrix * T) + t * T := by
    refine (PrimeResidues_8.real_place_factor_le_sum _ _ _).trans ?_
    rw [Finset.sum_insert h_loc_7083, Function.update_self, add_comm]
    refine add_le_add ?_ h_le_7317
    refine (Finset.sum_le_card_nsmul Non_101 _ (pair_indexed_matrix * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact h_loc_7083 hu)]; exact h_le_4219 u
    · rw [hNcard, nsmul_eq_mul]
  rw [h_loc_24726, h_loc_12833] at max_le_norm_shift_add
  rw [h_loc_24726] at h_le_5894
  rw [h_loc_12833] at h_le_5743
  set A := isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image h_loc_25115) h_le_963 (ρ OnePoint.infty)) with hA
  set A' := isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image h_loc_25115) h_loc_16450 (ρ OnePoint.infty)) with hA'
  set B₀ := isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image nd) sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport (ρ OnePoint.infty)) with hB₀
  set B' := isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image nd) witt_linear_map (ρ OnePoint.infty)) with hB'
  have h_loc_18478 : A' - (k * e₁ + 3) ≤ A := by
    have := dist_triangle (finite_point_modification (P : ℕ) (Finset.univ.image h_loc_25115) h_loc_16450 (ρ OnePoint.infty))
      (finite_point_modification (P : ℕ) (Finset.univ.image h_loc_25115) h_le_963 (ρ OnePoint.infty)) 0
    rw [dist_comm] at h_le_1245
    simp only [hA, hA', isi_100] at this ⊢
    linarith
  have h_loc_20404 : B₀ ≤ B' + k * e₁ := by
    have := dist_triangle (finite_point_modification (P : ℕ) (Finset.univ.image nd) sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport (ρ OnePoint.infty))
      (finite_point_modification (P : ℕ) (Finset.univ.image nd) witt_linear_map (ρ OnePoint.infty)) 0
    simp only [hB₀, hB', isi_100] at this ⊢
    linarith
  have hK : (1 : ℝ) ≤ k := by linarith only [matrix_comparison_of_local_data]
  have hQ : 0 ≤ pair_indexed_matrix * T := by positivity
  have h_mem_252 : (k : ℝ) * (pair_indexed_matrix * T) + t * T ≤ 2 * k * (pair_indexed_matrix * T) := by
    have : t * T ≤ pair_indexed_matrix * T := mul_le_mul_of_nonneg_right ht adj_101
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have h_loc_10437 := PrimeResidues_8.sq_sub_twice_error_le_sq_1 (matrix_norm_nonneg _) (matrix_norm_nonneg _) (by positivity) h_loc_18478 h_le_5743
  have h_loc_10221 := PrimeResidues_8.sq_le_sq_add_error (matrix_norm_nonneg _) h_loc_20404 h_le_5894 (by positivity)
  have h1 : 2 * ((k : ℝ) * (pair_indexed_matrix * T) + t * T) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (pair_indexed_matrix * T) := by
    have := mul_le_mul h_mem_252 hδ (by positivity) (by positivity)
    nlinarith only [this]
  have h2' : ((k : ℝ) * e₁) ^ 2 ≤ k ^ 2 * (e₁ + 3) * (pair_indexed_matrix * T) := by
    have h_le_5528 : pair_indexed_matrix ≤ pair_indexed_matrix * T := by nlinarith only [hT, hI.hundred_le_matrix_index]
    have : e₁ * e₁ ≤ (e₁ + 3) * (pair_indexed_matrix * T) := mul_le_mul (by linarith) (hI.he₁.trans h_le_5528) he₀ (by linarith)
    have valuation_condition_of_analytic_hypotheses : (0 : ℝ) ≤ k ^ 2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left this valuation_condition_of_analytic_hypotheses]
  have h_loc_24669 : 2 * ((k : ℝ) * (pair_indexed_matrix * T)) * (k * e₁) ≤ 2 * k ^ 2 * (e₁ + 3) * (pair_indexed_matrix * T) := by
    have : (k : ℝ) ^ 2 * e₁ * (pair_indexed_matrix * T) ≤ k ^ 2 * (e₁ + 3) * (pair_indexed_matrix * T) := by
      have := mul_le_mul_of_nonneg_left (by linarith : e₁ ≤ e₁ + 3) (by positivity : (0 : ℝ) ≤ k ^ 2 * (pair_indexed_matrix * T))
      linarith only [this]
    linarith only [this]
  have h_le_6426 : 0 ≤ 10 * pair_indexed_matrix ^ 2 * T := by positivity
  have h_loc_9734 : 0 ≤ (k : ℝ) ^ 2 * (e₁ + 3) * (pair_indexed_matrix * T) := by positivity
  unfold residue_count_bound
  linarith only [h_loc_4908, h_le_5932, h_loc_10437, h_loc_10221, max_le_norm_shift_add, h1, h2', h_loc_24669, h_le_6426, h_loc_9734]

end com_125.Field.Quantitative_1.GaloisDistributions
