module
public import P.GaloisScaleData_M64671
public import P.OnePointFactorNeZero_M98421
public import P.HouseIntCast_M62200
public import P.SupportedFamilyEstimate_M72659
import P.SupportedPairWeightBound_M92071
import P.SupportLowerUpperBounds_M78575
import P.ExistsMaximalIdealOfValuation_M25131
import P.FinitePointModificationZero_M91008
import P.HomogeneousSpanEqCoreRelation_M00286
import P.IncidenceIntegerBound_M62667
import P.FrameMatrixMulApplyMono_M48652

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1.GaloisInvariance
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {T pair_indexed_matrix h_le_7469 τ h_arg_6757 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {scaled_pair_sum : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → characteristic_locus → 𝓞 L}
  {cN : Fin k → ℤ} {D : weighted_atlas_transform.Data_1 w.W.M k}

open Classical in
theorem prime_coordinate_estimate_1 (hI : GaloisScaleData w ω n T pair_indexed_matrix h_le_7469 τ h_arg_6757 ε e₁ R B j scaled_pair_sum b k V cN D) (h3 : 3 * τ ≤ h_arg_6757)
    {P : Nat.Primes} (h_loc_14536 : P ∈ ω.S) (h_loc_18442 : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n))
    (h_loc_13119 : w.prime_power_approximation_1 P n τ h_loc_18442 V) (hinj : Function.Injective fun v => (cN v : ZMod (P : ℕ)))
    (h_arg_8653 : ∀ v, dist (w.dist_le_of_rare_residue_error P (D.z v)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b
      (row_transvection h_loc_18442 (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {t : ℝ} (mem_base_of_mem_dvr_localizations : 1 ≤ t) (ht : t ≤ pair_indexed_matrix) {Θ : Type} [Fintype Θ] (Z : characteristic_locus → Θ) (int_109 : siegel_uniformization_1 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : thi_100 (fun o => κ (Z o) ≠ V (some (.inr j)) o) ≤ h_arg_6757 / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (h_inj_43 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, observable_relation (V (some γ)) Z)
    (E₁ : w.IntegralUnimodularLifts (k + 1)) (h_arg_12029 : ∀ v : Fin k, E₁.exists_factorial_unit_threshold_of_std v.castSucc = weighted_incidence_operator ((cN v : ℤ) : 𝓞 L))
    (h_arg_12466 : E₁.exists_factorial_unit_threshold_of_std (Fin.last k) = integral_galois_matrix) (h_arg_14420 : ∀ v : Fin k, E₁.z v.castSucc = D.z v)
    (hy : dist (w.dist_le_of_rare_residue_error P (E₁.z (Fin.last k))) (t.toNNReal • witt_lift_matrix_condition (w.A.res P) Z) ≤ 3)
    (hei_109 : ∀ hP : P ∈ w.GermExpressionBound, ∀ nd : Fin (k + 1) → OnePoint (prime_field_alg_closure P), Function.Injective nd →
      (∀ v, matrix_pair_value (w.ι P hP) (E₁.exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0) → ∀ (z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.dist_le_of_rare_residue_error P (E₁.z v)) → ∀ (s : OnePoint (prime_field_alg_closure P)) (p : L × L), p ≠ 0 →
        isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ isi_100 ((E₁.h w.W.mass).exi_113 p) ^ 2 + 1) :
    2 * k * galois_weight_sum n b j scaled_pair_sum A₀ t - residue_count_bound pair_indexed_matrix T h_arg_6757 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      isi_100 ((E₁.h w.W.mass).exi_113 (0, 1)) ^ 2 - isi_100 (D.exi_107.exi_113 (0, 1)) ^ 2 := by
  have hk := hI.hk
  have hT := hI.hT
  have h_mem_368 : P ∈ w.GermExpressionBound := hI.hω (Finset.mem_coe.2 h_loc_14536)
  have h_le_1176 : 7 ≤ (P : ℕ) := ω.seven_le_mem P h_loc_14536
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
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
  have he₀ : 0 ≤ e₁ := le_trans dist_nonneg (h_arg_8653 ⟨0, by omega⟩)
  have h_le_4907 := hI.hτ
  have h_le_5679 : 0 ≤ h_arg_6757 := h_le_4907.trans hI.tau_le
  have h_loc_9253 : τ ≤ h_arg_6757 / 3 := by linarith only [h3]
  set N' : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with h_loc_17467
  have h_inj_67 : Function.Injective fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a a' h => hinj (OnePoint.coe_injective h)
  have h_loc_22079 : N'.card = k := by
    rw [h_loc_17467, Finset.card_image_of_injective _ h_inj_67]
    simp
  have h_loc_20540 : (OnePoint.infty : OnePoint (ZMod (P : ℕ))) ∉ N' := by simp [h_loc_17467]
  have h_loc_1127 : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) :=
    fun α m μ h => ⟨(hI.hsupp α m μ h).1, lt_of_lt_of_le (hI.hsupp α m μ h).2 (hI.prime_lower_bound P h_loc_14536)⟩
  have h_loc_22855 : siegel_uniformization_1 fun o (α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => h_loc_18442 α o := by convert h_loc_13119.1
  obtain ⟨hcong, hnorm, -, -⟩ := support_lower_upper_bounds (w.sys P h_le_1176) b N' (i := ((none : Option (σ₀ ⊕ σ₁)), scaled_pair_sum))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_pair_sum)) w.exists_int_of_linear_tests (by linarith only [hT]) (hI.hn P h_loc_14536)
    (by simp) h_mem_2316 hI.hb hI.weight_le h_loc_1127 hI.hint h_loc_20540 (by rw [h_loc_22079]; exact hk)
    (by rw [h_loc_22079]; exact hI.weight_difference_bound) (by linarith only [hI.hundred_le_matrix_index]) h_loc_18442 h_loc_22855
  set x := residue_pair_measure_1 (w.sys P h_le_1176) n b h_loc_18442 ((none : Option (σ₀ ⊕ σ₁)), scaled_pair_sum)
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_pair_sum) with h_arg_1444
  let f : σ₀ ⊕ σ₁ → Θ → 𝓞 L := fun γ θ => if h : ∃ o, Z o = θ then V (some γ) h.choose else 0
  have hf : ∀ γ ∈ A₀, ∀ o, V (some γ) o = f γ (Z o) := by
    intro γ hγ o
    have h : ∃ o', Z o' = Z o := ⟨o, rfl⟩
    simp only [f]
    rw [dif_pos h]
    exact hA γ hγ o h.choose h.choose_spec.symm
  let h_loc_23990 : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → Θ → ZMod ((P : ℕ) ^ n) := fun α θ =>
    if α.1 = some (.inr j) then w.pow_100 P n (α.2 • κ θ) else α.1.elim 0 fun γ => w.pow_100 P n (α.2 • f γ θ)
  let infinite_place_bounds_1 : Θ → ZMod ((P : ℕ) ^ n) := fun θ => w.pow_100 P n (scaled_pair_sum • κ θ)
  have h_loc_13997 : ∀ τ'', thi_100 (fun o => h_loc_18442 (some (.inr j), τ'') o ≠ w.pow_100 P n (τ'' • κ (Z o))) ≤ h_arg_6757 := by
    intro τ''
    refine (GaloisOrbits_2.frame_matrix_mul_le (B := fun o => h_loc_18442 (some (.inr j), τ'') o ≠ w.pow_100 P n (τ'' • V (some (.inr j)) o))
      (C := fun o => κ (Z o) ≠ V (some (.inr j)) o) ?_ (h_loc_13119.2 _ _) hκ).trans (by linarith only [h_loc_9253, h_le_5679])
    intro o h
    by_contra hc
    push_neg at hc
    exact h (by rw [hc.1, hc.2])
  have hL : thi_100 (fun o => combine_residue_coordinates h_loc_18442 ((none : Option (σ₀ ⊕ σ₁)), scaled_pair_sum) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_pair_sum)
      none o ≠ infinite_place_bounds_1 (Z o)) ≤ h_arg_6757 := h_loc_13997 scaled_pair_sum
  have h_loc_1265 := GaloisOrbits_2.none_not_mem_indices A₀ j scaled_pair_sum
  have h_loc_12670 := GaloisOrbits_2.right_not_mem_indices h_inj_43 scaled_pair_sum
  have h_mem_2343 : ∀ α ∈ paired_conjugates A₀ j scaled_pair_sum, thi_100 (fun o => h_loc_18442 α o ≠ h_loc_23990 α (Z o)) ≤ h_arg_6757 := by
    rintro ⟨a, τ''⟩ hα
    rcases GaloisOrbits_2.mem_index_family_cases hα with ⟨γ, hγ, ha⟩ | ⟨ha, hl⟩
    · simp only at ha
      subst ha
      have eva_108 : (some γ : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := fun he => h_inj_43 (Option.some_injective _ he ▸ hγ)
      have h_loc_8836 : ∀ o, h_loc_23990 (some γ, τ'') (Z o) = w.pow_100 P n (τ'' • V (some γ) o) := fun o => by
        simp only [h_loc_23990, if_neg eva_108, Option.elim_some]
        rw [hf γ hγ o]
      refine le_trans (com_125.frame_matrix_mul_apply_mono fun o h => ?_) ((h_loc_13119.2 (some γ) τ'').trans (by linarith only [h_loc_9253, h_le_5679]))
      rwa [h_loc_8836 o] at h
    · simp only at ha
      subst ha
      set τ₂ := τ''
      have h_loc_8836 : ∀ o, h_loc_23990 (some (.inr j), τ₂) (Z o) = w.pow_100 P n (τ₂ • κ (Z o)) := fun o => by
        simp only [h_loc_23990, if_pos rfl]
      refine le_trans (com_125.frame_matrix_mul_apply_mono fun o h => ?_) (h_loc_13997 τ₂)
      rwa [h_loc_8836 o] at h
  have exc_101 : (0 : ℝ) ≤ t := by linarith only [mem_base_of_mem_dvr_localizations]
  have h_loc_13771 := supported_pair_weight_bound (w.sys P h_le_1176) b N' (i := ((none : Option (σ₀ ⊕ σ₁)), scaled_pair_sum))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_pair_sum)) w.exists_int_of_linear_tests (by linarith only [hT]) (hI.hn P h_loc_14536) (by simp) h_mem_2316
    hI.hb hI.weight_le h_loc_1127 hI.hint h_loc_20540 (by rw [h_loc_22079]; exact hk) (by rw [h_loc_22079]; exact hI.weight_difference_bound) h_le_5679 hI.galois_error_le_half
    h_loc_18442 h_loc_22855 none (by simpa [reduce_projective_integer] using h_loc_20540) Z int_109 hΘ (paired_conjugates A₀ j scaled_pair_sum) h_loc_1265 h_loc_12670 infinite_place_bounds_1 h_loc_23990 hL h_mem_2343 t.toNNReal
    (by rw [Real.coe_toNNReal _ exc_101]; exact ht)
  have wi' := h_loc_13771 OnePoint.infty
  have hgm := supported_family_estimate w.exists_int_of_linear_tests (p := (P : ℕ)) (n := n) b j scaled_pair_sum hI.hb h_loc_1127 (fun m μ => (hI.hint m μ).1) A₀ h_inj_43
    exc_101
  have hgp : reduce_projective_integer (P : ℕ) none = OnePoint.infty := rfl
  have h_le_2360 : profile_pair_integral (P : ℕ) n b ((none : Option (σ₀ ⊕ σ₁)), scaled_pair_sum) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_pair_sum)
      (paired_conjugates A₀ j scaled_pair_sum) t.toNNReal = galois_weight_sum n b j scaled_pair_sum A₀ t := by
    exact hgm
  rw [h_le_2360, h_loc_22079, hgp] at wi'
  have h_loc_1470 : ∀ v, (w.core P).exi_102 (x (cN v)) = w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b (row_transvection h_loc_18442 ((none : Option (σ₀ ⊕ σ₁)), scaled_pair_sum)
      ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_pair_sum) (cN v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    rw [com_125.FlatUltrafilterModel.homogeneous_span_eq_core_relation w.exists_derivation_over_algebraic_extension P h_le_1176]
    rfl
  have h_loc_19511 : ∀ v, x (((cN v : ZMod P)).val : ℤ) = x (cN v) := fun v =>
    hcong _ _ ((ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp))
  have h_le_3142 : 0 ≤ pair_indexed_matrix := by linarith only [hI.hundred_le_matrix_index]
  have adj_101 : 0 ≤ T := by linarith only [hT]
  have hx0 : isi_100 (x 0) ≤ pair_indexed_matrix * T := by
    have hF : (fun o α => row_transvection h_loc_18442 ((none : Option (σ₀ ⊕ σ₁)), scaled_pair_sum)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_pair_sum) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => h_loc_18442 α o := by
      funext o α
      simp [row_transvection]
    have h1 := Cone.uniform_family_integral_bound (w.sys P h_le_1176) hI.hb (ϱ := pair_indexed_matrix.toNNReal) (F := fun o α => h_loc_18442 α o)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le h_le_3142).2 (hI.weight_le α 0 μ)) (by convert h_loc_13119.1)
    have h_loc_24277 : x 0 = Cone.homogeneous_mem_span_of_degree_gt (w.sys P h_le_1176) n b fun o α => h_loc_18442 α o := by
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
  have h_loc_15903 : Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) (K := prime_field_alg_closure P) (OnePoint.infty : OnePoint (ZMod P)) = OnePoint.infty := by
    simp [Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators]
  have h_loc_13290 : ∀ v, com_125.PrimeResidues_8.projective_residue_tuple P cN v =
      Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) ((cN v : ZMod P) : OnePoint (ZMod P)) := fun v =>
    (com_125.PrimeResidues_8.exists_prime_frame_representative P (cN v)).symm
  have h_inj_161 : Function.Injective (com_125.PrimeResidues_8.projective_residue_tuple P cN) := fun a a' h => by
    rw [h_loc_13290, h_loc_13290] at h
    exact h_inj_67 ((Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)).injective h)
  have h_mem_1599 : ∀ v, Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) (K := prime_field_alg_closure P)) (com_125.PrimeResidues_8.projective_residue_tuple P cN v) =
      ((cN v : ZMod P) : OnePoint (ZMod P)) := fun v => by
    rw [h_loc_13290]; exact Function.leftInverse_invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)).injective _
  have h_loc_6419 : Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) (K := prime_field_alg_closure P)) OnePoint.infty = OnePoint.infty := by
    rw [← h_loc_15903]; exact Function.leftInverse_invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)).injective _
  have h_loc_895 : N'.map (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)) = Finset.univ.image (com_125.PrimeResidues_8.projective_residue_tuple P cN) := by
    rw [h_loc_17467, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (h_loc_13290 v).symm
  have h_loc_4056 : (insert OnePoint.infty N').map (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)) =
      Finset.univ.image (com_125.PrimeResidues_8.projective_coefficient_points P cN) := by
    rw [Finset.map_insert, h_loc_895]
    ext s
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ',
      com_125.PrimeResidues_8.projective_coefficient_points, Fin.lastCases_castSucc, Fin.lastCases_last, h_loc_15903]
    tauto
  set z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F :=
    Function.extend (com_125.PrimeResidues_8.projective_residue_tuple P cN) (fun v => w.dist_le_of_rare_residue_error P (D.z v)) 0 with h_arg_1171
  have hz : ∀ v, z (com_125.PrimeResidues_8.projective_residue_tuple P cN v) = w.dist_le_of_rare_residue_error P (D.z v) := fun v => h_inj_161.extend_apply _ _ v
  set zero_mem_ideal := Function.update z OnePoint.infty (w.dist_le_of_rare_residue_error P (E₁.z (Fin.last k))) with h_arg_6296
  have h_ne_233 : ∀ v, com_125.PrimeResidues_8.projective_residue_tuple P cN v ≠ OnePoint.infty := fun v => OnePoint.coe_ne_infty _
  have hzI : ∀ v, zero_mem_ideal (com_125.PrimeResidues_8.projective_coefficient_points P cN v) = w.dist_le_of_rare_residue_error P (E₁.z v) := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [h_arg_6296, com_125.PrimeResidues_8.projective_coefficient_points]
    | cast u => simp [h_arg_6296, com_125.PrimeResidues_8.projective_coefficient_points, Function.update_of_ne (h_ne_233 u), hz, h_arg_14420]
  set F₁ := t.toNNReal • witt_lift_matrix_condition (w.core P).W' Z with h_arg_8554
  set witt_linear_map : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F := fun s =>
    (w.core P).exi_102 (projective_weighted_value x (Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)) s)) with hfw
  set h_loc_11111 : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F := fun s =>
    (w.core P).exi_102 (Function.update (projective_weighted_value x) OnePoint.infty F₁ (Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)) s))
    with h_arg_9582
  have h_loc_9800 : ∀ v, witt_linear_map (com_125.PrimeResidues_8.projective_residue_tuple P cN v) = w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b (row_transvection h_loc_18442
      ((none : Option (σ₀ ⊕ σ₁)), scaled_pair_sum) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_pair_sum) (cN v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    simp only [hfw, h_mem_1599]
    rw [← h_loc_1470, ← h_loc_19511]
    rfl
  have h_loc_23308 : ∀ v, h_loc_11111 (com_125.PrimeResidues_8.projective_coefficient_points P cN v.castSucc) = witt_linear_map (com_125.PrimeResidues_8.projective_residue_tuple P cN v) := by
    intro v
    simp only [h_arg_9582, hfw, com_125.PrimeResidues_8.projective_coefficient_points, Fin.lastCases_castSucc, h_mem_1599]
    rw [Function.update_of_ne (OnePoint.coe_ne_infty _)]
  have h_loc_8886 : Loc Z := int_109.1
  have h_inj_114 : Function.Injective (com_125.PrimeResidues_8.projective_coefficient_points P cN) := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' => simp [com_125.PrimeResidues_8.projective_coefficient_points] at h; exact absurd h.symm (h_ne_233 u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last => simp [com_125.PrimeResidues_8.projective_coefficient_points] at h; exact absurd h (h_ne_233 u)
      | cast u' => simp only [com_125.PrimeResidues_8.projective_coefficient_points, Fin.lastCases_castSucc] at h; rw [h_inj_161 h]
  have h_loc_15222 : dist (finite_point_modification (P : ℕ) (Finset.univ.image (com_125.PrimeResidues_8.projective_residue_tuple P cN)) z OnePoint.infty)
      (finite_point_modification (P : ℕ) (Finset.univ.image (com_125.PrimeResidues_8.projective_residue_tuple P cN)) witt_linear_map OnePoint.infty) ≤ k * e₁ := by
    refine (dist_finite_modification_le _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => h_inj_161 h]
    calc ∑ v, dist (z (com_125.PrimeResidues_8.projective_residue_tuple P cN v)) (witt_linear_map (com_125.PrimeResidues_8.projective_residue_tuple P cN v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [hz, h_loc_9800]; exact h_arg_8653 v
      _ = k * e₁ := by simp
  have hF₁ : (w.core P).exi_102 F₁ = t.toNNReal • witt_lift_matrix_condition (w.A.res P) Z := by
    rw [h_arg_8554, Core.map_nnreal_smul, Core.map_valuation_matrix_of_loc _ h_loc_8886]
  have h_le_1245 : dist (finite_point_modification (P : ℕ) (Finset.univ.image (com_125.PrimeResidues_8.projective_coefficient_points P cN)) zero_mem_ideal OnePoint.infty)
      (finite_point_modification (P : ℕ) (Finset.univ.image (com_125.PrimeResidues_8.projective_coefficient_points P cN)) h_loc_11111 OnePoint.infty) ≤ k * e₁ + 3 := by
    refine (dist_finite_modification_le _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => h_inj_114 h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (zero_mem_ideal (com_125.PrimeResidues_8.projective_coefficient_points P cN v.castSucc))
            (h_loc_11111 (com_125.PrimeResidues_8.projective_coefficient_points P cN v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [hzI, h_loc_23308, h_arg_14420, h_loc_9800]; exact h_arg_8653 v
        _ = k * e₁ := by simp
    · rw [hzI]
      simp only [h_arg_9582, com_125.PrimeResidues_8.projective_coefficient_points, Fin.lastCases_last, h_loc_6419, Function.update_self]
      rw [hF₁]; exact hy
  have h_le_4219 : ∀ u, isi_100 (projective_weighted_value x u) ≤ pair_indexed_matrix * T := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [projective_weighted_value, OnePoint.elim_infty]; rw [isi_100, dist_self]; positivity
    | coe a => exact hxs _
  have h_mem_1333 : Ari_102.PrimeLocalAnalysis.H Z ≤ 2 * T := by
    refine (entropy_le_log_card_of_loc h_loc_8886).trans ?_
    rcases eq_or_ne (Fintype.card Θ : ℝ) 0 with h0 | h0
    · rw [h0, Real.log_zero]; linarith only [hT]
    · exact (Real.log_le_log (lt_of_le_of_ne (Nat.cast_nonneg _) h0.symm) hΘ).trans (by rw [Real.log_exp])
  have h_le_7317 : isi_100 F₁ ≤ t * √(2 * T) := by
    rw [h_arg_8554, gauss_valuation_smul, Real.coe_toNNReal _ exc_101]
    refine mul_le_mul_of_nonneg_left ?_ exc_101
    calc isi_100 (witt_lift_matrix_condition (w.core P).W' Z) = √(isi_100 (witt_lift_matrix_condition (w.core P).W' Z) ^ 2) := (Real.sqrt_sq (matrix_norm_nonneg _)).symm
      _ = √(Ari_102.PrimeLocalAnalysis.H Z) := by rw [local_value_sq_eq h_loc_8886]
      _ ≤ √(2 * T) := Real.sqrt_le_sqrt h_mem_1333
  have h_le_5894 : isi_100 (real_place_factor (P : ℕ) N' (projective_weighted_value x) OnePoint.infty) ≤ k * (pair_indexed_matrix * T) := by
    refine (com_125.PrimeResidues_8.real_place_factor_le_sum _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => h_le_4219 u).trans ?_
    rw [h_loc_22079, nsmul_eq_mul]
  have h_le_5743 : isi_100 (real_place_factor (P : ℕ) (insert OnePoint.infty N') (Function.update (projective_weighted_value x) OnePoint.infty F₁)
      OnePoint.infty) ≤ k * (pair_indexed_matrix * T) + t * √(2 * T) := by
    refine (com_125.PrimeResidues_8.real_place_factor_le_sum _ _ _).trans ?_
    rw [Finset.sum_insert h_loc_20540, Function.update_self, add_comm]
    refine add_le_add ?_ h_le_7317
    refine (Finset.sum_le_card_nsmul N' _ (pair_indexed_matrix * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact h_loc_20540 hu)]; exact h_le_4219 u
    · rw [h_loc_22079, nsmul_eq_mul]
  have h_loc_24726 : isi_100 (real_place_factor (P : ℕ) N' (projective_weighted_value x) OnePoint.infty) =
      isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image (com_125.PrimeResidues_8.projective_residue_tuple P cN)) witt_linear_map OnePoint.infty) := by
    rw [GaloisOrbits_2.local_factor_norm_eq_modified_norm w P, h_loc_895, h_loc_15903]
  have h_loc_12833 : isi_100 (real_place_factor (P : ℕ) (insert OnePoint.infty N') (Function.update (projective_weighted_value x) OnePoint.infty F₁)
      OnePoint.infty) = isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image (com_125.PrimeResidues_8.projective_coefficient_points P cN)) h_loc_11111 OnePoint.infty) := by
    rw [GaloisOrbits_2.local_factor_norm_eq_modified_norm w P, h_loc_4056, h_loc_15903]
  rw [h_loc_24726, h_loc_12833] at wi'
  rw [h_loc_24726] at h_le_5894
  rw [h_loc_12833] at h_le_5743
  set E := GaloisOrbits_2.integral_unimodular_lifts_1 w cN D hI.hg hI.hfin (by omega) with h_loc_18443
  have height_bihomogeneous_le : ∀ v, matrix_pair_value (w.ι P h_mem_368) (E.exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (com_125.PrimeResidues_8.projective_residue_tuple P cN v)) = 0 := by
    intro v
    simp [h_loc_18443, GaloisOrbits_2.integral_unimodular_lifts_1, com_125.PrimeResidues_8.projective_residue_tuple, matrix_pair_value, weighted_atlas_transform.field_range_le_of_ratios_generate, weighted_incidence_operator]
  have h_loc_3612 : ∀ v, matrix_pair_value (w.ι P h_mem_368) (E₁.exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (com_125.PrimeResidues_8.projective_coefficient_points P cN v)) = 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => rw [h_arg_12466]; simp [com_125.PrimeResidues_8.projective_coefficient_points, matrix_pair_value, weighted_atlas_transform.field_range_le_of_ratios_generate, integral_galois_matrix]
    | cast u => rw [h_arg_12029]; simp [com_125.PrimeResidues_8.projective_coefficient_points, com_125.PrimeResidues_8.projective_residue_tuple, matrix_pair_value, weighted_atlas_transform.field_range_le_of_ratios_generate, weighted_incidence_operator]
  have h_le_5932 : isi_100 (D.exi_107.exi_113 (0, 1)) ^ 2 ≤
      isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image (com_125.PrimeResidues_8.projective_residue_tuple P cN)) z OnePoint.infty) ^ 2 :=
    (vanishing_of_ratio_condition w ω hI.hω E).1 P h_mem_368 (com_125.PrimeResidues_8.projective_residue_tuple P cN) h_inj_161 height_bihomogeneous_le z hz OnePoint.infty (0, 1)
      (by simp)
  have h_loc_4908 := hei_109 h_mem_368 (com_125.PrimeResidues_8.projective_coefficient_points P cN) h_inj_114 h_loc_3612 zero_mem_ideal hzI OnePoint.infty (0, 1) (by simp)
  set n746359 := isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image (com_125.PrimeResidues_8.projective_coefficient_points P cN)) zero_mem_ideal OnePoint.infty)
  set h_loc_550 := isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image (com_125.PrimeResidues_8.projective_coefficient_points P cN)) h_loc_11111 OnePoint.infty)
  set power_bounds_of_rank_le := isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image (com_125.PrimeResidues_8.projective_residue_tuple P cN)) z OnePoint.infty)
  set h_loc_9824 := isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image (com_125.PrimeResidues_8.projective_residue_tuple P cN)) witt_linear_map OnePoint.infty)
  have h_loc_18478 : h_loc_550 - (k * e₁ + 3) ≤ n746359 := by
    have := dist_triangle (finite_point_modification (P : ℕ) (Finset.univ.image (com_125.PrimeResidues_8.projective_coefficient_points P cN)) h_loc_11111 OnePoint.infty)
      (finite_point_modification (P : ℕ) (Finset.univ.image (com_125.PrimeResidues_8.projective_coefficient_points P cN)) zero_mem_ideal OnePoint.infty) 0
    rw [dist_comm] at h_le_1245
    simp only [n746359, h_loc_550, isi_100] at this ⊢
    linarith
  have h_loc_20404 : power_bounds_of_rank_le ≤ h_loc_9824 + k * e₁ := by
    have := dist_triangle (finite_point_modification (P : ℕ) (Finset.univ.image (com_125.PrimeResidues_8.projective_residue_tuple P cN)) z OnePoint.infty)
      (finite_point_modification (P : ℕ) (Finset.univ.image (com_125.PrimeResidues_8.projective_residue_tuple P cN)) witt_linear_map OnePoint.infty) 0
    simp only [power_bounds_of_rank_le, h_loc_9824, isi_100] at this ⊢
    linarith
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hQ : 0 ≤ pair_indexed_matrix * T := by positivity
  have h_loc_23778 : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left adj_101]; nlinarith only [hT]
  have h_mem_252 : (k : ℝ) * (pair_indexed_matrix * T) + t * √(2 * T) ≤ 2 * k * (pair_indexed_matrix * T) := by
    have : t * √(2 * T) ≤ pair_indexed_matrix * T := mul_le_mul ht h_loc_23778 (Real.sqrt_nonneg _) h_le_3142
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have h_loc_10437 := com_125.PrimeResidues_8.sq_sub_twice_error_le_sq_1 (matrix_norm_nonneg _) (matrix_norm_nonneg _) (by positivity) h_loc_18478 h_le_5743
  have h_loc_10221 := com_125.PrimeResidues_8.sq_le_sq_add_error (matrix_norm_nonneg _) h_loc_20404 h_le_5894 (by positivity)
  have h1 : 2 * ((k : ℝ) * (pair_indexed_matrix * T) + t * √(2 * T)) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (pair_indexed_matrix * T) := by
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
  linarith only [h_loc_4908, h_le_5932, h_loc_10437, h_loc_10221, wi', h1, h2', h_loc_24669, h_le_6426, h_loc_9734]

end com_125.Field.Quantitative_1.GaloisInvariance
