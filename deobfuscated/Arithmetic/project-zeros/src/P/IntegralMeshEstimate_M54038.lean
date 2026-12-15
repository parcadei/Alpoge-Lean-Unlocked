module
public import P.IntegrableOnPosOfIntervalSupport_M94808
public import P.RealPlacePairingLowerBound_M08898
public import P.NonnegativeFamilyBoundAdd_M59085
public import P.ConeOfNonnegativeFamily_M90789
public import P.FinitePointModificationZero_M91008
public import P.MatrixBoundsOfEntrywiseApprox_M14974
public import P.LieRepresentationOfAdjointGeneration_M73837

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeResidues_5

open com_125 com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform ExtendedRiemannHypothesis_1.BlockNormalForm ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility com_125.PrimeResidues_8

variable {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ]

open Classical in
theorem integral_mesh_estimate (w : com_125.FlatUltrafilterModel) (e : endpoint_order_condition Pl h_arg_11590 σ) (st : σ → ℕ → ℝ → ℝ≥0) (n : ℕ)
    (hst : ∀ α, nonnegative_function_family_bound n (st α)) (h_loc_20923 : scale_family_condition e st) (hle : ∀ α j μ, st α j μ ≤ 1)
    {lo hi Lp : ℝ} (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
    (hhi : hi ≤ 19 / 10 * lo) (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < Lp)
    (P : Nat.Primes) [Fact (P : ℕ).Prime] (h_le_1176 : 7 ≤ (P : ℕ)) (hLp : Lp ≤ P)
    (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) (hE : siegel_uniformization_1 fun o α => E α o)
    {k : ℕ} (ν : Fin k → ℤ) (hinj : Function.Injective fun v => ((ν v : ℤ) : ZMod (P : ℕ)))
    (σ' : ℝ≥0) (h_loc_18522 : (σ' : ℝ) ≤ lo)
    (real_coordinates : Fin k → (w.A.res P).M.F) {t δ₁ IsBoundedIndependentPresentation : ℝ} (ht : 0 ≤ t)
    (hxr : ∀ v, ∃ map_partial_sum : (w.core P).W'.M.F, admissible_parameter map_partial_sum ∧
      dist (real_coordinates v) ((w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
        (fun π => projective_residue_weight (w.sys P h_le_1176) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => sum_filtration_increments (w.sys P h_le_1176) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ map_partial_sum)) ≤ t)
    (hnx : ∀ v, isi_100 (real_coordinates v) ≤ IsBoundedIndependentPresentation) (s : ℤ) (yr : (w.A.res P).M.F)
    (hyr : dist yr ((w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
        (fun π => projective_residue_weight (w.sys P h_le_1176) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          (((s : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => sum_filtration_increments (w.sys P h_le_1176) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ t)
    (projective_line_zero_count : Fin k → (w.A.res P).M.F) (hzr : ∀ v, dist (projective_line_zero_count v) (σ' • real_coordinates v) ≤ δ₁)
    (hp : 16 * (n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ))
    (hsize : 8 * √(n : ℝ) * (k * (σ' * (IsBoundedIndependentPresentation + t))) ≤ (P : ℕ)) :
    ∀ z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F, (∀ v, z (projective_residue_tuple P ν v) = projective_line_zero_count v) →
      k * σ' * stage_measure_bound n st - aggregate_weight e n st - 2 * Fintype.card Pl -
          (k * (δ₁ + σ' * t) * isi_100 yr + t * (k * (σ' * (IsBoundedIndependentPresentation + t)))) ≤
        matrix_family_bilinear_form (finite_point_modification (P : ℕ) (Finset.univ.image (projective_residue_tuple P ν)) z ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) yr := by
  intro z hz
  choose map_partial_sum h_mem_399 hd using hxr
  set differential_growth_estimate : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F := fun x => prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
    (fun π => projective_residue_weight (w.sys P h_le_1176) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) x)
    (fun i => sum_filtration_increments (w.sys P h_le_1176) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) with hBt
  set C : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hC
  let zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F := fun x =>
    if h : ∃ v, (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = x then σ' • (differential_growth_estimate x ⊞₂ map_partial_sum h.choose) else 0
  have bounded_integral_weighted_coeff : ∀ v, zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) =
      σ' • (differential_growth_estimate (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ map_partial_sum v) := by
    intro v
    have h : ∃ v', (((ν v' : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) =
        (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := ⟨v, rfl⟩
    have wed_100 : h.choose = v := hinj (OnePoint.coe_injective h.choose_spec)
    simp only [zc, dif_pos h, wed_100]
  have h_loc_1831 : ∀ α, siegel_uniformization_1 (E α) := fun α =>
    hE.comp (prime_condition_of_surjective (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) α) fun x => ⟨fun _ => x, rfl⟩)
  have eva_108 : ∀ π, e.up π ≠ e.lo π := by
    intro π h
    have := e.injective h
    simp at this
  have h_loc_8693 : ∀ π, siegel_uniformization_1 (exi_114 (E (e.up π)) (E (e.lo π))) := by
    intro π
    refine hE.comp (prime_condition_of_surjective ((Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) (e.up π)).prod
      (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) (e.lo π))) fun x => ?_)
    refine ⟨fun α => if α = e.up π then x.1 else x.2, ?_⟩
    simp [(eva_108 π).symm]
  have h_ne_zero_473 : ∀ v, zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
        (fun π => projective_residue_weight (w.sys P h_le_1176) n (σ' • st (e.up π)) (σ' • st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => sum_filtration_increments (w.sys P h_le_1176) n (σ' • st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ σ' • map_partial_sum v := by
    intro v
    rw [bounded_integral_weighted_coeff v, MetricCone.smul_metric_cone_box, hBt, Ari_102.PrimeLocalAnalysis.smul_finset_sum_character]
    congr 2
    funext j
    rcases j with π | i
    · exact (com_125.Cone.FixedPairDecomposition.projective_residue_weight_smul_1 (w.sys P h_le_1176) (hst _) (hst _) σ' (h_loc_8693 π) _).symm
    · exact (sum_filtration_increments_smul (w.sys P h_le_1176) (hst _) σ' (h_loc_1831 _)).symm
  have hIP : ∀ v, admissible_parameter (σ' • map_partial_sum v) := by
    intro v
    obtain ⟨I, hI⟩ := h_mem_399 v
    exact ⟨I, ModularMeasures.bounded_and_zero_smul hI σ'⟩
  have ind_103 : ∀ v, isi_100 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ≤ σ' * (IsBoundedIndependentPresentation + t) := by
    intro v
    rw [bounded_integral_weighted_coeff v, MetricCone.gauss_valuation_smul]
    have h1 := ProjectiveKobayashiChain.cone_norm_le_add_dist ((w.core P).exi_102
      (differential_growth_estimate (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ map_partial_sum v)) (real_coordinates v)
    rw [((w.core P).preserves_pairing_and_invariant (differential_growth_estimate (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ map_partial_sum v)
      (differential_growth_estimate (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ map_partial_sum v)).2, dist_comm] at h1
    have h2 : isi_100 (differential_growth_estimate (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ map_partial_sum v) ≤ IsBoundedIndependentPresentation + t := by
      have := hd v
      linarith [hnx v]
    exact mul_le_mul_of_nonneg_left h2 σ'.2
  have hsum : ∑ x ∈ C, isi_100 (zc x) ≤ k * (σ' * (IsBoundedIndependentPresentation + t)) := by
    rw [hC, Finset.sum_image (fun a _ b _ h => hinj (OnePoint.coe_injective h))]
    calc ∑ v, isi_100 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        ≤ ∑ _v : Fin k, (σ' : ℝ) * (IsBoundedIndependentPresentation + t) := Finset.sum_le_sum fun v _ => ind_103 v
      _ = k * (σ' * (IsBoundedIndependentPresentation + t)) := by simp
  have h_loc_3445 : 8 * √(n : ℝ) * isi_100 (real_place_factor (P : ℕ) C zc (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ≤ (P : ℕ) := by
    refine le_trans ?_ hsize
    exact mul_le_mul_of_nonneg_left ((real_place_factor_le_sum C zc _).trans hsum) (by positivity)
  have key := bounded_support_estimate w e st n hst h_loc_20923 hle hsupp hlo hlh hhi hs1 P h_le_1176 hLp E hE ν hinj σ' h_loc_18522 zc
    (fun v => ⟨σ' • map_partial_sum v, hIP v, h_ne_zero_473 v⟩) s hp h_loc_3445
  set δ : ℝ := max (δ₁ + σ' * t) 0 with h_arg_13908
  have prime_bound_le : 0 ≤ δ := le_max_right _ _
  have h_diff_64 : ∀ v, dist (z (projective_residue_tuple P ν v)) ((w.core P).exi_102 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ≤ δ := by
    intro v
    rw [hz v, bounded_integral_weighted_coeff v, Core.map_nnreal_smul]
    refine le_trans ?_ (le_max_left _ _)
    calc dist (projective_line_zero_count v) (σ' • (w.core P).exi_102 (differential_growth_estimate (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ map_partial_sum v))
        ≤ dist (projective_line_zero_count v) (σ' • real_coordinates v) + dist (σ' • real_coordinates v)
            (σ' • (w.core P).exi_102 (differential_growth_estimate (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ map_partial_sum v)) :=
          dist_triangle _ _ _
      _ ≤ δ₁ + σ' * t := by
          rw [MetricCone.dist_smul_smul]
          exact add_le_add (hzr v) (mul_le_mul_of_nonneg_left (hd v) σ'.2)
  have h_loc_3471 := real_place_pairing_lower_bound_1 w P ν s zc _ key z prime_bound_le h_diff_64 yr hyr
  have h_le_3415 : (k : ℝ) * δ * isi_100 yr ≤ k * (δ₁ + σ' * t) * isi_100 yr := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · have h0 : 0 ≤ δ₁ := dist_nonneg.trans (hzr ⟨0, hk⟩)
      rw [h_arg_13908, max_eq_left (by positivity)]
  have ht' : t * ∑ x ∈ C, isi_100 (zc x) ≤ t * (k * (σ' * (IsBoundedIndependentPresentation + t))) := mul_le_mul_of_nonneg_left hsum ht
  linarith

end ExtendedRiemannHypothesis_1.PrimeResidues_5
