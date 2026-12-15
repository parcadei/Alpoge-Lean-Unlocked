module

public import P.ExistsResidueSpecialization_M80458
public import P.PowerBasisBoundedProduct_M31659
public import P.ConeNormLeAddDist_M03134
public import P.CardResidueFamilyBound_M41504
public import P.ExistsAnnihilatorModPrincipal_M80649
public import P.ExistsUniformAffineRelationBounds_M99667

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem power_basis_bounded_product : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m q : ℕ) [NeZero q] (a : galois_weight_type L) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q), E.EncodingSizeBounds m a q → siegel_uniformization_1 X →
      BoundedProductRing E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (E.ℛ.pow_100 a q X) :=
  ExtendedRiemannHypothesis_1.AdelicMeasure.power_basis_bounded_product

theorem joint_coordinate_measure : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ν μ : Type} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] (m : ℕ) (a : ν → galois_weight_type L)
      (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (Γ : μ → Type) [∀ j, Fintype (Γ j)]
      (Y : ∀ j, characteristic_locus → Γ j) (s : ν → ℝ≥0) (t : μ → ℝ≥0), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (Fintype.card μ : ℝ) ≤ E.Z ^ κ → (∀ i, E.EncodingSizeBounds m (a i) (q i)) → (∀ i, siegel_uniformization_1 (X i)) → (∀ j, siegel_uniformization_1 (Y j)) →
      (∀ j, Real.log (Fintype.card (Γ j)) ≤ E.Z ^ κ) → (∀ i, s i ≤ 1) → (∀ j, t j ≤ 1) →
      E.ultrafilter_bounded ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => s i • E.ℛ.pow_100 (a i) (q i) (X i)) ⊞₂
        prime_power_fiber_scaling_finset_sum Finset.univ fun j => t j • witt_lift_matrix_condition E.w.W (Y j)) :=
  ExtendedRiemannHypothesis_1.AdelicMeasure.joint_coordinate_measure

theorem card_residue_family_bound : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → galois_weight_type L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.EncodingSizeBounds m (a i) (q i)) →
      E.coordinate_extension_condition X →
      dist (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q X)) (prime_power_fiber_scaling_finset_sum Finset.univ fun i => E.commute_or_bounded_common_multiple (a i) (q i) (X i)) ≤ (E.Z ^ k)⁻¹ :=
  ExtendedRiemannHypothesis_1.AdelicMeasure.card_residue_family_bound

theorem coordinate_family_card_le : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → galois_weight_type L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.EncodingSizeBounds m (a i) (q i)) →
      E.coordinate_extension_condition X → ∀ n : E.S.X, E.S.compact_chart_density_gluing n = 0 → dist n ProjectiveKobayashiChain.o ≤ E.A * E.sc.T →
        ∑ i, E.S.b (E.ℛ.pow_100 (a i) (q i) (X i)) n - E.A * (E.Z ^ k)⁻¹ ≤ E.S.b (E.residue_family_element a q X) n :=
  ExtendedRiemannHypothesis_1.AdelicMeasure.coordinate_family_card_le

theorem exists_annihilator_mod_principal : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m q : ℕ) [NeZero q] (a : galois_weight_type L) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) {Γ : Type} [Fintype Γ] (T' : characteristic_locus → Γ)
      (z v : E.w.W.M.F), E.EncodingSizeBounds m a q → siegel_uniformization_1 (fun ω => (X ω, T' ω)) → bou_100 T' z → bou_100 T' v → E.ultrafilter_bounded z →
      E.ultrafilter_bounded v → matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 a q X ⊞₂ z)) (E.S.dist_le_of_rare_residue_error v) ≤ matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error z) (E.S.dist_le_of_rare_residue_error v) + (E.Z ^ k)⁻¹ :=
  ExtendedRiemannHypothesis_1.AdelicMeasure.exists_annihilator_mod_principal

theorem encoding_size_estimate : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m q : ℕ) [NeZero q] (a : galois_weight_type L) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) {Γ : Type} [Fintype Γ] (T' : characteristic_locus → Γ)
      (z : E.w.W.M.F) (v : E.S.R.F), E.EncodingSizeBounds m a q → siegel_uniformization_1 (fun ω => (X ω, T' ω)) → bou_100 T' z → bou_100 T' v →
      z.mul_volume_ball_le_lintegral_of_circle_average = 0 → isi_100 z ≤ E.Z ^ κ → BoundedProductRing E.w.toExt (E.Z ^ κ * Real.sqrt E.sc.T) (E.sc.T ^ 2)⁻¹ z →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 a q X ⊞₂ z)) v ≤ matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error z) v + isi_100 v * (E.Z ^ k)⁻¹ :=
  ExtendedRiemannHypothesis_1.AdelicMeasure.encoding_size_estimate

theorem exists_uniform_affine_relation_bounds : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r : ℕ) (a : ν → galois_weight_type L) (q q' : ν → ℕ)
      [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i))
      (X' : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q' i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (∀ i, E.EncodingSizeBounds m (a i) (q i)) → (∀ i, E.EncodingSizeBounds m (a i) (q' i)) → (∀ i, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (a i)) →
      (∀ i, E.RelativeDifferentialPointData m r (q i)) → (∀ i, E.RelativeDifferentialPointData m r (q' i)) → E.coordinate_extension_condition X → E.coordinate_extension_condition X' →
      (∀ i, thi_100 (fun o => E.exists_residue_specialization r (X i) o ≠ E.exists_residue_specialization r (X' i) o) ≤ E.sc.τ / 8) →
      dist (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q' X')) ≤ (E.Z ^ k)⁻¹ :=
  ExtendedRiemannHypothesis_1.AdelicMeasure.exists_uniform_affine_relation_bounds

theorem galois_weight_bound_1.mono {E : BlowupSequenceOpenCover L} {m m' r r' : ℕ} {δ δ' : ℝ} {a : galois_weight_type L} (hm : m ≤ m') (hr : r ≤ r')
    (hδ : δ ≤ δ') (h : E.galois_weight_bound_1 m r δ a) : E.galois_weight_bound_1 m' r' δ' a := by
  have hY : (1 : ℝ) ≤ E.sc.Y := by
    have eva_108 : E.sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have h1 := E.sc.ω.sum_fiber_eq_sum_sigma
      rw [hS, Finset.sum_empty] at h1
      exact zero_ne_one h1
    obtain ⟨P, hP⟩ := eva_108
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast E.sc.ω.seven_le_mem P hP
    linarith [(E.sc.exists_computable_growth_exponent P hP).2]
  have hP1 : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have h_le_8100 : ∀ q, E.RelativeDifferentialPointData m' r' q → E.RelativeDifferentialPointData m r q := by
    rintro q ⟨h1, h2, h3⟩
    refine ⟨le_trans ?_ h1, le_trans ?_ h2, h3⟩
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hY hm) (by positivity)
    · exact Nat.mul_le_mul (Nat.pow_le_pow_right hP1 hr) le_rfl
  have hres : ∀ {q : ℕ} (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (o : characteristic_locus),
      E.exists_residue_specialization r X o = fun j => ZMod.castHom (pow_dvd_pow E.P hr) (ZMod (E.P ^ r)) (E.exists_residue_specialization r' X o j) := by
    intro q X o
    funext j
    simp [BlowupSequenceOpenCover.exists_residue_specialization, basis_coordinates_mod]
  intro q q' _ _ X X' hq hq' hX hX' hpr
  refine le_trans ?_ hδ
  refine h q q' X X' (h_le_8100 q hq) (h_le_8100 q' hq') hX hX' (le_trans ?_ hpr)
  unfold thi_100
  refine measureReal_mono (fun o ho => ?_) (measure_ne_top _ _)
  simp only [Set.mem_setOf_eq] at ho ⊢
  intro heq
  apply ho
  rw [hres X o, hres X' o, heq]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
