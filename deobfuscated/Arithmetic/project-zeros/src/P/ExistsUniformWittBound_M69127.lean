module

public import P.ExistsResidueSpecialization_M80458
public import P.PadicCoefficientPi_M32236
public import P.ValCombineSlice_M77476
public import P.PrimePowerLiftConditionReindex_M74183
public import P.DifferentialCoverTransform_M59972
public import P.UniformSingleCoordinate_M44247

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_10
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem residue_specialization_eq_val_cast (E : BlowupSequenceOpenCover L) (r : ℕ) {q : ℕ} (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (o : characteristic_locus) (j : E.w.D) :
    E.exists_residue_specialization r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [BlowupSequenceOpenCover.exists_residue_specialization, basis_coordinates_mod, Quantitative_1.FlatUltrafilterModel.conjugate_integer_family, repr_lift_apply]

theorem le_ceil_fifth_power_1 (E : BlowupSequenceOpenCover L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h : (r : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := hr.trans ((pow_le_pow_right₀ map_zeta_ratio (by norm_num)).trans (Nat.le_ceil _))
  exact_mod_cast h

theorem witt_prime_power_ratio_le (E : BlowupSequenceOpenCover L) (hE : E.AffineRelationSystem 1) {m r q : ℕ} (hs : E.RelativeDifferentialPointData m r q) :
    Fintype.card E.w.D * ((E.P ^ r : ℕ) : ℝ) / q ≤ E.sc.τ / 32 := by
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) ≤ E.sc.T := by linarith
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have hW := E.log_terms_le_fractional_powers.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ pol_110) hW.2.2.1
  have h_mem_1684 : E.g.β⁻¹ ≤ E.sc.τ := E.log_terms_le_fractional_powers.1.1.2
  have h_mem_2083 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ pol_110
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    (le_self_pow₀ h_mem_2083 (by have := hE.1; omega)).trans hW.2.2.2.1
  have h_le_468 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [BlowupSequenceOpenCover.Υ, Nat.cast_pow]; exact E.lower_scale_sq_le_prime_pow
  have h_loc_11658 : 5 ≤ E.P := E.five_le_of_matrix_bound
  have hP : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast h_loc_11658
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ (E.P : ℝ) - 1 by linarith) (Fintype.card E.w.D)
    have h1 : (1 : ℝ) + ((E.P : ℝ) - 1) = E.P := by ring
    rw [h1] at hb
    have h2 : (Fintype.card E.w.D : ℝ) ≤ 1 + (Fintype.card E.w.D : ℝ) * ((E.P : ℝ) - 1) := by
      nlinarith [(Nat.cast_nonneg (Fintype.card E.w.D) : (0 : ℝ) ≤ _)]
    have hZT : E.Z ≤ E.sc.T := by simpa using hE.2.1
    exact h2.trans (hb.trans (E.pow_le.trans hZT))
  have hle_130 : 0 ≤ E.sc.lo := le_trans (by linarith) hlo
  have h_le_8080 : E.g.β * E.sc.T ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have a1 : E.g.β * E.sc.T ^ 4 ≤ (E.g.β * E.sc.T) ^ 4 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ (by norm_num)) (by positivity)
    have a2 : (E.g.β * E.sc.T) ^ 4 ≤ E.sc.lo ^ 4 := pow_le_pow_left₀ (by linarith) hlo 4
    have a3 : E.sc.lo ^ 4 = (E.sc.lo ^ 2) ^ 2 := by ring
    have le_one_sub_inv_mul : (E.sc.lo ^ 2) ^ 2 ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h_le_468 2
    linarith
  have h_ne_zero_1056 : 0 < E.g.β := by linarith
  have hlo_102 : 32 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 := by
    have evr_100 : E.g.β⁻¹ * (E.g.β * E.sc.T ^ 4) = E.sc.T ^ 4 := by field_simp
    have blm_100 : E.g.β⁻¹ * (E.g.β * E.sc.T ^ 4) ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 :=
      mul_le_mul h_mem_1684 h_le_8080 (by positivity) (le_trans (by positivity) h_mem_1684)
    have def_100 : 32 * E.sc.T ≤ E.sc.T ^ 4 := by
      have t2 : 32 * E.sc.T ≤ E.sc.T ^ 2 := by
        nlinarith [mul_nonneg adj_101 (by linarith [E.sc.hundred_le_thirtieth_power] : (0 : ℝ) ≤ E.sc.T - 32)]
      exact t2.trans (pow_le_pow_right₀ pol_110 (by norm_num))
    linarith
  have hq : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hs.2.1
  have h_le_7967 : (0 : ℝ) < ((E.P ^ r : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (by omega : 0 < E.P) r
  have tan_101 : (0 : ℝ) < q := lt_of_lt_of_le (mul_pos h_le_7967 (pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) hq
  rw [div_le_iff₀ tan_101]
  have h_le_4907 : 0 ≤ E.sc.τ := le_trans (by positivity) h_mem_1684
  calc (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) = ((E.P ^ r : ℕ) : ℝ) * (32 * Fintype.card E.w.D) / 32 := by ring
    _ ≤ ((E.P ^ r : ℕ) : ℝ) * (E.sc.τ * (E.Υ : ℝ) ^ 2) / 32 := by gcongr
    _ = E.sc.τ / 32 * (((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2) := by ring
    _ ≤ E.sc.τ / 32 * q := mul_le_mul_of_nonneg_left hq (by positivity)

theorem exists_uniform_witt_bound : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)), (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.RelativeDifferentialPointData m r (q i)) → E.coordinate_extension_condition X →
      ∃ sequence_index_bound : ι → characteristic_locus → mem_of_coordinate_extension E.w.D E.top, E.coordinate_extension_condition sequence_index_bound ∧
        ∀ i, thi_100 (fun o => E.exists_residue_specialization r (sequence_index_bound i) o ≠ E.exists_residue_specialization r (X i) o) ≤ E.sc.τ / 32 := by
  refine ⟨1, fun E hE ι _ _ m r q _ X hr hs hX => ?_⟩
  have h_loc_14692 := le_ceil_fifth_power_1 E hr
  have hk : ∀ i, E.P ^ r ≤ q i := fun i =>
    le_trans (le_mul_of_one_le_right (Nat.zero_le _)
      (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne E.Υ)))) (hs i).2.1
  have hX' : siegel_uniformization_1 (fun o i => X i o) := hX
  obtain ⟨Ê, h_loc_23810, h_loc_8553⟩ := FiberUnionBounds.uniform_reduced_coordinates (E.P ^ r) q X hk hX'
  have h_loc_13789 : siegel_uniformization_1 (fun ω => ((fun i => Ê i ω), ())) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_23810 (Equiv.prodPUnit (ι → mem_of_coordinate_extension E.w.D (E.P ^ r))).symm
  obtain ⟨sequence_index_bound, hXs, hres⟩ := WittFiberMeasure.binary_integral_basis_decomposition E r h_loc_14692 Ê (fun _ => ()) h_loc_13789
  refine ⟨sequence_index_bound, FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hXs, fun i => ?_⟩
  rw [hres i]
  have h1 : ∀ o, E.exists_residue_specialization r (X i) o = fun j => (((X i o j).val : ℤ) : ZMod (E.P ^ r)) :=
    fun o => funext (residue_specialization_eq_val_cast E r (X i) o)
  simp only [h1]
  exact (h_loc_8553 i).trans (witt_prime_power_ratio_le E hE (hs i))

theorem coordinate_extension_condition_map (E : BlowupSequenceOpenCover L) {μ : Type} [Fintype μ] [DecidableEq μ] (G : Matrix (Option μ) (Option μ) ℤ)
    (sequence_index_bound : Option μ → characteristic_locus → mem_of_coordinate_extension E.w.D E.top) (hG : G = 1 ∨ G = augmented_integer_matrix_1 μ) (hX : E.coordinate_extension_condition sequence_index_bound) :
    E.coordinate_extension_condition (fun i ω => ∑ j, G i j • sequence_index_bound j ω) ∧
      ∀ r : ℕ, (r : ℝ) ≤ E.Z ^ 3 → ∀ i, E.exists_residue_specialization r (fun ω => ∑ j, G i j • sequence_index_bound j ω) = E.matrix_prime_power_coordinates G r sequence_index_bound i := by
  classical
  let F : (Option μ → mem_of_coordinate_extension E.w.D E.top) →+ (Option μ → mem_of_coordinate_extension E.w.D E.top) :=
    { toFun := fun x i => ∑ j, G i j • x j
      map_zero' := by funext i; simp
      map_add' := fun x y => by funext i; simp [smul_add, Finset.sum_add_distrib] }
  have hF : Function.Surjective F := by
    rcases hG with rfl | rfl
    · intro y
      refine ⟨y, ?_⟩
      funext i
      simp [F, Matrix.one_apply]
    · intro y
      refine ⟨fun j => match j with
        | none => y none
        | some k => y (some k) - y none, ?_⟩
      funext i
      cases i with
      | none => simp [F, BlowupSequenceOpenCover.augmented_integer_matrix_1, Fintype.sum_option]
      | some k => simp [F, BlowupSequenceOpenCover.augmented_integer_matrix_1, Fintype.sum_option, ite_smul]
  have hX' : siegel_uniformization_1 (fun o i => sequence_index_bound i o) := hX
  refine ⟨siegel_uniformization_1.comp hX' (prime_condition_of_surjective F hF), fun r hr i => ?_⟩
  have h_loc_14692 := le_ceil_fifth_power_1 E hr
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ h_loc_14692
  let g : ZMod E.top →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hres : ∀ (Y : characteristic_locus → mem_of_coordinate_extension E.w.D E.top) (o : characteristic_locus) (j : E.w.D), E.exists_residue_specialization r Y o j = g (Y o j) := by
    intro Y o j
    show E.exists_residue_specialization r Y o j = ZMod.cast (Y o j)
    rw [residue_specialization_eq_val_cast, ZMod.cast_eq_val, Int.cast_natCast]
  funext o j
  simp only [hres, BlowupSequenceOpenCover.matrix_prime_power_coordinates, Finset.sum_apply, Pi.smul_apply, map_sum, map_zsmul]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_10

end
