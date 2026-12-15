module

public import P.CombineCoordinateFamilies_M58192
public import P.CoordinateMembershipBound_M17638
public import P.MixedRadixLt_M24918
public import P.UniformizationRowSum_M75763

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace FiniteArithmeticMatrices

namespace WittScaleBounds

theorem card_mul_scale_ratio_le (E : BlowupSequenceOpenCover L) {κ : ℕ} (h_loc_852 : E.AffineRelationSystem (κ + 2)) :
    (Fintype.card E.w.D : ℝ) * (E.Z ^ κ / E.Υ) ≤ E.sc.τ / 8 := by
  have hcR : κ + 2 ≤ E.nat_matrix_to_real := h_loc_852.1
  have hZT : E.Z ^ (κ + 2) ≤ E.sc.T := h_loc_852.2.1
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have hW := E.log_terms_le_fractional_powers.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ pol_110) hW.2.2.1
  have h_mem_2083 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ pol_110
  have h_le_3419 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo :=
    (pow_le_pow_right₀ h_mem_2083 (by omega : 2 ≤ E.nat_matrix_to_real)).trans hW.2.2.2.1
  have h_loc_19922 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [BlowupSequenceOpenCover.Υ, Nat.cast_pow]; exact E.lower_scale_sq_le_prime_pow
  have h_le_2528 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) := by
    have h1 : ((E.g.β * E.sc.T) ^ 2) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) h_le_3419 2
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ _ := h1.trans h_loc_19922
  have h_loc_15369 : E.g.β⁻¹ ≤ E.sc.τ := E.log_terms_le_fractional_powers.1.1.2
  have h_ne_zero_1056 : 0 < E.g.β := by linarith
  have h_loc_7122 : (0 : ℝ) < E.Υ := lt_of_lt_of_le (by positivity) h_le_2528
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    have h1 := Nat.lt_two_pow_self (n := Fintype.card E.w.D)
    have h2 : 2 ^ Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      Nat.pow_le_pow_left (le_trans (by norm_num) E.five_le_of_matrix_bound) _
    exact_mod_cast (h1.le.trans h2)
  have h_le_8627 : E.Z ≤ E.sc.T :=
    (le_self_pow₀ map_zeta_ratio (by omega : κ + 2 ≠ 0)).trans hZT
  have h_loc_24193 : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (hdP.trans E.pow_le).trans h_le_8627
  have h_le_1571 : E.Z ^ κ ≤ E.sc.T := (pow_le_pow_right₀ map_zeta_ratio (by omega : κ ≤ κ + 2)).trans hZT
  have h_loc_20097 : (8 : ℝ) ≤ E.sc.T := by linarith [E.sc.hundred_le_thirtieth_power]
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have h_loc_5231 : (0 : ℝ) ≤ E.Z ^ κ := by positivity
  have key : 8 * ((Fintype.card E.w.D : ℝ) * E.Z ^ κ) ≤ E.sc.τ * E.Υ := by
    have a1 : (Fintype.card E.w.D : ℝ) * E.Z ^ κ ≤ E.sc.T * E.sc.T := mul_le_mul h_loc_24193 h_le_1571 h_loc_5231 (by linarith)
    have a2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 ≤ E.sc.τ * E.Υ :=
      mul_le_mul h_loc_15369 h_le_2528 (by positivity) (le_trans (by positivity) h_loc_15369)
    have a3 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 = E.g.β ^ 3 * E.sc.T ^ 4 := by field_simp
    have le_one_sub_inv_mul : (1 : ℝ) ≤ E.g.β ^ 3 := one_le_pow₀ hβ
    have iterate_two_pow_le_ack : E.sc.T ^ 4 ≤ E.g.β ^ 3 * E.sc.T ^ 4 := le_mul_of_one_le_left (by positivity) le_one_sub_inv_mul
    have iterate_ack_le_higher_ack : 8 * (E.sc.T * E.sc.T) ≤ E.sc.T ^ 4 := by
      have t2 : (64 : ℝ) ≤ E.sc.T ^ 2 := by nlinarith
      have matrix_submodule_bound_combined := mul_le_mul_of_nonneg_right t2 (by positivity : (0 : ℝ) ≤ E.sc.T ^ 2)
      have integral_base_of_positive_level : E.sc.T ^ 4 = E.sc.T ^ 2 * E.sc.T ^ 2 := by ring
      have valuation_of_lie_reduction_1 : E.sc.T * E.sc.T = E.sc.T ^ 2 := by ring
      rw [integral_base_of_positive_level, valuation_of_lie_reduction_1]
      nlinarith
    nlinarith
  rw [mul_div_assoc', div_le_div_iff₀ h_loc_7122 (by norm_num)]
  nlinarith

theorem witt_coordinate_extension_estimate (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ)
    (h_arg_5322 : ∀ i j, G i j = 0 ∨ G i j = 1) {coordinate_field_condition_var : ι → ℕ} [∀ i, NeZero (coordinate_field_condition_var i)]
    (Y : ι → characteristic_locus → mem_of_coordinate_extension E.w.D E.top) (X' : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (coordinate_field_condition_var i)) (i : ι) (ω : characteristic_locus)
    (h : ∀ c, (Y i ω c).val + ∑ l, coordinate_field_condition_var l < E.top) :
    E.w.conjugate_integer_family 1 (NumberFieldMeasure_15.lift_coordinate_family E G Y X' i) ω =
      1 * E.w.conjugate_integer_family 1 (Y i) ω + ∑ l, (G i l : 𝓞 L) * exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (X' l ω) := by
  have com_102 : ∀ c, ((NumberFieldMeasure_15.lift_coordinate_family E G Y X' i ω c).val : ℤ) =
      ((Y i ω c).val : ℤ) + ∑ l, G i l * ((X' l ω c).val : ℤ) := by
    intro c
    have hle : ∑ l, (G i l).toNat * (X' l ω c).val ≤ ∑ l, coordinate_field_condition_var l := by
      refine Finset.sum_le_sum fun l _ => ?_
      rcases h_arg_5322 i l with hg | hg
      · simp [hg]
      · simp only [hg, Int.toNat_one, one_mul]
        exact (ZMod.val_lt _).le
    have hn : (Y i ω c).val + ∑ l, (G i l).toNat * (X' l ω c).val < E.top := by
      have := h c
      omega
    have hs : NumberFieldMeasure_15.lift_coordinate_family E G Y X' i ω c =
        (((Y i ω c).val + ∑ l, (G i l).toNat * (X' l ω c).val : ℕ) : ZMod E.top) := by
      unfold NumberFieldMeasure_15.lift_coordinate_family
      push_cast
      rw [ZMod.natCast_zmod_val]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rcases h_arg_5322 i l with hg | hg <;> simp [hg]
    rw [hs, ZMod.val_natCast_of_lt hn]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases h_arg_5322 i l with hg | hg <;> simp [hg]
  simp only [com_125.Field.Quantitative_1.FlatUltrafilterModel.conjugate_integer_family, com_125.Field.exists_uniform_adjoint_residual_bound, com_102, add_smul, Finset.sum_add_distrib, one_mul,
    Finset.sum_smul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => ?_
  rw [mul_smul, zsmul_eq_mul]

end WittScaleBounds

theorem exists_coordinate_extension_exponent : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (G : Matrix ι ι ℤ) (coordinate_field_condition_var h_loc_24982 : ι → ℕ) [∀ i, NeZero (coordinate_field_condition_var i)]
      [∀ i, NeZero (h_loc_24982 i)] (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (coordinate_field_condition_var i)) (D : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (h_loc_24982 i))
      (H : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.P ^ r ∣ coordinate_field_condition_var i) → (∀ i, E.P ^ r ∣ h_loc_24982 i) → (∀ i, h_loc_24982 i * E.Υ ≤ coordinate_field_condition_var i) → (∀ i, coordinate_field_condition_var i * E.Υ ≤ E.top) →
      siegel_uniformization_1 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      ∀ i, thi_100 (fun o => E.w.conjugate_integer_family 1 (NumberFieldMeasure_15.lift_coordinate_family E G (NumberFieldMeasure_15.witt_matrix_coordinates E G r D H)
          (fun l => NumberFieldMeasure_15.combine_coordinate_families (X l) (D l)) i) o ≠
          1 * E.w.conjugate_integer_family 1 (NumberFieldMeasure_15.witt_matrix_coordinates E G r D H i) o +
            ∑ l, (G i l : 𝓞 L) * exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (NumberFieldMeasure_15.combine_coordinate_families (X l) (D l) o)) ≤ E.sc.τ / 8 := by
  intro κ
  refine ⟨κ + 2, ?_⟩
  intro E hE ι _ _ r G coordinate_field_condition_var h_loc_24982 _ _ X D H hcard hr h_arg_5322 dif_105 h_loc_19477 h_loc_22298 h_arg_3284 hqX hU i
  classical
  have h_loc_2028 := WittScaleBounds.card_mul_scale_ratio_le E hE
  have h_loc_21316 := HadamardFieldMeasure.coordinate_membership_bound E r G coordinate_field_condition_var h_loc_24982 X D H hr dif_105 h_loc_22298 hU
  have hL : siegel_uniformization_1 (fun ω i => NumberFieldMeasure_15.witt_matrix_coordinates E G r D H i ω) := (uniform_pair_iff.1 h_loc_21316).1
  have h_loc_11844 : siegel_uniformization_1 (NumberFieldMeasure_15.witt_matrix_coordinates E G r D H i) :=
    ((joint_iff_marginals_and_independence (E := fun i ω => NumberFieldMeasure_15.witt_matrix_coordinates E G r D H i ω)).1 hL).1 i
  have hLc : ∀ c : E.w.D, siegel_uniformization_1 (fun ω => NumberFieldMeasure_15.witt_matrix_coordinates E G r D H i ω c) := fun c =>
    ((joint_iff_marginals_and_independence (E := fun c ω => NumberFieldMeasure_15.witt_matrix_coordinates E G r D H i ω c)).1 h_loc_11844).1 c
  set K : ℕ := ∑ l, coordinate_field_condition_var l with h_arg_13331
  have h_loc_1503 : ∀ ω, (E.w.conjugate_integer_family 1 (NumberFieldMeasure_15.lift_coordinate_family E G (NumberFieldMeasure_15.witt_matrix_coordinates E G r D H)
      (fun l => NumberFieldMeasure_15.combine_coordinate_families (X l) (D l)) i) ω ≠
        1 * E.w.conjugate_integer_family 1 (NumberFieldMeasure_15.witt_matrix_coordinates E G r D H i) ω +
          ∑ l, (G i l : 𝓞 L) * exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (NumberFieldMeasure_15.combine_coordinate_families (X l) (D l) ω)) →
      ∃ c : E.w.D, E.top - K ≤ (NumberFieldMeasure_15.witt_matrix_coordinates E G r D H i ω c).val := by
    intro ω eva_108
    by_contra hno
    push_neg at hno
    apply eva_108
    refine WittScaleBounds.witt_coordinate_extension_estimate E G h_arg_5322 (NumberFieldMeasure_15.witt_matrix_coordinates E G r D H) (fun l => NumberFieldMeasure_15.combine_coordinate_families (X l) (D l)) i ω
      fun c => ?_
    have := hno c
    omega
  have htop : (0 : ℝ) < E.top := by
    have : 0 < E.top := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have h_loc_7122 : (0 : ℝ) < E.Υ := by
    have : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have h_ne_104 : (K : ℝ) / E.top ≤ E.Z ^ κ / E.Υ := by
    have h1 : (K : ℝ) * E.Υ ≤ Fintype.card ι * E.top := by
      have h2 : ∀ l, (coordinate_field_condition_var l : ℝ) * E.Υ ≤ E.top := fun l => by exact_mod_cast hqX l
      calc (K : ℝ) * E.Υ = ∑ l, (coordinate_field_condition_var l : ℝ) * E.Υ := by rw [h_arg_13331]; push_cast; rw [Finset.sum_mul]
        _ ≤ ∑ _l : ι, (E.top : ℝ) := Finset.sum_le_sum fun l _ => h2 l
        _ = Fintype.card ι * E.top := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [div_le_div_iff₀ htop h_loc_7122]
    calc (K : ℝ) * E.Υ ≤ Fintype.card ι * E.top := h1
      _ ≤ E.Z ^ κ * E.top := mul_le_mul_of_nonneg_right hcard htop.le
  calc _ ≤ thi_100 (fun ω => ∃ c : E.w.D, E.top - K ≤ (NumberFieldMeasure_15.witt_matrix_coordinates E G r D H i ω c).val) :=
        ResidueSums.event_functional_mono h_loc_1503
    _ ≤ ∑ c : E.w.D, thi_100 (fun ω => E.top - K ≤ (NumberFieldMeasure_15.witt_matrix_coordinates E G r D H i ω c).val) :=
        ExtendedRiemannHypothesis_1.DiscreteScaleBounds.CongruenceMeasure_1.measure_finset_union_le_sum _
    _ ≤ ∑ _c : E.w.D, (K : ℝ) / E.top := by
        refine Finset.sum_le_sum fun c _ => ?_
        refine (com_125.ModularMeasure_12.uniform_upper_tail_le (hLc c) _).trans ?_
        refine div_le_div_of_nonneg_right ?_ htop.le
        exact_mod_cast (by omega : E.top - (E.top - K) ≤ K)
    _ = (Fintype.card E.w.D : ℝ) * ((K : ℝ) / E.top) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card E.w.D : ℝ) * (E.Z ^ κ / E.Υ) :=
        mul_le_mul_of_nonneg_left h_ne_104 (Nat.cast_nonneg _)
    _ ≤ E.sc.τ / 8 := h_loc_2028

end FiniteArithmeticMatrices

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
