module

public import P.LocalizedIndicatorWeightSubEq_M59447
public import P.ExistsUniformTraceBound_M17797
public import P.PrimePowerLiftConditionReindex_M74183
public import P.ExistsDerivationOverAlgebraicExtension_M42796

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.FinitePlaceMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : BlowupSequenceOpenCover L}

theorem measure_mono_1 {A B : characteristic_locus → Prop} (h : ∀ o, A o → B o) : thi_100 A ≤ thi_100 B :=
  measureReal_mono fun o ho => h o ho

theorem measure_exists_le_sum_1 {ι : Type} [Fintype ι] (A : ι → characteristic_locus → Prop) :
    thi_100 (fun o => ∃ i ∈ (Finset.univ : Finset ι), A i o) ≤ ∑ i ∈ (Finset.univ : Finset ι), thi_100 (A i) := by
  have e : {o | ∃ i ∈ (Finset.univ : Finset ι), A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by
    ext; simp
  unfold thi_100
  rw [e]
  exact measureReal_biUnion_finset_le _ _

theorem measure_residue_tail_le {q : ℕ} [NeZero q] {Y : characteristic_locus → ZMod q} (hY : siegel_uniformization_1 Y) (M : ℕ) :
    thi_100 (fun o => q ≤ (Y o).val + M) ≤ (M : ℝ) / q := by
  classical
  rw [FiniteMeasureModels.uniform_event_pullback_eq hY (fun x : ZMod q => q ≤ x.val + M)]
  unfold complex_function_condition_2.thi_100
  rw [ZMod.card]
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  apply div_le_div_of_nonneg_right _ hq.le
  have hc : (Finset.univ.filter fun x : ZMod q => q ≤ x.val + M).card ≤ (Finset.Ico (q - M) q).card := by
    apply Finset.card_le_card_of_injOn (fun x : ZMod q => x.val)
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨by omega, ZMod.val_lt x⟩
    · intro x _ y _ h
      exact ZMod.val_injective q h
  rw [Nat.card_Ico] at hc
  have hc' : (Finset.univ.filter fun x : ZMod q => q ≤ x.val + M).card ≤ M := hc.trans (by omega)
  convert (Nat.cast_le (α := ℝ)).2 hc'

theorem siegel_uniformization_coordinate (F : E.WeightSequenceData) {k : ℕ} (hk : k < F.r) (c : E.w.D) :
    siegel_uniformization_1 (fun o => F.X.X k o c) := by
  have hk' : k ≤ F.S.r := by rw [F.r_eq]; exact hk.le
  have h := F.X.uniformization_of_basis_images k hk'
  have h2 := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.uniformization_right h)
  have h3 := ((joint_iff_marginals_and_independence (E := fun (i : Fin (F.S.r + 1 - k)) (o : characteristic_locus) => F.X.X (k + i) o)).1 h2).1
    ⟨0, by omega⟩
  have h5 : siegel_uniformization_1 (F.X.X k) := h3
  exact ((joint_iff_marginals_and_independence (E := fun (j : E.w.D) (o : characteristic_locus) => F.X.X k o j)).1 h5).1 c

theorem exists_uniform_arithmetic_bound (F : E.WeightSequenceData) {k : ℕ} (hk : k < F.r)
    (h4 : 4 * (Fintype.card E.w.D : ℝ) * E.w.extension_set_of_finset ^ 3 * (F.S.P : ℝ) * F.S.N (k + 1) ≤ E.sc.τ * F.S.N k) :
    thi_100 (fun o => E.w.conjugate_integer_family 1 (F.X.X' k) o ≠ E.w.conjugate_integer_family 1 (F.X.X k) o + (F.S.P : 𝓞 L) * E.w.conjugate_integer_family 1 (F.X.X (k + 1)) o) ≤
      E.sc.τ / 4 := by
  classical
  set M : ℕ := F.S.P * F.S.N (k + 1) with h_arg_5284
  have hsub : ∀ o, E.w.conjugate_integer_family 1 (F.X.X' k) o ≠
      E.w.conjugate_integer_family 1 (F.X.X k) o + (F.S.P : 𝓞 L) * E.w.conjugate_integer_family 1 (F.X.X (k + 1)) o →
      ∃ c ∈ (Finset.univ : Finset E.w.D), F.S.N k ≤ (F.X.X k o c).val + M := by
    intro o ho
    by_contra hc
    push Not at hc
    apply ho
    have com_102 : ∀ c, ((F.X.X' k o c).val : ℤ) =
        ((F.X.X k o c).val : ℤ) + (F.S.P : ℤ) * ((F.X.X (k + 1) o c).val : ℤ) := by
      intro c
      have h1 := hc c (Finset.mem_univ c)
      have h2 : (F.X.X (k + 1) o c).val < F.S.N (k + 1) := ZMod.val_lt _
      have h3 : (F.X.X k o c).val + F.S.P * (F.X.X (k + 1) o c).val < F.S.N k := by
        have : F.S.P * (F.X.X (k + 1) o c).val ≤ M := Nat.mul_le_mul_left _ h2.le
        omega
      have e : F.X.X' k o c =
          (((F.X.X k o c).val + F.S.P * (F.X.X (k + 1) o c).val : ℕ) : ZMod (F.S.N k)) := by
        simp only [Local_1.ResidueConfigurations_1.invariant_pair_family.X']
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt h3]
      push_cast
      ring
    simp only [com_125.Field.Quantitative_1.FlatUltrafilterModel.conjugate_integer_family, com_125.Field.exists_uniform_adjoint_residual_bound, com_102, add_smul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  have hN : (0 : ℝ) < F.S.N k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  calc thi_100 _ ≤ thi_100 (fun o => ∃ c ∈ (Finset.univ : Finset E.w.D), F.S.N k ≤ (F.X.X k o c).val + M) :=
        measure_mono_1 hsub
    _ ≤ ∑ c ∈ (Finset.univ : Finset E.w.D), thi_100 (fun o => F.S.N k ≤ (F.X.X k o c).val + M) :=
        measure_exists_le_sum_1 _
    _ ≤ ∑ _c ∈ (Finset.univ : Finset E.w.D), ((M : ℝ) / F.S.N k) :=
        Finset.sum_le_sum fun c _ => measure_residue_tail_le (siegel_uniformization_coordinate F hk c) M
    _ = Fintype.card E.w.D * (M : ℝ) / F.S.N k := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
    _ ≤ E.sc.τ / 4 := by
        rw [div_le_div_iff₀ hN (by norm_num)]
        have hM : (M : ℝ) = (F.S.P : ℝ) * F.S.N (k + 1) := by rw [h_arg_5284]; push_cast; ring
        rw [hM]
        have hPN : 0 ≤ (F.S.P : ℝ) * F.S.N (k + 1) := by positivity
        rcases Nat.eq_zero_or_pos (Fintype.card E.w.D) with h0 | h0
        · rw [h0] at h4 ⊢
          push_cast at h4 ⊢
          nlinarith
        · have hd : (1 : ℝ) ≤ Fintype.card E.w.D := by exact_mod_cast h0
          have hc : 1 ≤ E.w.extension_set_of_finset := hd.trans E.w.card_domain_le_bound
          have hc3 : 1 ≤ E.w.extension_set_of_finset ^ 3 := one_le_pow₀ hc
          nlinarith [mul_le_mul_of_nonneg_left hc3
            (by positivity : (0 : ℝ) ≤ Fintype.card E.w.D * ((F.S.P : ℝ) * F.S.N (k + 1)))]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.FinitePlaceMeasure

end
