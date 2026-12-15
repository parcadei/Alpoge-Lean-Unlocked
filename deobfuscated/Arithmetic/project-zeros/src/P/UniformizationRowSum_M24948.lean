module

public import P.PairingIncrementsNonneg_M34854
import P.PrimePowerLiftConditionReindex_M74183
import P.EventFunctionalMono_M01722

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1.Quot

open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1

namespace FinitePrefixPermutation

theorem zmod_val_div_cast {P M N : ℕ} [NeZero N] (hP : 0 < P) (hN : N = P * M) {Y q : ℤ} (hY : Y / P = q) :
    ((((Y : ZMod N).val / P : ℕ)) : ZMod M) = (q : ZMod M) := by
  subst hN
  have h_loc_3635 : (P : ℤ) ≠ 0 := by exact_mod_cast hP.ne'
  have wed_100 : (((Y : ZMod (P * M)).val : ℕ) : ℤ) = Y % ((P * M : ℕ) : ℤ) := ZMod.val_intCast Y
  rw [← Int.cast_natCast, Int.natCast_div, wed_100, ← hY, ZMod.intCast_eq_intCast_iff_dvd_sub]
  have h1 : Y / (P : ℤ) = Y % ((P * M : ℕ) : ℤ) / P + M * (Y / ((P * M : ℕ) : ℤ)) := by
    have e : Y = Y % ((P * M : ℕ) : ℤ) + (P : ℤ) * (M * (Y / ((P * M : ℕ) : ℤ))) := by
      rw [Int.emod_def]
      push_cast
      ring
    conv_lhs => rw [e]
    exact Int.add_mul_ediv_left _ _ h_loc_3635
  rw [h1]
  exact ⟨Y / ((P * M : ℕ) : ℤ), by ring⟩

theorem int_cast_zmod_val_of_bounds {n : ℕ} [NeZero n] {z : ℤ} (h0 : 0 ≤ z) (h1 : z < n) :
    (((z : ZMod n).val : ℕ) : ℤ) = z := by
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]

theorem finite_union_le_sum {ι : Type} (s : Finset ι) (B : ι → characteristic_locus → Prop) :
    thi_100 (fun ω => ∃ i ∈ s, B i ω) ≤ ∑ i ∈ s, thi_100 (B i) := by
  have h : {ω | ∃ i ∈ s, B i ω} = ⋃ i ∈ s, {ω | B i ω} := by
    ext ω
    simp
  unfold thi_100
  rw [h]
  exact MeasureTheory.measureReal_biUnion_finset_le s _

variable {S : rational_scale_bound} {D : Type} [Fintype D] [DecidableEq D] (L : invariant_pair_family S D)

theorem level_integer_value_nonneg (j : ℕ) (ω : characteristic_locus) (c : D) : 0 ≤ L.level_integer_value j ω c := by
  unfold invariant_pair_family.level_integer_value
  split_ifs <;> positivity

theorem level_integer_value_succ (j : ℕ) (hj : j < S.r) (ω : characteristic_locus) (c : D) :
    L.level_integer_value (j + 1) ω c = ((L.A ω ⟨j, hj⟩ c).val : ℤ) := by
  rw [invariant_pair_family.level_integer_value, dif_neg (Nat.succ_ne_zero j), dif_pos (by omega)]
  rfl

theorem residue_coordinate_eq_of_interior (j : ℕ) (ω : characteristic_locus) (c : D) (h0 : 0 ≤ L.level_integer_value (j + 1) ω c + root_weight_of_positive_form (j + 1) * L.T (j + 1) ω c)
    (h1 : L.level_integer_value (j + 1) ω c + root_weight_of_positive_form (j + 1) * L.T (j + 1) ω c < S.N (j + 1)) :
    coe_div_1 S.P (S.residue_specialization_index j) (L.X' j ω) c = L.H j ω c := by
  have hP : (0 : ℤ) < S.P := by exact_mod_cast GeneratedSubspace.pairing_increments_nonneg S
  obtain ⟨t, ht⟩ : ∃ t, t = filtered_sign_index S.P j (L.level_integer_value j ω c) (L.T j ω c) := ⟨_, rfl⟩
  have hdvd : (S.P : ℤ) ∣ L.T j ω c - t := by
    refine Int.dvd_of_emod_eq_zero ?_
    rw [ht, Int.sub_emod, GeneratedSubspace.filtered_sign_index_mod, sub_self, Int.zero_emod]
  have hT' : L.T (j + 1) ω c = (L.T j ω c - t) / S.P := by
    rw [ht]
    rfl
  have h_loc_10696 : L.T j ω c = t + S.P * L.T (j + 1) ω c := by
    rw [hT', Int.mul_ediv_cancel' hdvd]
    ring
  have hsg : root_weight_of_positive_form (j + 1) = - root_weight_of_positive_form j := by simp [root_weight_of_positive_form, pow_succ]
  have hcell : (L.level_integer_value j ω c + root_weight_of_positive_form j * t) / S.P = L.level_integer_value j ω c / S.P := by
    rw [ht]
    exact GeneratedSubspace.filtered_index_div_eq S j _ _
  have wed_100 : (((L.X (j + 1) ω c).val : ℕ) : ℤ) = L.level_integer_value (j + 1) ω c + root_weight_of_positive_form (j + 1) * L.T (j + 1) ω c :=
    int_cast_zmod_val_of_bounds (n := S.N (j + 1)) h0 h1
  have hv' : (((L.X (j + 1) ω c).val : ℕ) : ZMod (S.N j)) =
      ((L.level_integer_value (j + 1) ω c + root_weight_of_positive_form (j + 1) * L.T (j + 1) ω c : ℤ) : ZMod (S.N j)) := by
    rw [← Int.cast_natCast, wed_100]
  have hY : L.level_integer_value j ω c + root_weight_of_positive_form j * L.T j ω c + (S.P : ℤ) * (L.level_integer_value (j + 1) ω c + root_weight_of_positive_form (j + 1) * L.T (j + 1) ω c) =
      L.level_integer_value j ω c + root_weight_of_positive_form j * t + S.P * L.level_integer_value (j + 1) ω c := by
    rw [h_loc_10696, hsg]
    ring
  have hX' : L.X' j ω c = ((L.level_integer_value j ω c + root_weight_of_positive_form j * t + S.P * L.level_integer_value (j + 1) ω c : ℤ) : ZMod (S.N j)) := by
    rw [show L.X' j ω c = L.X j ω c + (S.P : ZMod (S.N j)) * (((L.X (j + 1) ω c).val : ℕ) : ZMod (S.N j)) from rfl,
      hv', ← hY]
    show ((L.level_integer_value j ω c + root_weight_of_positive_form j * L.T j ω c : ℤ) : ZMod (S.N j)) + _ = _
    push_cast
    ring
  have hq : (L.level_integer_value j ω c + root_weight_of_positive_form j * t + S.P * L.level_integer_value (j + 1) ω c) / S.P = L.level_integer_value j ω c / S.P + L.level_integer_value (j + 1) ω c := by
    rw [Int.add_mul_ediv_left _ _ hP.ne', hcell]
  show ((((L.X' j ω c).val / S.P : ℕ)) : ZMod (S.residue_specialization_index j)) =
    ((L.level_integer_value j ω c / S.P + L.level_integer_value (j + 1) ω c : ℤ) : ZMod (S.residue_specialization_index j))
  rw [hX']
  exact zmod_val_div_cast (GeneratedSubspace.pairing_increments_nonneg S) (GeneratedSubspace.modulus_eq_prime_mul S j) hq

theorem uniformization_row_sum (j : ℕ) (hj : j < S.r) (c : D) : siegel_uniformization_1 fun ω => L.A ω ⟨j, hj⟩ c := by
  let f : (mem_of_coordinate_extension D S.Ω × mem_of_coordinate_extension D S.weighted_residue_transform × ((i : Fin S.r) → mem_of_coordinate_extension D (S.N (i + 1))) × (Fin S.r → mem_of_coordinate_extension D S.nilpotent_period_map_det_norm_criterion)) →+
      ZMod (S.N (j + 1)) :=
    { toFun := fun x => x.2.2.1 ⟨j, hj⟩ c, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y =>
    ⟨(0, 0, Pi.single (M := fun i : Fin S.r => mem_of_coordinate_extension D (S.N (i + 1))) ⟨j, hj⟩ (Pi.single c y), 0), by simp [f]⟩
  exact siegel_uniformization_1.comp L.eventually_norm_sub_fderiv_le_second_variable (prime_condition_of_surjective f hf)

theorem boundary_probability_le (j : ℕ) (hj : j < S.r) (c : D) :
    thi_100 (fun ω => (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω) ≤
      2 * (S.Ω : ℝ) / S.N (j + 1) := by
  rw [FiniteMeasureModels.uniform_event_pullback_eq (uniformization_row_sum L j hj c)
    (fun y : ZMod (S.N (j + 1)) => y.val < S.Ω ∨ S.N (j + 1) ≤ y.val + S.Ω)]
  unfold complex_function_condition_2.thi_100
  rw [ZMod.card]
  have hN : (0 : ℝ) < S.N (j + 1) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  rw [div_le_div_iff_of_pos_right hN]
  have hcard : (Finset.univ.filter fun y : ZMod (S.N (j + 1)) => y.val < S.Ω ∨ S.N (j + 1) ≤ y.val + S.Ω).card ≤
      2 * S.Ω := by
    calc _ ≤ (Finset.range S.Ω ∪ Finset.Ico (S.N (j + 1) - S.Ω) (S.N (j + 1))).card := by
          apply Finset.card_le_card_of_injOn ZMod.val
          · intro y hy
            have := ZMod.val_lt y
            simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy
            simp only [Finset.coe_union, Finset.coe_range, Finset.coe_Ico, Set.mem_union, Set.mem_Iio,
              Set.mem_Ico, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
            omega
          · intro y _ y' _ h
            exact ZMod.val_injective _ h
      _ ≤ (Finset.range S.Ω).card + (Finset.Ico (S.N (j + 1) - S.Ω) (S.N (j + 1))).card := Finset.card_union_le _ _
      _ ≤ 2 * S.Ω := by
          rw [Finset.card_range, Nat.card_Ico]
          omega
  have h_loc_14222 : ((Finset.univ.filter fun y : ZMod (S.N (j + 1)) => y.val < S.Ω ∨ S.N (j + 1) ≤ y.val + S.Ω).card : ℝ) ≤
      2 * S.Ω := by exact_mod_cast hcard
  convert h_loc_14222

end FinitePrefixPermutation

open FinitePrefixPermutation

variable {S : rational_scale_bound} {D : Type} [Fintype D] [DecidableEq D] (L : invariant_pair_family S D)

theorem mismatch_measure_le (j : ℕ) (hj : j < S.r) :
    thi_100 (fun ω => coe_div_1 S.P (S.residue_specialization_index j) (L.X' j ω) ≠ L.H j ω) ≤
      2 * (Fintype.card D : ℝ) * S.Ω / S.N (j + 1) := by
  have hsub : ∀ ω, coe_div_1 S.P (S.residue_specialization_index j) (L.X' j ω) ≠ L.H j ω → ∃ c ∈ (Finset.univ : Finset D),
      (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω := by
    intro ω eva_108
    by_contra hno
    simp only [Finset.mem_univ, true_and, not_exists, not_or, not_lt, not_le] at hno
    apply eva_108
    funext c
    obtain ⟨hA1, hA2⟩ := hno c
    have h_loc_22436 : (S.Ω : ℤ) ≤ ((L.A ω ⟨j, hj⟩ c).val : ℤ) := by exact_mod_cast hA1
    have h_loc_11441 : ((L.A ω ⟨j, hj⟩ c).val : ℤ) + S.Ω < S.N (j + 1) := by exact_mod_cast hA2
    have hs : |root_weight_of_positive_form (j + 1) * L.T (j + 1) ω c| ≤ S.Ω := by
      rw [abs_mul, show |root_weight_of_positive_form (j + 1)| = 1 by simp [root_weight_of_positive_form], one_mul]
      exact GeneratedSubspace.abs_coordinate_le_omega L (j + 1) ω c
    obtain ⟨hs1, det_eq_weight_two_minor⟩ := abs_le.mp hs
    apply residue_coordinate_eq_of_interior L j ω c <;> rw [level_integer_value_succ L j hj ω c] <;> linarith
  calc thi_100 (fun ω => coe_div_1 S.P (S.residue_specialization_index j) (L.X' j ω) ≠ L.H j ω)
      ≤ thi_100 (fun ω => ∃ c ∈ (Finset.univ : Finset D),
          (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω) := ResidueSums.event_functional_mono hsub
    _ ≤ ∑ c : D, thi_100 (fun ω => (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω) :=
        finite_union_le_sum _ (fun c ω => (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω)
    _ ≤ ∑ _c : D, 2 * (S.Ω : ℝ) / S.N (j + 1) := Finset.sum_le_sum fun c _ => boundary_probability_le L j hj c
    _ = 2 * (Fintype.card D : ℝ) * S.Ω / S.N (j + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1.Quot
