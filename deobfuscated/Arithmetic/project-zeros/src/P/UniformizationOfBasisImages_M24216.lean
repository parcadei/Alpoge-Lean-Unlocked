module

public import P.PairingIncrementsNonneg_M34854
import P.ExistsUniformTraceBound_M30734
import P.EventuallyNormSubFderivLeSecondVariabl_M94378

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1.Frame

open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1

variable {S : rational_scale_bound} {D : Type} [Fintype D] [DecidableEq D] (L : invariant_pair_family S D)

theorem uniform_of_same_fibers {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (int_109 : siegel_uniformization_1 Z)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') (hc : Fintype.card Γ = Fintype.card Δ) : siegel_uniformization_1 Z' := by
  choose g hg using int_109.surjective
  have hZ' : Z' = (fun x => Z' (g x)) ∘ Z := funext fun ω => ((h _ _).1 (hg (Z ω))).symm
  have hinj : Function.Injective fun x => Z' (g x) := fun x y hxy =>
    calc x = Z (g x) := (hg x).symm
      _ = Z (g y) := (h _ _).2 hxy
      _ = y := hg y
  rw [hZ']
  exact PrimeIndexedMeasures.uniform_comp_bijective int_109 ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hc⟩)

theorem level_integer_value_succ {i : ℕ} (hi : i < S.r) (ω : characteristic_locus) (c : D) : L.level_integer_value (i + 1) ω c = ((L.A ω ⟨i, hi⟩ c).val : ℤ) := by
  unfold invariant_pair_family.level_integer_value
  rw [dif_neg (by omega), dif_pos (by omega)]
  rfl

theorem level_integer_congr {ω ω' : characteristic_locus} (hV : L.V ω = L.V ω') (hA : L.A ω = L.A ω') (j : ℕ) : L.level_integer_value j ω = L.level_integer_value j ω' := by
  funext c
  simp only [invariant_pair_family.level_integer_value, hV, hA]

theorem trajectory_eq_of_coordinates_eq {ω ω' : characteristic_locus} (h_loc_23015 : L.indexed_characteristic_locus ω = L.indexed_characteristic_locus ω') (hV : L.V ω = L.V ω') (hA : L.A ω = L.A ω') (j : ℕ) :
    L.T j ω = L.T j ω' := by
  induction j with
  | zero => funext c; simp only [invariant_pair_family.T, h_loc_23015]
  | succ j ih => funext c; simp only [invariant_pair_family.T, ih, level_integer_congr L hV hA j]

theorem level_integer_cast_eq {i : ℕ} {ω ω' : characteristic_locus} (hX : L.X i ω = L.X i ω') (hT : L.T i ω = L.T i ω') (c : D) :
    ((L.level_integer_value i ω c : ℤ) : ZMod (S.N i)) = ((L.level_integer_value i ω' c : ℤ) : ZMod (S.N i)) := by
  have h := congrFun hX c
  simp only [invariant_pair_family.X, hT] at h
  push_cast at h
  exact add_right_cancel h

theorem digit_eq_of_level_congr {i : ℕ} (hi : i < S.r) {ω ω' : characteristic_locus}
    (h : ∀ c, ((L.level_integer_value (i + 1) ω c : ℤ) : ZMod (S.N (i + 1))) = ((L.level_integer_value (i + 1) ω' c : ℤ) : ZMod (S.N (i + 1)))) :
    L.A ω ⟨i, hi⟩ = L.A ω' ⟨i, hi⟩ := by
  funext c
  have e := h c
  rw [level_integer_value_succ L hi, level_integer_value_succ L hi] at e
  simpa using e

theorem initial_residue_eq (ω : characteristic_locus) (c : D) :
    L.X 0 ω c = ((S.Ω * (L.V ω c).val + (L.indexed_characteristic_locus ω c).val : ℕ) : ZMod (S.N 0)) := by
  simp [invariant_pair_family.X, invariant_pair_family.level_integer_value, invariant_pair_family.T, root_weight_of_positive_form]

theorem initial_residue_val_lt (ω : characteristic_locus) (c : D) : S.Ω * (L.V ω c).val + (L.indexed_characteristic_locus ω c).val < S.N 0 := by
  rw [GeneratedSubspace.count_zero_eq]
  have h1 : (L.V ω c).val + 1 ≤ S.weighted_residue_transform := ZMod.val_lt (L.V ω c)
  have h2 := ZMod.val_lt (L.indexed_characteristic_locus ω c)
  have h3 := Nat.mul_le_mul_left S.Ω h1
  rw [mul_add, mul_one] at h3
  linarith

theorem coordinates_eq_of_state_eq {ω ω' : characteristic_locus} (h0 : L.X 0 ω = L.X 0 ω') : L.indexed_characteristic_locus ω = L.indexed_characteristic_locus ω' ∧ L.V ω = L.V ω' := by
  have h_mem_2487 : 0 < S.Ω := Nat.pos_of_ne_zero (NeZero.ne _)
  have key : ∀ c, S.Ω * (L.V ω c).val + (L.indexed_characteristic_locus ω c).val = S.Ω * (L.V ω' c).val + (L.indexed_characteristic_locus ω' c).val := by
    intro c
    have h := congrFun h0 c
    rw [initial_residue_eq, initial_residue_eq] at h
    have e := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (initial_residue_val_lt L ω c),
      Nat.mod_eq_of_lt (initial_residue_val_lt L ω' c)] at e
  have hVc : ∀ c, (L.V ω c).val = (L.V ω' c).val := fun c => by
    have e := congrArg (· / S.Ω) (key c)
    rwa [Nat.mul_add_div h_mem_2487, Nat.mul_add_div h_mem_2487, Nat.div_eq_of_lt (ZMod.val_lt _),
      Nat.div_eq_of_lt (ZMod.val_lt _), add_zero, add_zero] at e
  refine ⟨funext fun c => ZMod.val_injective _ ?_, funext fun c => ZMod.val_injective _ (hVc c)⟩
  have e := key c
  rw [hVc c] at e
  exact Nat.add_left_cancel e

theorem state_eq_iff_coordinates_eq {ω ω' : characteristic_locus} (hX : ∀ i, i ≤ S.r → L.X i ω = L.X i ω') :
    L.indexed_characteristic_locus ω = L.indexed_characteristic_locus ω' ∧ L.V ω = L.V ω' ∧ L.A ω = L.A ω' := by
  obtain ⟨h_loc_23015, hV⟩ := coordinates_eq_of_state_eq L (hX 0 (Nat.zero_le _))
  have h_le_675 : ∀ i, i ≤ S.r → L.level_integer_value i ω = L.level_integer_value i ω' ∧ L.T i ω = L.T i ω' := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨funext fun c => by simp [invariant_pair_family.level_integer_value, hV], funext fun c => by simp [invariant_pair_family.T, h_loc_23015]⟩
    | succ i ih =>
      intro hi
      obtain ⟨ha, ht⟩ := ih (by omega)
      have ht' : L.T (i + 1) ω = L.T (i + 1) ω' := funext fun c => by simp only [invariant_pair_family.T, ha, ht]
      refine ⟨funext fun c => ?_, ht'⟩
      have h_le_8091 := digit_eq_of_level_congr L (by omega : i < S.r) (level_integer_cast_eq L (hX (i + 1) hi) ht')
      rw [level_integer_value_succ L (by omega), level_integer_value_succ L (by omega), h_le_8091]
  refine ⟨h_loc_23015, hV, funext fun k => ?_⟩
  obtain ⟨i, hi⟩ := k
  exact digit_eq_of_level_congr L hi (level_integer_cast_eq L (hX (i + 1) (by omega)) (h_le_675 (i + 1) (by omega)).2)

theorem uniformization_of_basis_images (j : ℕ) (hj : j ≤ S.r) :
    siegel_uniformization_1 fun ω => ((fun i : Fin j => L.X' i ω), (fun i : Fin (S.r + 1 - j) => L.X (j + i) ω), L.U ω) := by
  have hc : Fintype.card (mem_of_coordinate_extension D S.Ω × mem_of_coordinate_extension D S.weighted_residue_transform × ((k : Fin S.r) → mem_of_coordinate_extension D (S.N (k + 1))) ×
      (Fin S.r → mem_of_coordinate_extension D S.nilpotent_period_map_det_norm_criterion)) = Fintype.card (((i : Fin j) → mem_of_coordinate_extension D (S.N i)) ×
      ((i : Fin (S.r + 1 - j)) → mem_of_coordinate_extension D (S.N (j + i))) × (Fin S.r → mem_of_coordinate_extension D S.nilpotent_period_map_det_norm_criterion)) := by
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fun, ZMod.card, Finset.prod_const,
      Finset.card_univ]
    have e1 : ∏ i : Fin j, S.N i ^ Fintype.card D = ∏ i ∈ Finset.range j, S.N i ^ Fintype.card D :=
      Fin.prod_univ_eq_prod_range (fun i => S.N i ^ Fintype.card D) j
    have e2 : ∏ i : Fin (S.r + 1 - j), S.N (j + i) ^ Fintype.card D =
        ∏ i ∈ Finset.range (S.r + 1 - j), S.N (j + i) ^ Fintype.card D :=
      Fin.prod_univ_eq_prod_range (fun i => S.N (j + i) ^ Fintype.card D) (S.r + 1 - j)
    have spe_100 : ∏ i : Fin S.r, S.N (i + 1) ^ Fintype.card D =
        ∏ i ∈ Finset.range S.r, S.N (i + 1) ^ Fintype.card D :=
      Fin.prod_univ_eq_prod_range (fun i => S.N (i + 1) ^ Fintype.card D) S.r
    have finite_prime_condition_of_max_valuation_diff := Finset.prod_range_add (fun i => S.N i ^ Fintype.card D) j (S.r + 1 - j)
    have integral_polynomial_hypothesis_of_aux_conditions := Finset.prod_range_succ' (fun i => S.N i ^ Fintype.card D) S.r
    rw [Nat.add_sub_cancel' (by omega : j ≤ S.r + 1)] at finite_prime_condition_of_max_valuation_diff
    rw [e1, e2, spe_100, ← mul_assoc (∏ i ∈ Finset.range j, S.N i ^ Fintype.card D), ← finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, GeneratedSubspace.count_zero_eq,
      mul_pow]
    ring
  refine uniform_of_same_fibers L.eventually_norm_sub_fderiv_le_second_variable (fun ω ω' => ?_) hc
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h_loc_23015, hV, hA, hU⟩
    have hX : ∀ k, L.X k ω = L.X k ω' := fun k => funext fun c => by
      simp only [invariant_pair_family.X, level_integer_congr L hV hA, trajectory_eq_of_coordinates_eq L h_loc_23015 hV hA]
    refine ⟨funext fun i => funext fun c => ?_, funext fun i => hX _, hU⟩
    simp only [invariant_pair_family.X', hX]
  · rintro ⟨h1, h2, hU⟩
    have h_loc_13721 : ∀ i, j ≤ i → i ≤ S.r → L.X i ω = L.X i ω' := by
      intro i hji hir
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
      exact congrFun h2 ⟨d, by omega⟩
    have hei_109 : ∀ k, k ≤ j → L.X (j - k) ω = L.X (j - k) ω' := by
      intro k
      induction k with
      | zero => intro _; simpa using h_loc_13721 j le_rfl hj
      | succ k ih =>
        intro hk
        have h' := ih (by omega)
        have hxp : L.X' (j - (k + 1)) ω = L.X' (j - (k + 1)) ω' := congrFun h1 ⟨j - (k + 1), by omega⟩
        rw [show j - k = j - (k + 1) + 1 by omega] at h'
        funext c
        have e := congrFun hxp c
        simp only [invariant_pair_family.X', h'] at e
        exact add_right_cancel e
    have hX : ∀ i, i ≤ S.r → L.X i ω = L.X i ω' := by
      intro i hi
      by_cases hji : j ≤ i
      · exact h_loc_13721 i hji hi
      · have e := hei_109 (j - i) (by omega)
        rwa [show j - (j - i) = i by omega] at e
    obtain ⟨h_loc_23015, hV, hA⟩ := state_eq_iff_coordinates_eq L hX
    exact ⟨h_loc_23015, hV, hA, hU⟩

end ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1.Frame
