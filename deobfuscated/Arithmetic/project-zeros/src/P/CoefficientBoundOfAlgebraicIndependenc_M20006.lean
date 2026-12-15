module

public import P.EquivalentIffSpecializationEq_M48125
public import P.UniformResidueTriple_M64910
public import P.PrimePowerLiftConditionReindex_M74183
public import P.EventuallyNormSubFderivLeSecondVariabl_M94378

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1.NumberFieldGalois
open Ari_102 Ari_102.PrimeLocalAnalysis com_125 com_125.Field

theorem eq_of_digits_eq_1 {P : ℕ} (hP : 0 < P) : ∀ (n a b : ℕ), a < P ^ n → b < P ^ n →
    (∀ i < n, a / P ^ i % P = b / P ^ i % P) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | n + 1, a, b, ha, hb, h => by
    have h0 := h 0 (Nat.succ_pos n)
    simp only [pow_zero, Nat.div_one] at h0
    have hq : a / P = b / P := by
      refine eq_of_digits_eq_1 hP n (a / P) (b / P) ?_ ?_ fun i hi => ?_
      · rw [Nat.div_lt_iff_lt_mul hP]; rwa [pow_succ] at ha
      · rw [Nat.div_lt_iff_lt_mul hP]; rwa [pow_succ] at hb
      · have := h (i + 1) (by omega)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    rw [← Nat.div_add_mod a P, ← Nat.div_add_mod b P, hq, h0]

theorem digit_mod_pow {P n i : ℕ} (a : ℕ) (hi : i < n) : a % P ^ n / P ^ i % P = a / P ^ i % P := by
  have e : P ^ n = P ^ i * P ^ (n - i) := by rw [← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self P (by omega : n - i ≠ 0))]

variable {D : Type} [Fintype D] [DecidableEq D]

def residue_coordinate_family_1 (P r : ℕ) (x : mem_of_coordinate_extension D (P ^ r)) : Fin r → mem_of_coordinate_extension D P := fun i c => (((x c).val / P ^ (i : ℕ) : ℕ) : ZMod P)

theorem residue_coordinate_family_bijective (P r : ℕ) [NeZero P] : Function.Bijective (residue_coordinate_family_1 (D := D) P r) := by
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have : NeZero (P ^ r) := ⟨(pow_pos hP r).ne'⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => funext fun c => ZMod.val_injective _ ?_, ?_⟩
  · refine eq_of_digits_eq_1 hP r _ _ (ZMod.val_lt _) (ZMod.val_lt _) fun i hi => ?_
    have := congrFun (congrFun h ⟨i, hi⟩) c
    simp only [residue_coordinate_family_1] at this
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 this
  · simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, mul_comm]

theorem mod_pow_eq_iff_digits_eq_1 {P : ℕ} (hP : 0 < P) (k a b : ℕ) :
    a % P ^ k = b % P ^ k ↔ ∀ i < k, a / P ^ i % P = b / P ^ i % P := by
  constructor
  · intro h i hi
    rw [← digit_mod_pow (P := P) a hi, ← digit_mod_pow (P := P) b hi, h]
  · intro h
    refine eq_of_digits_eq_1 hP k _ _ (Nat.mod_lt _ (pow_pos hP k)) (Nat.mod_lt _ (pow_pos hP k)) fun i hi => ?_
    rw [digit_mod_pow a hi, digit_mod_pow b hi]
    exact h i hi

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1.NumberFieldGalois

namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1.NumberFieldGalois
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : BlowupSequenceOpenCover L}

def coefficient_bound_of_algebraic_independence (F : E.WeightSequenceData) (i : Fin F.S.r) : characteristic_locus → mem_of_coordinate_extension E.w.D F.S.P :=
  fun ω => residue_coordinate_family_1 F.S.P F.S.r (F.X.exists_residue_specialization F.S.r ω) i

theorem specialization_eq_of_relations (F : E.WeightSequenceData) (k : ℕ) (ω ω' : characteristic_locus) :
    F.X.exists_residue_specialization k ω = F.X.exists_residue_specialization k ω' ↔ ∀ c, (F.X.indexed_characteristic_locus ω c).val % F.S.P ^ k = (F.X.indexed_characteristic_locus ω' c).val % F.S.P ^ k := by
  simp only [Local_1.ResidueConfigurations_1.invariant_pair_family.exists_residue_specialization, Local_1.ResidueConfigurations_1.change_residue_modulus, funext_iff]
  exact forall_congr' fun c => ZMod.natCast_eq_natCast_iff' _ _ _

theorem coordinate_eq_iff_digits_eq (F : E.WeightSequenceData) (i : Fin F.S.r) (ω ω' : characteristic_locus) :
    coefficient_bound_of_algebraic_independence F i ω = coefficient_bound_of_algebraic_independence F i ω' ↔ ∀ c, (F.X.indexed_characteristic_locus ω c).val / F.S.P ^ (i : ℕ) % F.S.P =
      (F.X.indexed_characteristic_locus ω' c).val / F.S.P ^ (i : ℕ) % F.S.P := by
  simp only [coefficient_bound_of_algebraic_independence, residue_coordinate_family_1, Local_1.ResidueConfigurations_1.invariant_pair_family.exists_residue_specialization, Local_1.ResidueConfigurations_1.change_residue_modulus, funext_iff, ZMod.val_natCast]
  refine forall_congr' fun c => ?_
  rw [ZMod.natCast_eq_natCast_iff', digit_mod_pow _ i.isLt, digit_mod_pow _ i.isLt]

theorem valuation_matrices_mem (F : E.WeightSequenceData) :
    ∃ 𝒦 : Set E.w.W.M.F, AdditivePairingCone 𝒦 ∧ (∀ j < F.S.r, witt_lift_matrix_condition E.w.W (F.X.exists_residue_specialization (j + 1)) ∈ 𝒦) ∧
      witt_lift_matrix_condition E.w.W F.X.V ∈ 𝒦 ∧ witt_lift_matrix_condition E.w.W F.X.A ∈ 𝒦 := by
  classical
  have hP : 0 < F.S.P := Nat.pos_of_ne_zero (NeZero.ne _)
  let e := (Equiv.ofBijective _ (residue_coordinate_family_bijective (D := E.w.D) F.S.P F.S.r)).prodCongr
    (Equiv.refl (mem_of_coordinate_extension E.w.D F.S.weighted_residue_transform × ((j : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N (j + 1)))))
  have h_loc_10909 : siegel_uniformization_1 (fun ω => ((fun i => coefficient_bound_of_algebraic_independence F i ω), F.X.V ω, F.X.A ω)) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv (Local_1.ResidueConfigurations_1.BasedComparisonFamily.uniform_residue_triple F.X) e
  let Γ : Option (Option (Fin F.S.r)) → Type := fun o => match o with
    | none => mem_of_coordinate_extension E.w.D F.S.weighted_residue_transform
    | some none => ((j : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N (j + 1)))
    | some (some _) => mem_of_coordinate_extension E.w.D F.S.P
  have : ∀ o, Fintype (Γ o) := fun o => match o with
    | none => inferInstanceAs (Fintype (mem_of_coordinate_extension E.w.D F.S.weighted_residue_transform))
    | some none => inferInstanceAs (Fintype ((j : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N (j + 1))))
    | some (some _) => inferInstanceAs (Fintype (mem_of_coordinate_extension E.w.D F.S.P))
  let X : ∀ o, characteristic_locus → Γ o := fun o => match o with
    | none => F.X.V
    | some none => F.X.A
    | some (some i) => coefficient_bound_of_algebraic_independence F i
  let e2 : ((Fin F.S.r → mem_of_coordinate_extension E.w.D F.S.P) × mem_of_coordinate_extension E.w.D F.S.weighted_residue_transform × ((j : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N (j + 1)))) ≃
      ∀ o, Γ o :=
    { toFun := fun t o => match o with
        | none => t.2.1
        | some none => t.2.2
        | some (some i) => t.1 i
      invFun := fun g => (fun i => g (some (some i)), g none, g (some none))
      left_inv := fun t => rfl
      right_inv := fun g => by funext o; rcases o with _ | _ | i <;> rfl }
  have hX : siegel_uniformization_1 (fun ω o => X o ω) := by
    have h2 := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_10909 e2
    convert h2 using 1
    funext ω o
    rcases o with _ | _ | i <;> rfl
  obtain ⟨𝒦, h, hmem⟩ := FieldMeasureDecomposition.exists_additive_set_containing_valuations (E := E) hX
  have hV : witt_lift_matrix_condition E.w.W F.X.V ∈ 𝒦 := hmem none
  have hA : witt_lift_matrix_condition E.w.W F.X.A ∈ 𝒦 := hmem (some none)
  have hD : ∀ i, witt_lift_matrix_condition E.w.W (coefficient_bound_of_algebraic_independence F i) ∈ 𝒦 := fun i => hmem (some (some i))
  have hE : siegel_uniformization_1 (fun ω a => coefficient_bound_of_algebraic_independence F a ω) :=
    ((uniform_pair_iff (E := fun ω a => coefficient_bound_of_algebraic_independence F a ω) (E' := fun ω => (F.X.V ω, F.X.A ω))).1 h_loc_10909).1
  have key : ∀ j, j ≤ F.S.r → witt_lift_matrix_condition E.w.W (F.X.exists_residue_specialization j) ∈ 𝒦 := by
    intro j
    induction j with
    | zero =>
      intro _
      have e0 : witt_lift_matrix_condition E.w.W (F.X.exists_residue_specialization 0) = witt_lift_matrix_condition E.w.W (fun _ : characteristic_locus => ()) :=
        valuation_matrix_eq_of_same_fibers (fun ω ω' _ => (specialization_eq_of_relations F 0 ω ω').2 fun c => by simp [pow_zero, Nat.mod_one])
          (fun _ _ _ => rfl)
      rw [e0, valuation_matrix_const]
      exact h.zero
    | succ j ih =>
      intro hj
      have h_loc_17545 : j < F.S.r := hj
      let sec_103 : Fin F.S.r := ⟨j, h_loc_17545⟩
      have hI : Ari_102.PrimeLocalAnalysis.Indep (F.X.exists_residue_specialization j) (coefficient_bound_of_algebraic_independence F sec_103) := by
        refine indep_coordinate_of_not_mem hE (fun a : Fin F.S.r => (a : ℕ) < j) (fun ω ω' hω => ?_)
          (fun ω ω' hω => hω sec_103 (lt_irrefl j))
        refine (specialization_eq_of_relations F j ω ω').2 fun c => (mod_pow_eq_iff_digits_eq_1 hP j _ _).2 fun i hi => ?_
        exact (coordinate_eq_iff_digits_eq F ⟨i, by omega⟩ ω ω').1 (hω ⟨i, by omega⟩ hi) c
      have component_mul_projection_apply : witt_lift_matrix_condition E.w.W (F.X.exists_residue_specialization (j + 1)) = witt_lift_matrix_condition E.w.W (exi_114 (F.X.exists_residue_specialization j) (coefficient_bound_of_algebraic_independence F sec_103)) := by
        refine valuation_matrix_eq_of_same_fibers (fun ω ω' hω => ?_) (fun ω ω' hω => ?_)
        · have h_loc_10146 : (F.X.exists_residue_specialization j ω, coefficient_bound_of_algebraic_independence F sec_103 ω) = (F.X.exists_residue_specialization j ω', coefficient_bound_of_algebraic_independence F sec_103 ω') := hω
          obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h_loc_10146
          refine (specialization_eq_of_relations F (j + 1) ω ω').2 fun c => (mod_pow_eq_iff_digits_eq_1 hP (j + 1) _ _).2 fun i hi => ?_
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact (mod_pow_eq_iff_digits_eq_1 hP j _ _).1 ((specialization_eq_of_relations F j ω ω').1 h1 c) i hi
          · exact (coordinate_eq_iff_digits_eq F sec_103 ω ω').1 h2 c
        · have hm := (specialization_eq_of_relations F (j + 1) ω ω').1 hω
          show (F.X.exists_residue_specialization j ω, coefficient_bound_of_algebraic_independence F sec_103 ω) = (F.X.exists_residue_specialization j ω', coefficient_bound_of_algebraic_independence F sec_103 ω')
          refine Prod.ext ((specialization_eq_of_relations F j ω ω').2 fun c => ?_) ((coordinate_eq_iff_digits_eq F sec_103 ω ω').2 fun c => ?_)
          · exact (mod_pow_eq_iff_digits_eq_1 hP j _ _).2 fun i hi => (mod_pow_eq_iff_digits_eq_1 hP (j + 1) _ _).1 (hm c) i (by omega)
          · exact (mod_pow_eq_iff_digits_eq_1 hP (j + 1) _ _).1 (hm c) j (by omega)
      rw [component_mul_projection_apply, (independent_sum_and_orthogonality hI).1]
      exact h.box _ (ih (by omega)) _ (hD sec_103)
  exact ⟨𝒦, h, fun j hj => key (j + 1) hj, hV, hA⟩

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1.NumberFieldGalois

end
