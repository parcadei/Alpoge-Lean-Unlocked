module

public import P.CoefficientBoundOfAlgebraicIndependenc_M20006
public import P.SpecializationEqOfRelations_M26815
public import P.PairingIncrementsNonneg_M34854

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1.GaloisSubfields
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

theorem card_eq_of_same_uniform_fibers {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (int_109 : siegel_uniformization_1 Z)
    (hZ' : siegel_uniformization_1 Z') (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') [Nonempty Γ] : Fintype.card Γ = Fintype.card Δ := by
  obtain ⟨h_loc_16306, -⟩ := int_109.surjective (Classical.arbitrary Γ)
  have e1 := int_109.2 (Z h_loc_16306)
  have e2 := hZ'.2 (Z' h_loc_16306)
  have ev : (fun ω => Z ω = Z h_loc_16306) = fun ω => Z' ω = Z' h_loc_16306 := funext fun ω => propext (h ω h_loc_16306)
  rw [ev, e2] at e1
  have hΓ : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have hΔ : (0 : ℝ) < Fintype.card Δ := by
    have : Nonempty Δ := ⟨Z' h_loc_16306⟩
    exact_mod_cast Fintype.card_pos
  have := e1
  rw [one_div, one_div, inv_inj] at this
  exact_mod_cast this.symm

theorem siegel_uniformization_of_same_fibers_1 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (int_109 : siegel_uniformization_1 Z)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') (hc : Fintype.card Γ = Fintype.card Δ) : siegel_uniformization_1 Z' := by
  classical
  let e := Fintype.equivOfCardEq hc
  refine siegel_uniformization_1.siegel_uniformization_of_ker_eq (FiniteMeasureModels.siegel_uniformization_comp_equiv int_109 e) fun ω ω' => ?_
  rw [e.injective.eq_iff]
  exact h ω ω'

theorem independent_family_cone_estimate {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : BlowupSequenceOpenCover L} {Γ : ℕ → Type}
    [∀ i, Fintype (Γ i)] (Y : ∀ i, characteristic_locus → Γ i) {n : ℕ} (hU : siegel_uniformization_1 fun ω (i : Fin n) => Y i ω)
    {𝒦 : Set E.w.W.M.F} (h : AdditivePairingCone 𝒦) (hm : ∀ i < n, witt_lift_matrix_condition E.w.W (Y i) ∈ 𝒦) :
    ∀ k ≤ n, witt_lift_matrix_condition E.w.W (fun ω (i : Fin k) => Y i ω) = prime_power_fiber_scaling_finset_sum (Finset.range k) fun i => witt_lift_matrix_condition E.w.W (Y i) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    rw [Finset.range_zero, PrimeAverages.sum_character_empty, ← valuation_matrix_const (W := E.w.W) ()]
    exact valuation_matrix_eq_of_same_fibers (fun _ _ _ => funext fun i => i.elim0) fun _ _ _ => rfl
  | succ k ih =>
    intro hk
    have analytic_bound_of_normalizer_reduction : k < n := hk
    let a : Fin n := ⟨k, analytic_bound_of_normalizer_reduction⟩
    have hs := FiniteMeasureModels.siegel_uniformization_comp_equiv hU (Equiv.piSplitAt a fun i : Fin n => Γ i)
    obtain ⟨-, -, hI⟩ := (uniform_pair_iff (E := Y k) (E' := fun ω (j : {j : Fin n // j ≠ a}) => Y j ω)).1 hs
    have hI' : Ari_102.PrimeLocalAnalysis.Indep (Y k) (fun ω (i : Fin k) => Y i ω) := by
      refine hI.mono (fun ω ω' e => e) fun ω ω' e => funext fun i => ?_
      have := congrFun e ⟨⟨i, by omega⟩, fun h' => by
        have := congrArg Fin.val h'
        simp [a] at this
        omega⟩
      exact this
    have component_mul_projection_apply : witt_lift_matrix_condition E.w.W (fun ω (i : Fin (k + 1)) => Y i ω) =
        witt_lift_matrix_condition E.w.W (exi_114 (Y k) (fun ω (i : Fin k) => Y i ω)) := by
      refine valuation_matrix_eq_of_same_fibers (fun ω ω' e => ?_) (fun ω ω' e => ?_)
      · have e' : (Y k ω, fun i : Fin k => Y i ω) = (Y k ω', fun i : Fin k => Y i ω') := e
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e'
        funext i
        obtain ⟨i, mul_vec_mem_kernel⟩ := i
        rcases Nat.lt_succ_iff_lt_or_eq.1 mul_vec_mem_kernel with hi | hi
        · exact congrFun e2 ⟨i, hi⟩
        · subst hi
          exact e1
      · show (Y k ω, fun i : Fin k => Y i ω) = (Y k ω', fun i : Fin k => Y i ω')
        refine Prod.ext ?_ (funext fun i => ?_)
        · exact congrFun e ⟨k, by omega⟩
        · exact congrFun e ⟨i, by omega⟩
    rw [component_mul_projection_apply, (independent_sum_and_orthogonality hI').1, Finset.range_add_one, FiniteEnumeration.uniformized_polar_family_bound h Finset.notMem_range_self
      fun i hi => hm i (by simp at hi; omega), ih (by omega)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : BlowupSequenceOpenCover L}

theorem galois_weight_observable_bound (F : E.WeightSequenceData) {m : ℕ} (C : characteristic_locus → Fin m)
    (hU : siegel_uniformization_1 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : observable_relation C (fun ω => (F.X.V ω, F.X.A ω)))
    (h_le_2823 : observable_relation (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    ∃ 𝒦 : Set E.w.W.M.F, AdditivePairingCone 𝒦 ∧ (∀ i < F.S.r, witt_lift_matrix_condition E.w.W (F.X.δ i) ∈ 𝒦) ∧
      (∀ i < F.S.r, witt_lift_matrix_condition E.w.W (F.X.H i) ∈ 𝒦) ∧ witt_lift_matrix_condition E.w.W C ∈ 𝒦 ∧
      (∀ j < F.S.r, witt_lift_matrix_condition E.w.W (fun ω => (F.X.δ j ω, F.X.H j ω)) = witt_lift_matrix_condition E.w.W (F.X.δ j) ⊞₂ witt_lift_matrix_condition E.w.W (F.X.H j)) ∧
      ∀ j < F.S.r, witt_lift_matrix_condition E.w.W (fun ω => ((fun i : Fin (j + 1) => F.X.δ i ω), ((fun i : Fin F.S.r => F.X.H i ω), C ω))) =
        prime_power_fiber_scaling_finset_sum (Finset.range (j + 1)) (fun i => witt_lift_matrix_condition E.w.W (F.X.δ i)) ⊞₂
          (prime_power_fiber_scaling_finset_sum (Finset.range F.S.r) (fun i => witt_lift_matrix_condition E.w.W (F.X.H i)) ⊞₂ witt_lift_matrix_condition E.w.W C) := by
  classical
  obtain ⟨eventually_eq_of_equal_invariants, hr⟩ : ∃ eventually_eq_of_equal_invariants, F.S.r = eventually_eq_of_equal_invariants + 1 := ⟨F.S.r - 1, by have := F.S.one_le_rank; omega⟩
  have hj0 : eventually_eq_of_equal_invariants < F.S.r := by omega
  have u1 : siegel_uniformization_1 (fun ω => (F.X.exists_residue_specialization (eventually_eq_of_equal_invariants + 1) ω, F.X.V ω, F.X.A ω)) := by
    refine siegel_uniformization_of_same_fibers_1 (Local_1.ResidueConfigurations_1.BasedComparisonFamily.uniform_residue_triple F.X) (fun ω ω' => ?_) ?_
    · simp only [Prod.mk.injEq]
      rw [NumberFieldGalois.specialization_eq_of_relations, NumberFieldGalois.specialization_eq_of_relations]
      exact and_congr (forall_congr' fun c => by rw [hr]) Iff.rfl
    · simp only [Fintype.card_prod]
      congr 1
      simp only [Fintype.card_fun, ZMod.card, hr]
  have mem_subfield_of_algebraic_sequence : siegel_uniformization_1 (fun ω => ((fun i : Fin (eventually_eq_of_equal_invariants + 1) => F.X.δ i ω), F.X.V ω, F.X.A ω)) := by
    refine siegel_uniformization_of_same_fibers_1 u1 (fun ω ω' => ⟨fun e => Local_1.ResidueConfigurations_1.CommonMeasureFamily.digits_to_residue_triple F.X eventually_eq_of_equal_invariants hj0 ω ω' e,
      fun e => Local_1.ResidueConfigurations_1.CommonMeasureFamily.residue_triple_to_digits F.X eventually_eq_of_equal_invariants hj0 ω ω' e⟩) ?_
    simp only [Fintype.card_prod]
    congr 1
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← pow_mul, ← pow_mul, mul_comm]
  have h_loc_22182 : siegel_uniformization_1 (fun ω => (F.X.V ω, F.X.A ω)) :=
    ((uniform_pair_iff (E := F.X.exists_residue_specialization (eventually_eq_of_equal_invariants + 1)) (E' := fun ω => (F.X.V ω, F.X.A ω))).1 u1).2.1
  have exists_det_difference_representation : ∀ ω ω', (F.X.V ω, F.X.A ω) = (F.X.V ω', F.X.A ω') ↔
      ((fun j : Fin F.S.r => F.X.H j ω), C ω) = ((fun j : Fin F.S.r => F.X.H j ω'), C ω') :=
    fun ω ω' => ⟨fun e => Prod.ext (Local_1.ResidueConfigurations_1.invariant_pair_family.observable_coordinates_of_pair F.X ω ω' e) (hC ω ω' e),
      fun e => h_le_2823 ω ω' e⟩
  have hcard := card_eq_of_same_uniform_fibers h_loc_22182 hU exists_det_difference_representation
  have triple_sub_one_mul_eq_zero : siegel_uniformization_1 (fun ω => ((fun i : Fin (eventually_eq_of_equal_invariants + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))) := by
    refine siegel_uniformization_of_same_fibers_1 mem_subfield_of_algebraic_sequence (fun ω ω' => ⟨fun e => ?_, fun e => ?_⟩) ?_
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact Prod.ext e1 ((exists_det_difference_representation ω ω').1 e2)
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact Prod.ext e1 ((exists_det_difference_representation ω ω').2 e2)
    · simp only [Fintype.card_prod] at hcard ⊢
      rw [hcard]
  let Γ : Option (Fin (eventually_eq_of_equal_invariants + 1) ⊕ Fin F.S.r) → Type := fun o => match o with
    | none => Fin m
    | some (Sum.inl _) => mem_of_coordinate_extension E.w.D F.S.P
    | some (Sum.inr j) => mem_of_coordinate_extension E.w.D (F.S.residue_specialization_index j)
  have : ∀ o, Fintype (Γ o) := fun o => match o with
    | none => inferInstanceAs (Fintype (Fin m))
    | some (Sum.inl _) => inferInstanceAs (Fintype (mem_of_coordinate_extension E.w.D F.S.P))
    | some (Sum.inr j) => inferInstanceAs (Fintype (mem_of_coordinate_extension E.w.D (F.S.residue_specialization_index j)))
  let X : ∀ o, characteristic_locus → Γ o := fun o => match o with
    | none => C
    | some (Sum.inl i) => F.X.δ i
    | some (Sum.inr j) => F.X.H j
  let e2 : ((Fin (eventually_eq_of_equal_invariants + 1) → mem_of_coordinate_extension E.w.D F.S.P) × ((j : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.residue_specialization_index j)) × Fin m) ≃
      ∀ o, Γ o :=
    { toFun := fun t o => match o with
        | none => t.2.2
        | some (Sum.inl i) => t.1 i
        | some (Sum.inr j) => t.2.1 j
      invFun := fun g => (fun i => g (some (Sum.inl i)), fun j => g (some (Sum.inr j)), g none)
      left_inv := fun t => rfl
      right_inv := fun g => by funext o; rcases o with _ | i | j <;> rfl }
  have hX : siegel_uniformization_1 (fun ω o => X o ω) := by
    have h2 := FiniteMeasureModels.siegel_uniformization_comp_equiv triple_sub_one_mul_eq_zero e2
    convert h2 using 1
    funext ω o
    rcases o with _ | i | j <;> rfl
  obtain ⟨𝒦, h, hmem⟩ := FieldMeasureDecomposition.exists_additive_set_containing_valuations (E := E) hX
  have h_loc_18390 : ∀ i < eventually_eq_of_equal_invariants + 1, witt_lift_matrix_condition E.w.W (F.X.δ i) ∈ 𝒦 := fun i hi => hmem (some (Sum.inl ⟨i, hi⟩))
  have h_loc_10250 : ∀ i < F.S.r, witt_lift_matrix_condition E.w.W (F.X.H i) ∈ 𝒦 := fun i hi => hmem (some (Sum.inr ⟨i, hi⟩))
  have mem_of_coeff_mem : witt_lift_matrix_condition E.w.W C ∈ 𝒦 := hmem none
  obtain ⟨h_le_4667, -, hI⟩ := (uniform_pair_iff (E := fun ω (i : Fin (eventually_eq_of_equal_invariants + 1)) => F.X.δ i ω)
    (E' := fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))).1 triple_sub_one_mul_eq_zero
  obtain ⟨h_loc_19585, -, h_arg_4144⟩ := (uniform_pair_iff (E := fun ω (j : Fin F.S.r) => F.X.H j ω) (E' := C)).1 hU
  have h_loc_393 := independent_family_cone_estimate (E := E) (fun i => F.X.δ i) h_le_4667 h h_loc_18390
  have h_loc_20596 := independent_family_cone_estimate (E := E) (fun i => F.X.H i) h_loc_19585 h h_loc_10250
  refine ⟨𝒦, h, fun i hi => h_loc_18390 i (by omega), h_loc_10250, mem_of_coeff_mem, fun j hj => ?_, fun j hj => ?_⟩
  · have hI1 : Ari_102.PrimeLocalAnalysis.Indep (F.X.δ j) (F.X.H j) :=
      hI.mono (fun ω ω' e => congrFun e ⟨j, by omega⟩) (fun ω ω' e => congrFun (Prod.ext_iff.1 e).1 ⟨j, hj⟩)
    exact (independent_sum_and_orthogonality hI1).1
  · have hI2 : Ari_102.PrimeLocalAnalysis.Indep (fun ω (i : Fin (j + 1)) => F.X.δ i ω)
        (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) :=
      hI.mono (fun ω ω' e => funext fun i => congrFun e ⟨i, by omega⟩) (fun ω ω' e => e)
    refine ((independent_sum_and_orthogonality hI2).1).trans ?_
    rw [h_loc_393 (j + 1) (by omega)]
    congr 1
    refine ((independent_sum_and_orthogonality h_arg_4144).1).trans ?_
    rw [h_loc_20596 F.S.r le_rfl]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1.GaloisSubfields

end
