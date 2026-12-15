module

public import P.ExistsAnnihilatorModPrincipal_M91504
import P.ExistsUniformAffineRelationBound_M42479
import P.ObservableRelationPrimePowerZeroOne_M72875
import P.PrimePowerLiftConditionReindex_M74183
import P.DifferentialCoverTransform_M59972
import P.ResidueMapPreservesInvariants_M93060

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.WittFiberMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def lift_slice_residue (E : BlowupSequenceOpenCover L) (r : ℕ) (a : ZMod (E.P ^ r)) (h : ZMod (E.slice_count r)) : ZMod E.top :=
  ((a.val + E.P ^ r * h.val : ℕ) : ZMod E.top)

theorem val_combine_slice (E : BlowupSequenceOpenCover L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) [NeZero (E.P ^ r)]
    (a : ZMod (E.P ^ r)) (h : ZMod (E.slice_count r)) :
    (lift_slice_residue E r a h).val = a.val + E.P ^ r * h.val := by
  have htop : E.P ^ r * E.slice_count r = E.top := by
    simp only [BlowupSequenceOpenCover.slice_count, BlowupSequenceOpenCover.top]; rw [← pow_add, Nat.add_sub_cancel' hr]
  have ha := ZMod.val_lt a
  have hh := ZMod.val_lt h
  have hlt : a.val + E.P ^ r * h.val < E.top := by
    rw [← htop]
    have : E.P ^ r * h.val + E.P ^ r ≤ E.P ^ r * E.slice_count r := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hh
    omega
  unfold lift_slice_residue
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

theorem slice_encoding_injective (E : BlowupSequenceOpenCover L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) [NeZero (E.P ^ r)]
    {a a' : ZMod (E.P ^ r)} {h h' : ZMod (E.slice_count r)} (he : lift_slice_residue E r a h = lift_slice_residue E r a' h') :
    a = a' ∧ h = h' := by
  have wed_100 := congrArg ZMod.val he
  rw [val_combine_slice E hr, val_combine_slice E hr] at wed_100
  have h_le_7967 : 0 < E.P ^ r := Nat.pos_of_ne_zero (NeZero.ne _)
  have ha := ZMod.val_lt a
  have ha' := ZMod.val_lt a'
  have h1 : a.val = a'.val := by
    have := congrArg (· % E.P ^ r) wed_100
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at this
    exact this
  have h2 : h.val = h'.val := by
    have := congrArg (· / E.P ^ r) wed_100
    simp only [Nat.add_mul_div_left _ _ h_le_7967, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt ha', zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

theorem exists_residue_slice (E : BlowupSequenceOpenCover L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) [NeZero (E.P ^ r)]
    (z : ZMod E.top) : ∃ p : ZMod (E.P ^ r) × ZMod (E.slice_count r), lift_slice_residue E r p.1 p.2 = z := by
  have htop : E.P ^ r * E.slice_count r = E.top := by
    simp only [BlowupSequenceOpenCover.slice_count, BlowupSequenceOpenCover.top]; rw [← pow_add, Nat.add_sub_cancel' hr]
  have h_le_7967 : 0 < E.P ^ r := Nat.pos_of_ne_zero (NeZero.ne _)
  have hz := ZMod.val_lt z
  have height_ratio_le : z.val / E.P ^ r < E.slice_count r := by
    rw [Nat.div_lt_iff_lt_mul h_le_7967, mul_comm, htop]; exact hz
  refine ⟨(((z.val % E.P ^ r : ℕ) : ZMod (E.P ^ r)), ((z.val / E.P ^ r : ℕ) : ZMod (E.slice_count r))), ?_⟩
  apply ZMod.val_injective
  rw [val_combine_slice E hr, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, Nat.mod_eq_of_lt height_ratio_le,
    Nat.mod_add_div]

theorem binary_integral_basis_decomposition (E : BlowupSequenceOpenCover L) {ν : Type} [Fintype ν] [DecidableEq ν] (r : ℕ) (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Ê : ν → characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r)) {Γ : Type} [Fintype Γ] (V : characteristic_locus → Γ)
    (h : siegel_uniformization_1 (fun ω => ((fun i => Ê i ω), V ω))) :
    ∃ sequence_index_bound : ν → characteristic_locus → mem_of_coordinate_extension E.w.D E.top, siegel_uniformization_1 (fun ω => ((fun i => sequence_index_bound i ω), V ω)) ∧ ∀ i, E.exists_residue_specialization r (sequence_index_bound i) = Ê i := by
  classical
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  set analytic_ideal_condition_1 : characteristic_locus → (ν → mem_of_coordinate_extension E.w.D (E.P ^ r)) × Γ := fun ω => ((fun i => Ê i ω), V ω) with h_mem_1051
  obtain ⟨H, hH, hind⟩ := EquivariantArithmeticFamily.exists_independent_uniformization (fun _ : Unit => analytic_ideal_condition_1) (fun _ => h.1)
    (ν × E.w.D → ZMod (E.slice_count r))
  have h_inj_21 : Ari_102.PrimeLocalAnalysis.Indep analytic_ideal_condition_1 H := Ari_102.PrimeLocalAnalysis.Indep.mono hind (fun ω ω' e => congrFun e ()) (ModularMeasure_3.random_variable_relation_refl H)
  have hU := ModularMeasure_3.uniformization_of_pair_transform h hH h_inj_21
  have hbij : Function.Bijective (fun p : ((ν → mem_of_coordinate_extension E.w.D (E.P ^ r)) × Γ) × (ν × E.w.D → ZMod (E.slice_count r)) =>
      (((fun i j => lift_slice_residue E r (p.1.1 i j) (p.2 (i, j))) : ν → mem_of_coordinate_extension E.w.D E.top), p.1.2)) := by
    constructor
    · rintro ⟨⟨a, v⟩, k⟩ ⟨⟨a', v'⟩, k'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨he1, rfl⟩ := he
      have hij : ∀ i j, a i j = a' i j ∧ k (i, j) = k' (i, j) := fun i j =>
        slice_encoding_injective E hr (congrFun (congrFun he1 i) j)
      exact Prod.ext (Prod.ext (funext fun i => funext fun j => (hij i j).1) rfl)
        (funext fun p => (hij p.1 p.2).2)
    · rintro ⟨x, v⟩
      refine ⟨⟨⟨fun i j => (exists_residue_slice E hr (x i j)).choose.1, v⟩,
        fun p => (exists_residue_slice E hr (x p.1 p.2)).choose.2⟩, ?_⟩
      simp only [Prod.mk.injEq, and_true]
      funext i j
      exact (exists_residue_slice E hr (x i j)).choose_spec
  refine ⟨fun i ω j => lift_slice_residue E r (Ê i ω j) (H ω (i, j)), ?_, fun i => ?_⟩
  · exact FiniteMeasureModels.siegel_uniformization_comp_equiv hU (Equiv.ofBijective _ hbij)
  · funext ω j
    have key : E.exists_residue_specialization r (fun ω j => lift_slice_residue E r (Ê i ω j) (H ω (i, j))) ω j =
        (((lift_slice_residue E r (Ê i ω j) (H ω (i, j))).val : ℤ) : ZMod (E.P ^ r)) := by
      simp only [BlowupSequenceOpenCover.exists_residue_specialization, basis_coordinates_mod, Quantitative_1.FlatUltrafilterModel.conjugate_integer_family, repr_lift_apply]
    rw [key, val_combine_slice E hr, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero, ZMod.natCast_zmod_val]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.WittFiberMeasure

end
