import P.SpecializationComparison_M48759
import P.CommutingSpanInvolutionBound_M23979
import P.AffineLieMorphism_M43739

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module
noncomputable section
namespace finite_place_sum.ControlledFiberMap

variable {K M L : Equ_100} [NumberField K] [NumberField M] [NumberField L] {A : Abe_100 K} {e : Alg_100 →+* ℂ}
  {ε : ℚ → Alg_100} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type (Fin g)}

theorem exists_normal_subgroup_index_le_factorial {G C : Type} [Group G] [AddCommGroup C] (w : G →* AddMonoid.End C) {N c : ℕ}
    (f : {y : C | N • y = 0}.Finite) (h : {y : C | N • y = 0}.ncard ≤ c) : ∃ H : Subgroup G,
      H.Normal ∧ H.index ≠ 0 ∧ H.index ≤ c.factorial ∧ ∀ γ, γ ∈ H ↔ ∀ y, N • y = 0 → w γ y = y := by
  let S := {y : C | N • y = 0}
  have := f.fintype
  let a : G →* Function.End S :=
    { toFun γ y := ⟨w γ y, show N • _ = 0 by rw [← map_nsmul, show N • y.1 = 0 from y.2, map_zero]⟩
      map_one' := funext fun y => Subtype.ext (DFunLike.congr_fun w.map_one y.1)
      map_mul' γ δ := funext fun y => Subtype.ext (DFunLike.congr_fun (w.map_mul γ δ) y.1) }
  have k := Subgroup.index_ker a.toHomPerm
  refine ⟨a.toHomPerm.ker, inferInstance, k ▸ Nat.card_pos.ne', k ▸ (Subgroup.card_le_card_group _).trans
    (Nat.card_perm.trans_le (Nat.factorial_le h)), fun γ => ⟨fun q y o =>
      (congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.1 q) (⟨y, o⟩ : S)) :), fun q => Equiv.ext fun y =>
        Subtype.ext (q _ y.2)⟩⟩

theorem translated_threshold_of_frobenius {A : Eff_100.Abe_100 K} {m : ℕ}
    (h : ∀ (w : Eff_100.Pad_200 K) (E : Eff_100.TaggedMatrixPreservation w), m < E.p → Eff_100.iterated_derivative_bound A w) :
    action_order_condition (fun (γ : compatible_group_actions K) (P : PairedCoreHypotheses.TranslatedThresholdFamily (commuting_span_involution_bound A)) => γ • P) m := by
  intro p _ i γ lt f N y n z
  let E : TaggedMatrixPreservation (Int_102.pol_102 (i.comp (algebraMap K Alg_100))) := ⟨p, i, fun _ => Iff.rfl⟩
  exact h _ ⟨p, i, E.above⟩ lt γ ⟨⟨p, i, E.above⟩, f⟩ N y
    (fun c => n (Int.natCast_dvd_natCast.1 ((E.sub_is_relative_derivation_iff N).1 c))) z

end finite_place_sum.ControlledFiberMap

end
