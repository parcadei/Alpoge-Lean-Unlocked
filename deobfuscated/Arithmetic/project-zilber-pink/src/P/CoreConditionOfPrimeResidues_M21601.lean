import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

theorem prime_is_unit_mod_distinct_prime_power {P q : Nat.Primes} (h : P ≠ q) (n : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ n))) := by
  refine (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right n ((Nat.coprime_primes q.2 P.2).2 ?_))
  exact fun e => h (Subtype.ext e.symm)

theorem core_condition_of_prime_residues : core_uniqueness := by
  intro _ hframe A d n ι _ _ K dep τ a
  refine ⟨fun z s t b => ?_, fun U x hU => ?_⟩
  · intro P hP h_loc_3991 E hE h hh
    have hF := (hframe ((P : ℕ) ^ n) a.q a.InvolutionPreservingRepresentation z E (prime_is_unit_mod_distinct_prime_power h_loc_3991 n)).1 hE
    obtain ⟨κ₁, l, hz⟩ := (K.S.exact P hP).zeta
    have hfix : (fun α => prime_power_lift_condition_reindex h (shear_residue_pair a.q a.InvolutionPreservingRepresentation z E α)) = shear_residue_pair a.q a.InvolutionPreservingRepresentation z E := by
      funext α
      rcases α with ⟨β, _ | _⟩
      · funext ω
        show prime_power_lift_condition_reindex h (E (β, false)) ω + ((z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℤ) : ZMod ((P : ℕ) ^ n)) * prime_power_lift_condition_reindex h (E (β, true)) ω =
          E (β, false) ω + ((z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℤ) : ZMod ((P : ℕ) ^ n)) * E (β, true) ω
        rw [hh, hh]
      · funext ω
        show ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) ^ a.InvolutionPreservingRepresentation (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * prime_power_lift_condition_reindex h (E (β, true)) ω =
          ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) ^ a.InvolutionPreservingRepresentation (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * E (β, true) ω
        rw [hh]
    show ((A.res P).act.hom h).app Unit ((K.S.ζ' P (shear_residue_pair a.q a.InvolutionPreservingRepresentation z E) (G.wt dep s t)).step b) =
      (K.S.ζ' P (shear_residue_pair a.q a.InvolutionPreservingRepresentation z E) (G.wt dep s t)).step b
    rw [← NormalizedMeasureAction.action_step, ← NormalizedMeasureAction.smul_eq_left_mul_matrix, hz.modular_action_equivariance _ _ h hF, hfix]
  · intro P hP h_loc_3991 E hE h hh
    induction x with
    | atom i => exact hU i P hP h_loc_3991 E hE h hh
    | sup x y ihx ihy =>
      show ((A.res P).act.hom h).app Unit (x.eval _ ⊔ y.eval _) = x.eval _ ⊔ y.eval _
      rw [int_102.Hom.app_sup, ihx, ihy]
    | inf x y ihx ihy =>
      show ((A.res P).act.hom h).app Unit (x.eval _ ⊓ y.eval _) = x.eval _ ⊓ y.eval _
      rw [int_102.Hom.app_inf, ihx, ihy]

end w_arith.E.RationalUltrascale
