import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {N : ℕ}

def weight_coordinate_add_hom (u c : ι → ZMod N) : (NormalizedWeightCoordinates dep → ZMod N) →+ (NormalizedWeightCoordinates dep → ZMod N) where
  toFun v := fun
    | (β, false) => v (β, false) + c (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * v (β, true)
    | (β, true) => u (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * v (β, true)
  map_zero' := by
    funext α; rcases α with ⟨β, _ | _⟩ <;> simp
  map_add' v w := by
    funext α; rcases α with ⟨β, _ | _⟩ <;> simp <;> ring

theorem zmod_affine_map_surjective (u c : ι → ZMod N) (hu : ∀ l, IsUnit (u l)) :
    Function.Surjective (weight_coordinate_add_hom (dep := dep) u c) := by
  intro w
  let x : FilteredNilpotentGenerators dep → ZMod N := fun β => ((hu (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)
  refine ⟨fun
    | (β, false) => w (β, false) - c (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * x β
    | (β, true) => x β, ?_⟩
  funext α
  rcases α with ⟨β, _ | _⟩
  · show w (β, false) - c (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * x β + c (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * x β = w (β, false)
    ring
  · show u (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * (((hu (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)) = w (β, true)
    have h := Units.mul_inv_cancel_left (hu (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).unit (w (β, true))
    rw [IsUnit.unit_spec] at h
    exact h

theorem shear_residue_pair_eq (q : ℕ) (InvolutionPreservingRepresentation : ι → ℕ) (z : ι → ℤ) (E : NormalizedWeightCoordinates dep → characteristic_locus → ZMod N) (ω : characteristic_locus) :
    (fun α => shear_residue_pair q InvolutionPreservingRepresentation z E α ω) =
      weight_coordinate_add_hom (fun l => (q : ZMod N) ^ InvolutionPreservingRepresentation l) (fun l => (z l : ZMod N)) (fun α => E α ω) := by
  funext α; rcases α with ⟨β, _ | _⟩ <;> rfl

theorem residue_finiteness_1 : disjoint_index_blocks_core_hypothesis := by
  intro _ ι _ _ dep N q _ InvolutionPreservingRepresentation z E hq
  refine ⟨fun hE => ?_, fun y hy => ?_⟩
  · have hs := zmod_affine_map_surjective (dep := dep) (fun l => (q : ZMod N) ^ InvolutionPreservingRepresentation l) (fun l => (z l : ZMod N))
      (fun l => hq.pow _)
    have := hE.comp (PrimeLocalAnalysis.prime_condition_of_surjective _ hs)
    convert this using 1
    funext ω
    exact shear_residue_pair_eq q InvolutionPreservingRepresentation z E ω
  · funext α
    rcases α with ⟨β, _ | _⟩
    · funext ω
      show E (β, false) ω + ((0 : ι → ℤ) (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ZMod N) * E (β, true) ω +
          y (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * ((q : ZMod N) ^ InvolutionPreservingRepresentation (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * E (β, true) ω) =
        E (β, false) ω + (z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ZMod N) * E (β, true) ω
      rw [← hy]; simp; ring
    · rfl

end Frame

end w_arith.E.RationalUltrascale
