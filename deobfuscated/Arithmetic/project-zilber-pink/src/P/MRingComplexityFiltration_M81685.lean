module

public import P.IsAlgebraicOfMemAdjoin_M49428

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

@[ext] structure Mri_100 (L : Type*) [CompleteValuedLattice L] where
  step : ℝ → L
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  integrable_of_antitone : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
  integral_difference_integrable : IntegrableOn (fun a => a * (paired_integrals_eq_diagonal L - val (step a))) (Set.Iio 0)

structure IsCompleteFiltration {L : Type*} [CompleteValuedLattice L] (step : ℝ → L) : Prop where
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  integrable_of_antitone : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
  integral_difference_integrable : IntegrableOn (fun a => a * (paired_integrals_eq_diagonal L - val (step a))) (Set.Iio 0)

namespace Mri_100
variable {L : Type*} [CompleteValuedLattice L]
@[reducible] def reindex_bounded_family (s : ℝ → L) (h : IsCompleteFiltration s) : Mri_100 L :=
  ⟨s, h.anti, h.left, h.top, h.bot, h.integrable_of_antitone, h.integral_difference_integrable⟩
theorem step_is_complete_filtration (x : Mri_100 L) : IsCompleteFiltration x.step :=
  ⟨x.anti, x.left, x.top, x.bot, x.integrable_of_antitone, x.integral_difference_integrable⟩
def exists_monic_annihilator_of_commute (x y : Mri_100 L) (r : ℝ) : ℝ := ∫ a, Con_101.rel (x.step a) (y.step (a - r))
def filtration_pairing_1 (x y : Mri_100 L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (exists_monic_annihilator_of_commute x y r + exists_monic_annihilator_of_commute y x r))
end Mri_100

end Ari_102
