module

public import P.PairingIncrementsNonneg_M34854
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1.BasedComparisonFamily

open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1

variable {S : rational_scale_bound} {D : Type} [Fintype D] [DecidableEq D] (L : invariant_pair_family S D)

theorem uniform_residue_triple : siegel_uniformization_1 fun ω => (L.exists_residue_specialization S.r ω, L.V ω, L.A ω) := by
  have hdvd : S.P ^ S.r ∣ S.Ω := ⟨S.w, rfl⟩
  let g : ZMod S.Ω →+* ZMod (S.P ^ S.r) := ZMod.castHom hdvd (ZMod (S.P ^ S.r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let fueter_polya_count : mem_of_coordinate_extension D S.Ω →+ mem_of_coordinate_extension D (S.P ^ S.r) := AddMonoidHom.compLeft g.toAddMonoidHom D
  have h_mem_12 : Function.Surjective fueter_polya_count := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f : mem_of_coordinate_extension D S.Ω × mem_of_coordinate_extension D S.weighted_residue_transform × ((j : Fin S.r) → mem_of_coordinate_extension D (S.N (j + 1))) × (Fin S.r → mem_of_coordinate_extension D S.nilpotent_period_map_det_norm_criterion) →+
      mem_of_coordinate_extension D (S.P ^ S.r) × mem_of_coordinate_extension D S.weighted_residue_transform × ((j : Fin S.r) → mem_of_coordinate_extension D (S.N (j + 1))) :=
    fueter_polya_count.prodMap ((AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _))
  have hf : Function.Surjective f := by
    rintro ⟨y, v, a⟩
    obtain ⟨x, hx⟩ := h_mem_12 y
    exact ⟨(x, v, a, 0), by simp [f, hx]⟩
  have h := siegel_uniformization_1.comp L.eventually_norm_sub_fderiv_le_second_variable (prime_condition_of_surjective f hf)
  convert h using 1
  funext ω
  simp [f, fueter_polya_count, g, invariant_pair_family.exists_residue_specialization]
  funext c
  show ((L.indexed_characteristic_locus ω c).val : ZMod (S.P ^ S.r)) = ZMod.cast (L.indexed_characteristic_locus ω c)
  rw [ZMod.cast_eq_val]

end ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1.BasedComparisonFamily
