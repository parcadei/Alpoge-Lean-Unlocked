import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878
import P.ResidueFiniteness_M15170

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

theorem reindex_mul_1 {Γ : Type} (g h : configuration_permutation_subgroup) (X : characteristic_locus → Γ) : prime_power_lift_condition_reindex (g * h * g⁻¹) (prime_power_lift_condition_reindex g X) = prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex h X) := by
  funext ω
  show X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

theorem nnreal_log_bound_2 : finite_residue_of_submodule_limits := by
  intro logarithmic_bound_data A d n ι _ _ S dep F z g y e p p' m hloc hoff h_loc_20222
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_arg_5194, h_arg_9680, h_arg_876, -⟩ := logarithmic_bound_data.var
  obtain ⟨B, hB, hP⟩ := h_loc_20222
  refine ⟨B, hB, fun P h_loc_19122 h_loc_24806 E hE => ?_⟩
  have h_loc_2252 := h_arg_5194 _ (permute_configuration g F) (G.exists_fraction_of_adjoin_eq dep z F) _ p p' (h_arg_9680 _ F E p hE hloc g) hoff
  let Φ := weight_coordinate_add_hom (dep := dep) (N := (P : ℕ) ^ n) (fun _ => 1) (fun l => ((-z l : ℤ) : ZMod ((P : ℕ) ^ n)))
  have hΦ : Function.Surjective Φ := zmod_affine_map_surjective _ _ fun _ => isUnit_one
  have hcast : ∀ ω, Φ (fun α => ((G.exists_fraction_of_adjoin_eq dep z F α ω : ℤ) : ZMod ((P : ℕ) ^ n))) =
      fun α => ((F α ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω
    funext α
    rcases α with ⟨β, _ | _⟩
    · show (((F (β, false) + z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) • F (β, true)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) +
          ((-z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℤ) : ZMod ((P : ℕ) ^ n)) * ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n)) =
        ((F (β, false) ω : ℤ) : ZMod ((P : ℕ) ^ n))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    · show (1 : ZMod ((P : ℕ) ^ n)) * ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n)) = ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n))
      exact one_mul _
  obtain ⟨w, hw, hd⟩ := hP P h_loc_19122 h_loc_24806 _ (h_arg_876 _ (G.exists_fraction_of_adjoin_eq dep z F) (fun α => prime_power_lift_condition_reindex g (E α)) (p + p') F Φ h_loc_2252 hΦ hcast)
  refine ⟨g⁻¹ • w, fun h hh => ?_, ?_⟩
  · have hk : (g * h * g⁻¹) • w = w := by
      refine hw _ fun β => ?_
      funext ω
      show Φ (fun α => prime_power_lift_condition_reindex g (E α) ((g * h * g⁻¹).1.symm ω)) β = Φ (fun α => prime_power_lift_condition_reindex g (E α) ω) β
      refine congrArg (fun v => Φ v β) (funext fun α => ?_)
      exact congrFun ((reindex_mul_1 g h (E α)).trans (congrArg (prime_power_lift_condition_reindex g) (hh α))) ω
    rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
  · rw [show A.map_105 P (g⁻¹ • y) = g⁻¹ • A.map_105 P y from DenseRationalPlaceSystem.residue_map_permute P g⁻¹ y, _root_.dist_smul]
    exact hd

end w_arith.E.RationalUltrascale
