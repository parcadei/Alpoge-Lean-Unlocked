import P.AdmissiblePairOfWeightNonpos_M74285

noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis

theorem prime_residue_condition_holds_3 : admissible_pair_residue_condition := by
  intro Γ Δ Θ T Z E h hE
  obtain ⟨I, hI⟩ := (h.1.exi_114 h.2.1).exi_114 hE
  have polynomial_bound_transform : DependsOn T (I : Set prime_measure_index) := fun _ _ e => congrArg (fun x => x.1.1) (hI e)
  have hermitian_coordinate_derivation : DependsOn Z (I : Set prime_measure_index) := fun _ _ e => congrArg (fun x => x.1.2) (hI e)
  have h_loc_1856 : DependsOn (exi_114 E T) (I : Set prime_measure_index) := fun _ _ e =>
    Prod.ext (congrArg Prod.snd (hI e)) (congrArg (fun x => x.1.1) (hI e))
  obtain ⟨σ, I', scaled_box_comparison, hσ⟩ := exists_disjoint_translate I ∅
  have h_loc_14154 : DependsOn (prime_power_lift_condition_reindex σ Z) (I' : Set prime_measure_index) := by
    simpa using hσ.depends_on_residue_reindex (Finset.disjoint_empty_left _) (Z := Z) (by simpa using hermitian_coordinate_derivation)
  have disjoint_span_image_1 : Disjoint I I' := (scaled_box_comparison.mono_right Finset.subset_union_left).symm
  have law : residue_families_compatible (exi_114 T (prime_power_lift_condition_reindex σ Z)) (exi_114 T Z) :=
    FiniteMeasureModels.joint_law_eq_of_uniform_indep (indep_of_disjoint_supports polynomial_bound_transform h_loc_14154 disjoint_span_image_1) h (fun _ => rfl)
      (FiniteMeasureModels.residue_compatible_of_local h.2.1 σ)
  obtain ⟨g, hg⟩ := conj' (h.1.exi_114 (h.2.1.prime_power_lift_condition_reindex σ)) (h.1.exi_114 h.2.1) law
  have hT : prime_power_lift_condition_reindex g T = T := congrArg (fun W ω => (W ω).1) hg
  have int_109 : prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex σ Z) = Z := congrArg (fun W ω => (W ω).2) hg
  refine ⟨g, hT, ?_⟩
  have key := (indep_of_disjoint_supports h_loc_1856 h_loc_14154 disjoint_span_image_1).prime_power_lift_condition_reindex g
  rwa [show prime_power_lift_condition_reindex g (exi_114 E T) = exi_114 (prime_power_lift_condition_reindex g E) (prime_power_lift_condition_reindex g T) from rfl, hT, int_109] at key

end w_arith.E.PrimePowerResidues
