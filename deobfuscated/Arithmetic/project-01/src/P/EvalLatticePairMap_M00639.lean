import P.WittWeightMatrix_M64578

noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition Ari_102.Pri_101.PolynomialElimination_2 w_arith.E.ConstantFamily_1 w_arith.AllDegreesForm_1

private theorem eval_lattice_pair_map {L L' α : Type} [Lattice L] [Lattice L'] (T : L → L')
    (hsup : ∀ a b, T (a ⊔ b) = T a ⊔ T b) (hinf : ∀ a b, T (a ⊓ b) = T a ⊓ T b) (f : α → L) (x : BoundedLatticePairs α) :
    (x.eval fun a => T (f a)) = T (x.eval f) := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp only [BoundedLatticePairs.eval, ih, ih', hsup]
  | inf x y ih ih' => simp only [BoundedLatticePairs.eval, ih, ih', hinf]

theorem prime_modular_of_residue_field (h : prime_residue_field_condition_2) : weighted_residue_eval_valuation_eq := by
  intro p _ _ W n ζ ξ κ l ι _ _ dep E E' σ x hc hE hle_121
  obtain ⟨g, hg⟩ := PrimeLocalAnalysis.PrimeIndexedMeasures.exists_disjoint_reindexing hE hle_121
  have h_loc_13821 : (fun α => prime_power_lift_condition_reindex g (E α)) = E' :=
    funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  have atom : ∀ a : G.WeightedResidueData dep (ι → witt_vector_ring p), weighted_residue_subobject ξ E' (witt_coordinate_pairing dep) σ a =
      (W.act.hom g).app Unit (weighted_residue_subobject ξ E (witt_coordinate_pairing dep) σ a) := by
    intro a
    have frame : IntegralDifferentialBasis (Matrix.of (G.exists_fraction_of_adjoin_eq dep a.y (witt_coordinate_pairing dep))) := (h p dep a.y (witt_coordinate_pairing dep)).1
    simp only [weighted_residue_subobject]
    rw [← h_loc_13821, ← hc.exists_nonsingular_derivative_matrix.modular_action_equivariance E _ _ g hE frame]
    rfl
  have word : x.eval (weighted_residue_subobject ξ E' (witt_coordinate_pairing dep) σ) =
      (W.act.hom g).app Unit (x.eval (weighted_residue_subobject ξ E (witt_coordinate_pairing dep) σ)) := by
    rw [← eval_lattice_pair_map _ (map_sup _) (map_inf _)]
    exact congrArg (fun f => x.eval f) (funext atom)
  rw [word]
  exact (W.ratio_multiplier_eq g Unit _).symm

end w_arith.AllDegreesForm_1.CMFieldProperties_1
