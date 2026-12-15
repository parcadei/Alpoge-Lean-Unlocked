module
public import P.UpdateEquivariantDomainMap_M03559
import P.SiegelUniformizationFstOfProd_M67785
import P.InvariantSiegelFamilyExt_M89178
import P.BoundedParameterSetAtZero_M54249
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.FinsetSumCharacterCongr_M94857
import P.ExistsMaximalIdealOfValuation_M89781
import P.EventFunctionalMono_M01722
import P.ExistsUniformTraceBound_M17797
import P.PrimePowerLiftConditionReindex_M74183
import P.ExistsColumnChoiceForDetProduct_M70893
import P.FinsetSumMemCone_M52545

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueDistributions_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

private def residue_family_equiv (G : Type) (κ m : ℕ) : G × NormalizedWeightCoordinates κ m ≃ residue_family G κ m where
  toFun p := ((p.1, p.2.1), p.2.2)
  invFun α := (α.1.1, (α.1.2, α.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def weight_coordinate_curry_equiv (G : Type) (κ m N₁ : ℕ) : (residue_family G κ m → ZMod N₁) ≃ (G → NormalizedWeightCoordinates κ m → ZMod N₁) where
  toFun D g β := D ((g, β.1), β.2)
  invFun F α := F α.1.1 (α.1.2, α.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem square_corner_identity_eval {w : com_125.FlatUltrafilterModel} {G Γ : Type} [Fintype G] [DecidableEq G] [Fintype Γ] (lam : ℝ≥0)
    (u : Inv_100 w Γ) (A : characteristic_locus → G → Γ) (hA : siegel_uniformization_1 A) :
    (Inv_100.wei_100 fun _ : G => FiniteIndexData.square_corner_bounds_map lam id u).Y A =
      (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 lam) (Inv_100.wei_100 fun _ : G => u)).Y A := by
  set Z : G → characteristic_locus → Γ := fun g o => A o g with h_arg_7554
  obtain ⟨int_109, h_loc_10636⟩ := joint_iff_marginals_and_independence.1 (show siegel_uniformization_1 fun o g => Z g o from hA)
  have hI : Indep (fun ω g => Z g ω) (fun _ : characteristic_locus => ()) := ResidueSums.indep_const_of_loc (Loc.wei_100 h_loc_10636.1)
  have hC : ∀ g, BoxCone (parameter_fiber_set w.A (Z g)) := fun g => box_cone_of_observable w.A (Z g)
  have hN : ∀ g, ∀ y ∈ parameter_fiber_set w.A (Z g), mem_polar_cone_1 y ∧ bou_100 (Z g) y := fun g y hy => ⟨mem_polar_cone_of_action_eq_zero hy.2, hy.1⟩
  have hu : ∀ g, u.Y (Z g) ∈ parameter_fiber_set w.A (Z g) := fun g => ⟨u.fix _ (int_109 g), u.mean _ (int_109 g)⟩
  have hp : ∀ g, (Inv_100.differential_height_data_of_coordinates_2 (w := w) lam).Y (Z g) ∈ parameter_fiber_set w.A (Z g) := fun g =>
    ⟨(Inv_100.differential_height_data_of_coordinates_2 lam).fix _ (int_109 g), (Inv_100.differential_height_data_of_coordinates_2 lam).mean _ (int_109 g)⟩
  have hr := (independent_box_cone_estimate (W := w.A.toNormalizedMeasureAction) h_loc_10636 hI hC hN hu hp (prime_power_residue_family_condition.FiniteMeasureSum_3.bounded_parameter_set_at_zero (w := w) _)
    (prime_power_residue_family_condition.FiniteMeasureSum_3.bounded_parameter_set_at_zero (w := w) _)).2.2.2
  have hF : prime_power_fiber_scaling_finset_sum Finset.univ (fun g => lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (Z g)) =
      lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω g => Z g ω) := by
    rw [← first_iterate_eq_joint_value w.A.toNormalizedMeasureAction h_loc_10636 h_loc_10636.1, com_125.exists_iterate_close_to_constant, com_125.smul_finset_sum_character]
    simp only [Pi.one_apply, one_smul]
  show (prime_power_fiber_scaling_finset_sum Finset.univ fun g => u.Y (Z g) ⊞₂ lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => id (Z g o)) =
    lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction A ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun g => u.Y (Z g)
  have hr' : (prime_power_fiber_scaling_finset_sum Finset.univ fun g => u.Y (Z g) ⊞₂ lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => id (Z g o)) =
      prime_power_fiber_scaling_finset_sum Finset.univ (fun g => u.Y (Z g)) ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ (fun g => lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (Z g)) :=
    hr.symm
  rw [hr', hF, binary_sum_comm]

private theorem matrix_map_uniform_bound {w : com_125.FlatUltrafilterModel} {G : Type} [Fintype G] [DecidableEq G] {κ m N₁ : ℕ} [NeZero N₁]
    (y : residue_family G κ m → Inv_100 w (ZMod N₁)) (a : ℝ≥0) (X : characteristic_locus → residue_family G κ m → ZMod N₁) (hX : siegel_uniformization_1 X) :
    (FiniteIndexData.exi_108 (weight_coordinate_curry_equiv G κ m N₁) (FiniteIndexData.uniform_fibers_of_equiv _)
        (Inv_100.wei_100 fun g : G => Inv_100.smul a (Inv_100.wei_100 fun β : NormalizedWeightCoordinates κ m => y ((g, β.1), β.2)))).Y X =
      (Inv_100.smul a (Inv_100.wei_100 y)).Y X := by
  set V : residue_family G κ m → characteristic_locus → ZMod N₁ := fun α o => X o α with h_arg_13208
  obtain ⟨hV, h_loc_10636⟩ := joint_iff_marginals_and_independence.1 (show siegel_uniformization_1 fun o α => V α o from hX)
  obtain ⟨𝒦, hK, hmem, -⟩ := exists_pairing_cone_subset_polar (W := w.A.toNormalizedMeasureAction) h_loc_10636 (x := fun α => (y α).Y (V α))
    (fun α => ⟨mem_polar_cone_of_action_eq_zero ((y α).mean _ (hV α)), (y α).fix _ (hV α)⟩)
  show (prime_power_fiber_scaling_finset_sum Finset.univ fun g => a • prime_power_fiber_scaling_finset_sum Finset.univ fun β : NormalizedWeightCoordinates κ m => (y ((g, β.1), β.2)).Y (V ((g, β.1), β.2))) =
    a • prime_power_fiber_scaling_finset_sum Finset.univ fun α => (y α).Y (V α)
  have e1 : prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (y α).Y (V α)) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun g : G => prime_power_fiber_scaling_finset_sum Finset.univ fun β : NormalizedWeightCoordinates κ m => (y ((g, β.1), β.2)).Y (V ((g, β.1), β.2)) := by
    rw [hK.sum_character_equiv (residue_family_equiv G κ m).toEmbedding (fun α => hmem α)
      (fun α hα => absurd ⟨(residue_family_equiv G κ m).symm α, (residue_family_equiv G κ m).apply_symm_apply α⟩ hα)]
    exact hK.sum_character_prod_type (fun q => hmem _)
  rw [e1, Ari_102.PrimeLocalAnalysis.smul_finset_sum_character]

theorem residue_family_domain_estimate {w : com_125.FlatUltrafilterModel} {G : Type} [Fintype G] [DecidableEq G] [Nonempty G] {κ m N N₁ : ℕ}
    [NeZero N] [NeZero N₁] (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (u : Inv_100 w (EquivariantDomainMap 𝓔 N))
    (y : residue_family G κ m → Inv_100 w (ZMod N₁)) (a lam : ℝ≥0) (δ : ℝ)
    (h : ∀ g : G, Le (twist_equivariant_map (𝓔 := 𝓔) (N₁ := N₁)) u
      (Inv_100.smul a (Inv_100.wei_100 fun β : NormalizedWeightCoordinates κ m => y ((g, β.1), β.2))) δ) :
    Le (update_equivariant_domain_map 𝓔 N N₁) (Inv_100.wei_100 fun _ : G => FiniteIndexData.square_corner_bounds_map lam id u)
      (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 lam) (Inv_100.smul a (Inv_100.wei_100 y))) (√(Fintype.card G) * δ) := by
  classical
  have hpi := FiniteIndexData.weighted_product_estimate_1 (act := fun _ : G => twist_equivariant_map (𝓔 := 𝓔) (N₁ := N₁)) (F := fun _ : G => u)
    (G := fun g => Inv_100.smul a (Inv_100.wei_100 fun β : NormalizedWeightCoordinates κ m => y ((g, β.1), β.2))) (δ := fun _ => δ) h
  have hc0 := FiniteIndexData.action_le_reindex hpi (FiniteIndexData.uniform_fibers_of_equiv (weight_coordinate_curry_equiv G κ m N₁))
  have hc : Le (update_equivariant_domain_map 𝓔 N N₁) (Inv_100.wei_100 fun _ : G => u)
      (FiniteIndexData.exi_108 (weight_coordinate_curry_equiv G κ m N₁) (FiniteIndexData.uniform_fibers_of_equiv _)
        (Inv_100.wei_100 fun g : G => Inv_100.smul a (Inv_100.wei_100 fun β : NormalizedWeightCoordinates κ m => y ((g, β.1), β.2))))
      (√(∑ _ : G, δ ^ 2)) := hc0
  have hn : FiniteIndexData.SquareCornerBounds (FiniteIndexData.exi_108 (weight_coordinate_curry_equiv G κ m N₁) (FiniteIndexData.uniform_fibers_of_equiv _)
        (Inv_100.wei_100 fun g : G => Inv_100.smul a (Inv_100.wei_100 fun β : NormalizedWeightCoordinates κ m => y ((g, β.1), β.2))))
      (Inv_100.smul a (Inv_100.wei_100 y)) 0 := fun X hX => by rw [matrix_map_uniform_bound y a X hX, dist_self]
  have hc' := FiniteIndexData.le_of_square_corner_bounds hc hn
  have hb : ∀ d, Function.Bijective fun x => update_equivariant_domain_map 𝓔 N N₁ x d := hc.1
  have hp := FiniteIndexData.injective_action_transport (w := w) hb lam id id (fun d x => update_equivariant_domain_map 𝓔 N N₁ x d) (fun d => (hb d).1)
    (fun _ _ => rfl)
  have hp' : Le (update_equivariant_domain_map 𝓔 N N₁) (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := G → EquivariantDomainMap 𝓔 N) lam)
      (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := residue_family G κ m → ZMod N₁) lam) 0 := by
    rw [FiniteMeasureSpaces_1.corner_map_base_value lam, FiniteMeasureSpaces_1.corner_map_base_value lam]
    exact hp
  have ha := FiniteIndexData.lintegral_le_of_exceptional_set hp' hc'
  have hn2 : FiniteIndexData.SquareCornerBounds (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 lam) (Inv_100.wei_100 fun _ : G => u))
      (Inv_100.wei_100 fun _ : G => FiniteIndexData.square_corner_bounds_map lam id u) 0 := fun A hA => by rw [square_corner_identity_eval lam u A hA, dist_self]
  have hl := FiniteIndexData.action_bound_of_square_error ha hn2
  refine ⟨hl.1, fun A X h_le_5470 => ?_⟩
  have hd := hl.2 A X h_le_5470
  obtain ⟨hA, -, -⟩ := uniform_pair_iff.1 (show siegel_uniformization_1 (exi_114 A X) from h_le_5470)
  obtain ⟨hA', h_loc_14655⟩ := joint_iff_marginals_and_independence.1 (show siegel_uniformization_1 fun o g => A o g from hA)
  obtain ⟨symmetric_shear_conjugation⟩ := ‹Nonempty G›
  obtain ⟨E, hE, h_loc_3274⟩ := exists_independent_subset_rank_bound (NormalizedWeightCoordinates κ m → ZMod N₁) (h_loc_14655.1 symmetric_shear_conjugation)
  have h0 := (h symmetric_shear_conjugation).2 (fun o => A o symmetric_shear_conjugation) E (uniform_pair_iff.2 ⟨hA' symmetric_shear_conjugation, hE, h_loc_3274.symm⟩)
  have hδ : 0 ≤ δ := dist_nonneg.trans h0
  refine hd.trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hδ]
  ring

end ResidueDistributions_1

end ExtendedRiemannHypothesis_1.SignedPairingIdentities
