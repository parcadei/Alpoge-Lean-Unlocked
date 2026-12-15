import P.PolynomialSystemCriterionHolds_M45100
import P.FinProdMemWeightFiltrationMul_M11951
import P.ExistsAdjoinGeneratorSmulSq_M19009
import P.ProjectionRelationsVanish_M49344
import P.PrimeFamilyIndexLe_M61432
import P.PairedRepresentationBounds_M04787
import P.TensorMapOfPureTensorFormula_M92486
import P.MulLeOfLargerFactor_M21704
import P.FintypeProperty_M34217
import P.BoxDivisibilityOfSeparation_M31573
import P.PrimeIndexConditionHolds_M60053
import P.PolynomialEliminationConditionHolds_M96158
import P.PolynomialEliminationPrinciple_M35059
import P.InitialTermMemWeightFiltration_M31552
import P.PowMulProdRescale_M90600

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1.PolynomialCoordinates_4
open Ari_102 MvPolynomial w_arith.E w_arith.E.finsupp_integer_weight_compatibility

theorem counting_scale_estimate [Pol_100] (span : card_common_zeros_le_of_not_dvd) {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k Q : ℕ}
    (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k)
    (hL : CountingScaleBounds ι κ φ n s k)
    (hF : ∀ x : PairedCoordinateIndices ι φ s k, (paired_variable_data ι κ φ n s k x).AdmissibleHeightParameters → (∀ l, (paired_variable_data ι κ φ n s k x).τ l ≤ 1) →
      finite_variable_packing_condition (paired_variable_data ι κ φ n s k x) Q Q) :
    finite_atlas_condition ι κ φ n s k ((Q + 1) * Pol_100.sz k) ((Q + 1) * Pol_100.sz k) := by
  intro J pl w g τ γ M blo_104 hτ mat_106 hM h_loc_9014
  have hs := hL.le
  have val_151 : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := finite_type_condition_holds_2 ι κ φ n s k hι hκ hφ hn hnk hL
  have h_le_7021 : 1 ≤ Pol_100.sz k := le_trans val_151 hk.le
  have h_loc_7132 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) h_le_7021) blo_104
  obtain ⟨x, hA, hG, -⟩ := finite_index_condition_holds_1 ι φ s k hι hφ val_151 hs g τ γ (fun j f => derivation_finset_prod (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((mat_106 j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) h_loc_7132.le, by
      rw [div_le_iff₀ h_loc_7132]; linarith [((mat_106 j hj).1 f).2.2.2]⟩, (mat_106 j hj).2.2.1, (mat_106 j hj).2.2.2⟩)
  have hM' : derivation_finset_prod M ≤ ((paired_variable_data ι κ φ n s k x).k : ℝ) * J :=
    h_loc_9014.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_loc_7132.le)
  have h_loc_16021 : (Q : ℝ) ≤ J := by
    refine le_trans ?_ blo_104
    exact_mod_cast (show Q ≤ (Q + 1) * Pol_100.sz k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h_le_7021))
  obtain ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, szp_100⟩ := hF x (hwf x) (fintype_property ι κ φ n s k x val_151) J h_loc_16021 M hM hM'
  refine ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, ?_⟩
  intro y e ρ h_loc_11337 hρ h_arg_4358
  obtain ⟨p, hp, N, h_arg_894, hkp, h_loc_21313, size_le_theta_pow, h_arg_13839⟩ := szp_100 _ _
    (polynomial_evaluation_condition_holds_7 polynomial_elimination_principle_1 ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y e ρ x blo_104 hτ
      (fun j hj => ⟨(mat_106 j hj).1, (mat_106 j hj).2.1⟩) h_loc_19743 h_loc_11337 (fun i => (hρ i).1) h_arg_4358 hA)
  refine ⟨p, hp, h_arg_894, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => h_arg_894 (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, height_ratio_le⟩ := polynomial_degree_condition_holds_7 ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) h_arg_4358 hz
  exact polynomial_elimination_uniformity_holds box_divisibility_of_separation prime_index_condition_holds polynomial_elimination_condition_holds_1 span (mv_polynomial_condition_holds_4 polynomial_elimination_condition_holds_1 arithmetic_growth_condition_holds_1 mixed_polynomial_estimate polynomial_system_criterion_holds polynomial_elimination_bound_holds polynomial_size_condition_holds) rational_representation_exists ι κ φ n s k hι hκ hφ hn hnk hL z ρ (fun j f => X (pl j f)) g τ γ x p N
    (integer_constraint_entry (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => derivation_finset_prod (level_operator_entry (s := s) (k := k) n y w ρ pl v l) / J)
    (fun i f => derivation_finset_prod (w i f) / J)
    (fun c => ⟨(hρ c).1.1, height_ratio_le c⟩) (fun j _ f => by rw [totalDegree_X]; exact val_151) hkp h_loc_21313 size_le_theta_pow
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (h_arg_13839 _ hrep) hA

end w_arith.ConstantTuple_1.PolynomialCoordinates_4
