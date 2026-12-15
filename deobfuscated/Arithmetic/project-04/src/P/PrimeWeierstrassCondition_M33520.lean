module
public import P.JInvariantNeZero_M30986
public import P.TorsionBasisSubgroupAction_M36766
public import P.MapPointTower_M64748
public import P.CurveConditionTransferOfEqualJ_M62909
public import P.MapJInvariantEq_M41771
public import P.MatrixGroupTraceZeroDichotomy_M19565
public import P.MemSupZpowersNegOneIff_M24830
public import P.TracelessMatrixNonsplitCondition_M51556

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open Corollaries_1 AbcStatement_1 NumberField Module Matrix
open scoped MatrixGroups Classical

theorem prime_weierstrass_condition : dedekind_weierstrass_reduction := by
  intro h_loc_17789 h_subset_27 differential_condition h_loc_18474 B hB F _ _ W p hΔ h_loc_15807 hp five_le_prime_1 h_loc_17252 h_loc_19980 h_loc_15676
  have : Fact p.Prime := ⟨hp⟩
  have degree_budget := j_invariant_ne_zero hΔ h_loc_15807
  have hj₁ := j_invariant_ne_exceptional_value hΔ h_loc_15807
  have h_ne_zero_400 := canonical_model_discriminant_ne_zero degree_budget hj₁
  obtain ⟨polynomial_eval_at_point, h_mem_1664, -⟩ := h_loc_17789 (curve_coefficient_field W) (descended_curve W) p h_ne_zero_400 (by omega)
  obtain ⟨hlo_145, h_le_6316, ρ, hrel, h_loc_25190⟩ :=
    torsion_transfer_of_equal_j h_subset_27 h_ne_zero_400 hΔ (map_j_invariant_eq degree_budget hj₁) degree_budget hj₁ h_mem_1664
  have h_loc_8778 : finrank (curve_coefficient_field W) F ≤ finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ (curve_coefficient_field W) F]
    exact Nat.le_mul_of_pos_left _ Module.finrank_pos
  refine ⟨curve_coefficient_field W, inferInstance, inferInstance, descended_curve W, j_field_finrank_le W, h_ne_zero_400,
    curve_condition_transfer_of_equal_j h_ne_zero_400 hΔ (map_j_invariant_eq degree_budget hj₁) h_loc_15807, canonical_j_generates_field degree_budget hj₁, ?_⟩
  have hG : ((torsion_galois_representation_2 h_mem_1664).comp ρ).range ≤ (torsion_galois_representation_2 h_mem_1664).range := by
    rintro _ ⟨σ, rfl⟩
    exact ⟨ρ σ, rfl⟩
  rcases matrix_group_trace_zero_dichotomy differential_condition h_loc_18474 five_le_prime_1 (torsion_galois_representation_2 h_mem_1664).range with special_linear | ⟨J, h_arg_14698, blo_104, h_le_5412⟩ | ⟨H, v, wed_100, hHG, h_loc_22190⟩
  · refine absurd (torsion_bound_of_serre_uniformity h_le_6316 (contains_special_linear_1 differential_condition five_le_prime_1 fun g => ?_)) h_loc_15676
    have h_loc_18465 : (Matrix.SpecialLinearGroup.toGL : SL(2, ZMod p) →* GL (Fin 2) (ZMod p)).range ≤
        (torsion_galois_representation_2 h_mem_1664).range := by
      rintro _ ⟨g, rfl⟩
      exact special_linear g
    have hlt : ((torsion_galois_representation_2 h_mem_1664).comp ρ).range.relIndex
        (Matrix.SpecialLinearGroup.toGL : SL(2, ZMod p) →* GL (Fin 2) (ZMod p)).range < p :=
      lt_of_le_of_lt (Subgroup.relIndex_le_of_le_right h_loc_18465 Subgroup.index_ne_zero_of_finite) (by omega)
    obtain ⟨σ, hσ⟩ := special_linear_mem_of_index_lt_prime differential_condition five_le_prime_1 _ hlt g
    rw [MonoidHom.comp_apply] at hσ
    rcases h_loc_25190 σ with h | h
    · exact Or.inl ⟨σ, h ▸ hσ⟩
    · exact Or.inr ⟨σ, by rw [← hσ, h, neg_neg]⟩
  · exact traceless_matrix_nonsplit_condition h_mem_1664 h_arg_14698 blo_104 h_le_5412
  · exfalso
    have h_le_4621 : ∀ g ∈ H ⊔ Subgroup.zpowers (-1), ∃ c : ZMod p,
        (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = c • v := by
      intro g hg
      rcases mem_sup_zpowers_neg_one_iff.mp hg with hg | hg
      · exact h_loc_22190 g hg
      · obtain ⟨c, hc⟩ := h_loc_22190 _ hg
        refine ⟨-c, ?_⟩
        rw [Units.val_neg, Matrix.neg_mulVec] at hc
        rw [neg_smul, ← hc, neg_neg]
    have hS : H.comap ((torsion_galois_representation_2 h_mem_1664).comp ρ) ≤ (H ⊔ Subgroup.zpowers (-1)).comap (torsion_galois_representation_2 h_le_6316) := by
      intro σ hσ
      rw [Subgroup.mem_comap, MonoidHom.comp_apply] at hσ
      rw [Subgroup.mem_comap, mem_sup_zpowers_neg_one_iff]
      rcases h_loc_25190 σ with h | h
      · exact Or.inl (h ▸ hσ)
      · rw [h] at hσ
        exact Or.inr hσ
    have hidx : ((H ⊔ Subgroup.zpowers (-1)).comap (torsion_galois_representation_2 h_le_6316)).index ≤ 60 := by
      refine le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero ?_) (Subgroup.index_dvd_of_le hS)) ?_
      · rw [Subgroup.index_comap]
        exact Subgroup.index_ne_zero_of_finite
      · rw [Subgroup.index_comap]
        exact le_trans (Subgroup.relIndex_le_of_le_right hG Subgroup.index_ne_zero_of_finite) hHG
    have hm : finrank ℚ F * ((H ⊔ Subgroup.zpowers (-1)).comap (torsion_galois_representation_2 h_le_6316)).index ≤
        60 * finrank ℚ F ^ 2 := by
      have h1 : 1 ≤ finrank ℚ F := Module.finrank_pos
      calc _ ≤ finrank ℚ F * 60 := Nat.mul_le_mul_left _ hidx
        _ ≤ 60 * finrank ℚ F ^ 2 := by nlinarith
    have := torsion_basis_subgroup_action hB hΔ h_loc_15807 h_le_6316 _ wed_100 h_le_4621 hm
    omega

end Corollaries_1.SubspaceDegree
