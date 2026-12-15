module

public import P.FlatConditionTranspose_M42797
public import P.ExistsRegularEuclideanMap_M80161
import P.EventuallyConstantAdjoinOfUltralimit_M15442
import P.LogGrowthAsymptoticBound_M78612

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations
open MatrixIntegration

variable {F : Flat} {r : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)} (h : preserves_flat F r)
include h

theorem preserves_flat.value_direct_sum_ge_log_card (I : Finset indexed_three_by_three_matrix) (x : Bool → configuration_space indexed_three_by_three_matrix) (hx : ∀ j, (x j).ProjectiveKobayashiChain)
    (hc : configuration_space.agree_on_finset I (x false) (x true)) :
    regular_function_pairing r (fun j => configuration_condition_transform (x j)) (fun j => configuration_condition_transform (x j)) fun j j' => configuration_space.pairing_eq_weighted_sum I (x j) (x j') := by
  have hon : ∀ o, configuration_constraint I (x o) := fun o => ⟨hx o, by cases o; exacts [hc.1, hc.2.1]⟩
  obtain ⟨c, ξ, hξ⟩ : ∃ (c : RelationChain I) (ξ : Bool → Fin c.q → ℝ), ∀ o, c.ThresholdIndexedPath (x o) (ξ o) := by
    obtain ⟨c, ξ, coordinate_values, h₀, h₁⟩ := exists_backward_orbit_pair (hon false) (hon true) hc
    exact ⟨c, Bool.rec ξ coordinate_values, Bool.rec h₀ h₁⟩
  obtain ⟨n, hR, hn⟩ := constant_family_condition_iff c
  refine log_growth_asymptotic_bound F n c.e c.ramification_index_pos hn ξ (fun o => (hξ o).nonneg)
    (fun o o' => ((hξ o).pairing_eq_weighted_sum (hξ o') (hon o) (hon o')).symm) fun b a m => ?_
  refine (h I (fun k => ⟨configuration_condition_transform (x (b k).1) (b k).2.1, (b k).2.2⟩) (fun i => ⟨configuration_condition_transform (x (a i).1) (a i).2.1, (a i).2.2⟩) m
    (fun k => (hon _).configuration_condition_transform _) fun i => (hon _).configuration_condition_transform _).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  obtain ⟨R⟩ := hR j hj
  have sta_101 : ∀ o (y : ℝ≥0), SamePowerClasses (configuration_valuation_transfer I j (configuration_condition_transform (x o) y)) ((product_index_transfer (n j) j ((y : ℝ) • ξ o)).exi_108 R.e) :=
    fun o y => R.sta_101 ((hξ o).configuration_condition_transform y.2) ((hon o).configuration_condition_transform y).1.1
  exact (matrix_comparison_of_same_power_classes F one_pos (fun k => (sta_101 _ _).up _) (fun i => (sta_101 _ _).up _) m).trans
    (homogeneous_test_extension_eq F R.e 1 1 (fun k => (product_index_transfer (n j) j _).up _) (fun i => (product_index_transfer (n j) j _).up _) m)

theorem preserves_flat.add (I I' : Finset indexed_three_by_three_matrix) (x x' : configuration_space indexed_three_by_three_matrix) (hx : configuration_constraint I x) (hx' : configuration_constraint I' x') (hd : Disjoint I I') :
    regular_function_pairing r (fun j => configuration_condition_transform (![x, x', x.add x'] j)) (fun j => configuration_condition_transform (![x, x', x.add x'] j))
      !![configuration_space.pairing_eq_weighted_sum I x x, 0, configuration_space.pairing_eq_weighted_sum I x x;
        0, configuration_space.pairing_eq_weighted_sum I' x' x', configuration_space.pairing_eq_weighted_sum I' x' x';
        configuration_space.pairing_eq_weighted_sum I x x, configuration_space.pairing_eq_weighted_sum I' x' x', configuration_space.pairing_eq_weighted_sum I x x + configuration_space.pairing_eq_weighted_sum I' x' x'] := by
  obtain ⟨c, ξ, -, hξ, -⟩ := exists_backward_orbit_pair hx hx hx.configuration_agree_self
  obtain ⟨c', coordinate_values, -, h_loc_11991, -⟩ := exists_backward_orbit_pair hx' hx' hx'.configuration_agree_self
  obtain ⟨n, hR, hn⟩ := constant_family_condition_iff c
  obtain ⟨n', hR', hn'⟩ := constant_family_condition_iff c'
  let α : Fin 3 → ℝ := ![1, 0, 1]
  let α' : Fin 3 → ℝ := ![0, 1, 1]
  have hα : ∀ o, 0 ≤ α o ∧ 0 ≤ α' o := fun o => by fin_cases o <;> simp [α, α']
  let z : Fin 3 → ℝ → configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix := fun o y => (configuration_condition_transform x (y * α o), configuration_condition_transform x' (y * α' o))
  have hz : ∀ o y, configuration_constraint I (z o y).1 ∧ configuration_constraint I' (z o y).2 := fun o y => ⟨hx.configuration_condition_transform _, hx'.configuration_condition_transform _⟩
  have log_height_add_le_of_finrank_le : ∀ o y, (z o y).1.add (z o y).2 = configuration_condition_transform (![x, x', x.add x'] o) y := fun o y => by
    have h0 : ∀ w : configuration_space indexed_three_by_three_matrix, configuration_condition_transform w 0 = configuration_space.exists_bounded_local_ideal_expansion := fun w => ite_eq_left le_rfl
    fin_cases o <;> simp [z, α, α', h0, add_zero_and_zero_add, configuration_transform_add_left]
  refine log_growth_asymptotic_bound F (fun j => flat_bound_of_surjective_tests (n j) (n' j)) (flat_bound_of_surjective_tests c.e c'.e) (fun i => ?_) (fun i => ?_)
    (fun o => flat_bound_of_surjective_tests (α o • ξ) (α' o • coordinate_values)) (fun o i => ?_) (fun o o' => ?_) fun b a m => ?_
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> rw [append_apply_fin_sum_equiv]
    exacts [c.ramification_index_pos p, c'.ramification_index_pos p]
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> simp only [append_apply_fin_sum_equiv]
    exacts [hn p, hn' p]
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> rw [append_apply_fin_sum_equiv]
    exacts [mul_nonneg (hα o).1 (hξ.nonneg p), mul_nonneg (hα o).2 (h_loc_11991.nonneg p)]
  · rw [sum_fin_add_split, hξ.pairing_eq_weighted_sum hξ hx hx, h_loc_11991.pairing_eq_weighted_sum h_loc_11991 hx' hx']
    simp only [append_apply_fin_sum_equiv, Sum.elim_inl, Sum.elim_inr]
    fin_cases o <;> fin_cases o' <;> simp [α, α']
  have hP := h (I ∪ I') (fun k => ⟨configuration_condition_transform (![x, x', x.add x'] (b k).1) (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨configuration_condition_transform (![x, x', x.add x'] (a i).1) (a i).2.1, (a i).2.2⟩) m
    (fun k => log_height_add_le_of_finrank_le _ _ ▸ (hz _ _).1.add (hz _ _).2) fun i => log_height_add_le_of_finrank_le _ _ ▸ (hz _ _).1.add (hz _ _).2
  refine (tendsto_of_eventual_mul_comparison (by simpa only [log_height_add_le_of_finrank_le] using hP) fun η hη => Nat.hyperfilter_le_atTop
    (disjoint_configuration_matrix_bound F hd (fun k => ⟨z (b k).1 (b k).2.1, (b k).2.2⟩) (fun i => ⟨z (a i).1 (a i).2.1, (a i).2.2⟩) m
      (fun k => hz _ _) (fun i => hz _ _) hη)).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop ((eventually_ge_atTop #I).and (eventually_ge_atTop #I'))] with j hj
  obtain ⟨R⟩ := hR j hj.1
  obtain ⟨R'⟩ := hR' j hj.2
  have sta_101 : ∀ o (y : ℝ≥0), ∃ e, SamePowerClasses ((configuration_valuation_transfer I j (z o y).1).mul (configuration_valuation_transfer I' j (z o y).2)) e ∧
      SamePowerClasses e ((product_index_transfer (flat_bound_of_surjective_tests (n j) (n' j)) j ((y : ℝ) • flat_bound_of_surjective_tests (α o • ξ) (α' o • coordinate_values))).exi_108
        ((R.e.prodCongr R'.e).trans (prod_pi_equiv_pi_sum (n j) (n' j)))) := fun o y => by
    rw [smul_flat_bound, smul_smul, smul_smul]
    exact R.backward_orbit_coordinate_compatibility R' (hξ.configuration_condition_transform (mul_nonneg y.2 (hα o).1)) (h_loc_11991.configuration_condition_transform (mul_nonneg y.2 (hα o).2))
      (hz o y).1.1.1 (hz o y).2.1.1
  choose e h₁ h₂ using sta_101
  exact ((matrix_comparison_of_same_power_classes F one_pos (fun k => (h₁ _ _).up _) (fun i => (h₁ _ _).up _) m).trans
    (matrix_comparison_of_same_power_classes F one_pos (fun k => (h₂ _ _).up _) (fun i => (h₂ _ _).up _) m)).trans
    (homogeneous_test_extension_eq F _ 1 1 (fun k => (product_index_transfer _ j _).up _) (fun i => (product_index_transfer _ j _).up _) m)

end Ari_102.FiniteConfigurations
