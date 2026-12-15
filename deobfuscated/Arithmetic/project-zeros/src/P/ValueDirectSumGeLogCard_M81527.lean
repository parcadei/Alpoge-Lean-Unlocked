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
    regular_function_pairing r (fun j => configuration_condition_transform (x j)) (fun j => configuration_condition_transform (x j))
      fun j j' => configuration_space.pairing_eq_weighted_sum I (x j) (x j') := by
  have hP : ∀ j, configuration_constraint I (x j) := fun j => ⟨hx j, by cases j; exacts [hc.1, hc.2.1]⟩
  obtain ⟨c, h_loc_13854, ξ₁, h₀, h₁⟩ := exists_backward_orbit_pair (hP false) (hP true) hc
  let ξ : Bool → Fin c.q → ℝ := fun j => bif j then ξ₁ else h_loc_13854
  have hL : ∀ j, c.ThresholdIndexedPath (x j) (ξ j) := fun j => by cases j; exacts [h₀, h₁]
  obtain ⟨n, hR, hn⟩ := constant_family_condition_iff c
  refine log_growth_asymptotic_bound F n c.e c.ramification_index_pos hn ξ (fun j => (hL j).nonneg)
    (fun j j' => ((hL j).pairing_eq_weighted_sum (hL j') (hP j) (hP j')).symm) fun b a m => ?_
  refine (h I _ _ m (fun _ => (hP _).configuration_condition_transform _) fun _ => (hP _).configuration_condition_transform _).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  obtain ⟨R⟩ := hR j hj
  have hS : ∀ (p : Bool × ℝ≥0 × ℝ) s, SamePowerClasses ((configuration_valuation_transfer I j (configuration_condition_transform (x p.1) p.2.1)).up s)
      (((product_index_transfer (n j) j ((p.2.1 : ℝ) • ξ p.1)).up s).exi_108 R.e) :=
    fun p => (R.sta_101 ((hL p.1).configuration_condition_transform p.2.1.2) ((hP p.1).configuration_condition_transform _).1.1).up
  exact (matrix_comparison_of_same_power_classes F one_pos (fun k => hS (b k) _) (fun i => hS (a i) _) m).trans
    (homogeneous_test_extension_eq F R.e 1 1 _ _ m)

theorem preserves_flat.add (I I' : Finset indexed_three_by_three_matrix) (x x' : configuration_space indexed_three_by_three_matrix) (hx : configuration_constraint I x) (hx' : configuration_constraint I' x')
    (hd : Disjoint I I') :
    regular_function_pairing r (fun j => configuration_condition_transform (![x, x', x.add x'] j)) (fun j => configuration_condition_transform (![x, x', x.add x'] j))
      !![configuration_space.pairing_eq_weighted_sum I x x, 0, configuration_space.pairing_eq_weighted_sum I x x;
        0, configuration_space.pairing_eq_weighted_sum I' x' x', configuration_space.pairing_eq_weighted_sum I' x' x';
        configuration_space.pairing_eq_weighted_sum I x x, configuration_space.pairing_eq_weighted_sum I' x' x',
        configuration_space.pairing_eq_weighted_sum I x x + configuration_space.pairing_eq_weighted_sum I' x' x'] := by
  obtain ⟨c, ξ, -, hξ, -⟩ := exists_backward_orbit_pair hx hx hx.configuration_agree_self
  obtain ⟨c', coordinate_values, -, h_loc_11991, -⟩ := exists_backward_orbit_pair hx' hx' hx'.configuration_agree_self
  obtain ⟨n, hR, hn⟩ := constant_family_condition_iff c
  obtain ⟨n', hR', hn'⟩ := constant_family_condition_iff c'
  let α : Fin 3 → ℝ := ![1, 0, 1]
  let α' : Fin 3 → ℝ := ![0, 1, 1]
  have hα : ∀ t, 0 ≤ α t ∧ 0 ≤ α' t := by intro t; fin_cases t <;> simp [α, α']
  have hz : ∀ z, configuration_condition_transform z 0 = configuration_space.exists_bounded_local_ideal_expansion := fun _ => ite_eq_left le_rfl
  have h_mem_2089 : ∀ t y, configuration_condition_transform (![x, x', x.add x'] t) y =
      (configuration_condition_transform x (y * α t)).add (configuration_condition_transform x' (y * α' t)) := by
    intro t y; fin_cases t <;> simp [α, α', hz, add_zero_and_zero_add, configuration_transform_add_left]
  refine log_growth_asymptotic_bound F (fun j => flat_bound_of_surjective_tests (n j) (n' j)) (flat_bound_of_surjective_tests c.e c'.e) (fun i => ?_)
    (fun i => ?_) (fun t => flat_bound_of_surjective_tests (α t • ξ) (α' t • coordinate_values)) (fun t i => ?_) (fun t t' => ?_)
    fun b a m => ?_
  any_goals obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;>
    simp only [append_apply_fin_sum_equiv, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
  · exact c.ramification_index_pos p
  · exact c'.ramification_index_pos p
  · exact hn p
  · exact hn' p
  · exact mul_nonneg (hα t).1 (hξ.nonneg p)
  · exact mul_nonneg (hα t).2 (h_loc_11991.nonneg p)
  · rw [sum_fin_add_split, hξ.pairing_eq_weighted_sum hξ hx hx, h_loc_11991.pairing_eq_weighted_sum h_loc_11991 hx' hx']
    simp only [append_apply_fin_sum_equiv, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    fin_cases t <;> fin_cases t' <;> simp [α, α']
  simp only [h_mem_2089]
  refine tendsto_of_eventual_mul_comparison (h (I ∪ I') _ _ m (fun _ => (hx.configuration_condition_transform _).add (hx'.configuration_condition_transform _))
    fun _ => (hx.configuration_condition_transform _).add (hx'.configuration_condition_transform _)) fun η hη => ?_
  filter_upwards [Nat.hyperfilter_le_atTop (disjoint_configuration_matrix_bound F hd
    (fun k => ⟨(configuration_condition_transform x ((b k).2.1 * α (b k).1), configuration_condition_transform x' ((b k).2.1 * α' (b k).1)), (b k).2.2⟩)
    (fun i => ⟨(configuration_condition_transform x ((a i).2.1 * α (a i).1), configuration_condition_transform x' ((a i).2.1 * α' (a i).1)), (a i).2.2⟩) m
    (fun _ => ⟨hx.configuration_condition_transform _, hx'.configuration_condition_transform _⟩) (fun _ => ⟨hx.configuration_condition_transform _, hx'.configuration_condition_transform _⟩) hη),
    Nat.hyperfilter_le_atTop (eventually_ge_atTop (#I + #I'))] with j hj hj'
  obtain ⟨R⟩ := hR j (by omega)
  obtain ⟨R'⟩ := hR' j (by omega)
  have hS : ∀ (p : Fin 3 × ℝ≥0 × ℝ) s, ∃ e, SamePowerClasses (((configuration_valuation_transfer I j (configuration_condition_transform x (p.2.1 * α p.1))).mul
      (configuration_valuation_transfer I' j (configuration_condition_transform x' (p.2.1 * α' p.1)))).up s) e ∧ SamePowerClasses e (((product_index_transfer (flat_bound_of_surjective_tests (n j) (n' j)) j
      ((p.2.1 : ℝ) • flat_bound_of_surjective_tests (α p.1 • ξ) (α' p.1 • coordinate_values))).up s).exi_108
      ((R.e.prodCongr R'.e).trans (prod_pi_equiv_pi_sum (n j) (n' j)))) := fun p s => by
    rw [smul_flat_bound, smul_smul, smul_smul]
    obtain ⟨e, h₁, h₂⟩ := R.backward_orbit_coordinate_compatibility R' (hξ.configuration_condition_transform (mul_nonneg p.2.1.2 (hα p.1).1))
      (h_loc_11991.configuration_condition_transform (mul_nonneg p.2.1.2 (hα p.1).2)) (hx.configuration_condition_transform _).1.1 (hx'.configuration_condition_transform _).1.1
    exact ⟨e.up s, h₁.up s, h₂.up s⟩
  choose E hE hle_121 using hS
  have hQ := (matrix_comparison_of_same_power_classes F one_pos (fun k => hE (b k) (-(b k).2.2))
    (fun i => hE (a i) (a i).2.2) m).trans
    ((matrix_comparison_of_same_power_classes F one_pos (fun k => hle_121 (b k) _) (fun i => hle_121 (a i) _) m).trans
      (homogeneous_test_extension_eq F _ 1 1 _ _ m))
  exact ⟨hj.1.trans_eq (congrArg (η * ·) hQ), hQ.symm.trans_le hj.2⟩

end Ari_102.FiniteConfigurations
