module
public import P.RealWeightKernel_M71284
public import P.JointEventCardEstimate_M84506
public import P.AbsMulRepresentativeLe_M75442

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

def integer_residue_observable (H N' : ℕ) (v : ℤ) : characteristic_locus → ℤ := fun o => integer_observable H N' o + v * integer_coordinate_1 N' o

def prime_index_window (H N' : ℕ) : Finset prime_measure_index := {sum_sq_norm_inner_matrix_mul_vec_eq H 0, sum_sq_norm_inner_matrix_mul_vec_eq N' 1, sum_sq_norm_inner_matrix_mul_vec_eq N' 2}

def residue_pair_lift_bound (p n H N' : ℕ) : ℕ := H * N' / p ^ (n + 1)

structure ResiduePairLift (p n H N' : ℕ) [NeZero p] (v : ℤ) (h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)) (τ : ℝ) where
  E₁ : characteristic_locus → ZMod (p ^ (n + 1))
  E₂ : characteristic_locus → ZMod (p ^ (n + 1))
  R : characteristic_locus → Fin (residue_pair_lift_bound p n H N')
  R' : characteristic_locus → Fin (residue_pair_lift_bound p n H N')
  eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 fun o => (E₁ o, E₂ o, R o, R' o)
  residue_affine_eq : ∀ o, (((E₁ o).val : ℕ) : ZMod (p ^ n)) = h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o
  cast_lift_eq : ∀ o, (((E₂ o).val : ℕ) : ZMod (p ^ n)) = h_arg_7136 o
  dec : thi_100 (fun o => integer_residue_observable H N' v o ≠ ((E₁ o).val : ℤ) + (p : ℤ) ^ (n + 1) * ((R o : ℕ) : ℤ)) ≤ τ
  exists_weight_space_decomposition : thi_100 (fun o => integer_residue_observable H N' (v + p) o ≠
    ((E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o).val : ℤ) + (p : ℤ) ^ (n + 1) * ((R' o : ℕ) : ℤ)) ≤ τ
  top : ∃ (f : ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (residue_pair_lift_bound p n H N') × Fin (residue_pair_lift_bound p n H N') →
      ((m : prime_index_window H N') → Fin (SizedAtLeastTwo.size (m : prime_measure_index))))
    (g : ((m : prime_index_window H N') → Fin (SizedAtLeastTwo.size (m : prime_measure_index))) →
      ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (residue_pair_lift_bound p n H N') × Fin (residue_pair_lift_bound p n H N')),
    thi_100 (fun o => fin_110 (prime_index_window H N') o ≠ f (E₁ o, h_arg_7136 o, R o, R' o)) ≤ τ ∧
      thi_100 (fun o => (E₁ o, h_arg_7136 o, R o, R' o) ≠ g (fin_110 (prime_index_window H N') o)) ≤ τ

theorem residue_window_exception_bound {p n H N' H' : ℕ} [Fact p.Prime] (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) {v : ℤ}
    (wed_100 : |v| ≤ H') (hv' : |v + p - H| ≤ 2 * H') (hQ : p ^ (n + 1) ≤ H * N') {h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)}
    {τ₀ : ℝ} (h_loc_23810 : siegel_uniformization_1 (exi_114 h_arg_9710 h_arg_7136)) (hi : Indep h_arg_7136 (exi_114 (integer_observable H N') h_arg_9710))
    (h₁ : thi_100 (fun o => h_arg_9710 o ≠ derivation_residue_set (p ^ n) (integer_observable H N') o) ≤ τ₀)
    (h₂ : thi_100 (fun o => h_arg_7136 o ≠ derivation_residue_set (p ^ n) (integer_coordinate_1 N') o) ≤ τ₀) :
    Nonempty (ResiduePairLift p n H N' v h_arg_9710 h_arg_7136
      (4 * τ₀ + 4 * (p : ℝ) ^ (n + 1) / (H * N') + 16 * H' / H)) := by
  classical
  have hpp : p.Prime := Fact.out
  have : NeZero p := ⟨hpp.ne_zero⟩
  have hc : 0 < H * N' / p ^ (n + 1) := Nat.div_pos hQ (pow_pos hpp.pos _)
  have : NeZero (H * N' / p ^ (n + 1)) := ⟨hc.ne'⟩
  have hTU : siegel_uniformization_1 (fin_110 (prime_index_window_2 H N')) := finite_projection_uniformization _
  have h_loc_11455 := image_event_card_bound hTU (split_power_residue_coordinates p n H N' v) (split_residue_coordinates_on_good_set hH) (card_residue_blocks_le hH hN hHp)
  have h_loc_11553 : Loc fun o => split_power_residue_coordinates p n H N' v (fin_110 (prime_index_window_2 H N') o) :=
    (FiniteMeasureModels.loc_finite_coordinate_projection _).comp (split_power_residue_coordinates p n H N' v)
  have h_loc_2325 : siegel_uniformization_1 fun o => (h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o, h_arg_7136 o) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_23810
      ⟨fun norm_bound_operator_action => (norm_bound_operator_action.1 + (v : ZMod (p ^ n)) * norm_bound_operator_action.2, norm_bound_operator_action.2), fun norm_bound_operator_action => (norm_bound_operator_action.1 - (v : ZMod (p ^ n)) * norm_bound_operator_action.2, norm_bound_operator_action.2),
        fun norm_bound_operator_action => by simp, fun norm_bound_operator_action => by simp⟩
  have h0 : thi_100 (fun o => (h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o, h_arg_7136 o) ≠
      (split_power_residue_coordinates p n H N' v (fin_110 (prime_index_window_2 H N') o)).1) ≤ τ₀ + τ₀ := by
    refine le_trans (ResidueSums.measure_le_add_of_cover ?_) (add_le_add h₁ h₂)
    intro o h1 h2 h3
    apply h3
    have hb1 := not_not.mp h1
    have hb2 := not_not.mp h2
    simp only [derivation_residue_set] at hb1 hb2
    rw [integer_observable_eq_repr hH hN] at hb1
    rw [coordinate_eq_integer_representative (H := H) hN] at hb2
    refine Prod.ext ?_ hb2
    show h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o = ((shifted_index v (fin_110 (prime_index_window_2 H N') o) : ℤ) : ZMod (p ^ n))
    rw [hb1, hb2]
    unfold shifted_index
    push_cast
    ring
  obtain ⟨Z, int_109, h_loc_6571⟩ := joint_event_card_estimate h_loc_11553 h_loc_11455 h_loc_2325 h0
  obtain ⟨e, he, h_loc_7060⟩ := exists_independent_subset_rank_bound (ZMod p) int_109.1
  have h_loc_1829 : siegel_uniformization_1 (exi_114 (exi_114 (fun o => (h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o, h_arg_7136 o)) Z) e) :=
    uniform_pair_iff.2 ⟨int_109, he, h_loc_7060.symm⟩
  let F : ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × Fin (H * N' / p ^ (n + 1)) ×
      Fin (H * N' / p ^ (n + 1)))) × ZMod p →
      ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)) :=
    fun t => (combine_prime_power_residues p n t.1.1.1 t.1.2.1, combine_prime_power_residues p n t.1.1.2 t.2, t.1.2.2.1, t.1.2.2.2)
  have hF : Function.Bijective F := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨x, y⟩, d, R, R'⟩, d'⟩ ⟨⟨⟨x₂, y₂⟩, d₂, R₂, R₂'⟩, d₂'⟩ h
      simp only [F, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have shifted_commutator_sandwich_eq_zero := combine_prime_power_residues_injective (p := p) (n := n)
        (show (fun variable_dvd_sub_constant_1 : ZMod (p ^ n) × ZMod p => combine_prime_power_residues p n variable_dvd_sub_constant_1.1 variable_dvd_sub_constant_1.2) (x, d) =
          (fun variable_dvd_sub_constant_1 : ZMod (p ^ n) × ZMod p => combine_prime_power_residues p n variable_dvd_sub_constant_1.1 variable_dvd_sub_constant_1.2) (x₂, d₂) from h1)
      have mul_106 := combine_prime_power_residues_injective (p := p) (n := n)
        (show (fun variable_dvd_sub_constant_1 : ZMod (p ^ n) × ZMod p => combine_prime_power_residues p n variable_dvd_sub_constant_1.1 variable_dvd_sub_constant_1.2) (y, d') =
          (fun variable_dvd_sub_constant_1 : ZMod (p ^ n) × ZMod p => combine_prime_power_residues p n variable_dvd_sub_constant_1.1 variable_dvd_sub_constant_1.2) (y₂, d₂') from h2)
      simp only [Prod.mk.injEq] at shifted_commutator_sandwich_eq_zero mul_106
      obtain ⟨rfl, rfl⟩ := shifted_commutator_sandwich_eq_zero
      obtain ⟨rfl, rfl⟩ := mul_106
      subst h3 h4
      rfl
    · simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
      ring
  have h_loc_13516 := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_1829 (Equiv.ofBijective F hF)
  have hg := prime_window_discrepancy_le (n := n) hH hN wed_100 hv'
  have h_loc_9187 : thi_100 (fun o => Z o ≠ (split_power_residue_coordinates p n H N' v (fin_110 (prime_index_window_2 H N') o)).2) ≤
      thi_100 (fun o => ¬ residue_index_condition_2 p n H N' v (fin_110 (prime_index_window_2 H N') o)) + (τ₀ + τ₀) := h_loc_6571
  have key : ∀ A : characteristic_locus → Prop, (∀ o, (h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o, h_arg_7136 o) =
      (split_power_residue_coordinates p n H N' v (fin_110 (prime_index_window_2 H N') o)).1 → Z o = (split_power_residue_coordinates p n H N' v (fin_110 (prime_index_window_2 H N') o)).2 →
      residue_index_condition_2 p n H N' v (fin_110 (prime_index_window_2 H N') o) → ¬ A o) →
      thi_100 A ≤ 4 * τ₀ + 4 * (p : ℝ) ^ (n + 1) / (H * N') + 16 * H' / H := by
    intro A hA
    have s1 : thi_100 A ≤ thi_100 (fun o => (h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o, h_arg_7136 o) ≠
        (split_power_residue_coordinates p n H N' v (fin_110 (prime_index_window_2 H N') o)).1) +
        thi_100 (fun o => Z o ≠ (split_power_residue_coordinates p n H N' v (fin_110 (prime_index_window_2 H N') o)).2 ∨
          ¬ residue_index_condition_2 p n H N' v (fin_110 (prime_index_window_2 H N') o)) := by
      refine ResidueSums.measure_le_add_of_cover ?_
      intro o h1 h2 h_loc_19119
      refine hA o (not_not.mp h1) ?_ ?_ h_loc_19119
      · by_contra h
        exact h2 (Or.inl h)
      · by_contra h
        exact h2 (Or.inr h)
    have s2 : thi_100 (fun o => Z o ≠ (split_power_residue_coordinates p n H N' v (fin_110 (prime_index_window_2 H N') o)).2 ∨
        ¬ residue_index_condition_2 p n H N' v (fin_110 (prime_index_window_2 H N') o)) ≤
        thi_100 (fun o => Z o ≠ (split_power_residue_coordinates p n H N' v (fin_110 (prime_index_window_2 H N') o)).2) +
        thi_100 (fun o => ¬ residue_index_condition_2 p n H N' v (fin_110 (prime_index_window_2 H N') o)) := by
      refine ResidueSums.measure_le_add_of_cover ?_
      intro o h1 h2 h3
      exact h3.elim h1 h2
    have e1 : 6 * (H' : ℝ) / H = 6 * ((H' : ℝ) / H) := by ring
    have e2 : 16 * (H' : ℝ) / H = 16 * ((H' : ℝ) / H) := by ring
    have spe_100 : 2 * (p : ℝ) ^ (n + 1) / (H * N') = 2 * ((p : ℝ) ^ (n + 1) / (H * N')) := by ring
    have finite_prime_condition_of_max_valuation_diff : 4 * (p : ℝ) ^ (n + 1) / (H * N') = 4 * ((p : ℝ) ^ (n + 1) / (H * N')) := by ring
    have hnn : 0 ≤ (H' : ℝ) / H := by positivity
    rw [e1, spe_100] at hg
    rw [e2, finite_prime_condition_of_max_valuation_diff]
    linarith
  have hL : ∀ o w, integer_residue_observable H N' w o = shifted_index w (fin_110 (prime_index_window_2 H N') o) := by
    intro o w
    unfold integer_residue_observable shifted_index
    rw [integer_observable_eq_repr hH hN, coordinate_eq_integer_representative hN]
  have h_loc_17059 : ∀ o, (h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o, h_arg_7136 o) = (split_power_residue_coordinates p n H N' v (fin_110 (prime_index_window_2 H N') o)).1 →
      Z o = (split_power_residue_coordinates p n H N' v (fin_110 (prime_index_window_2 H N') o)).2 → residue_index_condition_2 p n H N' v (fin_110 (prime_index_window_2 H N') o) →
      (combine_prime_power_residues p n (h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o) (Z o).1, h_arg_7136 o, (Z o).2.1, (Z o).2.2) =
        residue_index_coordinates p n H N' v (fin_110 (prime_index_window_2 H N') o) := by
    intro o hA hB hG
    have hA1 : h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o = (split_power_residue_coordinates p n H N' v (fin_110 (prime_index_window_2 H N') o)).1.1 :=
      congrArg Prod.fst hA
    have hA2 : h_arg_7136 o = (split_power_residue_coordinates p n H N' v (fin_110 (prime_index_window_2 H N') o)).1.2 := congrArg Prod.snd hA
    rw [hA1, hB, recombine_split_eq_shifted_index hG.1, hA2]
    rfl
  refine ⟨{
    E₁ := fun o => combine_prime_power_residues p n (h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o) (Z o).1
    E₂ := fun o => combine_prime_power_residues p n (h_arg_7136 o) (e o)
    R := fun o => (Z o).2.1
    R' := fun o => (Z o).2.2
    eventually_norm_sub_fderiv_le_second_variable := h_loc_13516
    residue_affine_eq := fun o => combine_prime_power_residues_mod _ _
    cast_lift_eq := fun o => combine_prime_power_residues_mod _ _
    dec := ?_
    exists_weight_space_decomposition := ?_
    top := ?_ }⟩
  · refine key _ ?_
    intro o hA hB hG eva_108
    apply eva_108
    have h := congrArg (fun t => t.1) (h_loc_17059 o hA hB hG)
    have h' := congrArg (fun t => t.2.2.1) (h_loc_17059 o hA hB hG)
    simp only at h h'
    rw [h, h', hL o v]
    have := residue_add_mul_quotient (c := H * N' / p ^ (n + 1)) (Q := p ^ (n + 1)) hG.1 hG.2.1
    push_cast at this
    exact this.symm
  · refine key _ ?_
    intro o hA hB hG eva_108
    apply eva_108
    have h := congrArg (fun t => t.1) (h_loc_17059 o hA hB hG)
    have h' := congrArg (fun t => t.2.2.2) (h_loc_17059 o hA hB hG)
    have hY : h_arg_7136 o = (integer_representative_1 (fin_110 (prime_index_window_2 H N') o) : ZMod (p ^ n)) := congrArg Prod.snd hA
    simp only at h h'
    have hsum : combine_prime_power_residues p n (h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o) (Z o).1 +
        (p : ZMod (p ^ (n + 1))) * combine_prime_power_residues p n (h_arg_7136 o) (e o) =
        (shifted_index (v + p) (fin_110 (prime_index_window_2 H N') o) : ZMod (p ^ (n + 1))) := by
      rw [h, prime_mul_combined_residue hY, shifted_index_add]
      unfold residue_index_coordinates
      push_cast
      ring
    rw [hsum, h', hL o (v + p)]
    have := residue_add_mul_quotient (c := H * N' / p ^ (n + 1)) (Q := p ^ (n + 1)) hG.2.2.1 hG.2.2.2
    push_cast at this
    exact this.symm
  · refine ⟨residue_index_of_coordinates p n H N' v, residue_index_coordinates p n H N' v, key _ ?_, key _ ?_⟩
    · intro o hA hB hG eva_108
      apply eva_108
      exact ((congrArg (residue_index_of_coordinates p n H N' v) (h_loc_17059 o hA hB hG)).trans (residue_index_left_inverse hH hG)).symm
    · intro o hA hB hG eva_108
      exact eva_108 (h_loc_17059 o hA hB hG)

end com_125
