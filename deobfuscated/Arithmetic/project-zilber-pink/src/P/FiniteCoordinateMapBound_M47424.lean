module
public import P.FiniteResidueIndex_M37236
public import P.JointEventCardEstimate_M84506
public import P.ScaledEntropyErrorLeInvPow_M44968
public import P.FiniteRangeComparison_M77547
public import P.CombinePrimePowerResiduesMod_M54255

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Field.Quantitative_1.GeneralPosition_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone com_125.PrimeMeasureWeights com_125.PrimeIntegrals_1

variable {p : ℕ} [Fact p.Prime]

theorem finite_coordinate_map_bound (W : prime_measure_space_2 p) {n : ℕ} {I₀ : Finset prime_measure_index} {h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)}
    (h_loc_23810 : siegel_uniformization_1 (exi_114 h_arg_9710 h_arg_7136)) {ρ' : Type} [Fintype ρ'] [Nonempty ρ'] [DecidableEq ρ']
    (φ : ((m : I₀) → Fin (SizedAtLeastTwo.size (m : prime_measure_index))) → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ')
    {PairedRepresentationBounds : Set ((m : I₀) → Fin (SizedAtLeastTwo.size (m : prime_measure_index)))} (hφ : Set.InjOn φ PairedRepresentationBounds)
    (hc : Fintype.card (ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ') ≤
      Fintype.card ((m : I₀) → Fin (SizedAtLeastTwo.size (m : prime_measure_index))))
    (ℓ galois_coordinate_eq : ((m : I₀) → Fin (SizedAtLeastTwo.size (m : prime_measure_index))) → ℤ) (dec : ZMod (p ^ (n + 1)) × ρ' → ℤ)
    (h_mem_1416 : Function.Injective dec) (hℓ : ∀ x ∈ PairedRepresentationBounds, ℓ x = dec ((φ x).1, (φ x).2.2.1))
    (h_le_4752 : ∀ x ∈ PairedRepresentationBounds, galois_coordinate_eq x = dec ((φ x).1 + (p : ZMod (p ^ (n + 1))) * (((φ x).2.1.val : ℕ) : ZMod (p ^ (n + 1))),
      (φ x).2.2.2))
    (v : ℤ) {τ₀ : ℝ} (h_loc_6163 : 0 ≤ τ₀)
    (h_loc_11213 : thi_100 (fun o => (h_arg_9710 o, h_arg_7136 o) ≠ ((((φ (fin_110 I₀ o)).1.val : ℕ) : ZMod (p ^ n)) -
      (v : ZMod (p ^ n)) * (φ (fin_110 I₀ o)).2.1, (φ (fin_110 I₀ o)).2.1)) ≤ 2 * τ₀)
    (hτ : 4 * τ₀ + 2 * thi_100 (fun o => fin_110 I₀ o ∉ PairedRepresentationBounds) ≤ 1) :
    Nonempty (FiniteResidueIndex W n v h_arg_9710 h_arg_7136 I₀ (fun o => ℓ (fin_110 I₀ o)) (fun o => galois_coordinate_eq (fin_110 I₀ o))
      (2 * int_to_lex_product (4 * τ₀ + 2 * thi_100 (fun o => fin_110 I₀ o ∉ PairedRepresentationBounds))
        (Real.log (Fintype.card ((m : I₀) → Fin (SizedAtLeastTwo.size (m : prime_measure_index)))) + 2))) := by
  classical
  have hpp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hpp.ne_zero⟩
  haveI : Nonempty ((m : I₀) → Fin (SizedAtLeastTwo.size (m : prime_measure_index))) := by
    refine Fintype.card_pos_iff.mp (lt_of_lt_of_le Fintype.card_pos hc)
  let G : (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ') → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ' :=
    fun t => (combine_prime_power_residues p n t.1.1 t.2.1, t.1.2, t.2.2.1, t.2.2.2)
  have hG : Function.Bijective G := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, y⟩, d, r, r'⟩ ⟨⟨x₂, y₂⟩, d₂, r₂, r₂'⟩ h
      simp only [G, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have k := combine_prime_power_residues_injective (p := p) (n := n)
        (show (fun variable_dvd_sub_constant_1 : ZMod (p ^ n) × ZMod p => combine_prime_power_residues p n variable_dvd_sub_constant_1.1 variable_dvd_sub_constant_1.2) (x, d) =
          (fun variable_dvd_sub_constant_1 : ZMod (p ^ n) × ZMod p => combine_prime_power_residues p n variable_dvd_sub_constant_1.1 variable_dvd_sub_constant_1.2) (x₂, d₂) from h1)
      simp only [Prod.mk.injEq] at k
      obtain ⟨rfl, rfl⟩ := k
      subst h2 h3 h4
      rfl
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  let h_loc_16674 := Equiv.ofBijective G hG
  obtain ⟨V, h_arg_13208⟩ : ∃ V : characteristic_locus → (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ'),
      V = fun o => h_loc_16674.symm (φ (fin_110 I₀ o)) := ⟨_, rfl⟩
  have h_mem_389 : ∀ o, G (V o) = φ (fin_110 I₀ o) := by
    intro o
    rw [h_arg_13208]
    exact Equiv.ofBijective_apply_symm_apply G hG _
  have hc' : Fintype.card ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')) ≤
      Fintype.card ((m : I₀) → Fin (SizedAtLeastTwo.size (m : prime_measure_index))) := by
    rw [Fintype.card_congr h_loc_16674]
    exact hc
  have h_loc_11455 : ∀ A : Finset ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')),
      thi_100 (fun o => V o ∈ A) ≤ A.card / Fintype.card ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')) +
        thi_100 (fun o => fin_110 I₀ o ∉ PairedRepresentationBounds) := by
    intro A
    rw [h_arg_13208]
    exact image_event_card_bound (finite_projection_uniformization I₀) (fun x => h_loc_16674.symm (φ x)) (h_loc_16674.symm.injective.comp_injOn hφ) hc' A
  have h_loc_11553 : Loc V := by
    rw [h_arg_13208]
    exact (FiniteMeasureModels.loc_finite_coordinate_projection I₀).comp fun x => h_loc_16674.symm (φ x)
  have h_loc_2325 : siegel_uniformization_1 fun o => (h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o, h_arg_7136 o) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_23810
      ⟨fun norm_bound_operator_action => (norm_bound_operator_action.1 + (v : ZMod (p ^ n)) * norm_bound_operator_action.2, norm_bound_operator_action.2), fun norm_bound_operator_action => (norm_bound_operator_action.1 - (v : ZMod (p ^ n)) * norm_bound_operator_action.2, norm_bound_operator_action.2),
        fun norm_bound_operator_action => by simp, fun norm_bound_operator_action => by simp⟩
  have h0 : thi_100 (fun o => (h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o, h_arg_7136 o) ≠ (V o).1) ≤ 2 * τ₀ := by
    refine le_trans (ResidueSums.event_functional_mono ?_) h_loc_11213
    intro o eva_108 heq
    apply eva_108
    rw [Prod.mk.injEq] at heq
    obtain ⟨ha, hb⟩ := heq
    have g1 : (φ (fin_110 I₀ o)).1 = combine_prime_power_residues p n (V o).1.1 (V o).2.1 := (congrArg Prod.fst (h_mem_389 o)).symm
    have g2 : (φ (fin_110 I₀ o)).2.1 = (V o).1.2 := (congrArg (fun t => t.2.1) (h_mem_389 o)).symm
    refine Prod.ext ?_ ?_
    · show h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o = (V o).1.1
      rw [ha, hb, g1, combine_prime_power_residues_mod]
      ring
    · show h_arg_7136 o = (V o).1.2
      rw [hb, g2]
  obtain ⟨Z, int_109, h_loc_6571⟩ := joint_event_card_estimate h_loc_11553 h_loc_11455 h_loc_2325 h0
  obtain ⟨e, he, h_loc_7060⟩ := exists_independent_subset_rank_bound (ZMod p) int_109.1
  have h_loc_1829 : siegel_uniformization_1 (exi_114 (exi_114 (fun o => (h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o, h_arg_7136 o)) Z) e) :=
    uniform_pair_iff.2 ⟨int_109, he, h_loc_7060.symm⟩
  let F : ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')) × ZMod p →
      ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × ρ' × ρ' :=
    fun t => (combine_prime_power_residues p n t.1.1.1 t.1.2.1, combine_prime_power_residues p n t.1.1.2 t.2, t.1.2.2.1, t.1.2.2.2)
  have hF : Function.Bijective F := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨x, y⟩, d, r, r'⟩, d'⟩ ⟨⟨⟨x₂, y₂⟩, d₂, r₂, r₂'⟩, d₂'⟩ h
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
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  have h_loc_13516 := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_1829 (Equiv.ofBijective F hF)
  have key : ∀ A : characteristic_locus → Prop, (∀ o, (h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o, h_arg_7136 o) = (V o).1 → Z o = (V o).2 →
      fin_110 I₀ o ∈ PairedRepresentationBounds → ¬ A o) → thi_100 A ≤ 4 * τ₀ + 2 * thi_100 (fun o => fin_110 I₀ o ∉ PairedRepresentationBounds) := by
    intro A hA
    have s1 : thi_100 A ≤ thi_100 (fun o => (h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o, h_arg_7136 o) ≠ (V o).1) +
        thi_100 (fun o => Z o ≠ (V o).2 ∨ fin_110 I₀ o ∉ PairedRepresentationBounds) := by
      refine ResidueSums.measure_le_add_of_cover ?_
      intro o h1 h2 h_loc_19119
      push_neg at h1 h2
      exact hA o h1 h2.1 h2.2 h_loc_19119
    have s2 : thi_100 (fun o => Z o ≠ (V o).2 ∨ fin_110 I₀ o ∉ PairedRepresentationBounds) ≤
        thi_100 (fun o => Z o ≠ (V o).2) + thi_100 (fun o => fin_110 I₀ o ∉ PairedRepresentationBounds) := by
      refine ResidueSums.measure_le_add_of_cover ?_
      intro o h1 h2 h3
      exact h3.elim h1 h2
    linarith
  have h_loc_17059 : ∀ o, (h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o, h_arg_7136 o) = (V o).1 → Z o = (V o).2 →
      (combine_prime_power_residues p n (h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o) (Z o).1, h_arg_7136 o, (Z o).2.1, (Z o).2.2) =
        φ (fin_110 I₀ o) := by
    intro o hA hB
    have hA1 : h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o = (V o).1.1 := congrArg Prod.fst hA
    have hA2 : h_arg_7136 o = (V o).1.2 := congrArg Prod.snd hA
    rw [hA1, hA2, hB]
    exact h_mem_389 o
  have hτ' : 0 ≤ 4 * τ₀ + 2 * thi_100 (fun o => fin_110 I₀ o ∉ PairedRepresentationBounds) := by
    have := ResidueSums.frame_weight_nonneg (fun o => fin_110 I₀ o ∉ PairedRepresentationBounds)
    linarith
  have exh_100 : ∀ k : ℕ, k ≤ Fintype.card ((m : I₀) → Fin (SizedAtLeastTwo.size (m : prime_measure_index))) →
      Real.log k ≤ Real.log (Fintype.card ((m : I₀) → Fin (SizedAtLeastTwo.size (m : prime_measure_index)))) + 2 := by
    intro k hk
    have h_loc_23187 : 0 ≤ Real.log (Fintype.card ((m : I₀) → Fin (SizedAtLeastTwo.size (m : prime_measure_index)))) :=
      Real.log_natCast_nonneg _
    rcases Nat.eq_zero_or_pos k with rfl | matrix_comparison_of_local_data
    · simp only [Nat.cast_zero, Real.log_zero]
      linarith
    · have := Real.log_le_log (by exact_mod_cast matrix_comparison_of_local_data) (Nat.cast_le.mpr hk)
      linarith
  have r₀ : ρ' := Classical.arbitrary ρ'
  have h_le_1152 : Fintype.card (ZMod (p ^ (n + 1)) × ρ') ≤
      Fintype.card ((m : I₀) → Fin (SizedAtLeastTwo.size (m : prime_measure_index))) := by
    refine le_trans (Fintype.card_le_of_injective (fun a : ZMod (p ^ (n + 1)) × ρ' => (a.1, (0 : ZMod (p ^ n)),
      a.2, r₀)) ?_) hc
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.2.1
  have h_loc_1722 : ∀ f : ((m : I₀) → Fin (SizedAtLeastTwo.size (m : prime_measure_index))) → ℤ,
      Real.log (Finset.univ.image f).card ≤
        Real.log (Fintype.card ((m : I₀) → Fin (SizedAtLeastTwo.size (m : prime_measure_index)))) + 2 :=
    fun f => exh_100 _ (Finset.card_image_le.trans (by rw [Finset.card_univ]))
  refine ⟨{
    ρ := ρ'
    E₁ := fun o => combine_prime_power_residues p n (h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o) (Z o).1
    E₂ := fun o => combine_prime_power_residues p n (h_arg_7136 o) (e o)
    R := fun o => (Z o).2.1
    R' := fun o => (Z o).2.2
    eventually_norm_sub_fderiv_le_second_variable := h_loc_13516
    residue_affine_eq := fun o => combine_prime_power_residues_mod _ _
    cast_lift_eq := fun o => combine_prime_power_residues_mod _ _
    observable_projection := fun o o' h => congrArg ℓ h
    observable_projection_prime := fun o o' h => congrArg galois_coordinate_eq h
    mab_100 := ?_
    valuation_aeval_lt_one_iff_specialize := ?_
    projection_dist_le := ?_ }⟩
  · refine finite_range_comparison W (show Loc fun o => ℓ (fin_110 I₀ o) from (FiniteMeasureModels.loc_finite_coordinate_projection I₀).comp ℓ)
      (show Loc (exi_114 (fun o => combine_prime_power_residues p n (h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o) (Z o).1) fun o => (Z o).2.1) from ResidueSums.loc_map_two h_loc_1829.1 (ResidueSums.loc_const ()) fun t _ => (combine_prime_power_residues p n t.1.1.1 t.1.2.1, t.1.2.2.1))
      dec (Function.invFun dec) (Finset.univ.image ℓ) Finset.univ
      (fun o => Finset.mem_image_of_mem ℓ (Finset.mem_univ _)) (fun _ => Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (h_loc_1722 ℓ) (exh_100 _ (by rw [Finset.card_univ]; exact h_le_1152))
    · intro o hA hB hG eva_108
      apply eva_108
      rw [hℓ _ hG, ← h_loc_17059 o hA hB]
    · intro o hA hB hG eva_108
      apply eva_108
      have h1 : ℓ (fin_110 I₀ o) = dec (combine_prime_power_residues p n (h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o) (Z o).1, (Z o).2.1) := by
        rw [hℓ _ hG, ← h_loc_17059 o hA hB]
      show _ = Function.invFun dec (ℓ (fin_110 I₀ o))
      rw [h1, Function.leftInverse_invFun h_mem_1416]
  · refine finite_range_comparison W (show Loc fun o => galois_coordinate_eq (fin_110 I₀ o) from (FiniteMeasureModels.loc_finite_coordinate_projection I₀).comp galois_coordinate_eq)
      (show Loc (exi_114 (fun o => combine_prime_power_residues p n (h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o) (Z o).1 +
        (p : ZMod (p ^ (n + 1))) * combine_prime_power_residues p n (h_arg_7136 o) (e o)) fun o => (Z o).2.2) from ResidueSums.loc_map_two h_loc_1829.1 (ResidueSums.loc_const ()) fun t _ => (combine_prime_power_residues p n t.1.1.1 t.1.2.1 +
        (p : ZMod (p ^ (n + 1))) * combine_prime_power_residues p n t.1.1.2 t.2, t.1.2.2.2))
      dec (Function.invFun dec) (Finset.univ.image galois_coordinate_eq) Finset.univ
      (fun o => Finset.mem_image_of_mem galois_coordinate_eq (Finset.mem_univ _)) (fun _ => Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (h_loc_1722 galois_coordinate_eq) (exh_100 _ (by rw [Finset.card_univ]; exact h_le_1152))
    all_goals
      intro o hA hB hG
      have hm : (p : ZMod (p ^ (n + 1))) * combine_prime_power_residues p n (h_arg_7136 o) (e o) =
          (p : ZMod (p ^ (n + 1))) * (((h_arg_7136 o).val : ℕ) : ZMod (p ^ (n + 1))) := by
        rw [prime_mul_combined_residue (Y := ((h_arg_7136 o).val : ℤ)) (by simp)]
        push_cast
        ring
      have h1 : galois_coordinate_eq (fin_110 I₀ o) = dec (combine_prime_power_residues p n (h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o) (Z o).1 +
          (p : ZMod (p ^ (n + 1))) * combine_prime_power_residues p n (h_arg_7136 o) (e o), (Z o).2.2) := by
        rw [h_le_4752 _ hG, ← h_loc_17059 o hA hB, hm]
      intro eva_108
      apply eva_108
    · exact h1
    · show _ = Function.invFun dec (galois_coordinate_eq (fin_110 I₀ o))
      rw [h1, Function.leftInverse_invFun h_mem_1416]
  · refine finite_range_comparison W (FiniteMeasureModels.loc_finite_coordinate_projection I₀)
      (show Loc fun o => (combine_prime_power_residues p n (h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o) (Z o).1, h_arg_7136 o, (Z o).2.1, (Z o).2.2) from
        ResidueSums.loc_map_two h_loc_1829.1 h_loc_23810.1 fun t e' => (combine_prime_power_residues p n t.1.1.1 t.1.2.1, e'.2, t.1.2.2.1, t.1.2.2.2))
      (Function.invFunOn φ PairedRepresentationBounds) φ Finset.univ Finset.univ
      (fun _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (exh_100 _ (by rw [Finset.card_univ])) (exh_100 _ (by rw [Finset.card_univ]; exact hc))
    · intro o hA hB hG eva_108
      apply eva_108
      have hx := h_loc_17059 o hA hB
      show _ = Function.invFunOn φ PairedRepresentationBounds
        (combine_prime_power_residues p n (h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o) (Z o).1, h_arg_7136 o, (Z o).2.1, (Z o).2.2)
      rw [hx]
      exact (hφ.leftInvOn_invFunOn hG).symm
    · intro o hA hB hG eva_108
      exact eva_108 (h_loc_17059 o hA hB)

end com_125.Field.Quantitative_1.GeneralPosition_1
