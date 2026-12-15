import P.DisjointIndexBlocks_M18618
import P.PrimePowPos_M84837
import P.ExistsLevelCompatibleMap_M99027
import P.ExistsRingModelOfGaloisRatFunc_M34584

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

namespace ResidueSets_2

theorem polynomial_subspace_smul {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) {y : A.M.F} (hy : S.wit_100 y) (g : configuration_permutation_subgroup) :
    S.wit_100 (g • y) :=
  ⟨hy.1.aeval_preserves_congruence g, RealScaleEstimates.bounded_filtration_permute hy.2.1 g, (A.degree_invariant_of_weight_parity g hy.1).trans_le hy.2.2⟩

end ResidueSets_2

open ResidueSets_2 in
theorem finite_core_property : core_comparison_condition_5 := by
  classical
  intro hM hT h_loc_22387 A n S I y δ e m h_le_2504 h_loc_8905
  have hK := hM S
  have h_cont_63 : ∀ (P : A.IntegralFieldRealization) (k : configuration_permutation_subgroup), A.map_105 P (k • y) = k • A.map_105 P y := fun P k => A.residue_map_permute P k y
  refine ⟨?_, fun h_loc_2028 h => ?_⟩
  · obtain ⟨vector_submodule_of_matrix, hB1, h1⟩ := h_loc_8905
    obtain ⟨N₀, hN₀⟩ := w_arith.E.IntegralZeroSetBounds.InseparableResidueComparison.polynomial_point_condition.exists_ring_model_of_galois_rat_func S.W (fun P J => P ∉ vector_submodule_of_matrix →
        ∃ (Γ : Type) (V : characteristic_locus → Γ) (w : (A.exists_residue_specialization P).M.F), DependsOn V (J : Set prime_measure_index) ∧
        Indep V (PrimeLocalAnalysis.fin_110 I) ∧
        (∀ h : configuration_permutation_subgroup, prime_power_lift_condition_reindex h V = V → h • w = w) ∧ (∀ g : configuration_permutation_subgroup, Indep (prime_power_lift_condition_reindex g V) V → dist w (g • w) ≤ δ) ∧
        dist (A.map_105 P y) w ≤ e)
      (fun P J J' blo_104 hq hP => by
        obtain ⟨Γ, V, w, hE, h_mem_588⟩ := hq hP
        exact ⟨Γ, V, w, w_arith.E.IntegralZeroSetBounds.InseparableResidueComparison.polynomial_point_condition.depends_on_mono hE blo_104, h_mem_588⟩)
      (fun P hP => by
        by_cases h_loc_24806 : P ∈ vector_submodule_of_matrix
        · exact ⟨∅, fun h => absurd h_loc_24806 h⟩
        · obtain ⟨Γ, V, w, h_loc_10636, h_mem_588⟩ := h1 P hP h_loc_24806
          obtain ⟨J, blo_104⟩ := h_loc_10636.1
          exact ⟨J, fun _ => ⟨Γ, V, w, blo_104, h_loc_10636, h_mem_588⟩⟩)
    obtain ⟨g, K', hK', h_loc_4299⟩ := PrimeLocalAnalysis.exists_disjoint_translate ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
    have exists_normalized_moment_derivative : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
      rcases Finset.mem_union.1 hx with h | h
      · exact (Finset.mem_sdiff.1 h).2 hxI
      · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
    have has_deriv_at_linear_mul_difference : Disjoint K' ((I ∪ N₀) \ I) :=
      Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
    have hsub : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
      simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
    have residue_pair_value_1 : w_arith.E.IntegralZeroSetBounds.permutation_support_condition I g := ⟨(I ∪ N₀) \ I ∪ K', exists_normalized_moment_derivative, (PrimeLocalAnalysis.residue_index_sets_compatible.renaming h_loc_4299).1⟩
    refine ⟨g, residue_pair_value_1, ?_⟩
    obtain ⟨-, -, h_loc_8922⟩ := hT S y (g • y) h_le_2504 (polynomial_subspace_smul S h_le_2504 g)
    have h_loc_13518 : S.hol_101 m fun P => ∃ (Γ : Type) (V : characteristic_locus → Γ) (w : (A.exists_residue_specialization P).M.F),
        DependsOn V (N₀ : Set prime_measure_index) ∧ Indep V (PrimeLocalAnalysis.fin_110 I) ∧
        (∀ h : configuration_permutation_subgroup, prime_power_lift_condition_reindex h V = V → h • w = w) ∧
        (∀ g : configuration_permutation_subgroup, Indep (prime_power_lift_condition_reindex g V) V → dist w (g • w) ≤ δ) ∧ dist (A.map_105 P y) w ≤ e :=
      ⟨vector_submodule_of_matrix, hB1, fun P hP h_loc_24806 => hN₀ P hP h_loc_24806⟩
    refine hK.mono (hK.and h_loc_13518 h_loc_8922) le_rfl fun Q _ hQ => ?_
    obtain ⟨⟨Γ, V, w, h_loc_13491, h_loc_10636, hfix, homogeneous_component_mem_move, hdist⟩, -, h2b, -⟩ := hQ
    rw [h_cont_63 Q g] at h2b
    have h_loc_24898 : DependsOn V ((I ∪ ((I ∪ N₀) \ I) : Finset prime_measure_index) : Set prime_measure_index) :=
      w_arith.E.IntegralZeroSetBounds.InseparableResidueComparison.polynomial_point_condition.depends_on_mono h_loc_13491 (Finset.subset_union_right.trans hsub)
    have h_loc_9987 := w_arith.E.IntegralZeroSetBounds.InseparableResidueComparison.Indep.finset_bound_holds V I ((I ∪ N₀) \ I) K' g exists_normalized_moment_derivative has_deriv_at_linear_mul_difference h_loc_24898 h_loc_4299 h_loc_10636
    refine ⟨Γ × Γ, PrimeLocalAnalysis.exi_114 (prime_power_lift_condition_reindex g V) V, w ⊞₂ g • w, h_loc_9987.2, fun h hh => ?_,
      fun g' => (h_loc_22387 (A.exists_residue_specialization Q) V w δ h_loc_10636.1 hfix homogeneous_component_mem_move).2 g g' h_loc_9987.1, ?_⟩
    · have hA : prime_power_lift_condition_reindex h (prime_power_lift_condition_reindex g V) = prime_power_lift_condition_reindex g V := congrArg (fun F : characteristic_locus → Γ × Γ => fun ω => (F ω).1) hh
      have hB : prime_power_lift_condition_reindex h V = V := congrArg (fun F : characteristic_locus → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have h_loc_18451 : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          change prime_power_lift_condition_reindex g⁻¹ (prime_power_lift_condition_reindex h (prime_power_lift_condition_reindex g V)) = V
          rw [hA]; exact funext fun ω => congrArg V (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (w ⊞₂ g • w) = h • w ⊞₂ h • (g • w) := NormalizedMeasureAction.action_map_add (A.exists_residue_specialization Q) h w (g • w)
        _ = w ⊞₂ g • w := by rw [hw, h_loc_18451]
    · have height_bound_scaled_monomial := MetricCone.dist_translate_scaled_sum (A.map_105 Q y) (g • A.map_105 Q y) w (g • w)
      have evr_100 := _root_.dist_smul g (A.map_105 Q y) w
      have exi_200 := dist_triangle (A.map_105 Q (y ⊞₂ g • y)) (A.map_105 Q y ⊞₂ g • A.map_105 Q y) (w ⊞₂ g • w)
      linarith
  ·
    obtain ⟨-, -, h_loc_8922⟩ := hT S y (h • y) h_le_2504 (polynomial_subspace_smul S h_le_2504 h)
    obtain ⟨P, h_loc_19122, ⟨Γ, V, x, h_loc_10636, hfix, homogeneous_component_mem_move, hdist⟩, -, -, h_loc_14963, -⟩ :=
      hK.exists_of_small_exception (hK.and h_loc_8905 h_loc_8922) h_loc_2028
    rw [h_cont_63 P h] at h_loc_14963
    have hx := (h_loc_22387 (A.exists_residue_specialization P) V x δ h_loc_10636.1 hfix homogeneous_component_mem_move).1 h
    have a1 := dist_triangle4 (A.map_105 P y) x (h • x) (h • A.map_105 P y)
    have evr_100 := _root_.dist_smul h x (A.map_105 P y)
    have blm_100 := dist_comm x (A.map_105 P y)
    linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
