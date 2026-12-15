import P.ValuedLatticeSplittingEstimate_M62180
import P.ListSumMapMul_M08147
import P.LatticeRelationEqZeroOfLe_M43995
import P.PrimeModularNat_M81235
import P.ListCoverConditionHolds_M75054
import P.OneLeLogNormDiscrSum_M88900
import P.ListProductBoundEqSum_M42227
import P.FiniteListResidueTheorem_M92978
import P.PrimeResidueListTheorem_M63969
import P.FiniteListComputation_M93410
import P.ListConditionHolds_M85664

namespace w_arith.AllDegreesForm_1
open Ari_102 Ari_102.number_field_zeta_condition w_arith.E w_arith.E.PrimeListAlgorithms
open Ari_102.Pri_101 (RationalUltrascale)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

variable {T : FiniteVariableData} {s : RationalUltrascale} {m : ℕ} {dp : T.V → T.ι → ℝ} {p : ℕ} [Fact p.Prime]
  {W : PrimeLocalAnalysis.prime_measure_space_2 p} {A : Type} [Fintype A]

theorem valued_lattice_splitting_estimate (L : ValuedLatticeRealization T s m dp (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)))
    (hH : CubicSplittingHeightData T s m) (factorial_smul_divided_power : ∀ r ∈ T.rules, ∀ f ∈ r.pl, 0 ≤ dp r.z f.ϖ ∧ dp r.z f.ϖ ≤ 1)
    (ξ : local_measure_index W T.n) (Z : A → characteristic_locus → ZMod (p ^ T.n)) (wr : G.NormalizedWeightCoordinates T.dep → A → witt_vector_ring p) (σ : ℝ)
    (Y : T.V → T.ι → witt_vector_ring p) (hY : Y T.o = 0)
    (h_loc_23210 : ∀ x ∈ differential_membership_iff T s, |Con_101.val (x.eval L.val) -
      Con_101.val ((x.map (G.WeightedResidueData.map fun v : WittCoordinateLift T => Y v.1)).eval (weighted_residue_subobject ξ Z wr σ))| ≤
        matrix_list_prod_bound x * (1 / (1200 * (m : ℝ) ^ 6))) :
    E.lattice_length_condition T (fun x x' => Con_101.rel (lattice_pair_element ξ Z wr σ s Y x) (lattice_pair_element ξ Z wr σ s Y x'))
      dp (1 / m) := by
  have hε : (0 : ℝ) ≤ (1 / (1200 * (m : ℝ) ^ 6)) := by positivity
  have hw : 14 * m ^ 3 ≤ 35 * m ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
  have h_loc_4259 := InseparableResidueComparison.finite_list_cover_condition_holds InseparableResidueComparison.list_cover_condition_holds
  have h_loc_10714 := prime_modular_nat h_loc_4259 prime_modular_finset finite_configuration_criterion prime_residue_principle finite_residue_principle_1 modular_counting_principle InseparableResidueComparison.finite_list_computation
  have hPl := finite_list_condition_of_enumeration h_loc_4259 h_loc_10714 prime_residue_principle finite_configuration_criterion finite_residue_principle_1 modular_counting_principle InseparableResidueComparison.finite_list_computation InseparableResidueComparison.prime_residue_list_theorem
  have hR := prime_list_residue_theorem hPl InseparableResidueComparison.list_cover_condition_holds prime_residue_principle finite_configuration_criterion finite_residue_principle_1 InseparableResidueComparison.finite_list_residue_theorem
    InseparableResidueComparison.prime_modular_list modular_counting_principle InseparableResidueComparison.finite_list_computation InseparableResidueComparison.prime_residue_list_theorem
  have hrd := valued_lattice_splitting_estimate_1 L hH hε le_rfl ξ Z wr σ Y hY h_loc_23210
  obtain ⟨-, -, hk⟩ := hH.wf.card
  intro r hr
  have h_loc_17530 := hR T s m dp _ _ L hH hε hw r hr
  obtain ⟨-, -, -, h_ne_zero_669, h_loc_9386, hlen, mat_106⟩ := InseparableResidueComparison.finite_list_computation T hH.wf T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ dp r.z f.ϖ * f.g ∧ dp r.z f.ϖ * f.g ≤ T.k := by
    intro f hf
    obtain ⟨has_matrix_derivative_at_ratio, exists_normalized_moment_derivative⟩ := factorial_smul_divided_power r hr f hf
    obtain ⟨hg0, hgk, -⟩ := mat_106 f hf
    exact ⟨mul_nonneg has_matrix_derivative_at_ratio hg0, (mul_le_mul exists_normalized_moment_derivative hgk hg0 zero_le_one).trans_eq (one_mul _)⟩
  obtain ⟨analytic_geometry, hC⟩ :=
    list_condition_holds r.pl (fun f => dp r.z f.ϖ * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, rea_104⟩ := hrd r hr
  have ht := list_criterion r.pl (fun f => dp r.z f.ϖ * f.g)
    (fun f => Con_101.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => Con_101.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => Con_101.rel (lattice_pair_element ξ Z wr σ s Y r.S) (lattice_pair_element ξ Z wr σ s Y f.P))
    (fun f => Con_101.rel (lattice_pair_element ξ Z wr σ s Y r.S)
      (lattice_pair_element ξ Z wr σ s Y (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (Con_101.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (Con_101.rel (lattice_pair_element ξ Z wr σ s Y r.S) (lattice_pair_element ξ Z wr σ s Y (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity)
    (fun f hf => (hc f hf).1) hr1 rea_104 h_loc_17530
  exact ht.trans (add_le_add le_rfl (prime_measure_bound_2 T.k m _ r.γ s.N hk hH.k hH.index_mem analytic_geometry hC h_ne_zero_669 h_loc_9386))

end w_arith.AllDegreesForm_1
