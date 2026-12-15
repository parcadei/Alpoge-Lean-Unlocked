module

public import P.ThetaLocalHeightConditions_M76218
import P.InvariantPairApproximation_M95002
import P.EnergyGapLePerturbedNormSq_M05311
import P.MatrixActionSmul_M23618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.HadamardConeMeasures
open MetricCone Had_100
open weighted_atlas_transform
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
open EquivariantVectorCovectorFamily PrimeMeasureOperators PrimeMeasureBounds_5
variable {ι : Type} (𝒢 : ι → EquivariantVectorCovectorFamily a) {X : EquivariantVectorCovectorFamily a}
structure ValuedChartConditions {η ε : ℝ} (Φ : EquivariantFiltrationFamily X η) (Φ' : EquivariantFiltrationFamily X ε) (D : Fin_101.MeasurePreservingSubmoduleMap M M) : Prop where
  H₀ : Φ'.H₀ = D.adjoint_sub_eq_smul_imaginary_unit Φ.H₀
  fix : ∀ x, (∀ i, (𝒢 i).local_height_condition_on_valuation_subring 0 x) → D.adjoint_sub_eq_smul_imaginary_unit x = x
  der_100 : ∀ δ, Φ.UniformTestBounds δ → Φ'.UniformTestBounds δ
variable {𝒢}
namespace ValuedChartConditions
variable {η η' ε : ℝ} {Φ : EquivariantFiltrationFamily X η} {Φ₁ : EquivariantFiltrationFamily X η'} {Φ' : EquivariantFiltrationFamily X ε} {D D' : Fin_101.MeasurePreservingSubmoduleMap M M}
theorem exists_root_reflection_matrix (Φ : EquivariantFiltrationFamily X η) : ValuedChartConditions 𝒢 Φ Φ (AdmissibleActionHom.exists_root_reflection_matrix a).siegel_value_le_of_polynomial_map.toMeasurePreservingSubmoduleMap :=
  ⟨rfl, fun _ _ => rfl, fun _ => id⟩
theorem trans (h : ValuedChartConditions 𝒢 Φ Φ₁ D) (h' : ValuedChartConditions 𝒢 Φ₁ Φ' D') : ValuedChartConditions 𝒢 Φ Φ' (D'.comp D) where
  H₀ := by rw [h'.H₀, h.H₀]; rfl
  fix x hx := by rw [Fin_101.MeasurePreservingSubmoduleMap.filtration_map_comp, h.fix x hx, h'.fix x hx]
  der_100 δ hs := h'.der_100 δ (h.der_100 δ hs)
variable (h : ValuedChartConditions 𝒢 Φ Φ' D)
include h
theorem bilinear_le_adjoint_transform {x : M.F} (hx : ∀ i, (𝒢 i).local_height_condition_on_valuation_subring 0 x) (y : M.F) : matrix_family_bilinear_form y x ≤ matrix_family_bilinear_form (D.adjoint_sub_eq_smul_imaginary_unit y) x := by
  simpa only [h.fix x hx] using bilinear_form_le_map D y x
theorem scaled_pairing_sub_quad_le {x x' : M.F} (hx : ∀ i, (𝒢 i).local_height_condition_on_valuation_subring 0 x ∧ (𝒢 i).local_height_condition_on_valuation_subring 0 x') :
    local_derivation_defect x x' Φ'.H₀ ≤ local_derivation_defect x x' Φ.H₀ := by
  rw [local_derivation_defect, local_derivation_defect, h.H₀]
  linarith [h.bilinear_le_adjoint_transform (fun i => (hx i).1) Φ.H₀, h.bilinear_le_adjoint_transform (fun i => (hx i).2) Φ.H₀]
theorem sig (hc : ∀ i, theta_transformation_law X (𝒢 i)) (hV : local_derivation_defect X.V X.V' Φ.H₀ ≤ 0) :
    Φ'.sig = D.adjoint_sub_eq_smul_imaginary_unit Φ.sig := by
  have definable_iterate_growth_bounds : D.adjoint_sub_eq_smul_imaginary_unit X.V' = X.V' := h.fix _ fun i => (local_height_pair_of_theta_law (hc i)).2
  have h₁ := h.bilinear_le_adjoint_transform (fun i => (local_height_pair_of_theta_law (hc i)).1) Φ.H₀
  have h₂ := X.compatible_vector_covector_pair.bilinear_le_adjoint_transform (D.adjoint_sub_eq_smul_imaginary_unit Φ.H₀)
  rw [EquivariantFiltrationFamily.sig, EquivariantFiltrationFamily.sig, h.H₀, map_sum_of_pairing_le D, adjoint_map_nnreal_smul, definable_iterate_growth_bounds]
  rw [adjoint_map_nnreal_smul, definable_iterate_growth_bounds, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right]
  rw [local_derivation_defect] at hV
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
end ValuedChartConditions
variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (hc : ∀ i, theta_transformation_law X (𝒢 i))
include hM hc
theorem exists_filtration_perturbation (i : ι) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∃ η > 0, ∀ Φ : EquivariantFiltrationFamily X η,
    ∃ (Φ' : EquivariantFiltrationFamily X ε) (D : Fin_101.MeasurePreservingSubmoduleMap M M),
      ValuedChartConditions 𝒢 Φ Φ' D ∧ local_derivation_defect ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  obtain ⟨η, hη, cut⟩ := EquivariantFiltrationFamily.exists_derivative_of_vanishing hM X hε
  have hB : 0 < isi_100 X.equivariant_pairing_2 + η + 1 := by linarith [matrix_norm_nonneg X.equivariant_pairing_2]
  have lim := (Mri_100.tendsto_dist_approx_zero ((𝒢 i).f 0)).add ((tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop (2 : ℝ))
  rw [add_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually (eventually_le_nhds (div_pos (half_pos hδ) hB))).exists
  have exists_integral_tuple_of_valuation_bound := trace_approximation_distance_bound hM (𝒢 i) n (θ := 0) (by simp) n
  generalize core_of_compatible_pair p (𝒢 i).adj_100 n 0 n = c at exists_integral_tuple_of_valuation_bound
  refine ⟨η, hη, fun Φ => ?_⟩
  obtain ⟨Φ', hH, hs⟩ := cut Φ _ exists_integral_tuple_of_valuation_bound.inv fun k hk => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    exacts [⟨exists_integral_tuple_of_valuation_bound.the_104 _ (hc i).1, exists_integral_tuple_of_valuation_bound.the_104 _ (hc i).2.1⟩,
      ⟨exists_integral_tuple_of_valuation_bound.the_104 _ (hc i).2.2.1, exists_integral_tuple_of_valuation_bound.the_104 _ (hc i).2.2.2⟩]
  have e₀ : Φ'.H₀ = _ := hH (e p 0)
  refine ⟨Φ', _, ⟨e₀, fun x hx => core_action_fixed _ (exists_integral_tuple_of_valuation_bound.the_104 x (hx i)), hs⟩, ?_⟩
  have key := mul_le_mul hn (show isi_100 Φ.H₀ ≤ isi_100 X.equivariant_pairing_2 + η + 1 by linarith [initial_norm_le_pairing_add Φ])
    (matrix_norm_nonneg _) (div_pos (half_pos hδ) hB).le
  rw [div_mul_cancel₀ _ hB.ne'] at key
  rw [e₀]
  refine (exists_integral_tuple_of_valuation_bound.scaled_pairing_sub_quad_le (y := c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) fun _ => c.filtration_pair_compatibility _).trans ?_
  rw [norm_map_1]
  linarith
theorem exists_valued_chart_maps (h : ∀ i k, theta_transformation_law (𝒢 i) (𝒢 k)) {δ : ℝ} (hδ : 0 < δ) (s : Finset ι) {ε : ℝ}
    (hε : 0 < ε) : ∃ η > 0, ∀ Φ : EquivariantFiltrationFamily X η, ∃ (Φ' : EquivariantFiltrationFamily X ε) (D : Fin_101.MeasurePreservingSubmoduleMap M M), ValuedChartConditions 𝒢 Φ Φ' D ∧
      ∀ i ∈ s, local_derivation_defect ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty => exact ⟨ε, hε, fun Φ => ⟨Φ, _, ValuedChartConditions.exists_root_reflection_matrix Φ, by simp⟩⟩
  | @insert i s _ ih =>
    obtain ⟨η₁, hη₁, one⟩ := exists_filtration_perturbation hM hc i hε hδ
    obtain ⟨η, hη, nonneg_of_nonneg_on_cuts⟩ := ih hη₁
    refine ⟨η, hη, fun Φ => ?_⟩
    obtain ⟨Φ₁, D, hD, hs⟩ := nonneg_of_nonneg_on_cuts Φ
    obtain ⟨Φ', D', hD', hi⟩ := one Φ₁
    refine ⟨Φ', _, hD.trans hD', (Finset.forall_mem_insert _ _ _).2 ⟨hi, fun k hk => ?_⟩⟩
    exact (hD'.scaled_pairing_sub_quad_le fun m => ⟨(h k m).1, (h k m).2.1⟩).trans (hs k hk)
end Ari_102.PrimeLocalAnalysis.HadamardConeMeasures
