module
public import P.ConeOfNonnegativeFamily_M90789
public import P.PairTransformApply_M66120
public import P.PairedIntegralsEqDiagonal_M43883
public import P.PolynomialExpressionBoundMapOfMonomial_M47207
public import P.FinsetSumCharacterCongr_M81169
public import P.SquareCornerBounds_M41576
public import P.UniformizationPairOfNe_M09649
public import P.FinitePolynomialSystemEstimate_M68863
public import P.EventuallyNormSubFderivLeSecondVariabl_M49789
public import P.TendstoOfFlatValuationTransfer_M08107

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeMeasure_3
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 PrimeMeasureEstimates_1

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] (D : CommonMeasureFamily W) {n : ℕ}


theorem indicator_transform_shear {e f : characteristic_locus → ZMod p} (he : siegel_uniformization_1 (exi_114 e f)) {κ : ZMod p} (hκ : κ ≠ 0) {β : ℝ → ℝ≥0}
    (hβ : measurable_bounded_on_fundamental_interval p β) :
    D.indicator_transform_at_six β e ⊞₂ D.indicator_transform_at_six β f = D.indicator_transform_at_six β (fun ω => e ω + κ * f ω) ⊞₂ D.indicator_transform_at_six β f ∧
      D.indicator_transform_at_six β e ⊞₂ D.indicator_transform_at_six β (fun ω => e ω + κ * f ω) = D.indicator_transform_at_six β e ⊞₂ D.indicator_transform_at_six β f := by
  obtain ⟨B, -, hF⟩ := com_125.Cone.PrimeMeasure_14.pair_transform_apply D he
  have combine_arithmetic_bounds : ∀ s : OnePoint (ZMod p), lattice_atlas_compatible p 2 (projective_line_vector_1 s) := by
    intro s l hl
    rw [Finset.mem_range]
    by_contra exc_100
    have h0 : (0 : ℕ) ≠ l := by omega
    have h1 : (1 : ℕ) ≠ l := by omega
    apply Finsupp.mem_support_iff.1 hl
    induction s using OnePoint.rec with
    | infty => simp [projective_line_vector_1, Ari_102.PrimeLocalAnalysis.e, h1]
    | coe s => simp [projective_line_vector_1, Ari_102.PrimeLocalAnalysis.e, h0, h1]
  have coefficient_linear_map_3 : ∀ s, ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B β s =
      D.indicator_transform_at_six β (fun ω => ∑ α : Fin 2, (projective_line_vector_1 s) α * (![e, f] : Fin 2 → characteristic_locus → ZMod p) α ω) :=
    fun s => hF β (projective_line_vector_1 s) hβ (basis_add_smul_ne_zero s) (combine_arithmetic_bounds s)
  have analytic_at_of_local_condition : ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B β ((0 : ZMod p) : OnePoint (ZMod p)) = D.indicator_transform_at_six β e := by
    rw [coefficient_linear_map_3]; congr 1; funext ω; simp [projective_line_vector_1, Ari_102.PrimeLocalAnalysis.e, Fin.sum_univ_two]
  have h_le_710 : ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B β (κ : OnePoint (ZMod p)) = D.indicator_transform_at_six β (fun ω => e ω + κ * f ω) := by
    rw [coefficient_linear_map_3]; congr 1; funext ω; simp [projective_line_vector_1, Ari_102.PrimeLocalAnalysis.e, Fin.sum_univ_two]
  have h_loc_10482 : ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B β OnePoint.infty = D.indicator_transform_at_six β f := by
    rw [coefficient_linear_map_3]; congr 1; funext ω; simp [projective_line_vector_1, Ari_102.PrimeLocalAnalysis.e, Fin.sum_univ_two]
  have n0 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have h_le_6674 : (κ : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have h_loc_22662 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ (κ : OnePoint (ZMod p)) := by
    rw [Ne, OnePoint.coe_eq_coe]; exact fun h => hκ h.symm
  have v1 := (ContinuousMeasureTheory_1.pair_decomposition_of_ne B hβ n0).1
  have v2 := (ContinuousMeasureTheory_1.pair_decomposition_of_ne B hβ h_le_6674).1
  have v3 := (ContinuousMeasureTheory_1.pair_decomposition_of_ne B hβ h_loc_22662).1
  rw [analytic_at_of_local_condition, h_loc_10482] at v1
  rw [h_le_710, h_loc_10482] at v2
  rw [analytic_at_of_local_condition, h_le_710] at v3
  exact ⟨v1.symm.trans v2, v3.symm.trans v1⟩

section Sums

variable {K : Set W.M.F} {u v : ℕ → characteristic_locus → ZMod p}

omit [W.IsDense] in
theorem sum_mem_pow_bound (hK : AdditivePairingCone K) (hm : ∀ i < n, ∀ γ, measurable_bounded_on_fundamental_interval p γ → D.indicator_transform_at_six γ (u i) ∈ K) {β : ℕ → ℝ → ℝ≥0}
    (hβ : ∀ i, measurable_bounded_on_fundamental_interval p (β i)) : (prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (β i) (u i)) ∈ K :=
  (PrimeAverages.box_cone_generated hK).prime_power_fiber_scaling_finset_sum fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i)

theorem character_sum_measurable_bound (hK : AdditivePairingCone K) (hm : ∀ i < n, ∀ γ, measurable_bounded_on_fundamental_interval p γ → D.indicator_transform_at_six γ (u i) ∈ K)
    (hu : ∀ i < n, siegel_uniformization_1 (u i)) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, measurable_bounded_on_fundamental_interval p (β i)) (hβ' : ∀ i, measurable_bounded_on_fundamental_interval p (β' i)) :
    (prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (β i + β' i) (u i)) =
      (prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (β i) (u i)) ⊞₂ prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (β' i) (u i) := by
  rw [← PrimeAverages.pair_finset_sum hK (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i))
    (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ' i))]
  exact PrimeAverages.finset_sum_character_congr_1 fun i hi => D.add (hβ i) (hβ' i) (hu i (Finset.mem_range.1 hi))

omit [W.IsDense] in
theorem sum_by_antidiagonals (hK : AdditivePairingCone K) (hm : ∀ i < n, ∀ γ, measurable_bounded_on_fundamental_interval p γ → D.indicator_transform_at_six γ (u i) ∈ K)
    (hm' : ∀ i < n, ∀ γ, measurable_bounded_on_fundamental_interval p γ → D.indicator_transform_at_six γ (v i) ∈ K) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, measurable_bounded_on_fundamental_interval p (β i))
    (hβ' : ∀ i, measurable_bounded_on_fundamental_interval p (β' i)) :
    (prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (β i) (u i) ⊞₂ D.indicator_transform_at_six (β' i) (v i)) =
      (prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (β i) (u i)) ⊞₂ prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (β' i) (v i) :=
  PrimeAverages.pair_finset_sum hK (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i))
    (fun i hi => hm' i (Finset.mem_range.1 hi) _ (hβ' i))

omit [W.IsDense] in
theorem bilinear_form_measurable_family (hK : AdditivePairingCone K) (hm : ∀ i < n, ∀ γ, measurable_bounded_on_fundamental_interval p γ → D.indicator_transform_at_six γ (u i) ∈ K)
    (hm' : ∀ i < n, ∀ γ, measurable_bounded_on_fundamental_interval p γ → D.indicator_transform_at_six γ (v i) ∈ K) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, measurable_bounded_on_fundamental_interval p (β i))
    (hβ' : ∀ i, measurable_bounded_on_fundamental_interval p (β' i)) :
    matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (β i) (u i)) (prime_power_fiber_scaling_finset_sum (Finset.range n) fun j => D.indicator_transform_at_six (β' j) (v j)) =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, matrix_family_bilinear_form (D.indicator_transform_at_six (β' j) (v j)) (D.indicator_transform_at_six (β i) (u i)) := by
  rw [PrimeAverages.polar_family_comparison_1 hK (sum_mem_pow_bound D hK hm hβ) (fun j hj => hm' j (Finset.mem_range.1 hj) _ (hβ' j))]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [matrix_family_pairing_comm, PrimeAverages.polar_family_comparison_1 hK (hm' j (Finset.mem_range.1 hj) _ (hβ' j))
    (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i))]

theorem weighted_transform_mem_cone (hK : AdditivePairingCone K) (hm : ∀ i < n, ∀ γ, measurable_bounded_on_fundamental_interval p γ → D.indicator_transform_at_six γ (u i) ∈ K)
    (hu : ∀ i < n, siegel_uniformization_1 (u i)) (hind : ∀ i < n, ∀ j < n, i ≠ j → Indep (u i) (u j)) {β β' : ℕ → ℝ → ℝ≥0}
    (hβ : ∀ i, measurable_bounded_on_fundamental_interval p (β i)) (hβ' : ∀ i, measurable_bounded_on_fundamental_interval p (β' i)) :
    matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (β i) (u i)) (prime_power_fiber_scaling_finset_sum (Finset.range n) fun j => D.indicator_transform_at_six (β' j) (u j)) =
      ∑ i ∈ Finset.range n, ∫ μ, (β i μ * β' i μ : ℝ) ∂D.m := by
  rw [bilinear_form_measurable_family D hK hm hm hβ hβ']
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [Finset.sum_eq_single j]
  · rw [D.independent_sum_matrix_estimate (hβ' j) (hβ j) (hu j hj')]
    congr 1; funext μ; ring
  · intro i hi hij
    exact bilinear_form_eq_zero_of_indep (hind j hj' i (Finset.mem_range.1 hi) (Ne.symm hij)) ((D.equivariant_filtration_assignment_of_approx (hβ' j)).preserved_under_nonneg_shift _ (hu j hj'))
      ((D.equivariant_filtration_assignment_of_approx (hβ' j)).eqv.exists_base_coordinates_of_galois_stable_line (hu j hj')) ((D.equivariant_filtration_assignment_of_approx (hβ i)).eqv.exists_base_coordinates_of_galois_stable_line (hu i (Finset.mem_range.1 hi)))
  · intro h; exact absurd hj h

theorem independent_uniform_family_estimate (hK : AdditivePairingCone K) (hm : ∀ i < n, ∀ γ, measurable_bounded_on_fundamental_interval p γ → D.indicator_transform_at_six γ (u i) ∈ K)
    (hm' : ∀ i < n, ∀ γ, measurable_bounded_on_fundamental_interval p γ → D.indicator_transform_at_six γ (v i) ∈ K) (hu : ∀ i < n, siegel_uniformization_1 (u i)) (wed_100 : ∀ i < n, siegel_uniformization_1 (v i))
    (hind : ∀ i < n, ∀ j < n, Indep (v j) (u i)) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, measurable_bounded_on_fundamental_interval p (β i))
    (hβ' : ∀ i, measurable_bounded_on_fundamental_interval p (β' i)) :
    matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (β i) (u i)) (prime_power_fiber_scaling_finset_sum (Finset.range n) fun j => D.indicator_transform_at_six (β' j) (v j)) =
      0 := by
  rw [bilinear_form_measurable_family D hK hm hm' hβ hβ']
  refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi => ?_
  have hj' := Finset.mem_range.1 hj
  have hi' := Finset.mem_range.1 hi
  exact bilinear_form_eq_zero_of_indep (hind i hi' j hj') ((D.equivariant_filtration_assignment_of_approx (hβ' j)).preserved_under_nonneg_shift _ (wed_100 j hj')) ((D.equivariant_filtration_assignment_of_approx (hβ' j)).eqv.exists_base_coordinates_of_galois_stable_line (wed_100 j hj'))
    ((D.equivariant_filtration_assignment_of_approx (hβ i)).eqv.exists_base_coordinates_of_galois_stable_line (hu i hi'))

end Sums

theorem dist_sum_projective_le {E₁ V : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ V)) {b k : ZMod p} (hb : b ≠ 0)
    (hk : k ≠ 0) {α γ : ℕ → ℝ → ℝ≥0} (hα : ∀ i, measurable_bounded_on_fundamental_interval p (α i)) (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) :
    dist (prime_power_fiber_scaling_finset_sum (Finset.range n) (fun i => D.indicator_transform_at_six (α i) (admissible_ray_of_local_bounds p i ∘ E₁)) ⊞₂
          prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (γ i) (admissible_ray_of_local_bounds p i ∘ V))
        (prime_power_fiber_scaling_finset_sum (Finset.range n) (fun i => D.indicator_transform_at_six (α i) fun ω => b * admissible_ray_of_local_bounds p i (E₁ ω) + k * admissible_ray_of_local_bounds p i (V ω)) ⊞₂
          prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (γ i) (admissible_ray_of_local_bounds p i ∘ V)) ^ 2 =
      ∑ i ∈ Finset.range n, 2 * ∫ μ, ((α i μ - γ i μ : ℝ≥0) : ℝ) ^ 2 ∂D.m := by
  classical
  set κ : ZMod p := b⁻¹ * k with h_loc_24204
  have hκ : κ ≠ 0 := mul_ne_zero (inv_ne_zero hb) hk
  set Φ : Fin 2 × Fin n → characteristic_locus → ZMod p := fun a => admissible_ray_of_local_bounds p a.2 ∘ ![E₁, V] a.1 with h_cont_57
  have hΦ : siegel_uniformization_1 fun ω a => Φ a ω := siegel_uniformization_1.paired_local_ray_condition hE
  set Ψ₁ : Fin 2 × Fin n → characteristic_locus → ZMod p := fun a ω =>
    if a.1 = 0 then admissible_ray_of_local_bounds p a.2 (E₁ ω) + κ * admissible_ray_of_local_bounds p a.2 (V ω) else admissible_ray_of_local_bounds p a.2 (V ω) with h_arg_2026
  set Ψ₂ : Fin 2 × Fin n → characteristic_locus → ZMod p := fun a ω =>
    if a.1 = 0 then admissible_ray_of_local_bounds p a.2 (E₁ ω) else admissible_ray_of_local_bounds p a.2 (E₁ ω) + κ * admissible_ray_of_local_bounds p a.2 (V ω) with h_arg_7759
  have h_loc_13826 : ∀ ω ω', (fun a => Φ a ω) = (fun a => Φ a ω') ↔
      ∀ i : Fin n, admissible_ray_of_local_bounds p i (E₁ ω) = admissible_ray_of_local_bounds p i (E₁ ω') ∧ admissible_ray_of_local_bounds p i (V ω) = admissible_ray_of_local_bounds p i (V ω') := by
    intro ω ω'
    constructor
    · intro h i
      exact ⟨by simpa [Φ] using congrFun h (0, i), by simpa [Φ] using congrFun h (1, i)⟩
    · intro h
      funext a
      obtain ⟨c, i⟩ := a
      fin_cases c
      · simpa [Φ] using (h i).1
      · simpa [Φ] using (h i).2
  have h_loc_23981 : ∀ ω ω', (fun a => Ψ₁ a ω) = (fun a => Ψ₁ a ω') ↔
      ∀ i : Fin n, admissible_ray_of_local_bounds p i (E₁ ω) = admissible_ray_of_local_bounds p i (E₁ ω') ∧ admissible_ray_of_local_bounds p i (V ω) = admissible_ray_of_local_bounds p i (V ω') := by
    intro ω ω'
    constructor
    · intro h i
      have h0 : admissible_ray_of_local_bounds p i (E₁ ω) + κ * admissible_ray_of_local_bounds p i (V ω) = admissible_ray_of_local_bounds p i (E₁ ω') + κ * admissible_ray_of_local_bounds p i (V ω') := by
        simpa [Ψ₁] using congrFun h (0, i)
      have h1 : admissible_ray_of_local_bounds p i (V ω) = admissible_ray_of_local_bounds p i (V ω') := by simpa [Ψ₁] using congrFun h (1, i)
      refine ⟨?_, h1⟩
      rw [h1] at h0
      exact add_right_cancel h0
    · intro h
      funext a
      obtain ⟨c, i⟩ := a
      fin_cases c
      · simp [Ψ₁, (h i).1, (h i).2]
      · simpa [Ψ₁] using (h i).2
  have h_loc_18588 : ∀ ω ω', (fun a => Ψ₂ a ω) = (fun a => Ψ₂ a ω') ↔
      ∀ i : Fin n, admissible_ray_of_local_bounds p i (E₁ ω) = admissible_ray_of_local_bounds p i (E₁ ω') ∧ admissible_ray_of_local_bounds p i (V ω) = admissible_ray_of_local_bounds p i (V ω') := by
    intro ω ω'
    constructor
    · intro h i
      have h0 : admissible_ray_of_local_bounds p i (E₁ ω) = admissible_ray_of_local_bounds p i (E₁ ω') := by simpa [Ψ₂] using congrFun h (0, i)
      have h1 : admissible_ray_of_local_bounds p i (E₁ ω) + κ * admissible_ray_of_local_bounds p i (V ω) = admissible_ray_of_local_bounds p i (E₁ ω') + κ * admissible_ray_of_local_bounds p i (V ω') := by
        simpa [Ψ₂] using congrFun h (1, i)
      refine ⟨h0, ?_⟩
      rw [h0] at h1
      exact mul_left_cancel₀ hκ (add_left_cancel h1)
    · intro h
      funext a
      obtain ⟨c, i⟩ := a
      fin_cases c
      · simpa [Ψ₂] using (h i).1
      · simp [Ψ₂, (h i).1, (h i).2]
  have h_loc_21656 : siegel_uniformization_1 fun ω a => Ψ₁ a ω := siegel_uniformization_1.siegel_uniformization_of_ker_eq hΦ fun ω ω' => by rw [h_loc_13826, h_loc_23981]
  have h_loc_22909 : siegel_uniformization_1 fun ω a => Ψ₂ a ω := siegel_uniformization_1.siegel_uniformization_of_ker_eq hΦ fun ω ω' => by rw [h_loc_13826, h_loc_18588]
  set e : ℕ → characteristic_locus → ZMod p := fun i => admissible_ray_of_local_bounds p i ∘ E₁ with hed
  set f : ℕ → characteristic_locus → ZMod p := fun i => admissible_ray_of_local_bounds p i ∘ V with hfd
  set g : ℕ → characteristic_locus → ZMod p := fun i ω => e i ω + κ * f i ω with hgd
  have h_loc_3480 : ∀ i (hi : i < n), Φ (0, ⟨i, hi⟩) = e i := fun i hi => by funext ω; simp [Φ, e]
  have h_loc_7092 : ∀ i (hi : i < n), Φ (1, ⟨i, hi⟩) = f i := fun i hi => by funext ω; simp [Φ, f]
  have h_loc_9646 : ∀ i (hi : i < n), Ψ₁ (0, ⟨i, hi⟩) = g i := fun i hi => by funext ω; simp [Ψ₁, g, e, f]
  have h_loc_2804 : ∀ i (hi : i < n), Ψ₁ (1, ⟨i, hi⟩) = f i := fun i hi => by funext ω; simp [Ψ₁, f]
  have h_loc_19059 : ∀ i (hi : i < n), Ψ₂ (0, ⟨i, hi⟩) = e i := fun i hi => by funext ω; simp [Ψ₂, e]
  have h_loc_19678 : ∀ i (hi : i < n), Ψ₂ (1, ⟨i, hi⟩) = g i := fun i hi => by funext ω; simp [Ψ₂, g, e, f]
  have valuation_eq_of_uniformization : ∀ i < n, siegel_uniformization_1 (e i) := fun i hi => by simpa [h_loc_3480 i hi] using siegel_uniformization_1.tendsto_of_flat_valuation_transfer hΦ (0, ⟨i, hi⟩)
  have valuation_ideal_data_of_condition : ∀ i < n, siegel_uniformization_1 (f i) := fun i hi => by simpa [h_loc_7092 i hi] using siegel_uniformization_1.tendsto_of_flat_valuation_transfer hΦ (1, ⟨i, hi⟩)
  have invariant_form_functional : ∀ i < n, siegel_uniformization_1 (g i) := fun i hi => by simpa [h_loc_9646 i hi] using siegel_uniformization_1.tendsto_of_flat_valuation_transfer h_loc_21656 (0, ⟨i, hi⟩)
  have h_lt_399 : ∀ i < n, siegel_uniformization_1 (exi_114 (e i) (f i)) := fun i hi => by
    simpa [h_loc_3480 i hi, h_loc_7092 i hi] using ResidueLinearAlgebra.uniformization_pair_of_ne hΦ (a := (0, ⟨i, hi⟩)) (b := (1, ⟨i, hi⟩)) (by simp)
  have h_lt_1352 : ∀ i < n, ∀ j < n, i ≠ j → Indep (e i) (e j) := fun i hi j hj hij => by
    simpa [h_loc_3480 i hi, h_loc_3480 j hj] using
      (ResidueLinearAlgebra.uniformization_pair_of_ne hΦ (a := (0, ⟨i, hi⟩)) (b := (0, ⟨j, hj⟩)) (by simp [hij])).alg_100
  have h_lt_917 : ∀ i < n, ∀ j < n, i ≠ j → Indep (f i) (f j) := fun i hi j hj hij => by
    simpa [h_loc_7092 i hi, h_loc_7092 j hj] using
      (ResidueLinearAlgebra.uniformization_pair_of_ne hΦ (a := (1, ⟨i, hi⟩)) (b := (1, ⟨j, hj⟩)) (by simp [hij])).alg_100
  have h_lt_455 : ∀ i < n, ∀ j < n, i ≠ j → Indep (g i) (g j) := fun i hi j hj hij => by
    simpa [h_loc_9646 i hi, h_loc_9646 j hj] using
      (ResidueLinearAlgebra.uniformization_pair_of_ne h_loc_21656 (a := (0, ⟨i, hi⟩)) (b := (0, ⟨j, hj⟩)) (by simp [hij])).alg_100
  have h_lt_1050 : ∀ i < n, ∀ j < n, Indep (f j) (e i) := fun i hi j hj => by
    simpa [h_loc_3480 i hi, h_loc_7092 j hj] using
      (ResidueLinearAlgebra.uniformization_pair_of_ne hΦ (a := (1, ⟨j, hj⟩)) (b := (0, ⟨i, hi⟩)) (by simp)).alg_100
  have h_lt_1005 : ∀ i < n, ∀ j < n, Indep (e j) (f i) := fun i hi j hj => by
    simpa [h_loc_3480 j hj, h_loc_7092 i hi] using
      (ResidueLinearAlgebra.uniformization_pair_of_ne hΦ (a := (0, ⟨j, hj⟩)) (b := (1, ⟨i, hi⟩)) (by simp)).alg_100
  have h_lt_472 : ∀ i < n, ∀ j < n, Indep (f j) (g i) := fun i hi j hj => by
    simpa [h_loc_9646 i hi, h_loc_2804 j hj] using
      (ResidueLinearAlgebra.uniformization_pair_of_ne h_loc_21656 (a := (1, ⟨j, hj⟩)) (b := (0, ⟨i, hi⟩)) (by simp)).alg_100
  have h_lt_1286 : ∀ i < n, ∀ j < n, Indep (g j) (f i) := fun i hi j hj => by
    simpa [h_loc_9646 j hj, h_loc_2804 i hi] using
      (ResidueLinearAlgebra.uniformization_pair_of_ne h_loc_21656 (a := (0, ⟨j, hj⟩)) (b := (1, ⟨i, hi⟩)) (by simp)).alg_100
  have h_lt_1055 : ∀ i < n, ∀ j < n, Indep (g j) (e i) := fun i hi j hj => by
    simpa [h_loc_19059 i hi, h_loc_19678 j hj] using
      (ResidueLinearAlgebra.uniformization_pair_of_ne h_loc_22909 (a := (1, ⟨j, hj⟩)) (b := (0, ⟨i, hi⟩)) (by simp)).alg_100
  obtain ⟨K₁, hK₁, hm₁, -, -⟩ := D.flat hΦ
  obtain ⟨K₂, hK₂, hm₂, -, -⟩ := D.flat h_loc_21656
  obtain ⟨K₃, hK₃, h_loc_22255, -, -⟩ := D.flat h_loc_22909
  have h_mem_724 : ∀ i < n, ∀ β, measurable_bounded_on_fundamental_interval p β → D.indicator_transform_at_six β (e i) ∈ K₁ := fun i hi β hβ => by
    simpa [h_loc_3480 i hi] using hm₁ β (0, ⟨i, hi⟩) hβ
  have h_mem_2100 : ∀ i < n, ∀ β, measurable_bounded_on_fundamental_interval p β → D.indicator_transform_at_six β (f i) ∈ K₁ := fun i hi β hβ => by
    simpa [h_loc_7092 i hi] using hm₁ β (1, ⟨i, hi⟩) hβ
  have h_mem_2270 : ∀ i < n, ∀ β, measurable_bounded_on_fundamental_interval p β → D.indicator_transform_at_six β (g i) ∈ K₂ := fun i hi β hβ => by
    simpa [h_loc_9646 i hi] using hm₂ β (0, ⟨i, hi⟩) hβ
  have h_mem_1150 : ∀ i < n, ∀ β, measurable_bounded_on_fundamental_interval p β → D.indicator_transform_at_six β (f i) ∈ K₂ := fun i hi β hβ => by
    simpa [h_loc_2804 i hi] using hm₂ β (1, ⟨i, hi⟩) hβ
  have h_mem_1647 : ∀ i < n, ∀ β, measurable_bounded_on_fundamental_interval p β → D.indicator_transform_at_six β (e i) ∈ K₃ := fun i hi β hβ => by
    simpa [h_loc_19059 i hi] using h_loc_22255 β (0, ⟨i, hi⟩) hβ
  have h_mem_38 : ∀ i < n, ∀ β, measurable_bounded_on_fundamental_interval p β → D.indicator_transform_at_six β (g i) ∈ K₃ := fun i hi β hβ => by
    simpa [h_loc_19678 i hi] using h_loc_22255 β (1, ⟨i, hi⟩) hβ
  have hμ : ∀ i, measurable_bounded_on_fundamental_interval p (α i ⊓ γ i) := fun i => (hα i).min (hγ i).1
  have hδ : ∀ i, measurable_bounded_on_fundamental_interval p (α i - γ i) := fun i => (hα i).fg_adjoin_and_is_transcendence_basis (hγ i).1
  have prime_measure_eq_3 : ∀ i, measurable_bounded_on_fundamental_interval p (γ i - α i) := fun i => (hγ i).fg_adjoin_and_is_transcendence_basis (hα i).1
  have eα : ∀ i, α i = α i ⊓ γ i + (α i - γ i) := fun i => by
    funext μ; simp only [Pi.add_apply, Pi.inf_apply, Pi.sub_apply]; rw [add_comm]; exact tsub_add_min.symm
  have eγ : ∀ i, γ i = α i ⊓ γ i + (γ i - α i) := fun i => by
    funext μ; simp only [Pi.add_apply, Pi.inf_apply, Pi.sub_apply]; rw [add_comm, inf_comm]
    exact tsub_add_min.symm
  have hg' : (prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (α i) fun ω => b * admissible_ray_of_local_bounds p i (E₁ ω) + k * admissible_ray_of_local_bounds p i (V ω)) =
      prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (α i) (g i) := by
    refine PrimeAverages.finset_sum_character_congr_1 fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have h : (fun ω => b * admissible_ray_of_local_bounds p i (E₁ ω) + k * admissible_ray_of_local_bounds p i (V ω)) = fun ω => b * g i ω := by
      funext ω
      show b * admissible_ray_of_local_bounds p i (E₁ ω) + k * admissible_ray_of_local_bounds p i (V ω) = b * (admissible_ray_of_local_bounds p i (E₁ ω) + κ * admissible_ray_of_local_bounds p i (V ω))
      rw [h_loc_24204, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
    rw [h, D.exists_adjoin_coeffs_of_valuation_cover (hα i) (invariant_form_functional i hi') hb]
  rw [hg']
  change dist ((prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (α i) (e i)) ⊞₂
      prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (γ i) (f i))
      ((prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (α i) (g i)) ⊞₂
      prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (γ i) (f i)) ^ 2 = _
  have coordinate_row_pairing : (prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (α i) (e i)) =
      (prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (α i ⊓ γ i) (e i)) ⊞₂
        prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (α i - γ i) (e i) := by
    rw [← character_sum_measurable_bound D hK₁ h_mem_724 valuation_eq_of_uniformization hμ hδ]
    exact PrimeAverages.finset_sum_character_congr_1 fun i _ => by rw [← eα i]
  have period_series_value : (prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (γ i) (f i)) =
      (prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (α i ⊓ γ i) (f i)) ⊞₂
        prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (γ i - α i) (f i) := by
    rw [← character_sum_measurable_bound D hK₁ h_mem_2100 valuation_ideal_data_of_condition hμ prime_measure_eq_3]
    exact PrimeAverages.finset_sum_character_congr_1 fun i _ => by rw [← eγ i]
  have sA' : (prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (α i) (g i)) =
      (prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (α i ⊓ γ i) (g i)) ⊞₂
        prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (α i - γ i) (g i) := by
    rw [← character_sum_measurable_bound D hK₂ h_mem_2270 invariant_form_functional hμ hδ]
    exact PrimeAverages.finset_sum_character_congr_1 fun i _ => by rw [← eα i]
  rw [coordinate_row_pairing, period_series_value, sA']
  set A₁ := prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (α i ⊓ γ i) (e i) with hA₁
  set A₂ := prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (α i - γ i) (e i) with hA₂
  set B₁ := prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (α i ⊓ γ i) (f i) with hB₁
  set B₂ := prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (γ i - α i) (f i) with hB₂
  set B₃ := prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (α i - γ i) (f i) with h_loc_708
  set C₁ := prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (α i ⊓ γ i) (g i) with hC₁
  set C₂ := prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (α i - γ i) (g i) with hC₂
  have a₁ : A₁ ∈ K₁ := sum_mem_pow_bound D hK₁ h_mem_724 hμ
  have a₂ : A₂ ∈ K₁ := sum_mem_pow_bound D hK₁ h_mem_724 hδ
  have b₁ : B₁ ∈ K₁ := sum_mem_pow_bound D hK₁ h_mem_2100 hμ
  have b₂ : B₂ ∈ K₁ := sum_mem_pow_bound D hK₁ h_mem_2100 prime_measure_eq_3
  have b₃ : B₃ ∈ K₁ := sum_mem_pow_bound D hK₁ h_mem_2100 hδ
  have c₁ : C₁ ∈ K₂ := sum_mem_pow_bound D hK₂ h_mem_2270 hμ
  have c₂ : C₂ ∈ K₂ := sum_mem_pow_bound D hK₂ h_mem_2270 hδ
  have b₁' : B₁ ∈ K₂ := sum_mem_pow_bound D hK₂ h_mem_1150 hμ
  have b₂' : B₂ ∈ K₂ := sum_mem_pow_bound D hK₂ h_mem_1150 prime_measure_eq_3
  have hY : (A₁ ⊞₂ A₂) ⊞₂ (B₁ ⊞₂ B₂) = A₂ ⊞₂ ((A₁ ⊞₂ B₁) ⊞₂ B₂) := by
    rw [binary_sum_comm A₁ A₂, hK₁.indep_pair_reassoc a₂ a₁ (hK₁.box _ b₁ _ b₂), hK₁.indep_pair_reassoc a₁ b₁ b₂]
  have hY' : (C₁ ⊞₂ C₂) ⊞₂ (B₁ ⊞₂ B₂) = C₂ ⊞₂ ((C₁ ⊞₂ B₁) ⊞₂ B₂) := by
    rw [binary_sum_comm C₁ C₂, hK₂.indep_pair_reassoc c₂ c₁ (hK₂.box _ b₁' _ b₂'), hK₂.indep_pair_reassoc c₁ b₁' b₂']
  have hCB : C₁ ⊞₂ B₁ = A₁ ⊞₂ B₁ := by
    rw [hC₁, hB₁, hA₁, ← sum_by_antidiagonals D hK₂ h_mem_2270 h_mem_1150 hμ hμ, ← sum_by_antidiagonals D hK₁ h_mem_724 h_mem_2100 hμ hμ]
    exact PrimeAverages.finset_sum_character_congr_1 fun i hi =>
      ((indicator_transform_shear D (h_lt_399 i (Finset.mem_range.1 hi)) hκ (hμ i)).1).symm
  have hΘ : A₂ ⊞₂ C₂ = A₂ ⊞₂ B₃ := by
    rw [hC₂, h_loc_708, hA₂, ← sum_by_antidiagonals D hK₃ h_mem_1647 h_mem_38 hδ hδ, ← sum_by_antidiagonals D hK₁ h_mem_724 h_mem_2100 hδ hδ]
    exact PrimeAverages.finset_sum_character_congr_1 fun i hi => (indicator_transform_shear D (h_lt_399 i (Finset.mem_range.1 hi)) hκ (hδ i)).2
  set G := (A₁ ⊞₂ B₁) ⊞₂ B₂ with hG
  have g₁ : G ∈ K₁ := hK₁.box _ (hK₁.box _ a₁ _ b₁) _ b₂
  have g₂ : G ∈ K₂ := by rw [hG, ← hCB]; exact hK₂.box _ (hK₂.box _ c₁ _ b₁') _ b₂'
  have hδδ' : ∑ i ∈ Finset.range n, ∫ μ, ((α i - γ i) μ * (γ i - α i) μ : ℝ) ∂D.m = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : (fun μ => ((α i - γ i) μ * (γ i - α i) μ : ℝ)) = fun _ => 0 := by
      funext μ
      simp only [Pi.sub_apply]
      rcases le_total (α i μ) (γ i μ) with h | h
      · simp [tsub_eq_zero_of_le h]
      · simp [tsub_eq_zero_of_le h]
    rw [h0, integral_zero]
  have hip : matrix_family_bilinear_form G (A₂ ⊞₂ C₂) = matrix_family_bilinear_form G A₂ + matrix_family_bilinear_form G C₂ := by
    rw [hΘ, hK₁.add _ a₂ _ b₃ _ g₁]
    congr 1
    have l₁ : matrix_family_bilinear_form G B₃ = ∑ i ∈ Finset.range n, ∫ μ, ((α i - γ i) μ * (α i ⊓ γ i) μ : ℝ) ∂D.m := by
      rw [matrix_family_pairing_comm, hG, hK₁.add _ (hK₁.box _ a₁ _ b₁) _ b₂ _ b₃, hK₁.add _ a₁ _ b₁ _ b₃,
        independent_uniform_family_estimate D hK₁ h_mem_2100 h_mem_724 valuation_ideal_data_of_condition valuation_eq_of_uniformization h_lt_1005 hδ hμ, weighted_transform_mem_cone D hK₁ h_mem_2100 valuation_ideal_data_of_condition h_lt_917 hδ hμ,
        weighted_transform_mem_cone D hK₁ h_mem_2100 valuation_ideal_data_of_condition h_lt_917 hδ prime_measure_eq_3, hδδ', zero_add, add_zero]
    have l₂ : matrix_family_bilinear_form G C₂ = ∑ i ∈ Finset.range n, ∫ μ, ((α i - γ i) μ * (α i ⊓ γ i) μ : ℝ) ∂D.m := by
      rw [matrix_family_pairing_comm, hG, ← hCB, hK₂.add _ (hK₂.box _ c₁ _ b₁') _ b₂' _ c₂, hK₂.add _ c₁ _ b₁' _ c₂,
        weighted_transform_mem_cone D hK₂ h_mem_2270 invariant_form_functional h_lt_455 hδ hμ, independent_uniform_family_estimate D hK₂ h_mem_2270 h_mem_1150 invariant_form_functional valuation_ideal_data_of_condition h_lt_472 hδ hμ,
        independent_uniform_family_estimate D hK₂ h_mem_2270 h_mem_1150 invariant_form_functional valuation_ideal_data_of_condition h_lt_472 hδ prime_measure_eq_3, add_zero, add_zero]
    rw [l₁, l₂]
  have hr := germ_rigidity_of_local_constancy G A₂ C₂ hip 1
  rw [one_smul] at hr
  rw [hY, hY', hCB, ← hG, hr]
  have a₂' : A₂ ∈ K₃ := sum_mem_pow_bound D hK₃ h_mem_1647 hδ
  have c₂' : C₂ ∈ K₃ := sum_mem_pow_bound D hK₃ h_mem_38 hδ
  have hd : dist A₂ C₂ ^ 2 = isi_100 A₂ ^ 2 + isi_100 C₂ ^ 2 - 2 * matrix_family_bilinear_form A₂ C₂ := by simp only [matrix_family_bilinear_form]; ring
  rw [hd, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, weighted_transform_mem_cone D hK₃ h_mem_1647 valuation_eq_of_uniformization h_lt_1352 hδ hδ,
    weighted_transform_mem_cone D hK₃ h_mem_38 invariant_form_functional h_lt_455 hδ hδ, independent_uniform_family_estimate D hK₃ h_mem_1647 h_mem_38 valuation_eq_of_uniformization invariant_form_functional h_lt_1055 hδ hδ, mul_zero, sub_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← two_mul]
  congr 2
  funext μ
  simp [Pi.sub_apply, sq]

end com_125.PrimeMeasure_3
