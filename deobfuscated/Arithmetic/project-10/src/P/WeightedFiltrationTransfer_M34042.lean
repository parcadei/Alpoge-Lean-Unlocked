module

public import P.MatrixGroupDataComparison_M89266
public import P.CompatibleProjectiveFiltrations_M90152
public import P.FilterFamilyPointModification_M83911
import P.UniformPairBoundedComparison_M04596

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 weighted_atlas_transform Matrix
variable {K : Type} [Field K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem SpecialLinearAction.projective_measure_action_bound (S : SpecialLinearAction M) {m : ℕ} (hS : S.toSquareSummableGrading.DifferentialComparisonFamily m) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → BoundedLieFiltration M) (hy : ∀ v ∈ C, ∀ a, S.UniformTestBounds ((y (exists_intermediate_field_with_indep_generators p v)).step a)) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (exists_intermediate_field_with_indep_generators p v) = ω v) (s : OnePoint (ZMod p)) :
    finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => w v • S.exists_compatible_valuation_family v ⊞₂ y v) (exists_intermediate_field_with_indep_generators p s) =
      projective_weight_sum_2 C ω • S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p (weighted_point_map C ω s)) ⊞₂ finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) y (exists_intermediate_field_with_indep_generators p s) :=
  dedekind_number_ring_condition.projective_measure_action_bound p hS C hy hw s

omit [IsAlgClosed K] in
private theorem tendsto_zero_of_uniform_smallness {O : ℕ → PeriodPairCorrespondence M} (hO : Tendsto (fun n => Fin_101.eta_100 (O n)) atTop (𝓝 0)) {F : PeriodPairCorrespondence M → ℝ}
    (h₀ : ∀ O, 0 ≤ F O) (h : ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ O, Fin_101.eta_100 O ≤ δ → F O ≤ ε) :
    Tendsto (fun n => F (O n)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (h₀ _), fun ε hε => ?_⟩
  obtain ⟨δ, hδ, small⟩ := h (half_pos hε)
  exact (hO.eventually_le_const hδ).mono fun n hn => (small _ hn).trans_lt (half_lt_self hε)

theorem SpecialLinearAction.weighted_filtration_transfer (S : SpecialLinearAction M) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → BoundedLieFiltration M) (hy : ∀ v ∈ C, ∀ a, S.UniformTestBounds ((y (exists_intermediate_field_with_indep_generators p v)).step a)) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (exists_intermediate_field_with_indep_generators p v) = ω v) (s : OnePoint (ZMod p)) :
    finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => w v • S.exists_compatible_valuation_family v ⊞₂ y v) (exists_intermediate_field_with_indep_generators p s) =
      projective_weight_sum_2 C ω • S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p (weighted_point_map C ω s)) ⊞₂ finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) y (exists_intermediate_field_with_indep_generators p s) := by
  choose O m der_100 short h₁ h₂ using fun n : ℕ => S.exists_finite_measure_of_tail (Nat.one_div_pos_of_nat (n := n))
  have hO : Tendsto (fun n => Fin_101.eta_100 (O n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Fin_101.subspace_measure_nonneg_1 _) short tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨x, hx⟩ : ∃ x, x = projective_weight_sum_2 C ω • S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p (weighted_point_map C ω s)) := ⟨_, rfl⟩
  have quot : ∀ n, finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p))
      (fun v => constant_coeff_mem_range_of_expansion ⊤ (O n) le_top (w v • S.exists_compatible_valuation_family v) ⊞₂ constant_coeff_mem_range_of_expansion ⊤ (O n) le_top (y v)) (exists_intermediate_field_with_indep_generators p s) =
      constant_coeff_mem_range_of_expansion ⊤ (O n) le_top x ⊞₂ finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => constant_coeff_mem_range_of_expansion ⊤ (O n) le_top (y v)) (exists_intermediate_field_with_indep_generators p s) := fun n => by
    obtain ⟨S', bdd, exists_compatible_valuation_family, keep⟩ := S.compatible_family_eq_expansion (der_100 n) (h₁ n) (h₂ n)
    simp only [hx, expansion_map_smul, ← exists_compatible_valuation_family]
    exact S'.projective_measure_action_bound p bdd C _ (fun v wed_100 a => keep _ (hy v wed_100 a)) ω w hw s
  rw [← hx]
  generalize C.map (exists_intermediate_field_with_indep_generators (K := K) p) = N, exists_intermediate_field_with_indep_generators (K := K) p s = t at quot ⊢
  obtain ⟨z, hz⟩ : ∃ z, z = fun v => w v • S.exists_compatible_valuation_family v ⊞₂ y v := ⟨_, rfl⟩
  rw [← hz]
  have e₀ := tendsto_zero_of_uniform_smallness hO (F := fun O => dist (finite_point_modification p N z t) (x ⊞₂ finite_point_modification p N y t) -
    dist (constant_coeff_mem_range_of_expansion ⊤ O le_top (finite_point_modification p N z t)) (constant_coeff_mem_range_of_expansion ⊤ O le_top (x ⊞₂ finite_point_modification p N y t)))
    (fun O => sub_nonneg.2 (dist_projection_le _ _ _ _ _)) fun hε => by
      simpa only [sub_le_iff_le_add'] using pairing_le_projected_pairing_add_error _ _ hε
  have e₁ := tendsto_zero_of_uniform_smallness hO (fun _ => dist_nonneg) (finite_modification_dist_le p N z t)
  have e₂ := tendsto_finsetSum N fun v _ =>
    tendsto_zero_of_uniform_smallness hO (fun _ => dist_nonneg) (projection_add_dist_le (w v • S.exists_compatible_valuation_family v) (y v))
  have e₃ := tendsto_zero_of_uniform_smallness hO (fun _ => dist_nonneg) (finite_modification_dist_le p N y t)
  have e₄ := tendsto_zero_of_uniform_smallness hO (fun _ => dist_nonneg) (projection_add_dist_le x (finite_point_modification p N y t))
  have all := (((e₀.add e₁).add e₂).add e₃).add e₄
  simp only [Finset.sum_const_zero, add_zero] at all
  refine dist_le_zero.1 (ge_of_tendsto' all fun n => ?_)
  have exists_eval_growth_lipschitz := dist_finite_modification_le p N (fun v => constant_coeff_mem_range_of_expansion ⊤ (O n) le_top (z v))
    (fun v => constant_coeff_mem_range_of_expansion ⊤ (O n) le_top (w v • S.exists_compatible_valuation_family v) ⊞₂ constant_coeff_mem_range_of_expansion ⊤ (O n) le_top (y v)) t
  have box := dedekind_number_ring_condition.uniform_pair_bounded_comparison (constant_coeff_mem_range_of_expansion ⊤ (O n) le_top x) (finite_point_modification p N (fun v => constant_coeff_mem_range_of_expansion ⊤ (O n) le_top (y v)) t)
    (constant_coeff_mem_range_of_expansion ⊤ (O n) le_top (finite_point_modification p N y t))
  rw [quot] at exists_eval_growth_lipschitz
  have t₁ := dist_triangle_left (constant_coeff_mem_range_of_expansion ⊤ (O n) le_top (finite_point_modification p N z t)) (constant_coeff_mem_range_of_expansion ⊤ (O n) le_top (x ⊞₂ finite_point_modification p N y t))
    (finite_point_modification p N (fun v => constant_coeff_mem_range_of_expansion ⊤ (O n) le_top (z v)) t)
  have t₂ := dist_triangle_right (finite_point_modification p N (fun v => constant_coeff_mem_range_of_expansion ⊤ (O n) le_top (z v)) t)
    (constant_coeff_mem_range_of_expansion ⊤ (O n) le_top (x ⊞₂ finite_point_modification p N y t)) (constant_coeff_mem_range_of_expansion ⊤ (O n) le_top x ⊞₂ constant_coeff_mem_range_of_expansion ⊤ (O n) le_top (finite_point_modification p N y t))
  have t₃ := dist_triangle (finite_point_modification p N (fun v => constant_coeff_mem_range_of_expansion ⊤ (O n) le_top (z v)) t)
    (constant_coeff_mem_range_of_expansion ⊤ (O n) le_top x ⊞₂ finite_point_modification p N (fun v => constant_coeff_mem_range_of_expansion ⊤ (O n) le_top (y v)) t)
    (constant_coeff_mem_range_of_expansion ⊤ (O n) le_top x ⊞₂ constant_coeff_mem_range_of_expansion ⊤ (O n) le_top (finite_point_modification p N y t))
  subst hz
  linarith
end Ari_102.PrimeLocalAnalysis
