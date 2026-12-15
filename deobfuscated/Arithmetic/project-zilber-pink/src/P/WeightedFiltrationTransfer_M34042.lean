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
variable {K : Type} [Field K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

theorem SpecialLinearAction.projective_measure_action_bound (S : SpecialLinearAction M) {m : ℕ} (hS : S.toSquareSummableGrading.DifferentialComparisonFamily m)
    (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → BoundedLieFiltration M) (hy : ∀ v ∈ C, ∀ a, S.UniformTestBounds ((y (exists_intermediate_field_with_indep_generators p v)).step a))
    (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (exists_intermediate_field_with_indep_generators p v) = ω v)
    (s : OnePoint (ZMod p)) :
    finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => w v • S.exists_compatible_valuation_family v ⊞₂ y v) (exists_intermediate_field_with_indep_generators p s) =
      projective_weight_sum_2 C ω • S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p (weighted_point_map C ω s)) ⊞₂ finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) y (exists_intermediate_field_with_indep_generators p s) :=
  dedekind_number_ring_condition.projective_measure_action_bound p hS C hy hw s

theorem SpecialLinearAction.weighted_filtration_transfer (S : SpecialLinearAction M) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → BoundedLieFiltration M) (hy : ∀ v ∈ C, ∀ a, S.UniformTestBounds ((y (exists_intermediate_field_with_indep_generators p v)).step a))
    (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (exists_intermediate_field_with_indep_generators p v) = ω v)
    (s : OnePoint (ZMod p)) :
    finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => w v • S.exists_compatible_valuation_family v ⊞₂ y v) (exists_intermediate_field_with_indep_generators p s) =
      projective_weight_sum_2 C ω • S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p (weighted_point_map C ω s)) ⊞₂ finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) y (exists_intermediate_field_with_indep_generators p s) := by
  set N : Finset (OnePoint K) := C.map (exists_intermediate_field_with_indep_generators p) with hN
  set D := projective_weight_sum_2 C ω • S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p (weighted_point_map C ω s)) with hD
  set X := finite_point_modification p N (fun v => w v • S.exists_compatible_valuation_family v ⊞₂ y v) (exists_intermediate_field_with_indep_generators p s)
  set H := finite_point_modification p N y (exists_intermediate_field_with_indep_generators p s)
  choose O n trace_span_of_paired_scalars short has_independent_restrictions hlt using fun k : ℕ => S.exists_finite_measure_of_tail (Nat.one_div_pos_of_nat (n := k))
  choose S' bdd h_arg_961 st' using fun k => S.compatible_family_eq_expansion (trace_span_of_paired_scalars k) (has_independent_restrictions k) (hlt k)
  have lim : Tendsto (fun k => Fin_101.eta_100 (O k)) atTop (𝓝 0) :=
    squeeze_zero (fun k => Fin_101.subspace_measure_nonneg_1 _) short tendsto_one_div_add_atTop_nhds_zero_nat
  have ev : ∀ {P : PeriodPairCorrespondence M → Prop}, (∃ δ > 0, ∀ O, Fin_101.eta_100 O ≤ δ → P O) → ∀ᶠ k in atTop, P (O k) :=
    fun ⟨δ, hδ, h⟩ => (lim.eventually (Iic_mem_nhds hδ)).mono fun k hk => h _ hk
  have key : ∀ η > 0, dist X (D ⊞₂ H) ≤ (N.card + 4) * η := by
    intro η hη
    obtain ⟨k, h₁, h₂, h₃, h₄, h₅⟩ := (ev (pairing_le_projected_pairing_add_error X (D ⊞₂ H) hη) |>.and <|
      ev (finite_modification_dist_le p N (fun v => w v • S.exists_compatible_valuation_family v ⊞₂ y v) (exists_intermediate_field_with_indep_generators p s) hη) |>.and <|
      ev (finite_modification_dist_le p N y (exists_intermediate_field_with_indep_generators p s) hη) |>.and <| ev (projection_add_dist_le D H hη) |>.and <|
      N.eventually_all.2 fun v _ => ev (projection_add_dist_le (w v • S.exists_compatible_valuation_family v) (y v) hη)).exists
    have exact := (S' k).projective_measure_action_bound p (bdd k) C (fun v => constant_coeff_mem_range_of_expansion ⊤ (O k) le_top (y v))
      (fun v wed_100 a => st' k _ (hy v wed_100 a)) ω w hw s
    simp only [h_arg_961, ← expansion_map_smul, ← hN, ← hD] at exact
    have h₆ := (dist_finite_modification_le p N (fun v => constant_coeff_mem_range_of_expansion ⊤ (O k) le_top (w v • S.exists_compatible_valuation_family v ⊞₂ y v)) _ (exists_intermediate_field_with_indep_generators p s)).trans
      (Finset.sum_le_card_nsmul N _ _ h₅)
    rw [exact, nsmul_eq_mul] at h₆
    have h₇ := (dedekind_number_ring_condition.uniform_pair_bounded_comparison (constant_coeff_mem_range_of_expansion ⊤ (O k) le_top D) _ _).trans h₃
    rw [dist_comm] at h₂ h₄
    linarith [(dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add h₂ h₆)
      ((dist_triangle _ _ _).trans (add_le_add h₇ h₄)))]
  have h4 : (0 : ℝ) < N.card + 4 := by positivity
  exact eq_of_forall_dist_le fun ε hε => (key _ (div_pos hε h4)).trans_eq (mul_div_cancel₀ ε h4.ne')

end Ari_102.PrimeLocalAnalysis
