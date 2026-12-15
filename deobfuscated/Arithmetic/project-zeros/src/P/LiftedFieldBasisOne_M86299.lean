module

public import P.ResidueRingMatrixCondition_M21139
public import P.ValMono_M81603
public import P.MapMemConeOfMapsGenerators_M61607
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.IndependentSumMatrixEstimate_M99878
public import P.IsIntegralOfPrimeLocalTests_M70436
public import P.AdjointRelationOfTraceSqEq_M13756
public import P.ExistsBoundAfterMatrixMap_M75375

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

namespace arithmetic_elimination_condition_1

private theorem tendsto_call_difference_tail_measure (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) :
    Tendsto (fun k : ℕ => μ.real (Ici (a - 1 / ((k : ℝ) + 1)))) atTop (𝓝 (μ.real (Ici a))) := by
  have anti : Antitone fun k : ℕ => Ici (a - 1 / ((k : ℝ) + 1)) := by
    intro k k' hk
    refine Ici_subset_Ici.2 (sub_le_sub_left ?_ a)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  have inter : (⋂ k : ℕ, Ici (a - 1 / ((k : ℝ) + 1))) = Ici a := by
    ext t
    simp only [mem_iInter, mem_Ici]
    refine ⟨fun h => le_of_not_gt fun lt => ?_, fun h k => (sub_le_self a (by positivity)).trans h⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 lt)
    linarith [h k]
  have lim := tendsto_measure_iInter_atTop (μ := μ) (fun _ => measurableSet_Ici.nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  rw [inter] at lim
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim

private theorem theta_level_eq_of_corner_bounds {L : Type} [CompleteValuedLattice L] {y : Mri_100 L} {G : Measure ℝ} [IsFiniteMeasure G]
    (h : ∀ δ > 0, ∃ x : Mri_100 L, x.exists_computable_theta_level = G ∧ SquareCornerBounds x y δ) : y.exists_computable_theta_level = G := by
  have pos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  refine Mri_100.mee_100 y fun a => le_antisymm ?_ ?_
  · rw [← Mri_100.measure_ici_eq_step]
    refine ge_of_tendsto' (tendsto_call_difference_tail_measure y.exists_computable_theta_level a) fun k => ?_
    obtain ⟨x, hx, mab_100⟩ := h _ (pos k)
    rw [← hx, Mri_100.measure_ici_eq_step, Mri_100.measure_ici_eq_step]
    exact Mri_100.val_mono (mab_100.1 a)
  · refine ge_of_tendsto' (tendsto_call_difference_tail_measure G a) fun k => ?_
    obtain ⟨x, hx, mab_100⟩ := h _ (pos k)
    rw [← hx, Mri_100.measure_ici_eq_step]
    exact Mri_100.val_mono (mab_100.2 a)

private theorem local_parameter_eq_of_corner_bounds {L : Type} [CompleteValuedLattice L] {y : Mri_100 L} {s : ℝ}
    (h : ∀ δ > 0, ∃ x : Mri_100 L, isi_100 x = s ∧ SquareCornerBounds x y δ) : isi_100 y = s := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  have root : (0 : ℝ) < √(paired_integrals_eq_diagonal L) + 1 := by positivity
  obtain ⟨x, hx, mab_100⟩ := h (ε / (√(paired_integrals_eq_diagonal L) + 1)) (div_pos hε root)
  have close : dist x y ≤ ε / (√(paired_integrals_eq_diagonal L) + 1) * √(paired_integrals_eq_diagonal L) :=
    Mri_100.dist_le_of_mutual_shift (div_pos hε root).le (fun a => mab_100.1 a) fun a => mab_100.2 a
  have small : ε / (√(paired_integrals_eq_diagonal L) + 1) * √(paired_integrals_eq_diagonal L) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ root]
    nlinarith [Real.sqrt_nonneg (paired_integrals_eq_diagonal L)]
  rw [Real.dist_eq, ← hx, MetricCone.isi_100, MetricCone.isi_100]
  exact (abs_dist_sub_le y x 0).trans ((dist_comm y x ▸ close).trans small)

private theorem lifted_field_basis_one {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    IntegralDifferentialBasis (1 : Matrix σ σ (witt_vector_ring p)) := by
  have exists_complementary_rank_minor : (fun α l => ((1 : Matrix σ σ (witt_vector_ring p)) α l).coeff 0) = fun α => Pi.basisFun (PrimeLocalAnalysis.padic_matrix_set_transform p) σ α := by
    ext α l
    by_cases e : α = l <;> simp [Matrix.one_apply, e, eq_comm]
  unfold IntegralDifferentialBasis
  rw [exists_complementary_rank_minor]
  exact (Pi.basisFun (PrimeLocalAnalysis.padic_matrix_set_transform p) σ).linearIndependent

end arithmetic_elimination_condition_1

open arithmetic_elimination_condition_1 in
theorem arithmetic_elimination_holds : arithmetic_elimination_condition_1 := by
  intro _ p _ _ W n ζ ξ κ _ _ hex h_loc_17530 trace_bound_of_entry_bounds A σ _ _ _ Z w a int_109 hw
  classical
  obtain ⟨E, hE, h_loc_19040⟩ := trace_bound_of_entry_bounds (I := Unit) (τ := fun _ => σ) Z w (fun _ => 1) (fun _ => a) int_109 hw
    fun _ => lifted_field_basis_one
  have base := h_loc_17530.base E a hE
  have mab_100 : ∀ δ > 0, ∃ x : W.M.F, (x.exists_computable_theta_level = (ζ E a).exists_computable_theta_level ∧ isi_100 x = isi_100 (ζ E a)) ∧ SquareCornerBounds x (ξ Z w a) δ := by
    intro δ hδ
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, h⟩ := h_loc_19040 δ hδ
    refine ⟨induced_element_map hΦ (ζ E a), ⟨Fin_101.map_preserves_theta_level _ _ _, Pri_101.local_scale_map _ _ _⟩, ?_⟩
    simpa only [base, Matrix.one_mul] using h ()
  have hn := hex.normal E a hE
  unfold Pri_101.RelatedMatrixImages at hn ⊢
  rw [theta_level_eq_of_corner_bounds fun δ hδ => (mab_100 δ hδ).imp fun _ h => ⟨h.1.1, h.2⟩,
    local_parameter_eq_of_corner_bounds fun δ hδ => (mab_100 δ hδ).imp fun _ h => ⟨h.1.2, h.2⟩]
  exact hn
