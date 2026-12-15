module

public import P.FlatConditionTranspose_M42797
public import P.TendstoCenteredValueLog_M53265
import P.ValueDirectSumGeLogCard_M81527
import P.ExistsAdditiveLpIsometry_M03889
import P.ImageCardEqOfMatchingFibers_M44101
import P.ScaledPairCoordinateApply_M84527

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations

private theorem eventually_configuration_constraint {ι : Type} [Finite ι] {x : ι → configuration_space indexed_three_by_three_matrix} (hx : ∀ i, (x i).ProjectiveKobayashiChain) :
    ∀ᶠ I in atTop, ∀ i, configuration_constraint I (x i) :=
  eventually_all.2 fun i => let ⟨J, blo_104⟩ := (hx i).1
    (eventually_ge_atTop J).mono fun _ hI => configuration_constraint.mono ⟨hx i, blo_104⟩ hI

variable {F : Flat} {r : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)} (h : preserves_flat F r)
include h

theorem preserves_flat.move {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (configuration_space indexed_three_by_three_matrix)) (a : ι → Tag (configuration_space indexed_three_by_three_matrix))
    (m : Matrix κ ι ℚ) (g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)) (hb : ∀ k, (b k).c.ProjectiveKobayashiChain) (ha : ∀ i, (a i).c.ProjectiveKobayashiChain)
    (hg : admissible_permutation g) :
    r.N (Tag.map (configuration_space.move g) ∘ b) (Tag.map (configuration_space.move g) ∘ a) m = r.N b a m := by
  obtain ⟨J, blo_104⟩ := hg
  obtain ⟨I, hI, hb, ha⟩ := ((eventually_ge_atTop J).and ((eventually_configuration_constraint hb).and (eventually_configuration_constraint ha))).exists
  have hg := renaming_mono blo_104 hI
  refine NNReal.coe_injective (tendsto_nhds_unique (h I _ _ m (fun k => (hb k).move hg) fun i => (ha i).move hg)
    ((h I b a m hb ha).congr fun j => ?_))
  obtain ⟨e, he⟩ := scaled_pair_sum_move_iff hg j
  refine Eq.trans ?_ (homogeneous_test_extension_eq F e ..)
  exact le_antisymm
    ((matrix_configuration_congr (fun _ => (FiniteMatrixFamily.valuation_transfer_move_equiv he _).2.up le_rfl) (fun _ => (FiniteMatrixFamily.valuation_transfer_move_equiv he _).2.up le_rfl) m).ex_le_exp_mul F
      one_pos)
    ((matrix_configuration_congr (fun _ => (FiniteMatrixFamily.valuation_transfer_move_equiv he _).1.up le_rfl) (fun _ => (FiniteMatrixFamily.valuation_transfer_move_equiv he _).1.up le_rfl) m).ex_le_exp_mul F
      one_pos)

private theorem preserves_flat.configuration_transform_relation {I : Finset indexed_three_by_three_matrix} {x : configuration_space indexed_three_by_three_matrix} (hx : configuration_constraint I x) (y : ℝ≥0) (β : ℝ) :
    0 < r.tendsto_of_flat_valuation_transfer ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩ ⟨configuration_condition_transform x y, β⟩ := by
  obtain ⟨q, ξ, r', hr', -, hN⟩ := h.value_direct_sum_ge_log_card I (fun _ => x) (fun _ => hx.1) hx.configuration_agree_self
  have h₁ := hN (fun _ : Unit => (true, 0, 0)) (fun _ : Unit => (true, y, β)) 1
  have h₂ := hr'.matrix_norm_scaling_smul.col (fun _ : Unit => ⟨((0 : ℝ≥0) : ℝ) • ξ true, 0⟩) (fun _ : Unit => ⟨(y : ℝ) • ξ true, 0⟩) 1 β
  have h₃ := hr'.pair ((y : ℝ) • ξ true) (((0 : ℝ≥0) : ℝ) • ξ true)
  have h₀ : configuration_condition_transform x ((0 : ℝ≥0) : ℝ) = configuration_space.exists_bounded_local_ideal_expansion := ite_eq_left le_rfl
  simp only [Function.comp_def, Tag.up, zero_add] at h₂
  rw [FilteredMatrixGauge.tendsto_of_flat_valuation_transfer, ← h₀, h₁, h₂]
  exact mul_pos (Real.exp_pos _) ((Real.exp_pos _).trans_eq h₃.symm)

private theorem preserves_flat.normalized_gap_positive {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ] [Fintype κ]
    {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {I : Finset indexed_three_by_three_matrix} (hs : s.theta_value_entry_nonvanishing (configuration_constraint I)) {a : ℝ} (ha : 0 ≤ a) : 0 < theta_scale r s a := by
  classical
  obtain ⟨k⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 k
  let p : Matrix Unit ρ ℚ := .of fun _ k' => if k' = k then 1 else 0
  let q : Matrix κ Unit ℚ := .of fun i' _ => if i' = i then 1 else 0
  let v : Matrix ρ κ ℚ := s.v.map (↑)
  have e : (1 : Matrix Unit Unit ℚ) = (p * v : Matrix Unit κ ℚ) * q := by
    ext
    simp [p, q, v, Matrix.mul_apply, hi]
  refine (h.configuration_transform_relation (hs.1 i) ⟨a, ha⟩ (a * s.β i)).trans_le ?_
  rw [FilteredMatrixGauge.tendsto_of_flat_valuation_transfer, e]
  refine NNReal.coe_le_coe.2 ((r.col _ (fun i => ⟨configuration_condition_transform (s.x i) a, a * s.β i⟩) _ _ q fun i' _ hq => ?_).trans
    (r.row _ _ _ _ p fun _ _ _ => le_rfl))
  obtain rfl : i' = i := (ite_ne_right_iff.1 hq).1
  exact le_rfl

theorem preserves_flat.tendsto_centered_value_log (hF : F.finsupp_integer_weight_compatibility) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ] [Fintype κ]
    (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun j => (canonical_tensor_functional F.toMonotoneTensorFunctional (planar_configuration E j L)).weighted_tensor_size (tendsto_centered_value_log s I E j) (theta_error_entry s I E j) - L * CompatibleLieEmbedding I j) bounded_polynomial_field_transfer
      (𝓝 (L * Real.log (theta_scale r s (1 / L)))) := by
  have hon (i) : configuration_constraint I (s.x i) := ⟨(hs.1 i).1, (hs.1 i).2.1⟩
  have hpos := h.normalized_gap_positive ⟨hon, hs.2⟩ (one_div_pos.2 hL).le
  have hE : ∀ e ∈ E, 0 < e := (hs.1 (hs.2 (Classical.arbitrary ρ)).choose).2.2.1
  have hP : Tendsto (fun j => (FiniteMatrixFamily.finite_variable_family_of_finsets s I j L fun i => exists_uniform_witnesses (s.x i)).ex F L) bounded_polynomial_field_transfer (𝓝 (theta_scale r s (1 / L))) :=
    (h I (fun _ : ρ => ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩) (fun i => ⟨configuration_condition_transform (s.x i) (1 / L), 1 / L * s.β i⟩) _ (fun _ => configuration_constraint_local_ideal_expansion I)
      fun i => (hon i).configuration_condition_transform _).congr fun j => (FiniteMatrixFamily.configuration_transfer_estimate I j F hL hF fun i => (hon i).1.1).symm
  have hR : Tendsto (fun j => (∑ e ∈ E, e) * det_scaled_evaluations_eq_smul j) bounded_polynomial_field_transfer (𝓝 0) := by
    simpa using (PeriodMatrix.tendsto_linear_coefficient_zero.const_mul (∑ e ∈ E, e)).mono_left Nat.hyperfilter_le_atTop
  have height_linear_forms_le := hP.mul ((hR.mul_const (7 * (Real.log (Fintype.card κ) + Real.log (Fintype.card ρ)) +
    Real.pi * Real.log (Fintype.card κ))).div_const L).rexp
  rw [zero_mul, zero_div, Real.exp_zero, mul_one] at height_linear_forms_le
  have hW : Tendsto (fun j => (FiniteMatrixFamily.finite_variable_system s I E j L).ex F L) bounded_polynomial_field_transfer (𝓝 (theta_scale r s (1 / L))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hP height_linear_forms_le (fun j => FiniteMatrixFamily.expansion_le_finite_expansion I j F hL fun i => (hs.1 i).2.2)
      fun j => FiniteMatrixFamily.expansion_exponential_bound I j F hL (fun i => (hon i).1.1) hE
        (mul_nonneg (sum_nonneg fun e he => (hE e he).le) (PeriodMatrix.coordinate_weight_pos_1 j).le) fun e he =>
        mul_le_mul_of_nonneg_right (single_le_sum (fun e he => (hE e he).le) he) (PeriodMatrix.coordinate_weight_pos_1 j).le
  refine ((hW.log hpos.ne').const_mul L).congr' ?_
  filter_upwards [hW.eventually_const_lt hpos] with j hj
  rw [FiniteVariableFamily.ex_eq_exp_of_ne_zero F L fun h0 => hj.ne' (FiniteVariableFamily.ex_eq_zero_of_scale_eq_zero F L h0), Real.log_exp, mul_div_cancel₀ _ hL.ne']
  rfl

end Ari_102.FiniteConfigurations
