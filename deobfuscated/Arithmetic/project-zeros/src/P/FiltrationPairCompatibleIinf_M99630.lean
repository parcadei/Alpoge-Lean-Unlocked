module

public import P.LocalPrimeConditionOfGluing_M26387
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsUniformTraceBound_M39365
public import P.UniformTestBounds_M18542
public import P.SquareCornerBounds_M94311

@[expose] public section

open Filter Topology
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.Pri_101 ExtendedRiemannHypothesis_1.PrimeReduction_3

variable {K : Type} [Field K] {M : Fin_101.{0} K}

private theorem filtration_pair_compatible_iinf (n : Sig_100 M) {ι : Type} (S : ι → M.Sub Unit) (h : ∀ i, n.filtration_pair_compatible_1 (S i)) :
    n.filtration_pair_compatible_1 (⨅ i, S i) := by
  obtain ⟨C, -, -, the_104⟩ := n.exists_cell_measure_of_steps
  refine (the_104 _).1 (com_127 fun E _ => ?_)
  refine le_iInf fun i => (int_102.Sub.transform_submodule_mono _ (iInf_le S i)).trans ?_
  exact tra_127 ((the_104 (S i)).2 (h i)) _

private theorem step_eq_iinf_shift {L : Type} [CompleteValuedLattice L] (z : ℕ → Mri_100 L) (w : Mri_100 L) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (mab_100 : ∀ D, SquareCornerBounds (z D) w (e D)) (a : ℝ) :
    w.step a = ⨅ D, (z D).step (a - e D) := by
  refine le_antisymm (le_iInf fun D => (mab_100 D).2 a) ?_
  rw [w.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨D, hD⟩ := (he.eventually (gt_mem_nhds (half_pos (sub_pos.2 (Set.mem_Iio.1 hb))))).exists
  refine (iInf_le _ D).trans (((mab_100 D).1 (a - e D)).trans (w.anti ?_))
  linarith

private theorem weighted_matrix_condition_of_limit {p : ℕ} (hp : 1 < p) (n : Sig_100 M) {z : ℕ → M.F} {w : M.F}
    (hz : ∀ D, n.weighted_witt_matrix_condition (z D)) (lim : filtration_converges_at_prime p z w) : n.weighted_witt_matrix_condition w := by
  obtain ⟨c, hc⟩ := lim
  obtain ⟨D₀, h_loc_8654⟩ := eventually_atTop.1 hc
  have pos : (1 : ℝ) < p := by exact_mod_cast hp
  have he : Tendsto (fun D : ℕ => |c| / (p : ℝ) ^ (D + D₀)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt pos).comp (tendsto_add_atTop_nat D₀))
  have mab_100 : ∀ D, SquareCornerBounds (z (D + D₀)) w (|c| / (p : ℝ) ^ (D + D₀)) := fun D =>
    (h_loc_8654 _ (Nat.le_add_left D₀ D)).mono (div_le_div_of_nonneg_right (le_abs_self c) (by positivity))
  intro a
  rw [step_eq_iinf_shift (fun D => z (D + D₀)) w _ he mab_100 a]
  exact filtration_pair_compatible_iinf n _ fun D => hz (D + D₀) _

theorem prime_finset_condition_holds_5 : finite_prime_bound_finset_condition := by
  intro p _ m Ω κ X 𝒩 x y hx lim M Φ h n hn
  obtain ⟨c, hc⟩ := lim
  exact weighted_matrix_condition_of_limit (Fact.out : p.Prime).one_lt n (fun D => hx D M Φ h n hn)
    ⟨c, hc.mono fun D hD => (square_corner_bounds_map_iff h).2 hD⟩

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
