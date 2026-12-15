module

public import P.LocalSubgroupBounds_M53369
public import P.BoundedFiltration_M26432
public import P.IntegrableStepSubIndicator_M80717

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.MatrixSubmodules_1
open weighted_atlas_transform Fin_101 MetricCone
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem unit_shift_distance (x : M.F) : dist (x.represents_ultralimit_scalar_action 1) x = √M.paired_integrals_eq_diagonal := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, Mri_100.pairing_translate_left, Mri_100.pairing_translate_right,
    Mri_100.pairing_translate_left, Mri_100.first_moment_translate]
  congr 1
  rw [show Ari_102.paired_integrals_eq_diagonal (M.Sub Unit) = M.paired_integrals_eq_diagonal from rfl]
  ring

theorem eventually_filtration_dist_le (z : M.F) : ∀ᶠ R : ℕ in atTop, dist (filtration_eq_self_of_bounded R z) z ≤ √M.paired_integrals_eq_diagonal + 1 := by
  filter_upwards [(Mri_100.tendsto_dist_approx_zero z).eventually_le_const one_pos] with R hR
  refine (dist_triangle_left _ _ (z.prime_weight_bound_of_uniform_estimate R)).trans (add_le_add ?_ (by rwa [dist_comm]))
  exact (Mri_100.dist_discretization_le one_pos _).trans_eq (one_mul _)

theorem quadratic_midpoint_error_bound {x y z : M.F} {c : ℝ} (hx : dist x z ≤ c) (hy : dist y z ≤ 3 * c) :
    (isi_100 x ^ 2 - isi_100 y ^ 2) / 2 ≤ 4 * c * (isi_100 z + 2 * c) := by
  have h₁ : isi_100 x ≤ dist x z + isi_100 z := dist_triangle x z 0
  have h₂ : isi_100 y ≤ dist y z + isi_100 z := dist_triangle y z 0
  have h₃ : isi_100 z ≤ dist y z + isi_100 y := dist_comm y z ▸ dist_triangle z y 0
  have hc : 0 ≤ c := dist_nonneg.trans hx
  have h₄ : (isi_100 x - isi_100 y) * (isi_100 x + isi_100 y) ≤ 4 * c * (2 * isi_100 z + 4 * c) :=
    mul_le_mul (by linarith) (by linarith) (add_nonneg (matrix_norm_nonneg x) (matrix_norm_nonneg y)) (by positivity)
  linarith

namespace LocalMatrixApproximation
variable (S : LocalMatrixApproximation M)

theorem shifted_step_rank_gap {θ : ℝ} (hθ : 0 ≤ θ) (H : ℤ) :
    eta_100 (S.G.finrank_le_sum_local_contributions H ⊓ S.Moc_103 θ H) ≤ eta_100 (S.L₀.step (H * S.h)) - eta_100 (S.L₀.step (H * S.h + θ)) := by
  have h := weight_sup_add_weight_inf (S.G.finrank_le_sum_local_contributions H ⊓ S.Moc_103 θ H) (S.L₀.step (H * S.h + θ))
  have bot : S.G.finrank_le_sum_local_contributions H ⊓ S.Moc_103 θ H ⊓ S.L₀.step (H * S.h + θ) = ⊥ := by
    rw [inf_assoc, inf_comm (S.Moc_103 θ H), Moc_103, (S.compl _).inf_eq_bot, inf_bot_eq]
  have le : S.G.finrank_le_sum_local_contributions H ⊓ S.Moc_103 θ H ⊔ S.L₀.step (H * S.h + θ) ≤ S.L₀.step (H * S.h) :=
    sup_le (inf_le_left.trans (S.ge H).le) (S.L₀.anti (by linarith))
  rw [bot, bottom_weight_eq_zero] at h
  linarith [ratio_multiplier_mono le]

theorem subgroup_sequence_rank_bound (hh : 0 < S.h) (ha : ∀ a, S.L₀.exists_computable_theta_level {a} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ θ in 𝓝 (0 : ℝ), 0 ≤ θ → eta_100 (CoprimeTripleSequence S.G (S.Moc_103 θ) N) ≤ ε := by
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨n, h₀, h'⟩ := (((Mri_100.step_value_tendsto_zero S.L₀).eventually_le_const h3).and
    ((Mri_100.step_value_tendsto_zero S.L').eventually_le_const h3)).exists
  obtain ⟨N, hN⟩ := exists_nat_ge (n / S.h)
  have hN : (n : ℝ) ≤ N * S.h := (div_le_iff₀ hh).1 hN
  have lim : Tendsto (fun θ : ℝ => ∑ H ∈ Finset.Ico (-N : ℤ) N,
      (eta_100 (S.L₀.step (H * S.h)) - eta_100 (S.L₀.step (H * S.h + θ)))) (𝓝 0) (𝓝 (∑ _H ∈ Finset.Ico (-N : ℤ) N, 0)) := by
    refine tendsto_finsetSum _ fun H _ => ?_
    have : Tendsto (fun θ : ℝ => H * S.h + θ) (𝓝 0) (𝓝 (H * S.h)) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add (H * S.h)
    have := ((S.L₀.continuous_at_step_of_no_atom (ha _)).tendsto.comp this).const_sub (val (S.L₀.step (H * S.h)))
    rwa [sub_self] at this
  rw [Finset.sum_const_zero] at lim
  refine ⟨N, (lim.eventually_le_const h3).mono fun θ hθ h => (filtration_intersection_bound _).trans ?_⟩
  have t₀ : eta_100 (S.G.finrank_le_sum_local_contributions N) ≤ ε / 3 := by
    rw [S.ge]; exact (ratio_multiplier_mono (S.L₀.anti (by simpa using hN))).trans h₀
  have t' : eta_100 (S.G.weight_lt_of_boundary_bound (-N)) ≤ ε / 3 := by
    rw [S.lt]; exact (ratio_multiplier_mono (S.L'.anti (by simpa using hN))).trans h'
  linarith [Finset.sum_le_sum fun H (_ : H ∈ Finset.Ico (-N : ℤ) N) => S.shifted_step_rank_gap h H]

variable [Infinite K]

def FunctionFieldFrameBounds (v : K × K) (Λ : ℝ≥0) : Prop := ∀ T : ControlledDifferential M, dist (T.valuation_estimate_of_local_coordinates.exi_107.exi_113 v) (Λ • S.L₁) ≤
  dist T.x₀ (Λ • S.L₀) + dist T.x₁ (Λ • S.L₁) + dist T.x' (Λ • S.L')

theorem mean_square_fiber_bound (v : K × K) : ∃ E : ℝ, ∀ (Λ : ℝ≥0) (hΛ : Λ ≠ 0), 1 ≤ Λ → S.FunctionFieldFrameBounds v Λ → ∀ᶠ R in atTop,
    (isi_100 (S.scaled_pair_sum hΛ R).x₁ ^ 2 - isi_100 ((S.scaled_pair_sum hΛ R).valuation_estimate_of_local_coordinates.exi_107.exi_113 v) ^ 2) / 2 ≤ E * Λ := by
  set c : ℝ := 2 * √M.paired_integrals_eq_diagonal + 1 with hc
  have μ := Real.sqrt_nonneg M.paired_integrals_eq_diagonal
  refine ⟨4 * c * (isi_100 S.L₁ + 2 * c), fun Λ hΛ h₁ hfix => ?_⟩
  filter_upwards [eventually_filtration_dist_le (Λ • S.L₀), eventually_filtration_dist_le (Λ • S.L₁),
    eventually_filtration_dist_le ((Λ • S.L').represents_ultralimit_scalar_action 1)] with R d₀ d₁ d'
  have d'' := dist_triangle (filtration_eq_self_of_bounded R ((Λ • S.L').represents_ultralimit_scalar_action 1)) ((Λ • S.L').represents_ultralimit_scalar_action 1) (Λ • S.L')
  rw [unit_shift_distance] at d''
  have hx : dist (S.scaled_pair_sum hΛ R).x₁ (Λ • S.L₁) ≤ c := d₁.trans (by linarith)
  have hy : dist ((S.scaled_pair_sum hΛ R).valuation_estimate_of_local_coordinates.exi_107.exi_113 v) (Λ • S.L₁) ≤ 3 * c :=
    (hfix _).trans ((add_le_add (add_le_add d₀ d₁) d'').trans (by linarith))
  refine (quadratic_midpoint_error_bound hx hy).trans ?_
  have : (1 : ℝ) ≤ Λ := h₁
  rw [gauss_valuation_smul, mul_assoc (4 * c)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem integer_coefficient_subspace_estimate {j : ℕ} (hh : S.h = 1 / p ^ j) {v : K × K} (wed_100 : v ≠ 0) (hfix : ∀ e, S.FunctionFieldFrameBounds v ((p : ℝ≥0) ^ e))
    (n a : ℕ) (β : ℝ) (N : ℤ) :
    Con_101.rel ((S.L₁.step β).transform_submodule (S.G.fif_100 (integer_indexed_coefficients K (-1) (-1) n)) : M.Sub Unit)
      (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) ≤ eta_100 (CoprimeTripleSequence S.G (S.Moc_103 (1 / p ^ (j + a))) N) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨E, hE⟩ := S.mean_square_fiber_bound v
  have lim : Tendsto (fun b : ℕ => E * p ^ (j + a) / (p : ℝ) ^ b + eta_100 (CoprimeTripleSequence S.G (S.Moc_103 (1 / p ^ (j + a))) N)) atTop
      (𝓝 (0 + _)) := ((tendsto_pow_atTop_atTop_of_one_lt hp').const_div_atTop _).add_const _
  rw [zero_add] at lim
  refine ge_of_tendsto' lim fun b => ?_
  have hΛ : (p : ℝ≥0) ^ (j + a + b) ≠ 0 := by positivity
  have mul : Tendsto (fun k : ℕ => p ^ (a + b) * (p ^ n * k)) atTop atTop :=
    (tendsto_id.const_mul_atTop' (by positivity)).const_mul_atTop' (by positivity)
  have int : ∀ c : ℤ, ∀ᶠ R : ℕ in atTop, c ≤ R := fun c => tendsto_natCast_atTop_atTop.eventually_ge_atTop c
  obtain ⟨k, hk, hN, hβ⟩ := (mul.eventually ((hE _ hΛ (one_le_pow₀ (by exact_mod_cast hp.le)) (hfix _)).and
    ((int ((p ^ (a + b) : ℕ) * N)).and (int (|⌊((p : ℝ≥0) ^ (j + a + b) : ℝ≥0) * β⌋| + 2 * (p ^ b : ℕ) +
      (p ^ (a + b) * n : ℕ)))))).exists
  refine (S.bounded_degree_non_cm_reduction p hΛ (θ := 1 / p ^ (j + a)) ?_ ?_ (by positivity) (Nat.pow_le_pow_right hp.le (by omega))
    (Nat.lt_pow_self hp) rfl hN hβ wed_100).trans (add_le_add ?_ le_rfl)
  · rw [hh]; push_cast; field_simp; ring
  · push_cast; field_simp; ring
  · refine (div_le_div_of_nonneg_right hk (by positivity)).trans_eq ?_
    push_cast; field_simp; ring

theorem submodule_le_of_prime_scale {j : ℕ} (hh : S.h = 1 / p ^ j) (ha : ∀ a, S.L₀.exists_computable_theta_level {a} = 0) {v : K × K} (wed_100 : v ≠ 0)
    (hfix : ∀ e, S.FunctionFieldFrameBounds v ((p : ℝ≥0) ^ e)) (n : ℕ) (β : ℝ) :
    (S.L₁.step β).transform_submodule (S.G.fif_100 (integer_indexed_coefficients K (-1) (-1) n)) ≤ S.L₁.step (β - n * S.h) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have lim : Tendsto (fun a : ℕ => 1 / (p : ℝ) ^ (j + a)) atTop (𝓝 0) :=
    ((tendsto_pow_atTop_atTop_of_one_lt hp).comp
      (tendsto_atTop_mono (fun a => Nat.le_add_left a j) tendsto_id)).const_div_atTop 1
  rw [S.L₁.left (β - n * S.h)]
  refine le_iInf₂ fun γ hγ => Con_101.le_of_rel_nonpos (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨N, hN⟩ := S.subgroup_sequence_rank_bound (by rw [hh]; positivity) ha hε
  obtain ⟨a, h₁, h₂⟩ := ((lim.eventually hN).and (lim.eventually_le_const (sub_pos.2 (Set.mem_Iio.1 hγ)))).exists
  rw [zero_add]
  exact (Con_101.rel_antitone_right_1 _ (S.L₁.anti (by linarith))).trans
    ((S.integer_coefficient_subspace_estimate p hh wed_100 hfix n a β N).trans (h₁ (by positivity)))

end LocalMatrixApproximation
end Ari_102.PrimeLocalAnalysis.MatrixSubmodules_1
