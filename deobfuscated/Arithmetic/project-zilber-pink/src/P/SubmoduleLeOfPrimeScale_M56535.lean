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
  have h := dist_sq_eq_symm_integral (x.represents_ultralimit_scalar_action 1) x
  rw [← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, Mri_100.pairing_translate_left, Mri_100.pairing_translate_right, Mri_100.pairing_translate_left,
      Mri_100.first_moment_translate] at h
  rw [← Real.sqrt_sq dist_nonneg, h, Fin_101.weight_integral_eq_double_sum]
  congr 1
  ring

theorem eventually_filtration_dist_le (z : M.F) : ∀ᶠ R : ℕ in atTop, dist (filtration_eq_self_of_bounded R z) z ≤ √M.paired_integrals_eq_diagonal + 1 := by
  filter_upwards [(Mri_100.tendsto_dist_approx_zero z).eventually (gt_mem_nhds one_pos)] with R hR
  have h₁ : dist (filtration_eq_self_of_bounded R z) (z.prime_weight_bound_of_uniform_estimate R) ≤ √M.paired_integrals_eq_diagonal := by
    rw [filtration_eq_self_of_bounded, dist_comm]
    exact (Mri_100.dist_discretization_le one_pos (z.prime_weight_bound_of_uniform_estimate R)).trans_eq (one_mul _)
  linarith [dist_triangle (filtration_eq_self_of_bounded R z) (z.prime_weight_bound_of_uniform_estimate R) z, dist_comm z (z.prime_weight_bound_of_uniform_estimate R)]

theorem quadratic_midpoint_error_bound {x y z : M.F} {c : ℝ} (hx : dist x z ≤ c) (hy : dist y z ≤ 3 * c) :
    (isi_100 x ^ 2 - isi_100 y ^ 2) / 2 ≤ 4 * c * (isi_100 z + 2 * c) := by
  have hc : 0 ≤ c := dist_nonneg.trans hx
  have h0 : ∀ w : M.F, 0 ≤ isi_100 w := fun w => dist_nonneg
  have hx' : isi_100 x ≤ isi_100 z + c := by unfold isi_100; linarith [dist_triangle x z 0]
  have hy' : isi_100 z - 3 * c ≤ isi_100 y := by unfold isi_100; linarith [dist_triangle z y 0, dist_comm y z]
  have hsq := pow_le_pow_left₀ (h0 x) hx' 2
  rcases le_or_gt (isi_100 z) (3 * c) with h | h
  · nlinarith [h0 z, sq_nonneg (isi_100 y), mul_nonneg (h0 z) (sub_nonneg.2 h)]
  · nlinarith [h0 z, pow_le_pow_left₀ (by linarith) hy' 2]

namespace LocalMatrixApproximation
variable (S : LocalMatrixApproximation M)

theorem shifted_step_rank_gap {θ : ℝ} (hθ : 0 ≤ θ) (H : ℤ) :
    eta_100 (S.G.finrank_le_sum_local_contributions H ⊓ S.Moc_103 θ H) ≤ eta_100 (S.L₀.step (H * S.h)) - eta_100 (S.L₀.step (H * S.h + θ)) := by
  rw [S.ge, Moc_103]
  have hBA : S.L₀.step (H * S.h + θ) ≤ S.L₀.step (H * S.h) := S.L₀.anti (by linarith)
  have h0 : S.L₀.step (H * S.h) ⊓ S.L'.step (-(H * S.h + θ)) ⊓ S.L₀.step (H * S.h + θ) = ⊥ :=
    eq_bot_iff.2
        ((inf_le_inf_right _ inf_le_right).trans
        (by rw [inf_comm]; exact (S.compl _).inf_eq_bot.le))
  have hm := weight_sup_add_weight_inf (S.L₀.step (H * S.h) ⊓ S.L'.step (-(H * S.h + θ))) (S.L₀.step (H * S.h + θ))
  rw [h0, bottom_weight_eq_zero] at hm
  linarith [subspace_measure_strict_mono.monotone (sup_le inf_le_left hBA : _ ⊓ S.L'.step (-(H * S.h + θ)) ⊔ _ ≤ _)]

theorem subgroup_sequence_rank_bound (hh : 0 < S.h) (ha : ∀ a, S.L₀.exists_computable_theta_level {a} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ θ in 𝓝 (0 : ℝ), 0 ≤ θ → eta_100 (CoprimeTripleSequence S.G (S.Moc_103 θ) N) ≤ ε := by
  have h_le_1798 : (0 : ℝ) < ε / 3 := by linarith
  obtain ⟨n, hn₀, hn'⟩ := (((Mri_100.step_value_tendsto_zero S.L₀).eventually (gt_mem_nhds h_le_1798)).and
    ((Mri_100.step_value_tendsto_zero S.L').eventually (gt_mem_nhds h_le_1798))).exists
  obtain ⟨N, hN⟩ := exists_nat_ge ((n : ℝ) / S.h)
  have hlo_162 : (n : ℝ) ≤ N * S.h := by rwa [div_le_iff₀ hh] at hN
  refine ⟨N, ?_⟩
  let f : ℝ → ℝ := fun θ =>
    ∑ i ∈ Finset.Ico (-(N : ℤ)) N, (eta_100 (S.L₀.step (i * S.h)) - eta_100 (S.L₀.step (i * S.h + θ)))
  have hf : Tendsto f (𝓝 0) (𝓝 0) := by
    have : Tendsto f (𝓝 0) (𝓝 (∑ i ∈ Finset.Ico (-(N : ℤ)) N,
        (eta_100 (S.L₀.step (i * S.h)) - eta_100 (S.L₀.step (i * S.h + 0))))) := by
      refine tendsto_finsetSum _ fun i _ => tendsto_const_nhds.sub ?_
      have hθ : Tendsto (fun θ : ℝ => (i : ℝ) * S.h + θ) (𝓝 0) (𝓝 ((i : ℝ) * S.h)) := by
        simpa using (continuous_id.const_add ((i : ℝ) * S.h)).tendsto (0 : ℝ)
      rw [add_zero]
      exact (Mri_100.continuous_at_step_of_no_atom S.L₀ (ha (i * S.h))).tendsto.comp hθ
    simpa using this
  filter_upwards [hf.eventually (gt_mem_nhds h_le_1798)] with θ hθ hθ₀
  have hsum : ∑ i ∈ Finset.Ico (-(N : ℤ)) N, eta_100 (S.G.finrank_le_sum_local_contributions i ⊓ S.Moc_103 θ i) ≤ f θ :=
    Finset.sum_le_sum fun i _ => S.shifted_step_rank_gap hθ₀ i
  have h₁ : eta_100 (S.G.finrank_le_sum_local_contributions N) ≤ eta_100 (S.L₀.step n) := by
    rw [S.ge]; exact subspace_measure_strict_mono.monotone (S.L₀.anti (by push_cast; linarith))
  have h₂ : eta_100 (S.G.weight_lt_of_boundary_bound (-N)) ≤ eta_100 (S.L'.step n) := by
    rw [S.lt]; exact subspace_measure_strict_mono.monotone (S.L'.anti (by push_cast; linarith))
  change eta_100 (S.L₀.step n) < ε / 3 at hn₀
  change eta_100 (S.L'.step n) < ε / 3 at hn'
  linarith [filtration_intersection_bound S.G (Moc_103 := S.Moc_103 θ) (T := N)]

variable [Infinite K]

def FunctionFieldFrameBounds (v : K × K) (Λ : ℝ≥0) : Prop := ∀ T : ControlledDifferential M, dist (T.valuation_estimate_of_local_coordinates.exi_107.exi_113 v) (Λ • S.L₁) ≤
  dist T.x₀ (Λ • S.L₀) + dist T.x₁ (Λ • S.L₁) + dist T.x' (Λ • S.L')

theorem mean_square_fiber_bound (v : K × K) : ∃ E : ℝ, ∀ (Λ : ℝ≥0) (hΛ : Λ ≠ 0), 1 ≤ Λ → S.FunctionFieldFrameBounds v Λ → ∀ᶠ R in atTop,
    (isi_100 (S.scaled_pair_sum hΛ R).x₁ ^ 2 - isi_100 ((S.scaled_pair_sum hΛ R).valuation_estimate_of_local_coordinates.exi_107.exi_113 v) ^ 2) / 2 ≤ E * Λ := by
  have hm : 0 ≤ √M.paired_integrals_eq_diagonal := Real.sqrt_nonneg _
  refine ⟨4 * (2 * √M.paired_integrals_eq_diagonal + 1) * (isi_100 S.L₁ + 2 * (2 * √M.paired_integrals_eq_diagonal + 1)), fun Λ hΛ h_cont_51 hfix => ?_⟩
  filter_upwards [eventually_filtration_dist_le (Λ • S.L₀), eventually_filtration_dist_le (Λ • S.L₁),
    eventually_filtration_dist_le ((Λ • S.L').represents_ultralimit_scalar_action 1)] with R h₀ h₁ h'
  have hf := hfix (S.scaled_pair_sum hΛ R)
  have e₀ : (S.scaled_pair_sum hΛ R).x₀ = filtration_eq_self_of_bounded R (Λ • S.L₀) := rfl
  have e₁ : (S.scaled_pair_sum hΛ R).x₁ = filtration_eq_self_of_bounded R (Λ • S.L₁) := rfl
  have e' : (S.scaled_pair_sum hΛ R).x' = filtration_eq_self_of_bounded R ((Λ • S.L').represents_ultralimit_scalar_action 1) := rfl
  rw [e₀, e₁, e'] at hf
  have ht := dist_triangle (filtration_eq_self_of_bounded R ((Λ • S.L').represents_ultralimit_scalar_action 1)) ((Λ • S.L').represents_ultralimit_scalar_action 1) (Λ • S.L')
  have ha := unit_shift_distance (Λ • S.L')
  have hx : dist (S.scaled_pair_sum hΛ R).x₁ (Λ • S.L₁) ≤ 2 * √M.paired_integrals_eq_diagonal + 1 := by rw [e₁]; linarith
  have hy : dist ((S.scaled_pair_sum hΛ R).valuation_estimate_of_local_coordinates.exi_107.exi_113 v) (Λ • S.L₁) ≤ 3 * (2 * √M.paired_integrals_eq_diagonal + 1) := by linarith
  have h_loc_20888 : (1 : ℝ) ≤ Λ := by exact_mod_cast h_cont_51
  refine (quadratic_midpoint_error_bound hx hy).trans ?_
  rw [gauss_valuation_smul]
  nlinarith
      [mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (sq_nonneg (2 * √M.paired_integrals_eq_diagonal + 1))) (sub_nonneg.2 h_loc_20888),
    (dist_nonneg : 0 ≤ isi_100 S.L₁)]

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem integer_coefficient_subspace_estimate {j : ℕ} (hh : S.h = 1 / p ^ j) {v : K × K} (wed_100 : v ≠ 0) (hfix : ∀ e, S.FunctionFieldFrameBounds v ((p : ℝ≥0) ^ e))
    (n a : ℕ) (β : ℝ) (N : ℤ) :
    Con_101.rel ((S.L₁.step β).transform_submodule (S.G.fif_100 (integer_indexed_coefficients K (-1) (-1) n)) : M.Sub Unit)
      (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) ≤ eta_100 (CoprimeTripleSequence S.G (S.Moc_103 (1 / p ^ (j + a))) N) := by
  have hp : p.Prime := Fact.out
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨E, hE⟩ := S.mean_square_fiber_bound v
  obtain ⟨J, blo_104⟩ : ∃ J, n < p ^ J := ⟨n, Nat.lt_pow_self hp.one_lt⟩
  have key : ∀ m : ℕ, Con_101.rel ((S.L₁.step β).transform_submodule (S.G.fif_100 (integer_indexed_coefficients K (-1) (-1) n)) : M.Sub
      Unit)
      (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) ≤
        eta_100 (CoprimeTripleSequence S.G (S.Moc_103 (1 / p ^ (j + a))) N) + max E 0 * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m := by
    intro m
    have hΛ : (p : ℝ≥0) ^ (j + a + m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hE _ hΛ (one_le_pow₀
        (by exact_mod_cast hp.one_lt.le)) (hfix _))
    set k := R₀ + N.natAbs + (⌊(((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * β⌋).natAbs + 2 * p ^ m + p ^
        (a + m) * n
      with hk
    have h_loc_23798 : k ≤ p ^ (a + m) * (p ^ J * k) :=
      (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hp.pos)).trans
        (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hp.pos))
    have hQ : ((p ^ (a + m) : ℕ) : ℝ) = (((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * S.h := by
      rw [hh]
      push_cast
      field_simp
      ring
    have hW : ((p ^ m : ℕ) : ℝ) = (((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * (1 / p ^ (j + a)) := by
      push_cast
      field_simp
      ring
    have hN : ((p ^ (a + m) : ℕ) : ℤ) * N ≤ ((p ^ (a + m) * (p ^ J * k) : ℕ) : ℤ) := by
      have : N.natAbs ≤ p ^ J * k :=
        (by omega : N.natAbs ≤ k).trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hp.pos))
      rw [Nat.cast_mul (p ^ (a + m))]
      exact mul_le_mul_of_nonneg_left (Int.le_natAbs.trans (by exact_mod_cast this)) (by positivity)
    have hβ : (⌊(((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * β⌋).natAbs + 2 * p ^ m + p ^ (a + m) * n ≤
        p ^ (a + m) * (p ^ J * k) := by omega
    have hrel := S.bounded_degree_non_cm_reduction p hΛ hQ hW (pow_pos hp.pos m) (Nat.pow_le_pow_right hp.pos
        (by omega)) blo_104 rfl hN
      (by rw [Int.abs_eq_natAbs]; exact_mod_cast hβ) wed_100
    have smo_100 := hR₀ (p ^ (a + m) * (p ^ J * k)) (by omega)
    have h₂ : E * (((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) / ((p ^ m : ℕ) : ℝ) ^ 2 ≤
        max E 0 * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m :=
      calc _ = E * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m := by push_cast; field_simp; ring
        _ ≤ _ := by gcongr; exact le_max_left _ _
    linarith [div_le_div_of_nonneg_right smo_100 (by positivity : (0 : ℝ) ≤ ((p ^ m : ℕ) : ℝ) ^ 2)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (max E 0 * (p : ℝ) ^ (j + a) / ε)
  have projection_intertwines_matrix : (m : ℝ) < (p : ℝ) ^ m := by exact_mod_cast Nat.lt_pow_self hp.one_lt
  have hle : max E 0 * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m ≤ ε := by
    rw [div_le_iff₀ (pow_pos hp₀ m)]
    rw [div_lt_iff₀ hε] at hm
    nlinarith [mul_lt_mul_of_pos_left projection_intertwines_matrix hε]
  linarith [key m]

theorem submodule_le_of_prime_scale {j : ℕ} (hh : S.h = 1 / p ^ j) (ha : ∀ a, S.L₀.exists_computable_theta_level {a} = 0) {v : K × K} (wed_100 : v ≠ 0)
    (hfix : ∀ e, S.FunctionFieldFrameBounds v ((p : ℝ≥0) ^ e)) (n : ℕ) (β : ℝ) :
    (S.L₁.step β).transform_submodule (S.G.fif_100 (integer_indexed_coefficients K (-1) (-1) n)) ≤ S.L₁.step (β - n * S.h) := by
  have hp : p.Prime := Fact.out
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h_lt_987 : ∀ a : ℕ, 0 < 1 / (p : ℝ) ^ (j + a) := fun a => one_div_pos.2
      (pow_pos (by linarith) _)
  have hh₀ : 0 < S.h := by simpa [hh] using h_lt_987 0
  have hθ : Tendsto (fun a : ℕ => 1 / (p : ℝ) ^ (j + a)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop_atTop_of_one_lt hp₁).comp (tendsto_atTop_mono (Nat.le_add_left · j) tendsto_id))
  refine Con_101.le_of_rel_nonpos (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨N, hN⟩ := S.subgroup_sequence_rank_bound hh₀ ha (half_pos hε)
  have hleft : Tendsto (fun a : ℕ => β - n * S.h - 1 / (p : ℝ) ^ (j + a)) atTop
      (𝓝[<] (β - n * S.h)) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using (tendsto_const_nhds (x := β - n * S.h)).sub hθ,
      Eventually.of_forall fun a => by simpa using h_lt_987 a⟩
  have com_102 := (Mri_100.tendsto_step_val_left S.L₁ _).comp hleft
  obtain ⟨a, ha₁, ha₂⟩ := ((hθ.eventually hN).and
    (com_102.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε))))).exists
  have h_lt_786 : eta_100 (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) < eta_100 (S.L₁.step (β - n * S.h)) + ε /
      2 := ha₂
  have has_independent_restrictions : S.L₁.step (β - n * S.h) ≤ S.L₁.step (β - n * S.h - 1 / p ^ (j + a)) :=
    S.L₁.anti (by linarith [h_lt_987 a])
  have exists_square_parameter_configuration : Con_101.rel (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) (S.L₁.step (β - n * S.h)) =
      eta_100 (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) - eta_100 (S.L₁.step (β - n * S.h)) := by
    rw [Con_101.rel_eq_val_sup_sub, sup_eq_left.2 has_independent_restrictions]
    rfl
  have h_loc_16003 := Con_101.rel_triangle_1 (((S.L₁.step β).transform_submodule (S.G.fif_100 (integer_indexed_coefficients K (-1) (-1) n)) : M.Sub
      Unit))
    (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) (S.L₁.step (β - n * S.h))
  linarith [S.integer_coefficient_subspace_estimate p hh wed_100 hfix n a β N, ha₁ (h_lt_987 a).le]

end LocalMatrixApproximation
end Ari_102.PrimeLocalAnalysis.MatrixSubmodules_1
