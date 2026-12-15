module

public import P.ConstantModelValueOfDetNeZero_M32707

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 int_102 int_102.Sub
namespace weighted_atlas_transform.PolynomialMatrixIntegration
variable {K : Type} [Field K] {M : Fin_101.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

section Hom
variable {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102)

private theorem map_weighted_derivative_sum {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (deriv_eq_sum_of_weighted_sum A) = deriv_eq_sum_of_weighted_sum (M := N) fun j => φ.app Unit (A j) := by
  rw [deriv_eq_sum_of_weighted_sum, deriv_eq_sum_of_weighted_sum, ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
  exact (φ.map_finset_inf_2 _ _).trans (congrArg _ (funext fun _ => φ.matrix_identity_2 _ _))

private theorem app_finite_sup {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app Unit (⨆ j, A j) = ⨆ j, (φ.app Unit (A j) : N.Sub Unit) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact φ.map_finset_sup_2 _ _

theorem measure_preserving_hom_extension (hg : g.det ≠ 0) (𝔟 : SaturatedSiegelFamilyData M) (c : CoreHypotheses M)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) (c' : CoreHypotheses N)
    (hz : c'.z = Fin_101.map_mem_cone_of_maps_generators φ hφ c.z) (hz' : c'.z' = Fin_101.map_mem_cone_of_maps_generators φ hφ c.z') :
    (𝔟.hom φ).matrix_action_value g c' = φ.app Unit (𝔟.matrix_action_value g c) := by
  have step : ∀ a, c'.z.step a = φ.app Unit (c.z.step a) := fun a => by rw [hz]; rfl
  have step_neg_eq_sublevel : ∀ a, c'.z'.step a = φ.app Unit (c.z'.step a) := fun a => by rw [hz']; rfl
  have int : is_bounded_integral_filtration c'.z c.R :=
    ⟨c'.int.1, by rw [step, c.int.2.1, φ.app_top], by rw [step, c.int.2.2, φ.app_bot]⟩
  rw [← matrix_action_value_congr_1 hg _ (c := c') (c' := ⟨c'.z, c'.z', c.R, c'.adj_100, int⟩) rfl rfl, SaturatedSiegelFamilyData.matrix_action_value, SaturatedSiegelFamilyData.matrix_action_value, app_finite_sup]
  simp only [SaturatedSiegelFamilyData.one_le_valuation_of_integral_ratios, step, step_neg_eq_sublevel, φ.app_inf, φ.app_sup, φ.map_polynomial_action, map_weighted_derivative_sum, 𝔟.glued_residue_data_hom φ hφ]
end Hom

private theorem scaled_transition_le {z : M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) {q : ℕ} (hq : 0 < q) {k a : ℤ}
    (h : q * (a - 1) < k) : optional_place_transition ((q : ℝ≥0) • z) k ≤ optional_place_transition z a := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  rw [optional_place_transition, Mri_100.smul_step_bounds (Nat.cast_ne_zero.2 hq.ne'), hz.1]
  refine optional_place_transition_antitone z (Int.lt_add_one_iff.1 (sub_lt_iff_lt_add.1 (Int.lt_ceil.2 ?_)))
  rw [NNReal.coe_natCast, lt_div_iff₀ hq', mul_comm]
  exact_mod_cast h

private theorem arithmetic_action_coordinate {q r e : ℕ} (x : Fin e → M.W) (j : Fin ((e + q - 1 - r) / q)) (k : Fin e)
    (h : (k : ℕ) = q * j + r) : arithmeticAction_1 M.W (exists_independent_subfamily_span_eq K q r e) x j = x k := by
  rw [binary_map_apply_eq_sum, Finset.sum_eq_single k (fun i _ hi => ?_) (by simp), exists_independent_subfamily_span_eq, ite_eq_left h, one_smul]
  rw [exists_independent_subfamily_span_eq, ite_eq_right fun e => hi (Fin.ext (e.trans h.symm)), zero_smul]

private theorem scaled_index_reindex (hg : g.det ≠ 0) (𝔟 : SaturatedSiegelFamilyData M) {q : ℕ} (hq : 0 < q) {R : ℕ}
    {x : Fin (2 * (q * R) + 1) → M.W} (hx : x ∈ (Inv_100.pull q (𝔟.exists_glued_residue_data g) _).1)
    (f : Fin (2 * R + 1) → Fin (2 * (q * R) + 1)) (hf : ∀ i, (f i : ℕ) = q * i) :
    (fun i => x (f i)) ∈ (𝔟.exists_glued_residue_data g (2 * R + 1)).1 := by
  have le : 2 * R + 1 ≤ (2 * (q * R) + 1 + q - 1 - 0) / q := by
    rw [Nat.le_div_iff_mul_le hq]
    exact le_of_eq (by simp only [add_mul, Nat.sub_zero, Nat.add_right_comm _ 1 q, Nat.add_sub_cancel]; ring)
  rw [← 𝔟.map_trunc_residue_data hg le]
  refine ⟨_, iInf_le (fun r : Fin q => (𝔟.exists_glued_residue_data g _).exi_108 (exists_independent_subfamily_span_eq K q r (2 * (q * R) + 1))) ⟨0, hq⟩ hx, ?_⟩
  rw [trunc_apply_1 le]
  exact funext fun i => arithmetic_action_coordinate x _ _ (hf i)

theorem pullback_matrix_action (𝔟 : SaturatedSiegelFamilyData M) (c : CoreHypotheses M) (Λ : ThresholdIndexedPath K) (s : OnePoint K) :
    (𝔟.pull Λ).matrix_action_value (projective_point_matrix s) (c.smul Λ.q) = 𝔟.matrix_action_value (projective_point_matrix (Λ.up 1 s)) c := by
  have hg : ∀ s : OnePoint K, (projective_point_matrix s).det ≠ 0 := fun s => by rw [det_projective_point_matrix]; exact one_ne_zero
  refine Fin_101.eq_of_le_of_rank_ge ?_ (by rw [multiplier_eq_minor_criterion (hg _), multiplier_eq_minor_criterion (hg _), (𝔟.pull_invariants_and_degree Λ).1])
  have hq : (0 : ℤ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  have hR : ((c.smul Λ.q).R : ℤ) = Λ.q * c.R := Nat.cast_mul _ _
  rw [transition_inf_identity, transition_inf_identity]
  refine iSup_le fun j' => le_of_test_set_subset fun w hw => ?_
  by_cases hj : Λ.q ∣ j'
  · have hf : ∀ i : Fin (2 * c.R + 1), Λ.q * i < 2 * (Λ.q * c.R) + 1 := fun i => by
      have := Nat.mul_le_mul_left Λ.q (Nat.lt_succ_iff.1 i.2)
      linarith
    obtain ⟨j, hj⟩ := hj
    have h_lt_840 : j < 2 * c.R + 1 := by
      have : Λ.q * j ≤ Λ.q * (2 * c.R) := by
        linarith [Nat.lt_succ_iff.1 (show (j' : ℕ) < 2 * (Λ.q * c.R) + 1 from j'.2)]
      exact Nat.lt_succ_iff.2 (Nat.le_of_mul_le_mul_left this Λ.q_pos)
    obtain rfl : j' = ⟨Λ.q * j, hf ⟨j, h_lt_840⟩⟩ := Fin.ext hj
    obtain ⟨x, hx, hx', h⟩ := exists_simultaneous_residue_approximation.1 hw.1
    rw [𝔟.pull_projective_point_eq] at hx
    refine complexity_bound_mono (le_iSup (fun j : Fin (2 * c.R + 1) =>
      𝔟.one_le_valuation_of_integral_ratios (projective_point_matrix (Λ.up 1 s)) c.z c.R j ⊓ optional_place_transition c.z' (-(c.R - j))) ⟨j, h_lt_840⟩) (mem_inf_iff_2.2 ⟨exists_simultaneous_residue_approximation.2
        ⟨_, scaled_index_reindex (hg _) 𝔟 Λ.q_pos hx (fun i => ⟨_, hf i⟩) fun _ => rfl, fun i => ?_, ?_⟩, ?_⟩)
    · refine complexity_bound_mono (scaled_transition_le c.int Λ.q_pos ?_) (hx' ⟨_, hf i⟩)
      simp only [hR, Fin.lt_def, Nat.mul_lt_mul_left Λ.q_pos, Nat.cast_mul]
      split_ifs <;> linarith
    · refine complexity_bound_mono (scaled_transition_le c.int Λ.q_pos ?_) h
      simp only [hR, Nat.cast_mul]
      linarith
    · refine complexity_bound_mono (scaled_transition_le c.is_integral_of_jet_coordinates Λ.q_pos ?_) hw.2
      simp only [hR, Nat.cast_mul]
      linarith
  · have h₀ : (Λ.q : ℤ) * (j' / Λ.q : ℕ) + (j' % Λ.q : ℕ) = j' := by exact_mod_cast Nat.div_add_mod j' Λ.q
    have h₁ : (0 : ℤ) < (j' % Λ.q : ℕ) := Nat.cast_pos.2 (Nat.emod_pos_of_not_dvd hj)
    have h₂ : ((j' % Λ.q : ℕ) : ℤ) < Λ.q := Nat.cast_lt.2 (Nat.mod_lt _ Λ.q_pos)
    rw [vanishes_on_multiples_closure (c := c) (m := c.R - (j' / Λ.q : ℕ) - 1)
      (complexity_bound_mono (scaled_transition_le c.int Λ.q_pos (by linarith)) (complexity_bound_mono (weighted_integral_bound _ _ _ j') hw.1))
      (complexity_bound_mono (scaled_transition_le c.is_integral_of_jet_coordinates Λ.q_pos (by linarith)) hw.2)]
    exact Submodule.zero_mem _

end weighted_atlas_transform.PolynomialMatrixIntegration
end Ari_102
