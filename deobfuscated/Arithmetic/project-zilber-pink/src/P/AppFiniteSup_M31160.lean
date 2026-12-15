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
  simp only [deriv_eq_sum_of_weighted_sum, ← Finset.inf_univ_eq_iInf, int_102.Hom.map_finset_inf_2]
  exact Finset.inf_congr rfl fun j _ => φ.matrix_identity_2 _ _

private theorem app_finite_sup {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app Unit (⨆ j, A j) = ⨆ j, (φ.app Unit (A j) : N.Sub Unit) := by
  simp only [← Finset.sup_univ_eq_iSup, int_102.Hom.map_finset_sup_2]

theorem measure_preserving_hom_extension (hg : g.det ≠ 0) (𝔟 : SaturatedSiegelFamilyData M) (c : CoreHypotheses M)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) (c' : CoreHypotheses N)
    (hz : c'.z = Fin_101.map_mem_cone_of_maps_generators φ hφ c.z) (hz' : c'.z' = Fin_101.map_mem_cone_of_maps_generators φ hφ c.z') :
    (𝔟.hom φ).matrix_action_value g c' = φ.app Unit (𝔟.matrix_action_value g c) := by
  have hR : is_bounded_integral_filtration (Fin_101.map_mem_cone_of_maps_generators φ hφ c.z) c.R :=
    ⟨fun a => by simp only [Fin_101.map_filtration_step_2, c.int.1 a], by simp [c.int.2.1], by simp [c.int.2.2]⟩
  rw [matrix_action_value_congr_1 hg _ (c := ⟨_, _, c.R, Fin_101.compatible_pair_map_iff φ hφ c.adj_100, hR⟩) hz hz', SaturatedSiegelFamilyData.matrix_action_value,
      SaturatedSiegelFamilyData.matrix_action_value, app_finite_sup]
  refine iSup_congr fun j => ?_
  simp only [SaturatedSiegelFamilyData.one_le_valuation_of_integral_ratios, φ.app_inf, φ.app_sup, φ.map_polynomial_action, map_weighted_derivative_sum, SaturatedSiegelFamilyData.glued_residue_data_hom _ φ hφ,
      Fin_101.map_filtration_step_2]
end Hom

private theorem integral_filtration_rounding_bound {z : M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) {q : ℕ} (hq : 0 < q) {k : ℤ} (a : ℤ)
    (h₁ : q * (a - 1) < k := by (try split_ifs) <;> push_cast <;> linarith)
    (h₂ : k ≤ q * a := by (try split_ifs) <;> push_cast <;> linarith) :
    optional_place_transition ((q : ℝ≥0) • z) k = optional_place_transition z a := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have ha : ⌈(k : ℝ) / q⌉ = a := by
    rw [Int.ceil_eq_iff, lt_div_iff₀ hq', div_le_iff₀ hq']
    norm_cast
    constructor <;> linarith
  rw [optional_place_transition, optional_place_transition, Mri_100.smul_step_bounds (by exact_mod_cast hq.ne'), NNReal.coe_natCast, hz.1 (_ / _), ha]

private theorem arithmetic_action_coordinate {q r e : ℕ} (x : Fin e → M.W) (j : Fin ((e + q - 1 - r) / q)) (k : Fin e)
    (h : (k : ℕ) = q * j + r) : arithmeticAction_1 M.W (exists_independent_subfamily_span_eq K q r e) x j = x k := by
  rw [binary_map_apply_eq_sum, Finset.sum_eq_single k (fun i _ hi => by
    simp [exists_independent_subfamily_span_eq, show (i : ℕ) ≠ q * j + r from fun e => hi (Fin.ext (e.trans h.symm))]) (by simp)]
  simp [exists_independent_subfamily_span_eq, h]

private theorem scaled_index_reindex (hg : g.det ≠ 0) (𝔟 : SaturatedSiegelFamilyData M) {q : ℕ} (hq : 0 < q) {R : ℕ}
    {x : Fin (2 * (q * R) + 1) → M.W} (hx : x ∈ (Inv_100.pull q (𝔟.exists_glued_residue_data g) _).1)
    (f : Fin (2 * R + 1) → Fin (2 * (q * R) + 1)) (hf : ∀ i, (f i : ℕ) = q * i) :
    (fun i => x (f i)) ∈ (𝔟.exists_glued_residue_data g (2 * R + 1)).1 := by
  have hy := (iInf_le _ ⟨0, hq⟩ : Inv_100.pull q (𝔟.exists_glued_residue_data g) _ ≤ _) hx
  have hn : 2 * R + 1 ≤ (2 * (q * R) + 1 + q - 1 - 0) / q := by
    rw [Nat.le_div_iff_mul_le hq]
    ring_nf
    omega
  rw [← SaturatedSiegelFamilyData.map_trunc_residue_data 𝔟 hg hn]
  refine ⟨_, hy, funext fun i => ?_⟩
  rw [trunc_apply_1 hn]
  exact arithmetic_action_coordinate x _ (f i) (by simp [hf])

theorem pullback_matrix_action (𝔟 : SaturatedSiegelFamilyData M) (c : CoreHypotheses M) (Λ : ThresholdIndexedPath K) (s : OnePoint K) :
    (𝔟.pull Λ).matrix_action_value (projective_point_matrix s) (c.smul Λ.q) = 𝔟.matrix_action_value (projective_point_matrix (Λ.up 1 s)) c := by
  have hg : ∀ t : OnePoint K, (projective_point_matrix t).det ≠ 0 := fun t => by simp [det_projective_point_matrix]
  have hq := Λ.q_pos
  refine Fin_101.eq_of_le_of_rank_ge ?_ (by rw [multiplier_eq_minor_criterion (hg _), multiplier_eq_minor_criterion (hg _), (𝔟.pull_invariants_and_degree Λ).1])
  rw [transition_inf_identity, transition_inf_identity]
  refine iSup_le fun j => Sub.le_of_test_set_subset fun w hw => ?_
  obtain ⟨x, hx, hxi, hxj⟩ := exists_simultaneous_residue_approximation.1 hw.1
  have hs : w ∈ (optional_place_transition ((Λ.q : ℝ≥0) • c.z') _).bounded_aeval_of_common_denominator := hw.2
  have h1 := Sub.complexity_bound_mono (weighted_integral_bound _ _ _ j) hw.1
  dsimp only [CoreHypotheses.smul] at hxj hs h1
  rw [SaturatedSiegelFamilyData.pull_projective_point_eq] at hx
  obtain ⟨j', r, hr, hj⟩ : ∃ j' r, r < Λ.q ∧ (j : ℕ) = Λ.q * j' + r :=
    ⟨j / Λ.q, j % Λ.q, Nat.mod_lt _ hq, (Nat.div_add_mod _ _).symm⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  ·
    have hj' : j' < 2 * c.R + 1 := by
      have := j.2
      simp only [CoreHypotheses.smul, hj] at this
      nlinarith
    have hf : ∀ i : Fin (2 * c.R + 1), Λ.q * (i : ℕ) < 2 * (Λ.q * c.R) + 1 := fun i => by
      nlinarith [i.2]
    have hy := scaled_index_reindex (hg _) 𝔟 hq hx (fun i => ⟨_, hf i⟩) fun _ => rfl
    have h_loc_15441 : (⟨Λ.q * j', hf ⟨j', hj'⟩⟩ : Fin (2 * (Λ.q * c.R) + 1)) = j := Fin.ext (by simp [hj])
    apply Sub.complexity_bound_mono (le_iSup _ (⟨j', hj'⟩ : Fin (2 * c.R + 1)))
    refine Sub.mem_inf_iff_2.2 ⟨exists_simultaneous_residue_approximation.2 ⟨_, hy, fun i => ?_, ?_⟩, ?_⟩
    · have key : (⟨_, hf i⟩ : Fin (2 * (c.smul Λ.q).R + 1)) < j ↔ i < ⟨j', hj'⟩ := by
        simp [Fin.lt_def, hj, hq]
      have := hxi ⟨_, hf i⟩
      simp only [key] at this
      dsimp only [CoreHypotheses.smul] at this
      rwa [integral_filtration_rounding_bound c.int hq (c.R - i + if i < ⟨j', hj'⟩ then 1 else 0)] at this
    · dsimp only
      rw [h_loc_15441]
      rwa [integral_filtration_rounding_bound c.int hq (c.R - j' + 1)] at hxj
    · rwa [integral_filtration_rounding_bound c.is_integral_of_jet_coordinates hq (-(c.R - j'))] at hs
  ·
    rw [integral_filtration_rounding_bound c.int hq (c.R - j' - 1 + 1)] at h1
    rw [integral_filtration_rounding_bound c.is_integral_of_jet_coordinates hq (-(c.R - j' - 1))] at hs
    exact vanishes_on_multiples_closure h1 hs ▸ zero_mem _

end weighted_atlas_transform.PolynomialMatrixIntegration
end Ari_102
