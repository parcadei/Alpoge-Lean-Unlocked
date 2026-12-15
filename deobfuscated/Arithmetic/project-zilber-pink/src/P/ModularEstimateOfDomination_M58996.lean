module
public import P.ConeOfNonnegativeFamily_M90789
public import P.ProjectionBoundOfMeasurable_M82234

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : characteristic_locus → ZMod (p ^ n)}

theorem sum_filtration_increments_mono (ha : nonnegative_function_family_bound n a) (hb : nonnegative_function_family_bound n b) (h : ∀ i, ∀ μ ∈ ima_100 p, a i μ ≤ b i μ) :
    Le (sum_filtration_increments S n a) (sum_filtration_increments S n b) := by
  have hs := Order.pairing_filtration_increments S ha hb 0 (fun m μ hμ => by simpa using h m μ hμ) 1
  simp only [Fin.val_zero, pow_zero, mul_one] at hs
  exact PrimeResidueMeasures.monomial_circuit_one_iff_le.1 hs

theorem filtration_increments_le (ha : nonnegative_function_family_bound n a) {ϱ : ℝ≥0} (h : ∀ μ ∈ ima_100 p, a 0 μ ≤ ϱ) :
    Le (sum_filtration_increments S n a) fun E => ϱ • witt_lift_matrix_condition W E := by
  have h_loc_11788 := Order.projection_bound_of_measurable ha
  have noe_100 : ∃ B : ℝ≥0, ∀ μ, a 0 μ ≤ B := by obtain ⟨B, hB⟩ := ha.2.1; exact ⟨B, hB 0⟩
  have h_loc_11894 : InseparableResidueComparison p (com_125.mat_100 p (a 0)) := Order.residue_comparison_of_measurable_bounded (ha.1 0) noe_100
  have h1 : Le (sum_filtration_increments S n a) (sum_filtration_increments S n (pri_103 n (a 0))) := by
    refine sum_filtration_increments_mono S ha h_loc_11788 fun i μ _ => ?_
    unfold pri_103
    split_ifs with hi
    · exact Order.family_antitone ha μ (Nat.zero_le i)
    · simp [ha.2.2.2 i (not_lt.1 hi)]
  have h2 : Le (sum_filtration_increments S n (pri_103 n (a 0))) fun E => ϱ • witt_lift_matrix_condition W E := by
    intro E E' hE
    have hsum : siegel_uniformization_1 (fun ω => E ω + E' ω) := (siegel_uniformization_1.siegel_uniformization_add_right_function hE id).exists_level_three_translate
    rw [projection_filtration_eq S (ha.1 0) noe_100 le_rfl hsum, projection_filtration_eq S (ha.1 0) noe_100 le_rfl hE.exists_level_three_translate]
    refine S.le_smul_of_weight_le h_loc_11894 (fun μ => ?_) le_rfl E E' hE
    rw [Order.local_correction_apply]
    split_ifs with hμ
    · exact h μ hμ
    · exact zero_le
  exact Le.trans (equivariant_sum_filtration_increments S ha).eqv (equivariant_sum_filtration_increments S h_loc_11788) ((equivariant_valuation_assignment (W := W)).eqv.smul ϱ) h1 h2

theorem filtration_sum_of_shift_le (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (i : Fin 2) (h : ∀ m, ∀ μ ∈ ima_100 p, a (m + i) μ ≤ c m μ)
    (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) {E E' : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E E')) :
    sum_filtration_increments S n a (fun ω => β * E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) ⊞₂ sum_filtration_increments S n c E' =
      sum_filtration_increments S n a E ⊞₂ sum_filtration_increments S n c E' := by
  have hβ : (fun ω => β * E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) =
      fun ω => (β : ZMod (p ^ n)) * (E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * ((↑β⁻¹ : ZMod (p ^ n)) * χ) * E' ω) := by
    funext ω
    have hu : (β : ZMod (p ^ n)) * (↑β⁻¹ : ZMod (p ^ n)) = 1 := Units.mul_inv β
    linear_combination (-(p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) * hu
  rw [hβ, filtration_increments_scale_invariant S ha β (PrimeResidueMeasures.uniformization_shear_1 hE _).exists_level_three_translate]
  exact Order.pairing_filtration_increments S ha hc i h _ E E' hE

theorem filtration_shift_eq {Δ : Type} {Z : characteristic_locus → Δ} (κ : Δ → ZMod (p ^ n)) (ha : nonnegative_function_family_bound n a) {ϱ : ℝ≥0}
    (h : ∀ μ ∈ ima_100 p, a 0 μ ≤ ϱ) (hE : siegel_uniformization_1 E) (hi : Indep E Z) :
    sum_filtration_increments S n a (fun ω => E ω + κ (Z ω)) ⊞₂ ϱ • witt_lift_matrix_condition W Z = sum_filtration_increments S n a E ⊞₂ ϱ • witt_lift_matrix_condition W Z :=
  independent_shift_identity (equivariant_sum_filtration_increments S ha).eqv (filtration_increments_le S ha h) hE hi κ

theorem filtration_increment_dist_le (ha : nonnegative_function_family_bound n a) {ϱ : ℝ≥0} (h : ∀ μ ∈ ima_100 p, a 0 μ ≤ ϱ) {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}
    (h₁ : siegel_uniformization_1 E₁) (h₂ : siegel_uniformization_1 E₂) :
    dist (sum_filtration_increments S n a E₁) (sum_filtration_increments S n a E₂) ≤ 4 * ϱ * √(H fun ω => E₁ ω - E₂ ω) := by
  have hm := dist_le_of_observable_family_close (equivariant_sum_filtration_increments S ha).eqv (valuation_le_iff_inv_mul_mem_comap.1 (filtration_increments_le S ha h)) h₁ h₂
  simpa using hm

theorem modular_estimate_of_domination (ha : nonnegative_function_family_bound n a) (hb : nonnegative_function_family_bound n b) (hc : nonnegative_function_family_bound n c) (he : nonnegative_function_family_bound n e)
    (hca : ∀ i, ∀ μ ∈ ima_100 p, c i μ ≤ a i μ) (h_loc_19195 : ∀ i, ∀ μ ∈ ima_100 p, e i μ ≤ b i μ)
    {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (v : OnePoint (ZMod p)) :
    matrix_family_bilinear_form (projective_residue_weight S n a c E₁ E₂ v) (projective_residue_weight S n b e E₁ E₂ v) = sum_100 p n a b + sum_100 p n c e := by
  obtain ⟨hL, -, -⟩ := uniformization_projective_transform (p := p) hE v
  have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {X : characteristic_locus → ZMod (p ^ n)}, nonnegative_function_family_bound n d → siegel_uniformization_1 X →
      mem_polar_cone_1 (sum_filtration_increments S n d X) ∧ bou_100 X (sum_filtration_increments S n d X) := fun hd hX => (S.cone_additive_and_bounded hX).2 _ (cone_of_nonnegative_family S hd)
  have hab : mem_polar_cone_1 (sum_filtration_increments S n a (projective_linear_combination E₁ E₂ v) ⊞₂ sum_filtration_increments S n b (projective_linear_combination E₁ E₂ v)) :=
    ((S.cone_additive_and_bounded hL.exists_level_three_translate).2 _ (Cone.box (cone_of_nonnegative_family S ha) (cone_of_nonnegative_family S hb))).1
  unfold projective_residue_weight scaled_pair_sum
  rw [(polar_cone_of_indep hL.alg_100 (fix ha hL.exists_level_three_translate).1 (fix hb hL.exists_level_three_translate).1 hab (fix ha hL.exists_level_three_translate).2 (fix hb hL.exists_level_three_translate).2
    (fix hc hL.snd).2 (fix he hL.snd).2).2.1, bilinear_sum_filtration_increments S ha hb hL.exists_level_three_translate, bilinear_sum_filtration_increments S hc he hL.snd]

private theorem projective_weight_at_distinct_points (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (hca : ∀ i, ∀ μ ∈ ima_100 p, c i μ ≤ a i μ)
    {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : v ≠ w) :
    projective_residue_weight S n a c E₁ E₂ v = sum_filtration_increments S n a (projective_linear_combination E₁ E₂ v) ⊞₂ sum_filtration_increments S n c (projective_linear_combination E₁ E₂ w) ∧
      siegel_uniformization_1 (exi_114 (projective_linear_combination E₁ E₂ v) (projective_linear_combination E₁ E₂ w)) := by
  obtain ⟨hL, -, -⟩ := uniformization_projective_transform (p := p) hE v
  obtain ⟨β, χ, hw⟩ := Order.projective_change_of_coordinates (E₁ := E₁) (E₂ := E₂) hvw
  have hs := filtration_sum_of_shift_le S hc ha 0 (fun m μ hμ => by simpa using hca m μ hμ) β χ hL.swap
  simp only [Fin.val_zero, pow_zero, one_mul] at hs
  refine ⟨?_, ?_⟩
  · unfold projective_residue_weight scaled_pair_sum
    rw [binary_sum_comm, ← hs, ← hw, binary_sum_comm]
  · rw [hw]
    exact (PrimeResidueMeasures.siegel_uniformization_unit_shear hL.swap β χ).swap

theorem uniformized_weight_comparison (ha : nonnegative_function_family_bound n a) (hb : nonnegative_function_family_bound n b) (hc : nonnegative_function_family_bound n c) (he : nonnegative_function_family_bound n e)
    (hca : ∀ i, ∀ μ ∈ ima_100 p, c i μ ≤ a i μ) (h_loc_19195 : ∀ i, ∀ μ ∈ ima_100 p, e i μ ≤ b i μ)
    {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : v ≠ w) :
    matrix_family_bilinear_form (projective_residue_weight S n a c E₁ E₂ v) (projective_residue_weight S n b e E₁ E₂ w) = sum_100 p n a e + sum_100 p n c b := by
  obtain ⟨h₁, hU⟩ := projective_weight_at_distinct_points S ha hc hca hE hvw
  obtain ⟨h₂, -⟩ := projective_weight_at_distinct_points S hb he h_loc_19195 hE (Ne.symm hvw)
  have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {X : characteristic_locus → ZMod (p ^ n)}, nonnegative_function_family_bound n d → siegel_uniformization_1 X →
      mem_polar_cone_1 (sum_filtration_increments S n d X) ∧ bou_100 X (sum_filtration_increments S n d X) := fun hd hX => (S.cone_additive_and_bounded hX).2 _ (cone_of_nonnegative_family S hd)
  have hae : mem_polar_cone_1 (sum_filtration_increments S n a (projective_linear_combination E₁ E₂ v) ⊞₂ sum_filtration_increments S n e (projective_linear_combination E₁ E₂ v)) :=
    ((S.cone_additive_and_bounded hU.exists_level_three_translate).2 _ (Cone.box (cone_of_nonnegative_family S ha) (cone_of_nonnegative_family S he))).1
  rw [h₁, h₂, binary_sum_comm (sum_filtration_increments S n b _),
    (polar_cone_of_indep hU.alg_100 (fix ha hU.exists_level_three_translate).1 (fix he hU.exists_level_three_translate).1 hae (fix ha hU.exists_level_three_translate).2 (fix he hU.exists_level_three_translate).2
      (fix hc hU.snd).2 (fix hb hU.snd).2).2.1, bilinear_sum_filtration_increments S ha he hU.exists_level_three_translate, bilinear_sum_filtration_increments S hc hb hU.snd]

theorem projective_residue_weight_add (ha : nonnegative_function_family_bound n a) (hb : nonnegative_function_family_bound n b) (hc : nonnegative_function_family_bound n c) (he : nonnegative_function_family_bound n e)
    {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (v : OnePoint (ZMod p)) :
    projective_residue_weight S n (a + b) (c + e) E₁ E₂ v = projective_residue_weight S n a c E₁ E₂ v ⊞₂ projective_residue_weight S n b e E₁ E₂ v := by
  obtain ⟨hL, -, -⟩ := uniformization_projective_transform (p := p) hE v
  obtain ⟨ℒ, h_arg_13434, h₁, h₂⟩ := Order.normalized_action_comparison_1 S hL
  unfold projective_residue_weight scaled_pair_sum
  rw [add_head_shift S ha hb hL.exists_level_three_translate, add_head_shift S hc he hL.snd]
  exact PrimeIndexedMeasures.AdditivePairingCone.cone_add_add_swap h_arg_13434 (h₁ _ (cone_of_nonnegative_family S ha)) (h₁ _ (cone_of_nonnegative_family S hb)) (h₂ _ (cone_of_nonnegative_family S hc))
    (h₂ _ (cone_of_nonnegative_family S he))

theorem projective_residue_weight_diag (ha : nonnegative_function_family_bound n a) {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (v : OnePoint (ZMod p)) :
    projective_residue_weight S n a a E₁ E₂ v = projective_residue_weight S n a a E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) := by
  have h0 : projective_linear_combination (p := p) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = E₁ := by
    funext ω; simp [projective_linear_combination]
  have h_loc_23187 : projective_cases (p := p) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = E₂ := rfl
  unfold projective_residue_weight scaled_pair_sum
  rw [h0, h_loc_23187]
  rcases v with _ | v
  · exact binary_sum_comm _ _
  · have hs := filtration_sum_of_shift_le S ha ha 0 (fun m μ _ => by simp) 1 (v.val : ZMod (p ^ n)) hE
    simp only [Fin.val_zero, pow_zero, one_mul, Units.val_one] at hs
    simpa [projective_linear_combination, projective_cases] using hs

theorem filtration_increments_congr_mod (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (h : ∀ m, ∀ μ ∈ ima_100 p, a (m + 1) μ ≤ c m μ)
    {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {v v' : ℤ} (wed_100 : (v : ZMod p) = v') :
    sum_filtration_increments S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ sum_filtration_increments S n c E₂ =
      sum_filtration_increments S n a (fun ω => E₁ ω + (v' : ZMod (p ^ n)) * E₂ ω) ⊞₂ sum_filtration_increments S n c E₂ := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub v v' p).1 wed_100
  have hs := filtration_sum_of_shift_le S ha hc 1 (by simpa using h) 1 (k : ZMod (p ^ n))
    (PrimeResidueMeasures.uniformization_shear_1 hE (v : ZMod (p ^ n)))
  rw [← hs]
  congr 2
  funext ω
  have hv' : v' = v + p * k := by linarith
  rw [hv']
  push_cast
  simp only [Fin.val_one, pow_one, Units.val_one, one_mul]
  ring

end com_125.Cone
