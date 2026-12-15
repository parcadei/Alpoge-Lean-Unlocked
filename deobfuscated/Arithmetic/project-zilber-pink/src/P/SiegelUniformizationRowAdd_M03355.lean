module

public import P.ProjectiveWeightedValue_M69870
public import P.ProjectivePairVanishing_M65303
public import P.UniformizationRowSum_M01645
public import P.AggregateProfileBound_M90746
import P.EventuallyNormSubFderivLeSecondVariabl_M49789
import P.SiegelUniformizationCompEquiv_M60858
import P.SumCharacterMap_M52599

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone weighted_atlas_transform com_125.Cone

open Classical in
private theorem real_place_factor_norm_bound {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → M.F) {v : OnePoint (ZMod p)} (wed_100 : v ∉ N) (u : M.F) (r : OnePoint (ZMod p)) :
    isi_100 (real_place_factor p N z r) ^ 2 + 2 * TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) u (projective_scalar_extension N z) ≤
      isi_100 (real_place_factor p (insert v N) (Function.update z v u) r) ^ 2 := by
  have H := projective_line_map_condition N z
  have H' := projective_line_map_condition (insert v N) (Function.update z v u)
  have hs := H'.growth_sub_sq_le_sub_dist_sq H.fin
  have hsum : ∑ w ∈ insert v N, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p w) (Function.update z v u w) (projective_scalar_extension N z) =
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) u (projective_scalar_extension N z) + ∑ w ∈ N, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p w) (z w) (projective_scalar_extension N z) := by
    have h_mem_588 : ∑ w ∈ N, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p w) (Function.update z v u w) (projective_scalar_extension N z) =
        ∑ w ∈ N, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p w) (z w) (projective_scalar_extension N z) :=
      Finset.sum_congr rfl fun w hw => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw wed_100)]
    rw [Finset.sum_insert wed_100, Function.update_self, h_mem_588]
  have he := H.eq
  unfold TranscendentalParameter.PolynomialGrowthFiltration at hs he
  rw [Finset.sum_map] at hs he
  simp only [ContinuousMeasureTheory_1.inv_fun_apply_projective_lift] at hs he
  rw [hsum] at hs
  have h1 : isi_100 (real_place_factor p N z r) = isi_100 (projective_scalar_extension N z) := by rw [← projective_family_fiber N z r, TranscendentalParameter.integrality_invariant_under_modification_1]
  have h2 : isi_100 (real_place_factor p (insert v N) (Function.update z v u) r) =
      isi_100 (projective_scalar_extension (insert v N) (Function.update z v u)) := by
    rw [← projective_family_fiber _ _ r, TranscendentalParameter.integrality_invariant_under_modification_1]
  rw [h1, h2]
  nlinarith [sq_nonneg (dist (projective_scalar_extension N z) (projective_scalar_extension (insert v N) (Function.update z v u)))]

private theorem projective_scalar_extension_congr {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} (N : Finset (OnePoint (ZMod p)))
    {z z' : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ N, z v = z' v) : projective_scalar_extension N z = projective_scalar_extension N z' := by
  have hd := (projective_line_map_condition N z).dist_le_of_approx_minimizers (projective_line_map_condition N z')
  rw [Finset.sum_map] at hd
  simp only [ContinuousMeasureTheory_1.inv_fun_apply_projective_lift] at hd
  rw [Finset.sum_eq_zero fun v wed_100 => by rw [h v wed_100, dist_self]] at hd
  exact dist_le_zero.1 hd

private theorem siegel_uniformization_row_add {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω) {i j : σ} (hij : i ≠ j) (c : ZMod (p ^ n)) :
    siegel_uniformization_1 fun ω α => row_transvection E i j c α ω := by
  let g : (σ → ZMod (p ^ n)) →+ (σ → ZMod (p ^ n)) :=
    { toFun := fun y => Function.update y i (y i + c * y j)
      map_zero' := by
        funext α
        by_cases h : α = i <;> simp [h]
      map_add' := fun y y' => by
        funext α
        by_cases h : α = i <;> (simp [h]; try ring) }
  have hg : Function.Surjective g := fun y => ⟨Function.update y i (y i - c * y j), by
    funext α
    by_cases h : α = i
    · subst h
      simp [g, Function.update_of_ne hij.symm]
    · simp [g, Function.update_of_ne h]⟩
  have h := hE.comp (prime_condition_of_surjective g hg)
  convert h using 1
  funext ω α
  by_cases h' : α = i
  · subst h'
    simp [row_transvection, g]
  · simp [row_transvection, g, Function.update_of_ne h']

private theorem pair_uniformization_of_ne {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω) {i j : σ} (hij : i ≠ j) :
    siegel_uniformization_1 (exi_114 (E i) (E j)) :=
  hE.comp (prime_condition_of_surjective ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) i).prod
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) j)) fun q =>
      ⟨Function.update (fun _ => q.2) i q.1, Prod.ext (by simp) (by simp [Function.update_of_ne hij.symm])⟩)

private theorem distinct_prime_weight_comparison {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}
    (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D) {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {i j : σ}
    {b : σ → ℕ → ℝ → ℝ≥0} (hb : ∀ α, nonnegative_function_family_bound n (b α)) (hij : i ≠ j) {E : σ → characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 fun ω α => E α ω) (x : ZMod p) :
    projective_weighted_value (residue_pair_measure_1 S n b E i j) (x : OnePoint (ZMod p)) =
      projective_residue_weight S n (b i) (b j) (E i) (E j) (x : OnePoint (ZMod p)) ⊞₂
        homogeneous_mem_span_of_degree_gt S n (fun α : {α // ¬(α = i ∨ α = j)} => b α.1) (fun ω α => E α.1 ω) := by
  set c : ZMod (p ^ n) := ((x.val : ℤ) : ZMod (p ^ n)) with hc
  have hF := siegel_uniformization_row_add hE hij c
  obtain ⟨ℒ, h_arg_13434, hmem, -, -⟩ := S.exists_additive_pairing_cone_2 (E := fun α ω => row_transvection E i j c α ω) hF
  set u : σ → W.M.F := fun α => sum_filtration_increments S n (b α) fun ω => row_transvection E i j c α ω with h_arg_6372
  have hu : ∀ α, u α ∈ ℒ := fun α => hmem α _ (cone_of_nonnegative_family S (hb α))
  let P : σ → Prop := fun α => ¬(α = i ∨ α = j)
  have huniv : (Finset.univ : Finset σ) =
      insert i (insert j ((Finset.univ : Finset {α // P α}).map (Function.Embedding.subtype P))) := by
    ext α
    by_cases h1 : α = i <;> by_cases h2 : α = j <;> simp [P, h1, h2]
  have hj : j ∉ (Finset.univ : Finset {α // P α}).map (Function.Embedding.subtype P) := by simp [P]
  have hi : i ∉ insert j ((Finset.univ : Finset {α // P α}).map (Function.Embedding.subtype P)) := by
    simp [P, hij]
  have outside_exceptional_primes : projective_weighted_value (residue_pair_measure_1 S n b E i j) (x : OnePoint (ZMod p)) = prime_power_fiber_scaling_finset_sum Finset.univ u := rfl
  have hui : u i = sum_filtration_increments S n (b i) (projective_linear_combination (E i) (E j) (x : OnePoint (ZMod p))) := by
    have : (fun ω => row_transvection E i j c i ω) = projective_linear_combination (E i) (E j) (x : OnePoint (ZMod p)) := by
      funext ω
      simp [row_transvection, projective_linear_combination, c]
    simp only [u, this]
  have h_loc_14599 : u j = sum_filtration_increments S n (b j) (E j) := by
    simp only [u, row_transvection, Function.update_of_ne hij.symm]
  have nonvanishing_on_closed_ball_of_preconnected : (fun a : {α // P α} => u ((Function.Embedding.subtype P) a)) = fun a : {α // P α} => sum_filtration_increments S n (b a.1) fun ω => E a.1 ω := by
    funext a
    have ha : a.1 ≠ i := fun h => a.2 (Or.inl h)
    simp only [Function.Embedding.subtype_apply, u, row_transvection, Function.update_of_ne ha]
  rw [outside_exceptional_primes, huniv, uniformized_polar_family_bound h_arg_13434 hi (fun α _ => hu α), uniformized_polar_family_bound h_arg_13434 hj (fun α _ => hu α),
    h_arg_13434.sum_character_map _ (fun α _ => hu _), ← h_arg_13434.indep_pair_reassoc (hu i) (hu j) (h_arg_13434.finset_sum_mem_cone fun α _ => hu _), nonvanishing_on_closed_ball_of_preconnected, hui, h_loc_14599]
  rfl


variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D)
  {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (i j : σ)
  (b : σ → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

open Classical in
theorem prime_weight_eq_or_gap (hW : pri_102) (hij : i ≠ j) (hb : ∀ α, nonnegative_function_family_bound n (b α))
    (hint : ∀ m, ∀ μ ∈ ima_100 p, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hd : ∀ m, ∀ μ ∈ ima_100 p, b i m μ = b j m μ ∨
      (2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ))
    (h_loc_20540 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (E : σ → characteristic_locus → ZMod (p ^ n)) (hE : siegel_uniformization_1 fun ω α => E α ω)
    {v : OnePoint (ZMod p)} (wed_100 : v ∉ N) {L L' : characteristic_locus → ZMod (p ^ n)} (hF : projective_direction_relation (E i) (E j) v L L')
    {Δ' : Type} {Z' : characteristic_locus → Δ'} (hZ' : Indep L Z') (A : Finset σ) (h_le_8091 : i ∉ A) (h_loc_3229 : j ∉ A)
    (hA : ∀ α ∈ A, ∃ (Δ : Type) (h_arg_7083 : characteristic_locus → Δ), Indep (E α) h_arg_7083 ∧ observable_relation (exi_114 L Z') (exi_114 (E α) h_arg_7083) ∧
      observable_relation (exi_114 (E α) h_arg_7083) (exi_114 L Z'))
    (t : ℝ≥0) (r : OnePoint (ZMod p)) :
    isi_100 (real_place_factor p N (projective_weighted_value (residue_pair_measure_1 S n b E i j)) r) ^ 2 +
            2 * (t * paired_integrals_eq_diagonal p n (aggregate_projective_profiles N (fun _ => b i) fun _ => b j) +
              ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (projective_family_weight N ((fun _ => b i) - fun _ => b j) m))
                (com_125.mat_100 p fun μ => min t μ.toNNReal) +
              N.card * t * ∑ α ∈ A, paired_integrals_eq_diagonal p n (b α) -
              3 * t * projective_weight_sum_1 p n N (fun _ => b i) (fun _ => b j) / (N.card - 2)) ≤
      isi_100 (real_place_factor p (insert v N) (Function.update (projective_weighted_value (residue_pair_measure_1 S n b E i j)) v
        (t • witt_lift_matrix_condition W (exi_114 L Z'))) r) ^ 2 := by
  classical
  set P : σ → Prop := fun α => ¬(α = i ∨ α = j) with hP
  set IsSymplecticLatticeComparison : characteristic_locus → {α // P α} → ZMod (p ^ n) := fun ω α => E α.1 ω with h_loc_12931
  set y₀ : W.M.F := homogeneous_mem_span_of_degree_gt S n (fun α : {α // P α} => b α.1) IsSymplecticLatticeComparison with h_arg_13498
  have h_le_407 : siegel_uniformization_1 (exi_114 (E i) (E j)) := pair_uniformization_of_ne hE hij
  have h_loc_8499 : siegel_uniformization_1 IsSymplecticLatticeComparison := (distinct_coordinate_moduli_aux hE fun α => α = i ∨ α = j).snd
  have hind : Indep (exi_114 (E i) (E j)) IsSymplecticLatticeComparison := by
    refine indep_coordinate_of_not_mem hE (fun α => α = i ∨ α = j) (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [exi_114, h i (Or.inl rfl), h j (Or.inr rfl)]
    · funext a
      exact h a.1 a.2
  have h_mem_1178 : ∀ α : {α // P α}, nonnegative_function_family_bound n (b α.1) := fun α => hb α.1
  have hy₀ : mem_polar_cone_1 y₀ ∧ bou_100 IsSymplecticLatticeComparison y₀ := ⟨(equivariant_of_nonnegative_bounds S h_mem_1178).preserved_under_nonneg_shift IsSymplecticLatticeComparison h_loc_8499, bounded_parameter_of_uniform S h_mem_1178 h_loc_8499⟩
  have h_le_6141 := (prime_measure_profile_comparison (N := N) hW (hb i) (hb j) hint hk hd).1
  have hC := projective_pair_vanishing_1 S (a := fun _ => b i) (c := fun _ => b j) hW (fun _ => hb i) (fun _ => hb j)
    (fun _ => hint) h_le_6141 hk h_le_407 hind hy₀ wed_100 hF t hZ'
  have h_loc_11649 : theta_pair_extension S n N (fun _ => b i) (fun _ => b j) y₀ (E i) (E j) =
      projective_scalar_extension N (projective_weighted_value (residue_pair_measure_1 S n b E i j)) := by
    refine projective_scalar_extension_congr N fun w hw => ?_
    induction w using OnePoint.rec with
    | infty => exact absurd hw h_loc_20540
    | coe x => exact (distinct_prime_weight_comparison S hb hij hE x).symm
  have h_loc_4271 := real_place_factor_norm_bound N (projective_weighted_value (residue_pair_measure_1 S n b E i j)) wed_100 (t • witt_lift_matrix_condition W (exi_114 L Z')) r
  have hip : ∑ α ∈ A, paired_integrals_eq_diagonal p n (b α) ≤ matrix_family_bilinear_form (witt_lift_matrix_condition W (exi_114 L Z')) y₀ := by
    have h_mem_505 : Loc (exi_114 L Z') := Loc.exi_114 hZ'.1 hZ'.2.1
    have h_loc_6181 : admissible_parameter (witt_lift_matrix_condition W (exi_114 L Z')) := (bounded_parameter_set_of_loc h_mem_505).parameter_condition_of_local h_mem_505
    have h_loc_10509 : ∀ α, siegel_uniformization_1 (E α) := fun α => ((joint_iff_marginals_and_independence (E := E)).1 hE).1 α
    set g : {α // P α} → ℝ := fun a => matrix_family_bilinear_form (witt_lift_matrix_condition W (exi_114 L Z')) (sum_filtration_increments S n (b a.1) fun ω => E a.1 ω) with hg
    have hg0 : ∀ a, 0 ≤ g a := fun a => by
      simp only [hg]
      rw [matrix_family_pairing_comm]
      exact pairing_increments_nonneg S (hb a.1) (h_loc_10509 a.1) h_loc_6181
    have hgA : ∀ a : {α // P α}, a.1 ∈ A → g a = paired_integrals_eq_diagonal p n (b a.1) := by
      intro a ha
      obtain ⟨Δ, h_arg_7083, h_arg_2108, h1, h2⟩ := hA a.1 ha
      simp only [hg]
      rw [valuation_matrix_eq_of_same_fibers h1 h2]
      exact filtration_pairing_eq_diagonal S (hb a.1) (h_loc_10509 a.1) h_arg_2108
    have hsub : ∑ α ∈ A, paired_integrals_eq_diagonal p n (b α) = ∑ a ∈ A.subtype P, g a := by
      rw [Finset.sum_congr rfl fun a ha => hgA a (Finset.mem_subtype.1 ha),
        Finset.sum_subtype_eq_sum_filter (fun α => paired_integrals_eq_diagonal p n (b α)),
        Finset.filter_true_of_mem fun α hα => ?_]
      rintro (h | h)
      · exact h_le_8091 (h ▸ hα)
      · exact h_loc_3229 (h ▸ hα)
    rw [hsub]
    refine (Finset.sum_le_univ_sum_of_nonneg hg0).trans ?_
    exact sum_bilinear_form_le _ Finset.univ _
  rw [h_loc_11649] at hC
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ N.card * t := by positivity
  have := mul_le_mul_of_nonneg_left hip matrix_comparison_of_local_data
  linarith

end com_125
