module
public import P.FamilyBoundSmul_M43210
public import P.ExistsRelationWithNonzeroConstant_M30952
public import P.NonnegativeFamilyBoundAdd_M59085
public import P.PrimeIdealExtensionStep_M92068
public import P.BoundedAndZeroSmul_M44795
public import P.EnergyGapLePerturbedNormSq_M91336
public import P.SumCharacterMap_M52599

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}
variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : characteristic_locus → σ → ZMod (p ^ n)}

omit [W.IsDense] in
theorem filtration_eq_sum_increments (a : ℕ → ℝ → ℝ≥0) (E : characteristic_locus → ZMod (p ^ n)) :
    sum_filtration_increments S n a E = sum_filtration_increments S n (fun m => com_125.mat_100 p (a m)) E := by
  have h : ∀ m, com_125.mat_100 p (a m - a (m + 1)) = com_125.mat_100 p (com_125.mat_100 p (a m) - com_125.mat_100 p (a (m + 1))) := by
    intro m
    funext μ
    simp only [com_125.mat_100, Set.indicator, Pi.sub_apply]
    split_ifs <;> simp
  unfold sum_filtration_increments
  congr 1
  funext m
  rw [h m]

omit [Fact p.Prime] in
private theorem local_mean_square_idempotent (f : ℝ → ℝ≥0) : com_125.mat_100 p (com_125.mat_100 p f) = com_125.mat_100 p f := by
  funext μ
  simp only [com_125.mat_100, Set.indicator]
  split_ifs <;> rfl

private abbrev FiniteSystemHypotheses (α γ : σ) : Type := {β : σ // β ≠ α ∧ β ≠ γ}

private theorem even_theta_filter_estimate (hA : ∀ β, nonnegative_function_family_bound n (A β)) {α γ : σ} (hαγ : α ≠ γ) {G : characteristic_locus → σ → ZMod (p ^ n)}
    (hG : siegel_uniformization_1 G) :
    homogeneous_mem_span_of_degree_gt S n A G = (sum_filtration_increments S n (A α) (fun ω => G ω α) ⊞₂ sum_filtration_increments S n (A γ) (fun ω => G ω γ)) ⊞₂
      homogeneous_mem_span_of_degree_gt S n (fun β : FiniteSystemHypotheses α γ => A β) (fun ω β => G ω β) := by
  obtain ⟨ℒ, h_arg_13434, hmem, -, -⟩ := S.exists_additive_pairing_cone_2 (E := fun β ω => G ω β) hG
  have hu : ∀ β, sum_filtration_increments S n (A β) (fun ω => G ω β) ∈ ℒ := fun β => hmem β _ (cone_of_nonnegative_family S (hA β))
  have huniv : (Finset.univ : Finset σ) =
      insert α (insert γ (Finset.univ.map (Function.Embedding.subtype _ : FiniteSystemHypotheses α γ ↪ σ))) := by
    ext β
    by_cases h1 : β = α
    · simp [h1]
    by_cases h2 : β = γ
    · simp [h2]
    · simp [h1, h2]
  have h_le_2063 : γ ∉ Finset.univ.map (Function.Embedding.subtype _ : FiniteSystemHypotheses α γ ↪ σ) := by simp
  have hnα : α ∉ insert γ (Finset.univ.map (Function.Embedding.subtype _ : FiniteSystemHypotheses α γ ↪ σ)) := by
    simp [hαγ]
  simp only [homogeneous_mem_span_of_degree_gt]
  rw [huniv, uniformized_polar_family_bound h_arg_13434 hnα (fun i _ => hu i), uniformized_polar_family_bound h_arg_13434 h_le_2063 (fun i _ => hu i),
    h_arg_13434.sum_character_map _ (fun i _ => hu _), ← h_arg_13434.indep_pair_reassoc (hu α) (hu γ) (h_arg_13434.finset_sum_mem_cone fun i _ => hu _)]
  rfl

omit [W.IsDense] in
private theorem distinct_coordinate_moduli_aux (hF : siegel_uniformization_1 F) {α γ : σ} (hαγ : α ≠ γ) :
    siegel_uniformization_1 (exi_114 (fun ω (β : FiniteSystemHypotheses α γ) => F ω β) (exi_114 (fun ω => F ω α) (fun ω => F ω γ))) := by
  let f : (σ → ZMod (p ^ n)) →+ (FiniteSystemHypotheses α γ → ZMod (p ^ n)) × (ZMod (p ^ n) × ZMod (p ^ n)) :=
    { toFun := fun g => (fun β => g β, (g α, g γ)), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hs : Function.Surjective f := by
    rintro ⟨r, x, y⟩
    refine ⟨fun β => if h : β = α then x else if h' : β = γ then y else r ⟨β, h, h'⟩, ?_⟩
    refine Prod.ext (funext fun β => ?_) (Prod.ext ?_ ?_)
    · simp [f, β.2.1, β.2.2]
    · simp [f]
    · simp [f, hαγ.symm]
  exact hF.comp (prime_condition_of_surjective f hs)

omit [W.IsDense] in
private theorem uniform_transvection (hF : siegel_uniformization_1 F) {α γ : σ} (hαγ : α ≠ γ) (c : ZMod (p ^ n)) :
    siegel_uniformization_1 fun ω => Function.update (F ω) α (F ω α + c * F ω γ) := by
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun g => Function.update g α (g α + c * g γ)
      invFun := fun g => Function.update g α (g α - c * g γ)
      left_inv := fun g => by
        funext β
        by_cases h : β = α
        · rw [h]; simp [Function.update_of_ne hαγ.symm]
        · simp [Function.update_of_ne h]
      right_inv := fun g => by
        funext β
        by_cases h : β = α
        · rw [h]; simp [Function.update_of_ne hαγ.symm]
        · simp [Function.update_of_ne h] }
  exact FiniteMeasureModels.siegel_uniformization_comp_equiv hF e

omit [W.IsDense] in
private theorem finite_system_trace_bound {Δ : Type} {Z : characteristic_locus → Δ} (hF : siegel_uniformization_1 F) (int_109 : Indep F Z) {α γ : σ} (hαγ : α ≠ γ) :
    Indep (exi_114 (fun ω => F ω α) (fun ω => F ω γ)) (exi_114 Z (fun ω (β : FiniteSystemHypotheses α γ) => F ω β)) := by
  have h' := (uniform_pair_iff.1 (distinct_coordinate_moduli_aux hF hαγ)).2.2
  have h : Indep Z (exi_114 (fun ω (β : FiniteSystemHypotheses α γ) => F ω β) (exi_114 (fun ω => F ω α) (fun ω => F ω γ))) :=
    int_109.symm.mono (fun _ _ e => e) (fun ω ω' e => by simp only [exi_114, e])
  exact (Indep.indep_pair_reassoc h h').1.symm

private theorem uniform_projective_update {B : σ → ℕ → ℝ → ℝ≥0} (hB : ∀ β, nonnegative_function_family_bound n (B β)) (hF : siegel_uniformization_1 F) {α γ : σ}
    (hαγ : α ≠ γ) (v : ZMod p) :
    homogeneous_mem_span_of_degree_gt S n B (fun ω => Function.update (F ω) α
      (projective_linear_combination (fun ω' => F ω' α) (fun ω' => F ω' γ) (v : OnePoint (ZMod p)) ω)) =
      projective_residue_weight S n (B α) (B γ) (fun ω => F ω α) (fun ω => F ω γ) v ⊞₂
        homogeneous_mem_span_of_degree_gt S n (fun β : FiniteSystemHypotheses α γ => B β) fun ω β => F ω β := by
  have hl : ∀ ω, projective_linear_combination (fun ω' => F ω' α) (fun ω' => F ω' γ) (v : OnePoint (ZMod p)) ω =
      F ω α + ((v.val : ℕ) : ZMod (p ^ n)) * F ω γ := fun ω => rfl
  simp only [hl]
  rw [even_theta_filter_estimate S hB hαγ (uniform_transvection hF hαγ ((v.val : ℕ) : ZMod (p ^ n)))]
  simp only [Function.update_self, Function.update_of_ne hαγ.symm]
  have hr : (fun ω (β : FiniteSystemHypotheses α γ) => Function.update (F ω) α (F ω α + ((v.val : ℕ) : ZMod (p ^ n)) * F ω γ) β) =
      fun ω (β : FiniteSystemHypotheses α γ) => F ω β := by
    funext ω β
    exact Function.update_of_ne β.2.1 _ _
  rw [hr]
  rfl

omit [W.IsDense] in
theorem homogeneous_span_update_ne {α γ : σ} (hαγ : α ≠ γ) (a' c' : ℕ → ℝ → ℝ≥0) (G : characteristic_locus → σ → ZMod (p ^ n)) :
    homogeneous_mem_span_of_degree_gt S n (Function.update (Function.update A α a') γ c') G =
      homogeneous_mem_span_of_degree_gt S n (Function.update (Function.update A α (fun m => com_125.mat_100 p (a' m))) γ
        (fun m => com_125.mat_100 p (c' m))) G := by
  unfold homogeneous_mem_span_of_degree_gt
  congr 1
  funext β
  rw [filtration_eq_sum_increments S, filtration_eq_sum_increments S (Function.update (Function.update A α _) γ _ β)]
  congr 1
  funext m
  by_cases h2 : β = γ
  · rw [h2]
    simp [local_mean_square_idempotent]
  by_cases h1 : β = α
  · rw [h1]
    simp [Function.update_of_ne hαγ, local_mean_square_idempotent]
  · simp [Function.update_of_ne h1, Function.update_of_ne h2]

omit [Fact p.Prime] [Fintype σ] in
theorem updated_family_nonnegative (hA : ∀ β, nonnegative_function_family_bound n (A β)) {α γ : σ} (hαγ : α ≠ γ) {a' c' : ℕ → ℝ → ℝ≥0}
    (ha' : nonnegative_function_family_bound n fun m => com_125.mat_100 p (a' m)) (hc' : nonnegative_function_family_bound n fun m => com_125.mat_100 p (c' m)) (β : σ) :
    nonnegative_function_family_bound n (Function.update (Function.update A α (fun m => com_125.mat_100 p (a' m))) γ
      (fun m => com_125.mat_100 p (c' m)) β) := by
  by_cases h2 : β = γ
  · rw [h2]
    simpa using hc'
  by_cases h1 : β = α
  · rw [h1]
    simpa [Function.update_of_ne hαγ] using ha'
  · simpa [Function.update_of_ne h1, Function.update_of_ne h2] using hA β

omit [Fact p.Prime] [Fintype σ] in
private theorem prime_transform_update_pair {α γ : σ} (hαγ : α ≠ γ) (a' c' : ℕ → ℝ → ℝ≥0) (β : σ) (i : ℕ) :
    com_125.mat_100 p (Function.update (Function.update A α (fun m => com_125.mat_100 p (a' m))) γ
      (fun m => com_125.mat_100 p (c' m)) β i) = com_125.mat_100 p (Function.update (Function.update A α a') γ c' β i) := by
  by_cases h2 : β = γ
  · rw [h2]
    simp [local_mean_square_idempotent]
  by_cases h1 : β = α
  · rw [h1]
    simp [Function.update_of_ne hαγ, local_mean_square_idempotent]
  · simp [Function.update_of_ne h1, Function.update_of_ne h2]

theorem filtration_increments_extension {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c)
    (h : ∀ m, ∀ μ ∈ ima_100 p, a (m + 1) μ ≤ c m μ) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (v : ℤ) :
    projective_residue_weight S n a c E₁ E₂ (ScaledFiltrationCompatibility.prime_ideal_extension_step p v) =
      sum_filtration_increments S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ sum_filtration_increments S n c E₂ := by
  rw [filtration_increments_congr_mod S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

theorem homogeneous_coordinate_translation {B : σ → ℕ → ℝ → ℝ≥0} (hB : ∀ β, nonnegative_function_family_bound n (B β)) (hF : siegel_uniformization_1 F) {α γ : σ}
    (hαγ : α ≠ γ) (h : ∀ m, ∀ μ ∈ ima_100 p, B α (m + 1) μ ≤ B γ m μ) (v : ℤ) :
    homogeneous_mem_span_of_degree_gt S n B (fun ω => Function.update (F ω) α (F ω α + (v : ZMod (p ^ n)) * F ω γ)) =
      homogeneous_mem_span_of_degree_gt S n B (fun ω => Function.update (F ω) α
        (projective_linear_combination (fun ω' => F ω' α) (fun ω' => F ω' γ) (ScaledFiltrationCompatibility.prime_ideal_extension_step p v) ω)) := by
  have hE : siegel_uniformization_1 (exi_114 (fun ω => F ω α) (fun ω => F ω γ)) := FiniteMeasureModels.uniformization_right (distinct_coordinate_moduli_aux hF hαγ)
  rw [uniform_projective_update S hB hF hαγ, even_theta_filter_estimate S hB hαγ (uniform_transvection hF hαγ _),
    filtration_increments_extension S (hB α) (hB γ) h hE v]
  simp only [Function.update_self, Function.update_of_ne hαγ.symm]
  have hr : (fun ω (β : FiniteSystemHypotheses α γ) => Function.update (F ω) α (F ω α + (v : ZMod (p ^ n)) * F ω γ) β) =
      fun ω (β : FiniteSystemHypotheses α γ) => F ω β := by
    funext ω β
    exact Function.update_of_ne β.2.1 _ _
  rw [hr]

theorem projective_profile_separation_bound (hW : pri_102) (hA : ∀ β, nonnegative_function_family_bound n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ ima_100 p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ ima_100 p, A α m μ = A γ m μ ∨
      (2 * μ / N.card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hN : ∀ v ∈ N, v ≠ OnePoint.infty) (hF : siegel_uniformization_1 F) {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Indep F Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, bou_100 Z (y v)) (s : ZMod p) :
    real_place_factor p N (fun v => homogeneous_mem_span_of_degree_gt S n A (fun ω => Function.update (F ω) α (projective_linear_combination (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v) s =
      (N.card : ℝ≥0) • homogeneous_mem_span_of_degree_gt S n (Function.update (Function.update A α (A α - combined_scale_bound N.card (A α) (A γ))) γ (A γ + combined_scale_bound N.card (A α) (A γ))) (fun ω => Function.update (F ω) α (projective_linear_combination (fun ω' => F ω' α) (fun ω' => F ω' γ) (s : OnePoint (ZMod p)) ω)) ⊞₂ real_place_factor p N y s := by
  have hu := distinct_coordinate_moduli_aux hF hαγ
  have hE : siegel_uniformization_1 (exi_114 (fun ω => F ω α) (fun ω => F ω γ)) := FiniteMeasureModels.uniformization_right hu
  have h_le_5518 : siegel_uniformization_1 fun ω (β : FiniteSystemHypotheses α γ) => F ω β := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hu
  have hind := finite_system_trace_bound hF int_109 hαγ
  have h_linIndep_34 : Indep (fun ω (β : FiniteSystemHypotheses α γ) => F ω β) Z :=
    int_109.mono (fun ω ω' e => by simp only [e]) (fun _ _ e => e)
  have h_le_3989 : ∀ β : FiniteSystemHypotheses α γ, nonnegative_function_family_bound n (A β) := fun β => hA β
  have h_mem_710 : mem_polar_cone_1 (homogeneous_mem_span_of_degree_gt S n (fun β : FiniteSystemHypotheses α γ => A β) fun ω β => F ω β) := (equivariant_of_nonnegative_bounds S h_le_3989).preserved_under_nonneg_shift _ h_le_5518
  have h_loc_22674 : bou_100 (fun ω (β : FiniteSystemHypotheses α γ) => F ω β) (homogeneous_mem_span_of_degree_gt S n (fun β : FiniteSystemHypotheses α γ => A β) fun ω β => F ω β) :=
    bounded_parameter_of_uniform S h_le_3989 h_le_5518
  have h_loc_14954 := h_loc_22674.mono (FiniteMeasureModels.coordinate_pair_relation Z (fun ω (β : FiniteSystemHypotheses α γ) => F ω β))
  have hyf : ∀ v ∈ N, bou_100 (exi_114 Z fun ω (β : FiniteSystemHypotheses α γ) => F ω β) (y v) :=
    fun v wed_100 => (hy v wed_100).mono (FiniteMeasureModels.observable_relation_prime_power_zero_one _ _)
  obtain ⟨ha', hc', -⟩ := integral_comparison_of_local_alternatives hW (hA α) (hA γ) hac hk hd
  have hL : ∀ v ∈ N, homogeneous_mem_span_of_degree_gt S n A (fun ω => Function.update (F ω) α
      (projective_linear_combination (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v =
      projective_residue_weight S n (A α) (A γ) (fun ω => F ω α) (fun ω => F ω γ) v ⊞₂
        ((homogeneous_mem_span_of_degree_gt S n (fun β : FiniteSystemHypotheses α γ => A β) fun ω β => F ω β) ⊞₂ y v) := by
    intro v wed_100
    induction v using OnePoint.rec with
    | infty => exact absurd rfl (hN _ wed_100)
    | coe v =>
      rw [uniform_projective_update S hA hF hαγ v]
      obtain ⟨h_le_5481, h_loc_16121⟩ := FixedPairDecomposition.residue_weight_mem S (hA α) (hA γ) hE (v : OnePoint (ZMod p))
      exact (indep_dist_and_assoc hind h_le_5481 h_loc_16121 h_loc_14954 (hyf _ wed_100)).2.symm
  have hc := weight_comparison_of_disjunction S hW (hA α) (hA γ) hac hk hd hE hind
    (y := fun v => (homogeneous_mem_span_of_degree_gt S n (fun β : FiniteSystemHypotheses α γ => A β) fun ω β => F ω β) ⊞₂ y v)
    (fun v wed_100 => WeightFiltrationSplitting.exists_uniform_witt_bound_1 h_loc_14954 (hyf v wed_100)) (s : OnePoint (ZMod p))
  rw [ContinuousMeasureTheory_1.real_place_factor_congr_1 N _ hL, hc, real_place_factor_bounded N h_linIndep_34 h_mem_710 h_loc_22674 hy]
  have hX' : projective_residue_weight S n (A α - combined_scale_bound N.card (A α) (A γ)) (A γ + combined_scale_bound N.card (A α) (A γ))
      (fun ω => F ω α) (fun ω => F ω γ) (s : OnePoint (ZMod p)) =
      projective_residue_weight S n (fun m => com_125.mat_100 p (A α m - combined_scale_bound N.card (A α) (A γ) m))
        (fun m => com_125.mat_100 p (A γ m + combined_scale_bound N.card (A α) (A γ) m))
        (fun ω => F ω α) (fun ω => F ω γ) (s : OnePoint (ZMod p)) := by
    unfold projective_residue_weight scaled_pair_sum
    rw [filtration_eq_sum_increments S (A α - _), filtration_eq_sum_increments S (A γ + _)]
    rfl
  obtain ⟨h_le_8041, h_arg_423⟩ := FixedPairDecomposition.residue_weight_mem S ha' hc' hE (s : OnePoint (ZMod p))
  rw [hX', (indep_dist_and_assoc hind (h_le_8041.smul _) (WeightFiltrationSplitting.bounded_and_zero_smul h_arg_423 _) (WeightFiltrationSplitting.bounded_and_zero_smul h_loc_14954 _)
    (PrimeWeights.bounded_real_place_factor hyf _)).2, ← smul_metric_cone_box, homogeneous_span_update_ne S hαγ]
  have hB : ∀ β, nonnegative_function_family_bound n (Function.update (Function.update A α
      (fun m => com_125.mat_100 p ((A α - combined_scale_bound N.card (A α) (A γ)) m))) γ
      (fun m => com_125.mat_100 p ((A γ + combined_scale_bound N.card (A α) (A γ)) m)) β) := by
    intro β
    by_cases h2 : β = γ
    · rw [h2]
      simpa using hc'
    by_cases h1 : β = α
    · rw [h1]
      simpa [Function.update_of_ne hαγ] using ha'
    · simpa [Function.update_of_ne h1, Function.update_of_ne h2] using hA β
  rw [uniform_projective_update S hB hF hαγ s]
  simp only [Function.update_self, Function.update_of_ne hαγ]
  congr 3
  congr 1
  funext β
  simp [Function.update_of_ne β.2.1, Function.update_of_ne β.2.2]

theorem prime_weight_comparison_of_card (hW : pri_102) (hA : ∀ β, nonnegative_function_family_bound n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ ima_100 p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ ima_100 p, A α m μ = A γ m μ ∨
      (2 * μ / N.card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hN : ∀ v ∈ N, v ≠ OnePoint.infty) (hF : siegel_uniformization_1 F) {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Indep F Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, bou_100 Z (y v)) (s : ZMod p) :
    isi_100 (real_place_factor p N (fun v => homogeneous_mem_span_of_degree_gt S n A (fun ω => Function.update (F ω) α (projective_linear_combination (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v) s) ^ 2 =
      (N.card : ℝ) ^ 2 * ∑ β, sum_100 p n ((Function.update (Function.update A α (A α - combined_scale_bound N.card (A α) (A γ))) γ (A γ + combined_scale_bound N.card (A α) (A γ))) β) ((Function.update (Function.update A α (A α - combined_scale_bound N.card (A α) (A γ))) γ (A γ + combined_scale_bound N.card (A α) (A γ))) β) + isi_100 (real_place_factor p N y s) ^ 2 := by
  obtain ⟨ha', hc', -⟩ := integral_comparison_of_local_alternatives hW (hA α) (hA γ) hac hk hd
  have hB := updated_family_nonnegative (a' := A α - combined_scale_bound N.card (A α) (A γ))
    (c' := A γ + combined_scale_bound N.card (A α) (A γ)) hA hαγ ha' hc'
  have hU : siegel_uniformization_1 fun ω => Function.update (F ω) α
      (projective_linear_combination (fun ω' => F ω' α) (fun ω' => F ω' γ) (s : OnePoint (ZMod p)) ω) :=
    uniform_transvection hF hαγ ((s.val : ℕ) : ZMod (p ^ n))
  have hi : Indep (fun ω => Function.update (F ω) α
      (projective_linear_combination (fun ω' => F ω' α) (fun ω' => F ω' γ) (s : OnePoint (ZMod p)) ω)) Z :=
    int_109.mono (fun ω ω' e => by simp only [projective_linear_combination, e]) (fun _ _ e => e)
  rw [projective_profile_separation_bound S hW hA hαγ hac hk hd hN hF int_109 hy s, homogeneous_span_update_ne S hαγ]
  have h0 := bilinear_form_eq_zero_of_indep hi (((equivariant_of_nonnegative_bounds S hB).preserved_under_nonneg_shift _ hU).smul (N.card : ℝ≥0)) (WeightFiltrationSplitting.bounded_and_zero_smul (bounded_parameter_of_uniform S hB hU) _)
    (PrimeWeights.bounded_real_place_factor hy (s : OnePoint (ZMod p)))
  rw [norm_add_sq_1, h0, gauss_valuation_smul, mul_pow, ← FixedPairDecomposition.bilinear_self_eq_norm_sq, bilinear_form_eq_sum S hB hB hU]
  simp only [sum_100, prime_transform_update_pair hαγ, NNReal.coe_natCast]
  ring

end com_125.Cone
