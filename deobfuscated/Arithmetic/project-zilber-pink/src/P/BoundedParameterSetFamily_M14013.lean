module
public import P.ProjectiveLineMapCondition_M33943
public import P.SumFiltrationIncrementsCongr_M91076
public import P.LocalMeanSquareBound_M94726
public import P.BoundedProfileComparison_M47680
public import P.MeasurableBoundedOfFamilyBound_M74270
public import P.UniformizationDigit_M32292
public import P.SquareCornerFamilyBound_M25964
public import P.DistLeOfRareResidueError_M22460
public import P.FinsetSumCharacterCongr_M81169
public import P.MatrixBoundsOfEntrywiseApprox_M14974
public import P.AdjointRelationOfTraceSqEq_M88747
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.FinitePolynomialSystemEstimate_M68863
public import P.ExistsBoundedAnnihilatorOfAeval_M11961
public import P.RealPlaceFactorCongr_M90316

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform ResidueMeasure_2

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

omit [W.IsDense] in
private theorem weighted_matrix_condition_finset_sum {Ξ h_arg_3910 : W.M.F} (h : Mri_100.compatible_ring_filtrations Ξ h_arg_3910) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (u i)) : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (prime_power_fiber_scaling_finset_sum s u) := by
  unfold prime_power_fiber_scaling_finset_sum
  have hl : ∀ i ∈ s.toList, Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.weighted_condition_const 0
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.weighted_matrix_condition_add_2 (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

omit [W.IsDense] in
private theorem bounded_parameter_set_zero_1 {Γ : Type} (Z : characteristic_locus → Γ) : PrimeLocalAnalysis.bou_100 Z (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [MetricCone.nnreal_zero_smul]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [MetricCone.nnreal_zero_smul]

omit [W.IsDense] in
private theorem bounded_parameter_set_family {Γ : Type} {Z : characteristic_locus → Γ} {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, PrimeLocalAnalysis.bou_100 Z (u i)) : PrimeLocalAnalysis.bou_100 Z (prime_power_fiber_scaling_finset_sum s u) := by
  unfold prime_power_fiber_scaling_finset_sum
  have hl : ∀ i ∈ s.toList, PrimeLocalAnalysis.bou_100 Z (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact bounded_parameter_set_zero_1 Z
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact ModularMeasures.exists_uniform_witt_bound_1 (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

private theorem independent_bounded_pair_comparison {Γ Δ : Type} {Z₁ : characteristic_locus → Γ} {Z₂ : characteristic_locus → Δ} (hi : PrimeLocalAnalysis.Indep Z₁ Z₂)
    {x x' y : W.M.F} (hx : mem_polar_cone_1 x) (hx' : mem_polar_cone_1 x') (hxx : mem_polar_cone_1 (x ⊞₂ x')) (fx : PrimeLocalAnalysis.bou_100 Z₁ x)
    (fx' : PrimeLocalAnalysis.bou_100 Z₁ x') (hy : PrimeLocalAnalysis.bou_100 Z₂ y) : (x ⊞₂ x') ⊞₂ y = x ⊞₂ (x' ⊞₂ y) := by
  have h := (polar_cone_of_indep hi hx hx' hxx fx fx' (bounded_parameter_set_zero_1 Z₂) hy).2.2
  rw [box_zero_eq_top, zero_box_add_1] at h
  exact h.symm

omit [W.IsDense] in
private theorem square_corner_bounds_self (Ξ x : W.M.F) : PrimeLocalAnalysis.SquareCornerBounds Ξ x x :=
  le_antisymm ((projected_distance_le_dist Ξ x x).trans (by simp)) (matrix_weight_nonneg Ξ x x)

omit [Fact p.Prime] [W.IsDense] in
private theorem measurable_bounded_interval_sub {α β : ℝ → ℝ≥0} (hα : measurable_bounded_on_fundamental_interval p α) (hβ : measurable_bounded_on_fundamental_interval p β) : measurable_bounded_on_fundamental_interval p (α - β) := by
  refine ⟨hα.1.sub hβ.1, ?_⟩
  obtain ⟨B, hB⟩ := hα.2
  refine ⟨B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact tsub_le_self.trans (hB ⟨μ, hμ, rfl⟩)

private theorem projective_digit_indicator_transform (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (v : OnePoint (ZMod p)) :
    ∃ 𝒦 : Set W.M.F, AdditivePairingCone 𝒦 ∧
      (∀ γ i, measurable_bounded_on_fundamental_interval p γ → i < n → D.indicator_transform_at_six γ (projective_linear_combination (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v) ∈ 𝒦 ∧
        D.indicator_transform_at_six γ (projective_cases (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v) ∈ 𝒦) ∧
      ∀ x ∈ 𝒦, mem_polar_cone_1 x ∧ PrimeLocalAnalysis.bou_100 (exi_114 E₁ E₂) x := by
  have hd := siegel_uniformization_1.paired_local_ray_condition hE
  set G : characteristic_locus → Fin 2 × Fin n → ZMod p := fun ω a => (admissible_ray_of_local_bounds p ↑a.2 ∘ ![E₁, E₂] a.1) ω with hG
  obtain ⟨T, adj_101, pol_110⟩ : ∃ T : (Fin 2 × Fin n → ZMod p) ≃ (Fin 2 × Fin n → ZMod p),
      (∀ x (i : Fin n), T x (0, i) = projective_linear_combination (fun _ : Unit => x (0, i)) (fun _ => x (1, i)) v ()) ∧
      (∀ x (i : Fin n), T x (1, i) = projective_cases (fun _ : Unit => x (0, i)) (fun _ => x (1, i)) v ()) := by
    cases v with
    | infty =>
      refine ⟨⟨fun x a => x (Fin.rev a.1, a.2), fun x a => x (Fin.rev a.1, a.2), ?_, ?_⟩, ?_, ?_⟩
      · intro x; funext a; simp
      · intro x; funext a; simp
      · intro x i; rfl
      · intro x i; rfl
    | coe s =>
      refine ⟨⟨fun x a => if a.1 = 0 then x (0, a.2) + (s.val : ZMod p) * x (1, a.2) else x a,
        fun x a => if a.1 = 0 then x (0, a.2) - (s.val : ZMod p) * x (1, a.2) else x a, fun x => ?_, fun x => ?_⟩,
        ?_, ?_⟩
      · funext ⟨α, i⟩; fin_cases α <;> simp
      · funext ⟨α, i⟩; fin_cases α <;> simp
      · intro x i; simp [projective_linear_combination]
      · intro x i; simp [projective_cases]
  have hU : siegel_uniformization_1 fun ω => T (G ω) := FiniteMeasureModels.siegel_uniformization_comp_equiv hd T
  obtain ⟨𝒦, exists_chain_preimage, h_loc_19966, hfix, -⟩ := D.flat (E := fun a ω => T (G ω) a) hU
  refine ⟨𝒦, exists_chain_preimage, fun γ i hγ hi => ⟨?_, ?_⟩, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono ?_⟩⟩
  · have h : projective_linear_combination (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v = fun ω => T (G ω) (0, ⟨i, hi⟩) := by
      funext ω; rw [adj_101]; cases v <;> simp [projective_linear_combination, hG]
    rw [h]; exact h_loc_19966 γ _ hγ
  · have h : projective_cases (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v = fun ω => T (G ω) (1, ⟨i, hi⟩) := by
      funext ω; rw [pol_110]; cases v <;> simp [projective_cases, hG]
    rw [h]; exact h_loc_19966 γ _ hγ
  · intro ω ω' h
    simp only [Prod.mk.injEq] at h
    have h_loc_11871 : G ω = G ω' := by
      funext ⟨α, i⟩; fin_cases α <;> simp [hG, h.1, h.2]
    funext a; simp only [h_loc_11871]

private theorem indicator_transform_projective_sum {e e' : characteristic_locus → ZMod p} (he : siegel_uniformization_1 (exi_114 e e')) {α β : ℝ → ℝ≥0} (hα : measurable_bounded_on_fundamental_interval p α)
    (hβ : measurable_bounded_on_fundamental_interval p β) (hle : β ≤ α) (v : OnePoint (ZMod p)) :
    D.indicator_transform_at_six α (projective_linear_combination e e' v) ⊞₂ D.indicator_transform_at_six β (projective_cases e e' v) =
      D.indicator_transform_at_six (α - β) (projective_linear_combination e e' v) ⊞₂ (D.indicator_transform_at_six β e ⊞₂ D.indicator_transform_at_six β e') := by
  have hd : measurable_bounded_on_fundamental_interval p (α - β) := by
    refine ⟨hα.1.sub hβ.1, ?_⟩
    obtain ⟨B, hB⟩ := hα.2
    refine ⟨B, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    exact tsub_le_self.trans (hB ⟨μ, hμ, rfl⟩)
  have hl := uniformization_projective_transform (p := p) he v
  have h_loc_17868 : siegel_uniformization_1 (projective_linear_combination e e' v) := (uniform_pair_iff.mp hl.1).1
  obtain ⟨𝒦, hK, hmem, -⟩ := D.flat (E := ![projective_linear_combination e e' v, projective_cases e e' v]) (siegel_uniformization_1.uniform_pair_to_vector hl.1)
  have h1 : D.indicator_transform_at_six (α - β) (projective_linear_combination e e' v) ∈ 𝒦 := by simpa using hmem _ 0 hd
  have h2 : D.indicator_transform_at_six β (projective_linear_combination e e' v) ∈ 𝒦 := by simpa using hmem _ 0 hβ
  have h3 : D.indicator_transform_at_six β (projective_cases e e' v) ∈ 𝒦 := by simpa using hmem _ 1 hβ
  have hsplit : D.indicator_transform_at_six α (projective_linear_combination e e' v) = D.indicator_transform_at_six (α - β) (projective_linear_combination e e' v) ⊞₂ D.indicator_transform_at_six β (projective_linear_combination e e' v) := by
    rw [← D.add hd hβ h_loc_17868, tsub_add_cancel_of_le hle]
  rw [hsplit, hK.indep_pair_reassoc h1 h2 h3, indicator_transform_projective_cases D he hβ v]

private theorem local_mean_square_average (hp : 3 ≤ p) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}
    (hca : ∀ v i, ∀ μ ∈ ima_100 p, c v i μ ≤ a v i μ) (i : ℕ) :
    ∫ μ, (2 * (∑ v ∈ N, (((com_125.mat_100 p (a v i) - com_125.mat_100 p (c v i)) μ : ℝ) / 2 + com_125.mat_100 p (c v i) μ)) ^ 2 +
        ((μ.toNNReal * projective_weight_sum_2 N (fun v => (com_125.mat_100 p (a v i) - com_125.mat_100 p (c v i)) μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 /
          2) ∂D.m =
      ∫ μ in ima_100 p, ((1 / 2) * (∑ v ∈ N, ((a v i μ : ℝ) + c v i μ)) ^ 2 +
        (1 / 2) * (fin_112 N (a - c) i μ : ℝ) ^ 2) ∂rea_101 p := by
  have h_loc_18809 : MeasurableSet (ima_100 p) := measurableSet_Ioo
  rw [D.measure_eq_real_line hp, ← integral_indicator h_loc_18809]
  congr 1
  funext μ
  by_cases hμ : μ ∈ ima_100 p
  · rw [Set.indicator_of_mem hμ]
    simp only [com_125.mat_100, Pi.sub_apply, Set.indicator_of_mem hμ, fin_112]
    have hs : ∑ v ∈ N, (((a v i μ - c v i μ : ℝ≥0) : ℝ) / 2 + (c v i μ : ℝ)) =
        (∑ v ∈ N, ((a v i μ : ℝ) + c v i μ)) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [NNReal.coe_sub (hca v i μ hμ)]
      ring
    rw [hs]
    ring
  · rw [Set.indicator_of_notMem hμ]
    have h0 : projective_weight_sum_2 N (fun _ => (0 : ℝ≥0)) = 0 := le_antisymm ((projective_weight_sum_le_sum_1 N _).trans (by simp)) bot_le
    simp [com_125.mat_100, Set.indicator_of_notMem hμ, h0]

omit [W.IsDense] in
private theorem indicator_projective_cases_relation {e e' : characteristic_locus → ZMod p} (he : siegel_uniformization_1 (exi_114 e e')) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ)
    (v : OnePoint (ZMod p)) : PrimeLocalAnalysis.bou_100 (exi_114 e e') (D.indicator_transform_at_six γ (projective_cases e e' v)) := by
  cases v with
  | infty =>
    have h := bounded_projective_indicator D he hγ ((0 : ZMod p) : OnePoint (ZMod p))
    have hl : projective_linear_combination e e' ((0 : ZMod p) : OnePoint (ZMod p)) = e := by funext ω; simp [projective_linear_combination]
    rw [hl] at h
    simpa [projective_cases] using h
  | coe s => simpa [projective_cases, projective_linear_combination] using bounded_projective_indicator D he hγ OnePoint.infty

omit [W.IsDense] in
private theorem reduce_coordinates_pair {Δ : Type} (Z : characteristic_locus → Δ) {i k : ℕ} (hik : i < k) (analytic_bound_of_normalizer_reduction : k ≤ n) :
    observable_relation (exi_114 (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂)) (exi_114 Z (reduce_coordinates k ![E₁, E₂])) := by
  intro ω ω' h
  have hL := congrArg Prod.snd h
  have h0 := congrFun hL 0
  have h1 := congrFun hL 1
  simp only [reduce_coordinates, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  simp only [exi_114, Function.comp]
  rw [← ray_truncate_of_lt hik analytic_bound_of_normalizer_reduction (E₁ ω), ← ray_truncate_of_lt hik analytic_bound_of_normalizer_reduction (E₂ ω), h0, h1, ray_truncate_of_lt hik analytic_bound_of_normalizer_reduction, ray_truncate_of_lt hik analytic_bound_of_normalizer_reduction]

private theorem local_profile_mono (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {Δ : Type} {Z : characteristic_locus → Δ}
    (int_109 : PrimeLocalAnalysis.Indep (exi_114 E₁ E₂) Z) {α β : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (hα : ∀ v i, measurable_bounded_on_fundamental_interval p (α v i))
    (hβ : ∀ v i, measurable_bounded_on_fundamental_interval p (β v i)) (hle : ∀ v i, β v i ≤ α v i) (s : OnePoint (ZMod p)) (k : ℕ) (hk : k ≤ n) :
    ∀ {y : OnePoint (ZMod p) → W.M.F}, (∀ v ∈ N, PrimeLocalAnalysis.bou_100 Z (y v)) →
      isi_100 (real_place_factor p N (fun v => prime_power_fiber_scaling_finset_sum (Finset.range k) (fun i => D.indicator_transform_at_six (α v i) (projective_linear_combination (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v) ⊞₂
              D.indicator_transform_at_six (β v i) (projective_cases (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v)) ⊞₂ y v) s) ^ 2 =
        ∑ i ∈ Finset.range k, ∫ μ, (2 * (∑ v ∈ N, (((α v i - β v i) μ : ℝ) / 2 + β v i μ)) ^ 2 +
          ((μ.toNNReal * projective_weight_sum_2 N (fun v => (α v i - β v i) μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2) ∂D.m +
        isi_100 (real_place_factor p N y s) ^ 2 := by
  induction k with
  | zero =>
    intro y hy
    simp [prime_power_fiber_scaling_finset_sum, zero_box_add_1]
  | succ k ih =>
    intro y hy
    have analytic_bound_of_normalizer_reduction : k < n := hk
    have he : siegel_uniformization_1 (exi_114 (admissible_ray_of_local_bounds p k ∘ E₁) (admissible_ray_of_local_bounds p k ∘ E₂)) := PrimeIndexedMeasures.uniformization_reduce hE analytic_bound_of_normalizer_reduction
    have h_loc_24243 : siegel_uniformization_1 fun ω α => ![E₁, E₂] α ω := siegel_uniformization_1.uniform_pair_to_vector hE
    have h_le_1965 := indep_reduced_upper_digits h_loc_24243 (i := k) analytic_bound_of_normalizer_reduction.le
    have hf1 : observable_relation (exi_114 (admissible_ray_of_local_bounds p k ∘ E₁) (admissible_ray_of_local_bounds p k ∘ E₂)) (upper_digits k ![E₁, E₂]) := by
      intro ω ω' h
      have h0 := congrFun h ⟨((0 : Fin 2), ⟨k, analytic_bound_of_normalizer_reduction⟩), le_rfl⟩
      have h1 := congrFun h ⟨((1 : Fin 2), ⟨k, analytic_bound_of_normalizer_reduction⟩), le_rfl⟩
      simp only [upper_digits, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      simp only [exi_114, Function.comp, h0, h1]
    have hi1 : PrimeLocalAnalysis.Indep (exi_114 (admissible_ray_of_local_bounds p k ∘ E₁) (admissible_ray_of_local_bounds p k ∘ E₂)) (reduce_coordinates k ![E₁, E₂]) :=
      h_le_1965.symm.mono hf1 (fun _ _ h => h)
    have h_ne_zero_828 : observable_relation (exi_114 (exi_114 (admissible_ray_of_local_bounds p k ∘ E₁) (admissible_ray_of_local_bounds p k ∘ E₂)) (reduce_coordinates k ![E₁, E₂])) (exi_114 E₁ E₂) := by
      intro ω ω' h
      have h1 : E₁ ω = E₁ ω' := congrArg Prod.fst h
      have h2 : E₂ ω = E₂ ω' := congrArg Prod.snd h
      refine Prod.ext (Prod.ext (by simp [h1]) (by simp [h2])) (funext fun α => ?_)
      fin_cases α <;> simp [reduce_coordinates, h1, h2]
    have norm_inv_two_mul_i_le_one := int_109.mono h_ne_zero_828 (fun _ _ h => h)
    have hind := (Indep.indep_pair_reassoc norm_inv_two_mul_i_le_one.symm hi1).2
    have h_mem_1704 : ∀ v, ∀ i < k, PrimeLocalAnalysis.bou_100 (exi_114 Z (reduce_coordinates k ![E₁, E₂]))
        (D.indicator_transform_at_six (α v i) (projective_linear_combination (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v) ⊞₂
          D.indicator_transform_at_six (β v i) (projective_cases (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v)) := by
      intro v i hi
      have five_dimensional_bracket : siegel_uniformization_1 (exi_114 (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂)) := PrimeIndexedMeasures.uniformization_reduce hE (by omega)
      exact (ModularMeasures.exists_uniform_witt_bound_1 (bounded_projective_indicator D five_dimensional_bracket (hα v i) v) (indicator_projective_cases_relation five_dimensional_bracket (hβ v i) v)).mono
        (reduce_coordinates_pair Z hi analytic_bound_of_normalizer_reduction.le)
    have h_mem_514 : ∀ v ∈ N, PrimeLocalAnalysis.bou_100 (exi_114 Z (reduce_coordinates k ![E₁, E₂]))
        (prime_power_fiber_scaling_finset_sum (Finset.range k) (fun i => D.indicator_transform_at_six (α v i) (projective_linear_combination (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v) ⊞₂
          D.indicator_transform_at_six (β v i) (projective_cases (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v)) ⊞₂ y v) := by
      intro v wed_100
      exact ModularMeasures.exists_uniform_witt_bound_1 (bounded_parameter_set_family _ _ fun i hi => h_mem_1704 v i (Finset.mem_range.mp hi))
        ((hy v wed_100).mono (fun _ _ h => congrArg Prod.fst h))
    have hsplit : ∀ v ∈ N,
        prime_power_fiber_scaling_finset_sum (Finset.range (k + 1)) (fun i => D.indicator_transform_at_six (α v i) (projective_linear_combination (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v) ⊞₂
          D.indicator_transform_at_six (β v i) (projective_cases (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v)) ⊞₂ y v =
        (D.indicator_transform_at_six (α v k - β v k) (projective_linear_combination (admissible_ray_of_local_bounds p k ∘ E₁) (admissible_ray_of_local_bounds p k ∘ E₂) v) ⊞₂
          (D.indicator_transform_at_six (β v k) (admissible_ray_of_local_bounds p k ∘ E₁) ⊞₂ D.indicator_transform_at_six (β v k) (admissible_ray_of_local_bounds p k ∘ E₂))) ⊞₂
          (prime_power_fiber_scaling_finset_sum (Finset.range k) (fun i => D.indicator_transform_at_six (α v i) (projective_linear_combination (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v) ⊞₂
            D.indicator_transform_at_six (β v i) (projective_cases (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v)) ⊞₂ y v) := by
      intro v wed_100
      obtain ⟨𝒦, h_loc_5357, hmem, h_loc_758⟩ := projective_digit_indicator_transform (D := D) hE v
      have hP : ∀ i < n, (D.indicator_transform_at_six (α v i) (projective_linear_combination (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v) ⊞₂
          D.indicator_transform_at_six (β v i) (projective_cases (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v)) ∈ 𝒦 := fun i hi =>
        h_loc_5357.box _ (hmem _ i (hα v i) hi).1 _ (hmem _ i (hβ v i) hi).2
      have hR : prime_power_fiber_scaling_finset_sum (Finset.range k) (fun i => D.indicator_transform_at_six (α v i) (projective_linear_combination (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v) ⊞₂
          D.indicator_transform_at_six (β v i) (projective_cases (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v)) ∈ 𝒦 :=
        h_loc_5357.finset_sum_mem_cone fun i hi => hP i (by simp at hi; omega)
      rw [PrimeAverages.character_sum_range_succ h_loc_5357 (fun i hi => hP i (by omega)), binary_sum_comm (prime_power_fiber_scaling_finset_sum _ _)]
      rw [independent_bounded_pair_comparison int_109 (h_loc_758 _ (hP k analytic_bound_of_normalizer_reduction)).1 (h_loc_758 _ hR).1 (h_loc_758 _ (h_loc_5357.box _ (hP k analytic_bound_of_normalizer_reduction) _ hR)).1
        (h_loc_758 _ (hP k analytic_bound_of_normalizer_reduction)).2 (h_loc_758 _ hR).2 (hy v wed_100)]
      rw [indicator_transform_projective_sum he (hα v k) (hβ v k) (hle v k) v]
    have h_le_1179 := bounded_profile_comparison D he hind N (fun v => α v k - β v k) (fun v => β v k)
      (fun v => measurable_bounded_interval_sub (hα v k) (hβ v k)) (fun v => hβ v k) h_mem_514 s
    rw [real_place_factor_congr_1 hsplit s, h_le_1179, ih (by omega) hy, Finset.sum_range_succ]
    ring

theorem independent_projective_weight_estimate {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, nonnegative_function_family_bound n (a v)) (hc : ∀ v, nonnegative_function_family_bound n (c v))
    (hca : ∀ v i, ∀ μ ∈ ima_100 p, c v i μ ≤ a v i μ) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {Δ : Type} {Z : characteristic_locus → Δ}
    (int_109 : Indep (exi_114 E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, bou_100 Z (y v)) (s : OnePoint (ZMod p)) :
    isi_100 (real_place_factor p N (fun v => projective_residue_weight S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s) ^ 2 ≤
      ∑ m ∈ Finset.range n, ∫ μ in ima_100 p, ((1 / 2) * (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) ^ 2 +
        (1 / 2) * (fin_112 N (a - c) m μ : ℝ) ^ 2) ∂rea_101 p + isi_100 (real_place_factor p N y s) ^ 2 := by

  rcases n with _ | j
  · have h0 : ∀ v, projective_residue_weight S 0 (a v) (c v) E₁ E₂ v ⊞₂ y v = y v := by
      intro v
      simp [projective_residue_weight, scaled_pair_sum, sum_filtration_increments, prime_power_fiber_scaling_finset_sum, zero_box_add_1]
    simp only [h0, Finset.range_zero, Finset.sum_empty, zero_add, le_refl]
  · have hp : 3 ≤ p := le_trans (by norm_num) S.meromorphic_data
    have h_loc_24243 : siegel_uniformization_1 fun ω α => ![E₁, E₂] α ω := siegel_uniformization_1.uniform_pair_to_vector hE
    have h_loc_8470 : PrimeLocalAnalysis.Indep (fun ω α => ![E₁, E₂] α ω) Z := int_109.mono (by
      intro ω ω' h
      have h1 : E₁ ω = E₁ ω' := congrArg Prod.fst h
      have h2 : E₂ ω = E₂ ω' := congrArg Prod.snd h
      funext α
      fin_cases α <;> simp [h1, h2]) (fun _ _ h => h)
    obtain ⟨B, hB, h_mem_481⟩ := siegel_uniformization_1.periodic_relation_of_coefficients h_loc_24243 h_loc_8470
    obtain ⟨h_arg_3910, h_loc_8599, -, -, hoff, h_loc_10909⟩ := observable_family_polar_bounds (W := W) h_loc_24243 hB
    have h_loc_11813 : ∀ v i, com_125.mat_100 p (c v i) ≤ com_125.mat_100 p (a v i) := by
      intro v i μ
      unfold com_125.mat_100
      by_cases hμ : μ ∈ ima_100 p
      · rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ]
        exact hca v i μ hμ
      · rw [Set.indicator_of_notMem hμ, Set.indicator_of_notMem hμ]
    have outside_exceptional_primes : ∀ v, projective_measure_element D (j + 1) (a v) (c v) E₁ E₂ v = prime_power_fiber_scaling_finset_sum (Finset.range (j + 1)) (fun i =>
        D.indicator_transform_at_six (com_125.mat_100 p (a v i)) (projective_linear_combination (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v) ⊞₂
          D.indicator_transform_at_six (com_125.mat_100 p (c v i)) (projective_cases (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v)) := by
      intro v
      obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := projective_digit_indicator_transform (D := D) hE v
      rw [h_loc_5357.pair_finset_sum (fun i hi => (hmem _ i (measurable_bounded_of_family_bound (ha v) i) (Finset.mem_range.mp hi)).1)
        (fun i hi => (hmem _ i (measurable_bounded_of_family_bound (hc v) i) (Finset.mem_range.mp hi)).2)]
      rfl
    have hfd : ∀ i, observable_relation (exi_114 (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂)) (fun ω α => admissible_ray_of_local_bounds p i (![E₁, E₂] α ω)) := by
      intro i ω ω' h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      simp only [exi_114, Function.comp, h0, h1]
    have h_loc_3222 : ∀ v, Mri_100.weighted_witt_matrix_condition (observable_family_value W (j + 1) ![E₁, E₂]) h_arg_3910 (projective_measure_element D (j + 1) (a v) (c v) E₁ E₂ v) := by
      intro v
      rw [outside_exceptional_primes v]
      refine weighted_matrix_condition_finset_sum h_loc_8599 _ _ fun i hi => h_loc_8599.weighted_matrix_condition_add_2 ?_ ?_
      · exact h_loc_10909 i (Finset.mem_range.mp hi) _
          ((bounded_projective_indicator D (PrimeIndexedMeasures.uniformization_reduce hE (Finset.mem_range.mp hi)) (measurable_bounded_of_family_bound (ha v) i) v).mono (hfd i))
      · exact h_loc_10909 i (Finset.mem_range.mp hi) _
          ((indicator_projective_cases_relation (PrimeIndexedMeasures.uniformization_reduce hE (Finset.mem_range.mp hi)) (measurable_bounded_of_family_bound (hc v) i) v).mono (hfd i))
    have h_le_267 : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition (observable_family_value W (j + 1) ![E₁, E₂]) h_arg_3910 (projective_measure_element D (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v) :=
      fun v wed_100 => h_loc_8599.weighted_matrix_condition_add_2 (h_loc_3222 v) (hoff _ ((hy v wed_100).exists_common_exceptional_integer h_mem_481))
    have h_loc_19040 : ∀ v ∈ N, PrimeLocalAnalysis.SquareCornerBounds (observable_family_value W (j + 1) ![E₁, E₂]) (projective_residue_weight S (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v)
        (projective_measure_element D (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v) := by
      intro v wed_100
      refine (bilinear_le_of_corner_bounds h_loc_8599 (h_loc_3222 v) (hoff _ ((hy v wed_100).exists_common_exceptional_integer h_mem_481))
        (square_corner_bounds_pair S (ha v) (hc v) hE v) (square_corner_bounds_self _ _)).2 ?_
      obtain ⟨𝒦, h_loc_5357, hmem, h_loc_758⟩ := projective_digit_indicator_transform (D := D) hE v
      have hdl : projective_measure_element D (j + 1) (a v) (c v) E₁ E₂ v ∈ 𝒦 := by
        rw [outside_exceptional_primes v]
        exact h_loc_5357.finset_sum_mem_cone fun i hi => h_loc_5357.box _ (hmem _ i (measurable_bounded_of_family_bound (ha v) i) (Finset.mem_range.mp hi)).1 _
          (hmem _ i (measurable_bounded_of_family_bound (hc v) i) (Finset.mem_range.mp hi)).2
      have hl := uniformization_projective_transform (p := p) hE v
      have coefficient_linear_map_3 : mem_polar_cone_1 (projective_residue_weight S (j + 1) (a v) (c v) E₁ E₂ v) :=
        PrimeIndexedMeasures.polar_cone_add (equivariant_sum_filtration_increments S (ha v)) (equivariant_sum_filtration_increments S (hc v)) hl.1
      have hfl : PrimeLocalAnalysis.bou_100 (exi_114 E₁ E₂) (projective_residue_weight S (j + 1) (a v) (c v) E₁ E₂ v) :=
        ModularMeasures.exists_uniform_witt_bound_1 ((bounded_sum_filtration_increments_1 S (ha v) hl.1.exists_level_three_translate).mono fun ω ω' h => congrArg Prod.fst (hl.2.1 ω ω' h))
          ((bounded_sum_filtration_increments_1 S (hc v) hl.1.snd).mono fun ω ω' h => congrArg Prod.snd (hl.2.1 ω ω' h))
      rw [bilinear_form_eq_zero_of_indep int_109 (h_loc_758 _ hdl).1 (h_loc_758 _ hdl).2 (hy v wed_100), bilinear_form_eq_zero_of_indep int_109 coefficient_linear_map_3 hfl (hy v wed_100)]
    have h1 := (square_corner_family_bound h_loc_8599 N h_le_267 h_loc_19040 s).1
    have hcong : real_place_factor p N (fun v => projective_measure_element D (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v) s =
        real_place_factor p N (fun v => prime_power_fiber_scaling_finset_sum (Finset.range (j + 1)) (fun i =>
          D.indicator_transform_at_six (com_125.mat_100 p (a v i)) (projective_linear_combination (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v) ⊞₂
            D.indicator_transform_at_six (com_125.mat_100 p (c v i)) (projective_cases (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v)) ⊞₂ y v) s :=
      real_place_factor_congr_1 (fun v _ => by rw [outside_exceptional_primes v]) s
    rw [hcong] at h1
    have h2 := local_profile_mono (D := D) (N := N) hE int_109 (α := fun v i => com_125.mat_100 p (a v i))
      (β := fun v i => com_125.mat_100 p (c v i)) (fun v i => measurable_bounded_of_family_bound (ha v) i) (fun v i => measurable_bounded_of_family_bound (hc v) i) h_loc_11813 s
      (j + 1) le_rfl hy
    have h3 := pow_le_pow_left₀ (matrix_norm_nonneg _) h1 2
    rw [h2] at h3
    refine h3.trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun i _ => local_mean_square_average (D := D) hp hca i

end com_125.Cone
