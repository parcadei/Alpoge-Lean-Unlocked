module
public import P.PrimeWeightBoundOfInterlacing_M35826
public import P.InterlacedProfileEstimate_M51463

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeFamilyBounds

open com_125 com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform ExtendedRiemannHypothesis_1.BlockNormalForm

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}

private theorem list_mem_constraint_locus {Γ ι : Type} {T : characteristic_locus → Γ} (f : ι → W.M.F) (hf : ∀ j, bou_100 T (f j)) :
    ∀ l : List ι, bou_100 T ((l.map f).foldr (· ⊞₂ ·) 0)
  | [] => (box_cone_and_is_closed_of_bounded_parameters T).1.zero
  | a :: l => (box_cone_and_is_closed_of_bounded_parameters T).1.box _ (hf a) _ (list_mem_constraint_locus f hf l)

private theorem bounded_family_local_estimate {Γ ι : Type} {T : characteristic_locus → Γ} (hT : Loc T) (η : scalar_extension_condition_1 p W.M)
    (h_loc_6181 : ∀ u : W.M.F, admissible_parameter u → 0 ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) η) (s : OnePoint (padic_matrix_set_transform p)) (f : ι → W.M.F)
    (hf : ∀ j, bou_100 T (f j)) (j₀ : ι) :
    ∀ l : List ι, j₀ ∈ l → TranscendentalParameter.estimate_of_single_depth_weight s (f j₀) η ≤ TranscendentalParameter.estimate_of_single_depth_weight s ((l.map f).foldr (· ⊞₂ ·) 0) η
  | [], h => absurd h List.not_mem_nil
  | a :: l, h => by
    simp only [List.map_cons, List.foldr_cons]
    by_cases ha : a = j₀
    · subst ha
      have hb := TranscendentalParameter.estimate_add_limit_le_translate η s (f a) ((l.map f).foldr (· ⊞₂ ·) 0)
      have h0 := h_loc_6181 _ (bou_100.parameter_condition_of_local (list_mem_constraint_locus f hf l) hT)
      linarith
    · have hl : j₀ ∈ l := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm ha
        · exact h
      have ih := bounded_family_local_estimate hT η h_loc_6181 s f hf j₀ l hl
      rw [MetricCone.binary_sum_comm]
      have hb := TranscendentalParameter.estimate_add_limit_le_translate η s ((l.map f).foldr (· ⊞₂ ·) 0) (f a)
      have h0 := h_loc_6181 _ (bou_100.parameter_condition_of_local (hf a) hT)
      linarith

private theorem local_bounded_family_estimate {Γ ι : Type} [Fintype ι] {T : characteristic_locus → Γ} (hT : Loc T) (η : scalar_extension_condition_1 p W.M)
    (h_loc_6181 : ∀ u : W.M.F, admissible_parameter u → 0 ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) η) (s : OnePoint (padic_matrix_set_transform p)) (f : ι → W.M.F)
    (hf : ∀ j, bou_100 T (f j)) (j₀ : ι) {e : W.M.F} (he : admissible_parameter e) :
    TranscendentalParameter.estimate_of_single_depth_weight s (f j₀) η ≤ TranscendentalParameter.estimate_of_single_depth_weight s (prime_power_fiber_scaling_finset_sum Finset.univ f ⊞₂ e) η := by
  have h1 : TranscendentalParameter.estimate_of_single_depth_weight s (f j₀) η ≤ TranscendentalParameter.estimate_of_single_depth_weight s (prime_power_fiber_scaling_finset_sum Finset.univ f) η :=
    bounded_family_local_estimate hT η h_loc_6181 s f hf j₀ _ (Finset.mem_toList.2 (Finset.mem_univ _))
  have h2 := TranscendentalParameter.estimate_add_limit_le_translate η s (prime_power_fiber_scaling_finset_sum Finset.univ f) e
  have h3 := h_loc_6181 e he
  linarith

private theorem pairing_le_real_place_factor (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → W.M.F) (u : W.M.F)
    (s : OnePoint (ZMod p)) : ∑ w ∈ N, matrix_family_bilinear_form (z w) u ≤ matrix_family_bilinear_form (real_place_factor p N z s) u := by
  have h1 := sum_bilinear_le_extension N z u
  have h2 := TranscendentalParameter.bilinear_form_le_specialization (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) (projective_scalar_extension N z) (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s)
  rw [TranscendentalParameter.recover_lattice_coordinate, projective_family_fiber] at h2
  rw [MetricCone.matrix_family_pairing_comm (real_place_factor p N z s) u]
  linarith

private theorem siegel_uniformization_apply_1 {ι : Type} [Fintype ι] [DecidableEq ι] {G : characteristic_locus → ι → ZMod (p ^ n)} (h : siegel_uniformization_1 G)
    (i : ι) : siegel_uniformization_1 fun ω => G ω i :=
  h.comp (prime_condition_of_surjective (Pi.evalAddMonoidHom (fun _ : ι => ZMod (p ^ n)) i) fun x => ⟨fun _ => x, rfl⟩)

private theorem uniform_pair_eval {ι : Type} [Fintype ι] [DecidableEq ι] {G G' : characteristic_locus → ι → ZMod (p ^ n)}
    (h : siegel_uniformization_1 (exi_114 G G')) (i : ι) : siegel_uniformization_1 (exi_114 (fun ω => G ω i) fun ω => G' ω i) :=
  h.comp (prime_condition_of_surjective ((Pi.evalAddMonoidHom (fun _ : ι => ZMod (p ^ n)) i).prodMap
    (Pi.evalAddMonoidHom (fun _ : ι => ZMod (p ^ n)) i)) fun x => ⟨(fun _ => x.1, fun _ => x.2), rfl⟩)

private theorem observable_relation_trans {Γ Δ Θ : Type} {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {T : characteristic_locus → Θ} (h : observable_relation Z Z')
    (h' : observable_relation Z' T) : observable_relation Z T :=
  fun ω ω' e => h ω ω' (h' ω ω' e)

private theorem bounded_parameter_of_trace_relation {Γ : Type} {T : characteristic_locus → Γ} {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c)
    {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (hT : observable_relation (exi_114 E₁ E₂) T) (v : OnePoint (ZMod p)) :
    bou_100 T (projective_residue_weight S n a c E₁ E₂ v) := by
  obtain ⟨hu, hf, -⟩ := uniformization_projective_transform (p := p) hE v
  have h1 : bou_100 T (sum_filtration_increments S n a (projective_linear_combination E₁ E₂ v)) :=
    (com_125.PrimeMeasureEstimates_2.bounded_sum_filtration_increments S ha (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hu)).mono
      (observable_relation_trans (observable_relation_trans (FiniteMeasureModels.observable_relation_prime_power_zero_one _ _) hf) hT)
  have h2 : bou_100 T (sum_filtration_increments S n c (projective_cases E₁ E₂ v)) :=
    (com_125.PrimeMeasureEstimates_2.bounded_sum_filtration_increments S hc (FiniteMeasureModels.uniformization_right hu)).mono
      (observable_relation_trans (observable_relation_trans (FiniteMeasureModels.coordinate_pair_relation _ _) hf) hT)
  exact (box_cone_and_is_closed_of_bounded_parameters T).1.box _ h1 _ h2

open Classical in
private theorem bounded_profile_interval_estimate (hW : pri_102) {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c)
    (hac : ∀ m, ∀ μ ∈ ima_100 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (harnack_imaginary_part : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : ∀ v ∈ N, ∀ η' : scalar_extension_condition_1 p W.M, (∀ u : W.M.F, admissible_parameter u → 0 ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) η') →
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (projective_residue_weight S n (σ • a) (σ • c) E₁ E₂ v) η' ≤
        TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (z v) η')
    (v₀ : ZMod p) (hv₀ : (v₀ : OnePoint (ZMod p)) ∉ N)
    (hz₀ : ∀ η' : scalar_extension_condition_1 p W.M, (∀ u : W.M.F, admissible_parameter u → 0 ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) η') →
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (v₀ : OnePoint (ZMod p)))
          (projective_residue_weight S n (pri_103 n fun _ => lo) 0 E₁ E₂ (v₀ : OnePoint (ZMod p))) η' ≤
        TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (v₀ : OnePoint (ZMod p))) (z v₀) η')
    (s : OnePoint (ZMod p))
    (h_loc_3445 : 8 * √(n : ℝ) * isi_100 (real_place_factor p (insert (v₀ : OnePoint (ZMod p)) N) z s) ≤ p) :
    N.card * σ * prime_power_comparison p n a c - prime_power_weight_bound_1 p n a c + lo * paired_integrals_eq_diagonal p n a - 2 ≤
      matrix_family_bilinear_form (real_place_factor p (insert (v₀ : OnePoint (ZMod p)) N) z s) (projective_residue_weight S n a c E₁ E₂ s) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : projective_residue_weight S 0 a c E₁ E₂ s = 0 := by
      unfold projective_residue_weight scaled_pair_sum
      rw [com_125.Cone.PrimeBilinearForms.sum_filtration_increments_zero, com_125.Cone.PrimeBilinearForms.sum_filtration_increments_zero, box_zero_eq_top]
    rw [hl]
    simp [prime_power_comparison, prime_power_weight_bound_1, sum_100, com_125.Cone.paired_integrals_eq_diagonal]
  · have hcard : (insert (v₀ : OnePoint (ZMod p)) N).card = N.card + 1 := Finset.card_insert_of_notMem hv₀
    have hp' : 16 * (n : ℝ) ^ 2 * ((insert (v₀ : OnePoint (ZMod p)) N).card + 1) * hi ≤ p := by
      rw [hcard]
      push_cast
      linarith
    obtain ⟨transform_germ_unique, h_ne_41⟩ : ∃ transform_germ_unique : OnePoint (ZMod p) → Fin 3,
        ∀ v, transform_germ_unique v = if v = (v₀ : OnePoint (ZMod p)) then 1 else 0 := ⟨_, fun _ => rfl⟩
    have hz' : ∀ v ∈ insert (v₀ : OnePoint (ZMod p)) N, ∀ η' : scalar_extension_condition_1 p W.M,
        (∀ u : W.M.F, admissible_parameter u → 0 ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) η') →
        TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (projective_residue_weight S n (ExtendedRiemannHypothesis_1.BlockNormalForm.IntegrableFamilies.scaled_lower_upper_family n σ lo hi a (transform_germ_unique v))
          (ExtendedRiemannHypothesis_1.BlockNormalForm.IntegrableFamilies.first_coordinate_weight σ c (transform_germ_unique v)) E₁ E₂ v) η' ≤ TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (z v) η' := by
      intro v wed_100
      rcases Finset.mem_insert.1 wed_100 with rfl | h_le_8635
      · rw [h_ne_41, if_pos rfl]
        exact hz₀
      · have eva_108 : v ≠ (v₀ : OnePoint (ZMod p)) := fun h => hv₀ (h ▸ h_le_8635)
        rw [h_ne_41, if_neg eva_108]
        exact hz v h_le_8635
    have h := ExtendedRiemannHypothesis_1.PrimeDistribution_6.interlaced_profile_estimate_1 S hW ha hc hac harnack_imaginary_part hσ hlo hlh hhi hsupp hE hn
      (insert (v₀ : OnePoint (ZMod p)) N) transform_germ_unique hp' z hz' s h_loc_3445
    rw [Finset.sum_insert hv₀] at h
    have hs : ∑ v ∈ N, ExtendedRiemannHypothesis_1.BlockNormalForm.IntegrableFamilies.paired_integral_sum p n σ lo hi a c (transform_germ_unique v) =
        ∑ _v ∈ N, ExtendedRiemannHypothesis_1.BlockNormalForm.IntegrableFamilies.paired_integral_sum p n σ lo hi a c 0 :=
      Finset.sum_congr rfl fun v h_le_8635 => by
        rw [h_ne_41, if_neg (fun h : v = (v₀ : OnePoint (ZMod p)) => hv₀ (h ▸ h_le_8635))]
    have h0 : ExtendedRiemannHypothesis_1.BlockNormalForm.IntegrableFamilies.paired_integral_sum p n σ lo hi a c 0 = σ * prime_power_comparison p n a c := rfl
    have h1 : ExtendedRiemannHypothesis_1.BlockNormalForm.IntegrableFamilies.paired_integral_sum p n σ lo hi a c (transform_germ_unique (v₀ : OnePoint (ZMod p))) =
        lo * paired_integrals_eq_diagonal p n a := by
      rw [h_ne_41, if_pos rfl]
      rfl
    have h2 : ∑ m ∈ Finset.range n, ∫ μ in ima_100 p, ((a m μ : ℝ) - c m μ) * μ ∂rea_101 p = prime_power_weight_bound_1 p n a c := rfl
    rw [hs, Finset.sum_const, nsmul_eq_mul, h0, h1, h2] at h
    linarith

open Classical in
theorem prime_measure_weight_comparison (hW : pri_102) {Pl h_arg_11590 : Type} [Fintype Pl] [Fintype h_arg_11590]
    {a c : Pl → ℕ → ℝ → ℝ≥0} {d : h_arg_11590 → ℕ → ℝ → ℝ≥0}
    (ha : ∀ π, nonnegative_function_family_bound n (a π)) (hc : ∀ π, nonnegative_function_family_bound n (c π)) (hd : ∀ i, nonnegative_function_family_bound n (d i))
    (hac : ∀ π m, ∀ μ ∈ ima_100 p, c π m μ ≤ a π m μ ∧ a π (m + 1) μ ≤ c π m μ)
    (harnack_imaginary_part : ∀ π m μ, a π m μ ≤ 1) (exists_normalized_moment_derivative : ∀ i m μ, d i m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ π m μ, a π m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi)
    (h_arg_11710 : ∀ i m μ, d i m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi)
    (E₁ E₂ : Pl → characteristic_locus → ZMod (p ^ n)) (F : h_arg_11590 → characteristic_locus → ZMod (p ^ n))
    (hE : siegel_uniformization_1 fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)))
    (N : Finset (OnePoint (ZMod p))) (h_loc_20540 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : ∀ v ∈ N, ∃ e : W.M.F, admissible_parameter e ∧
      z v = prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim (fun π => projective_residue_weight S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) v)
        (fun i => sum_filtration_increments S n (σ • d i) (F i))) ⊞₂ e)
    (v₀ : ZMod p) (hv₀ : (v₀ : OnePoint (ZMod p)) ∉ N)
    (hz₀ : ∃ e : W.M.F, admissible_parameter e ∧
      z v₀ = prime_power_fiber_scaling_finset_sum Finset.univ (fun π => projective_residue_weight S n (pri_103 n fun _ => lo) 0 (E₁ π) (E₂ π) v₀) ⊞₂ e)
    (s : OnePoint (ZMod p)) (hs : s ∉ insert (v₀ : OnePoint (ZMod p)) N)
    (h_loc_3445 : 8 * √(n : ℝ) * isi_100 (real_place_factor p (insert (v₀ : OnePoint (ZMod p)) N) z s) ≤ p) :
    N.card * σ * (∑ π, prime_power_comparison p n (a π) (c π) + ∑ i, sum_100 p n (d i) (d i)) - ∑ π, prime_power_weight_bound_1 p n (a π) (c π) +
        lo * ∑ π, paired_integrals_eq_diagonal p n (a π) - 2 * Fintype.card Pl ≤
      matrix_family_bilinear_form (real_place_factor p (insert (v₀ : OnePoint (ZMod p)) N) z s)
        (prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim (fun π => projective_residue_weight S n (a π) (c π) (E₁ π) (E₂ π) s)
          (fun i => sum_filtration_increments S n (d i) (F i)))) := by
  classical
  have hT : Loc fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)) := hE.1
  obtain ⟨hme_110, h_arg_10523, h_loc_10636⟩ := (uniform_pair_iff (E := fun o π => E₁ π o)
    (E' := exi_114 (fun o π => E₂ π o) fun o i => F i o)).1 hE
  have h_loc_2730 : siegel_uniformization_1 fun o π => E₂ π o := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_arg_10523
  have h_ne_zero_1173 : siegel_uniformization_1 fun o i => F i o := FiniteMeasureModels.uniformization_right h_arg_10523
  have hAB : siegel_uniformization_1 (exi_114 (fun o π => E₁ π o) fun o π => E₂ π o) :=
    uniform_pair_iff.2 ⟨hme_110, h_loc_2730, h_loc_10636.mono (FiniteMeasureModels.random_variable_relation_refl _) (FiniteMeasureModels.observable_relation_prime_power_zero_one _ _)⟩
  have dedekind_valuation_condition_1 : ∀ π, siegel_uniformization_1 (exi_114 (E₁ π) (E₂ π)) := fun π => uniform_pair_eval hAB π
  have matrix_inv_and_det_derivative_formulas : ∀ i, siegel_uniformization_1 (F i) := fun i => siegel_uniformization_apply_1 h_ne_zero_1173 i
  have h_loc_17757 : ∀ π, observable_relation (exi_114 (E₁ π) (E₂ π))
      (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o))) := by
    intro π ω ω' h
    simp only [Prod.mk.injEq] at h
    show (E₁ π ω, E₂ π ω) = (E₁ π ω', E₂ π ω')
    rw [show E₁ π ω = E₁ π ω' from congrFun h.1 π, show E₂ π ω = E₂ π ω' from congrFun h.2.1 π]
  have h_loc_4291 : ∀ i, observable_relation (F i) (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o))) := by
    intro i ω ω' h
    simp only [Prod.mk.injEq] at h
    exact congrFun h.2.2 i
  have h_loc_8439 : nonnegative_function_family_bound n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have hbl : nonnegative_function_family_bound n (pri_103 n fun _ => lo) := PrimeIntegrals_2.PrimeDensity_2.nonnegative_prime_projection_const n lo
  have aut_fixes_algebra_map : ∀ (v : OnePoint (ZMod p)) j, bou_100 (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)))
      (Sum.elim (fun π => projective_residue_weight S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) v)
        (fun i => sum_filtration_increments S n (σ • d i) (F i)) j) := by
    intro v j
    rcases j with π | i
    · exact bounded_parameter_of_trace_relation S (com_125.PrimeMeasureEstimates_2.family_bound_smul_1 σ (ha π)) (com_125.PrimeMeasureEstimates_2.family_bound_smul_1 σ (hc π)) (dedekind_valuation_condition_1 π)
        (h_loc_17757 π) v
    · exact (com_125.PrimeMeasureEstimates_2.bounded_sum_filtration_increments S (com_125.PrimeMeasureEstimates_2.family_bound_smul_1 σ (hd i)) (matrix_inv_and_det_derivative_formulas i)).mono (h_loc_4291 i)
  have automorphism_fixes_generators : ∀ π, bou_100 (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)))
      (projective_residue_weight S n (pri_103 n fun _ => lo) 0 (E₁ π) (E₂ π) (v₀ : OnePoint (ZMod p))) :=
    fun π => bounded_parameter_of_trace_relation S hbl h_loc_8439 (dedekind_valuation_condition_1 π) (h_loc_17757 π) _
  have energy_gap_le_perturbed_norm_sq : ∀ π, (N.card : ℝ) * σ * prime_power_comparison p n (a π) (c π) - prime_power_weight_bound_1 p n (a π) (c π) +
      lo * paired_integrals_eq_diagonal p n (a π) - 2 ≤
      matrix_family_bilinear_form (real_place_factor p (insert (v₀ : OnePoint (ZMod p)) N) z s) (projective_residue_weight S n (a π) (c π) (E₁ π) (E₂ π) s) := by
    intro π
    refine bounded_profile_interval_estimate S hW (ha π) (hc π) (hac π) (harnack_imaginary_part π) hlo hlh hhi (hsupp π) (dedekind_valuation_condition_1 π) N
      hσ hp z ?_ v₀ hv₀ ?_ s h_loc_3445
    · intro v wed_100 η' mat_106
      obtain ⟨e, he, h_le_5623⟩ := hz v wed_100
      rw [h_le_5623]
      exact local_bounded_family_estimate hT η' mat_106 _ _ (aut_fixes_algebra_map v) (Sum.inl π) he
    · intro η' mat_106
      obtain ⟨e, he, h_le_5623⟩ := hz₀
      rw [h_le_5623]
      exact local_bounded_family_estimate hT η' mat_106 _ _ automorphism_fixes_generators π he
  have idle : ∀ i, (N.card : ℝ) * σ * sum_100 p n (d i) (d i) ≤
      matrix_family_bilinear_form (real_place_factor p (insert (v₀ : OnePoint (ZMod p)) N) z s) (sum_filtration_increments S n (d i) (F i)) := by
    intro i
    have hu : admissible_parameter (sum_filtration_increments S n (d i) (F i)) :=
      bou_100.parameter_condition_of_local (com_125.PrimeMeasureEstimates_2.bounded_sum_filtration_increments S (hd i) (matrix_inv_and_det_derivative_formulas i)) (matrix_inv_and_det_derivative_formulas i).1
    have hsum := pairing_le_real_place_factor (insert (v₀ : OnePoint (ZMod p)) N) z (sum_filtration_increments S n (d i) (F i)) s
    rw [Finset.sum_insert hv₀] at hsum
    have hpos : ∀ {a' : ℕ → ℝ → ℝ≥0} {E : characteristic_locus → ZMod (p ^ n)}, nonnegative_function_family_bound n a' → siegel_uniformization_1 E →
        0 ≤ matrix_family_bilinear_form (sum_filtration_increments S n (d i) (F i)) (sum_filtration_increments S n a' E) := fun ha' hle_121 => by
      rw [MetricCone.matrix_family_pairing_comm]
      exact pairing_increments_nonneg S ha' hle_121 hu
    have h_loc_17868 : ∀ {a' c' : ℕ → ℝ → ℝ≥0}, nonnegative_function_family_bound n a' → nonnegative_function_family_bound n c' → ∀ v π,
        0 ≤ matrix_family_bilinear_form (sum_filtration_increments S n (d i) (F i)) (projective_residue_weight S n a' c' (E₁ π) (E₂ π) v) := by
      intro a' c' ha' hc' v π
      obtain ⟨hle_119, -, -⟩ := uniformization_projective_transform (p := p) (dedekind_valuation_condition_1 π) v
      have h1 := MetricCone.pairing_box_add_of_opposite (sum_filtration_increments S n (d i) (F i)) (sum_filtration_increments S n a' (projective_linear_combination (E₁ π) (E₂ π) v))
        (sum_filtration_increments S n c' (projective_cases (E₁ π) (E₂ π) v))
      have h2 := hpos ha' (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hle_119)
      have h3 := hpos hc' (FiniteMeasureModels.uniformization_right hle_119)
      exact le_trans (by linarith) h1
    have ind_103 : ∀ w ∈ N, (σ : ℝ) * sum_100 p n (d i) (d i) ≤ matrix_family_bilinear_form (z w) (sum_filtration_increments S n (d i) (F i)) := by
      intro w hw
      obtain ⟨e, he, h_le_5623⟩ := hz w hw
      rw [h_le_5623, MetricCone.matrix_family_pairing_comm]
      have h1 := MetricCone.pairing_box_add_of_opposite (sum_filtration_increments S n (d i) (F i)) (prime_power_fiber_scaling_finset_sum Finset.univ
        (Sum.elim (fun π => projective_residue_weight S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) w)
          (fun i => sum_filtration_increments S n (σ • d i) (F i)))) e
      have h2 := Ari_102.PrimeLocalAnalysis.sum_bilinear_form_le (sum_filtration_increments S n (d i) (F i)) Finset.univ
        (Sum.elim (fun π => projective_residue_weight S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) w)
          (fun i => sum_filtration_increments S n (σ • d i) (F i)))
      rw [Fintype.sum_sum_type] at h2
      simp only [Sum.elim_inl, Sum.elim_inr] at h2
      have h3 : 0 ≤ matrix_family_bilinear_form (sum_filtration_increments S n (d i) (F i)) e := pairing_increments_nonneg S (hd i) (matrix_inv_and_det_derivative_formulas i) he
      have h4 : 0 ≤ ∑ π, matrix_family_bilinear_form (sum_filtration_increments S n (d i) (F i)) (projective_residue_weight S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) w) :=
        Finset.sum_nonneg fun π _ =>
          h_loc_17868 (com_125.PrimeMeasureEstimates_2.family_bound_smul_1 σ (ha π)) (com_125.PrimeMeasureEstimates_2.family_bound_smul_1 σ (hc π)) w π
      have h5 : matrix_family_bilinear_form (sum_filtration_increments S n (d i) (F i)) (sum_filtration_increments S n (σ • d i) (F i)) ≤
          ∑ i', matrix_family_bilinear_form (sum_filtration_increments S n (d i) (F i)) (sum_filtration_increments S n (σ • d i') (F i')) :=
        Finset.single_le_sum (f := fun i' => matrix_family_bilinear_form (sum_filtration_increments S n (d i) (F i)) (sum_filtration_increments S n (σ • d i') (F i')))
          (fun i' _ => hpos (com_125.PrimeMeasureEstimates_2.family_bound_smul_1 σ (hd i')) (matrix_inv_and_det_derivative_formulas i')) (Finset.mem_univ i)
      have abv_100 : matrix_family_bilinear_form (sum_filtration_increments S n (d i) (F i)) (sum_filtration_increments S n (σ • d i) (F i)) = σ * sum_100 p n (d i) (d i) := by
        rw [sum_filtration_increments_smul S (hd i) σ (matrix_inv_and_det_derivative_formulas i), MetricCone.matrix_family_bilinear_form_smul_right, bilinear_sum_filtration_increments S (hd i) (hd i) (matrix_inv_and_det_derivative_formulas i)]
      linarith
    have ring_hom_ext_of_surjective_mod : 0 ≤ matrix_family_bilinear_form (z v₀) (sum_filtration_increments S n (d i) (F i)) := by
      obtain ⟨e, he, h_le_5623⟩ := hz₀
      rw [h_le_5623, MetricCone.matrix_family_pairing_comm]
      have h1 := MetricCone.pairing_box_add_of_opposite (sum_filtration_increments S n (d i) (F i)) (prime_power_fiber_scaling_finset_sum Finset.univ
        (fun π => projective_residue_weight S n (pri_103 n fun _ => lo) 0 (E₁ π) (E₂ π) (v₀ : OnePoint (ZMod p)))) e
      have h2 := Ari_102.PrimeLocalAnalysis.sum_bilinear_form_le (sum_filtration_increments S n (d i) (F i)) Finset.univ
        (fun π => projective_residue_weight S n (pri_103 n fun _ => lo) 0 (E₁ π) (E₂ π) (v₀ : OnePoint (ZMod p)))
      have h3 : 0 ≤ matrix_family_bilinear_form (sum_filtration_increments S n (d i) (F i)) e := pairing_increments_nonneg S (hd i) (matrix_inv_and_det_derivative_formulas i) he
      have h4 : 0 ≤ ∑ π, matrix_family_bilinear_form (sum_filtration_increments S n (d i) (F i))
          (projective_residue_weight S n (pri_103 n fun _ => lo) 0 (E₁ π) (E₂ π) (v₀ : OnePoint (ZMod p))) :=
        Finset.sum_nonneg fun π _ => h_loc_17868 hbl h_loc_8439 _ π
      linarith
    have hN := Finset.sum_le_sum ind_103
    rw [Finset.sum_const, nsmul_eq_mul] at hN
    linarith
  have h_loc_3471 := Ari_102.PrimeLocalAnalysis.sum_bilinear_form_le (real_place_factor p (insert (v₀ : OnePoint (ZMod p)) N) z s) Finset.univ
    (Sum.elim (fun π => projective_residue_weight S n (a π) (c π) (E₁ π) (E₂ π) s) (fun i => sum_filtration_increments S n (d i) (F i)))
  rw [Fintype.sum_sum_type] at h_loc_3471
  simp only [Sum.elim_inl, Sum.elim_inr] at h_loc_3471
  have hP := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => energy_gap_le_perturbed_norm_sq π
  have hI := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => idle i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hP hI
  linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeFamilyBounds
