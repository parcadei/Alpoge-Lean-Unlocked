module
public import P.ValuationSequenceOfPositiveDepth_M53224
import P.PeriodIsogenySplit_M25638

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition

open EquivariantCone

namespace ValuedEquivariantCone
variable {R : UltrafilterScale} {a b c : ℕ → ℕ} (W : ValuedEquivariantCone R a b c)
theorem eventual_coordinate_separation (hn : 0 < R.n) {𝔭 : PadicComplexValuation} (h : 𝔭.AffineRelationSystem R) (hd : 0 < 𝔭.depth R) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → prime_residue_family} {z} (int_109 : R.prime_residue_bounds Z z) {α γ : σ} (eva_108 : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (𝔭.u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.max_valuation_eq_pow_mul_max_valuation fun i => z α i + Real.log (𝔭.u i)) (w : σ × Fin R.n → ℝ≥0)
    (hw : weight_vector_condition (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.gram_form_eq_quadratic_of_sum (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  have hP := FiniteAverages_3.prime_residue_log_separation int_109 eva_108 h.1 hd h1 h2
  cases 𝔭 with
  | fin u => exact FiniteAverages_3.weighted_sequence_pair_bound W hn h int_109 eva_108 hP hw
  | inf u => exact FiniteAverages_3.weighted_sequence_residue_bound W hn h int_109 eva_108 hP hw

private theorem valuation_condition_log_gap {u : ℕ → ℕ} {w y : ℕ → ℝ} (hw : R.max_valuation_eq_pow_mul_max_valuation w) (hy : R.max_valuation_eq_pow_mul_max_valuation y)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), y i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    R.max_valuation_eq_pow_mul_max_valuation (fun i => y i + 2 * Real.log (R.J i)) ∧
      R.max_valuation_eq_pow_mul_max_valuation (fun i => y i + 2 * Real.log (R.J i) + Real.log (u i)) ∧
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (y i + 2 * Real.log (R.J i)) ≤ Real.exp (w i)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (y i) ≤ Real.exp (w i) := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i ∧ 0 ≤ Real.log (R.J i) ∧ 0 < (u i : ℝ) ∧
      0 ≤ Real.log (u i) ∧ y i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i := by
    filter_upwards [UltrafilterScale.index_tendsto_at_top.eventually_ge_atTop 1, hu, h2] with i hJi hui h2i
    have hu1 : (1 : ℝ) ≤ u i := by exact_mod_cast le_trans (by norm_num) hui
    exact ⟨by linarith, Real.log_nonneg hJi, by linarith, Real.log_nonneg hu1, h2i⟩
  refine ⟨FiniteAverages_3.valuation_condition_squeeze hw hy ?_, FiniteAverages_3.valuation_condition_squeeze hw hy ?_, ?_, ?_⟩
  · filter_upwards [hb] with i ⟨_, hl, _, hl', h⟩
    constructor <;> linarith
  · filter_upwards [hb] with i ⟨_, hl, _, hl', h⟩
    constructor <;> linarith
  · filter_upwards [hb] with i ⟨h_loc_16021, hl, _, hl', h⟩
    rw [← Real.exp_log h_loc_16021, ← Real.exp_add, Real.exp_log h_loc_16021]
    exact Real.exp_le_exp.mpr (by linarith)
  · filter_upwards [hb] with i ⟨h_loc_16021, hl, hu0, hl', h⟩
    have e : R.J i * u i * Real.exp (y i) = Real.exp (Real.log (R.J i) + Real.log (u i) + y i) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log h_loc_16021, Real.exp_log hu0]
    exact e ▸ Real.exp_le_exp.mpr (by linarith)

private theorem finite_count_one : R.finite_family_count_condition (1 : prime_measure_index_1) := ⟨0, Eventually.of_forall fun i => by simp⟩

private theorem prime_residue_bound_distinct_indices (hn : 0 < R.n) {u : ℕ → ℕ} (h : (PadicComplexValuation.fin u).AffineRelationSystem R)
    (hd : 0 < (PadicComplexValuation.fin u).depth R) {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → prime_residue_family}
    {v : ι → ℕ → ℝ} (hV : R.prime_residue_bounds V v) {α γ ξ : ι} (hαγ : α ≠ γ) (h_arg_9495 : α ≠ ξ) (h_arg_9417 : ξ ≠ γ)
    (hξ : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ v γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), v γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ v α i)
    (y : ι × Fin R.n → ℝ≥0) (hI : weight_vector_condition (fun j => y (α, j)) fun j => y (γ, j))
    (hy : ∀ j, y (ξ, j) = y (α, j)) :
    W.ν (.fin u) (W.K (Function.update V α (V α + algebraic_relation_of_cofinite_specializations u • V γ)) y) = W.ν (.fin u) (W.K V y) := by
  obtain ⟨-, -, h_loc_19144, h_arg_8816⟩ := valuation_condition_log_gap (u := u) (hV.2.1 α) (hV.2.1 γ) h.1 h2
  have h_loc_24173 : R.max_valuation_eq_pow_mul_max_valuation fun i => v ξ i + Real.log (u i) :=
    FiniteAverages_3.valuation_condition_squeeze (hV.2.1 α) (hV.2.1 γ) (by
      filter_upwards [hξ, h2, UltrafilterScale.index_tendsto_at_top.eventually_ge_atTop 1, h.1] with i h_mem_2142 h2i hJi hui
      have := Real.log_nonneg hJi
      have := Real.log_nonneg (show (1 : ℝ) ≤ u i by exact_mod_cast le_trans (by norm_num) hui)
      constructor <;> linarith)
  have h_loc_7251 : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i) ∧
      Real.log ((PadicComplexValuation.fin u).u i) + Real.log (R.J i) ≤ v γ i := hξ.and h1
  have h_loc_8406 : weight_vector_condition (fun j => y (ξ, j)) fun j => y (γ, j) := by simpa only [hy] using hI
  have h_loc_9611 : ∀ l, norm_kronecker_eq_mul (fun j => y (α, j)) l ≤ norm_kronecker_eq_mul (fun j => y (ξ, j)) l := fun l => by
    simp only [hy, le_refl]
  have eva_108 : ∀ᶠ i in (R.U : Filter ℕ), (1 : prime_measure_index_1) i ≠ 0 := Eventually.of_forall fun i => one_ne_zero
  set V₂ := Function.update V α (V α + algebraic_relation_of_cofinite_specializations u • V γ) with h_arg_10166
  set V₁ := Function.update V α (V α + (-1 : prime_measure_index_1) • V ξ) with h_arg_2075
  have hV₂ : R.prime_residue_bounds V₂ v :=
    FiniteAverages_3.prime_residue_bounds_update hV hαγ (by filter_upwards [h_arg_8816] with i hi; simpa [algebraic_relation_of_cofinite_specializations] using hi)
  have hV₁ : R.prime_residue_bounds V₁ v :=
    FiniteAverages_3.prime_residue_bounds_update hV h_arg_9495 (by filter_upwards [h_loc_19144, hξ] with i hi h_mem_2142; simpa [h_mem_2142] using hi)
  have h_loc_13405 : V₂ ξ = V ξ := Function.update_of_ne h_arg_9495.symm _ _
  have h_loc_4169 : V₂ γ = V γ := Function.update_of_ne hαγ.symm _ _
  have h_loc_23235 : V₁ ξ = V ξ := Function.update_of_ne h_arg_9495.symm _ _
  have h_loc_3108 : V₁ γ = V γ := Function.update_of_ne hαγ.symm _ _
  have decode_assignment := eventual_coordinate_separation W hn h hd hV₂ h_arg_9417 h_loc_7251 h_loc_24173 y h_loc_8406
  have indexed_polynomial_row := eventual_coordinate_separation W hn h hd hV₁ h_arg_9417 h_loc_7251 h_loc_24173 y h_loc_8406
  set V₃ := Function.update V₁ ξ ((PadicComplexValuation.fin u).gram_form_eq_quadratic_of_sum (V₁ ξ) (V₁ γ)) with h_arg_6062
  have h_loc_4493 : Inv_100 R V₃ := by
    have hs : R.locus_weight_bound (V₁ ξ + algebraic_relation_of_cofinite_specializations u • V₁ γ) fun i => v γ i + Real.log (u i) :=
      UltrafilterScale.WeightedSequenceRelations.weighted_bound_of_sequence_relations (FiniteAverages_3.prime_residue_log_separation hV₁ h_arg_9417 h.1 hd h_loc_7251 h_loc_24173) ()
    have := Inv_100.finite_polynomial_system_estimate (Inv_100.invariant_siegel_family_of_specialization hV₁) h_arg_9417 finite_count_one eva_108 ⟨_, by rw [one_smul]; exact hs⟩
    rwa [one_smul] at this
  have hsum : (V α + (-1 : prime_measure_index_1) • V ξ) + (V ξ + algebraic_relation_of_cofinite_specializations u • V γ) = V α + algebraic_relation_of_cofinite_specializations u • V γ := by
    funext i ω
    change (V α i ω + (-1 : ℤ) * V ξ i ω) + (V ξ i ω + (u i : ℤ) * V γ i ω) =
      V α i ω + (u i : ℤ) * V γ i ω
    ring
  have h_loc_1797 : V₃ α + V₃ ξ = V₂ α := by
    rw [h_arg_6062, Function.update_self, Function.update_of_ne h_arg_9495, h_loc_23235, h_loc_3108, h_arg_2075, Function.update_self,
      h_arg_10166, Function.update_self]
    exact hsum
  have E2 := W.toEquivariantCone.distinct_residue_family_estimate V₃ α ξ 1 1 y h_arg_9495 h_loc_4493.1 h_loc_4493.2 finite_count_one finite_count_one eva_108
    ⟨v α, by rw [one_smul, one_smul, h_loc_1797]; exact hV₂.specialization_add_smul α⟩ h_loc_9611
  have key : Function.update V₃ α ((1 : prime_measure_index_1) • V₃ α + (1 : prime_measure_index_1) • V₃ ξ) =
      Function.update V₂ ξ ((PadicComplexValuation.fin u).gram_form_eq_quadratic_of_sum (V₂ ξ) (V₂ γ)) := by
    rw [one_smul, one_smul, h_loc_1797, h_loc_13405, h_loc_4169]
    funext β
    by_cases hβα : β = α
    · subst hβα; simp [Function.update_of_ne h_arg_9495]
    · by_cases h_arg_9620 : β = ξ
      · subst h_arg_9620; simp [V₃, h_loc_23235, h_loc_3108, Function.update_of_ne h_arg_9495.symm]
      · simp [V₃, V₁, V₂, Function.update_of_ne h_arg_9620, Function.update_of_ne hβα]
  have finitary_prime_condition : W.K V₁ y = W.K V y := by
    have := W.toEquivariantCone.distinct_residue_family_estimate V α ξ 1 (-1) y h_arg_9495 (Inv_100.invariant_siegel_family_of_specialization hV).1 (Inv_100.invariant_siegel_family_of_specialization hV).2
      finite_count_one ⟨0, Eventually.of_forall fun i => by simp⟩ eva_108
      ⟨v α, by have := hV₁.specialization_add_smul α; rwa [h_arg_2075, Function.update_self, ← one_smul prime_measure_index_1 (V α)] at this⟩ h_loc_9611
    rwa [one_smul] at this
  rw [← decode_assignment, ← key, E2, indexed_polynomial_row, finitary_prime_condition]

theorem finite_place_weight_comparison (hn : 0 < R.n) {u : ℕ → ℕ} (h : (PadicComplexValuation.fin u).AffineRelationSystem R) (hd : 0 < (PadicComplexValuation.fin u).depth R) {w w' : ℕ → ℝ}
    (hw : R.max_valuation_eq_pow_mul_max_valuation w) (hw' : R.max_valuation_eq_pow_mul_max_valuation w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toEquivariantCone.SiegelGeneratorStep (.fin u) Set.univ w w' := by
  obtain ⟨hx, -, -, h_arg_8816⟩ := valuation_condition_log_gap (u := u) hw hw' h.1 h2
  intro σ _ _ Z z α γ y eva_108 int_109 h_loc_6159 h_loc_20654 _ hI
  subst h_loc_6159 h_loc_20654
  change W.ν (.fin u) (W.K (Function.update Z α (Z α + algebraic_relation_of_cofinite_specializations u • Z γ)) y) = W.ν (.fin u) (W.K Z y)
  refine dist_le_zero.mp (EquivariantCone.exists_invariant_siegel_families W.toEquivariantCone h _ _ 0
    (Real.sqrt (∑ j : Fin R.n, ∑ j' : Fin R.n,
      (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ))) fun m => ?_)
  obtain ⟨X, -, -, ring_hom_ext_of_surjective_mod⟩ := UltrafilterScale.exists_residue_family_realization (τ := Fin m) int_109.1
    (w := fun _ i => z γ i + 2 * Real.log (R.J i)) fun _ => hx
  have hV := ring_hom_ext_of_surjective_mod (fun β _ v => v β) z int_109
  have hαγ : (Sum.inl α : σ ⊕ Fin m) ≠ Sum.inl γ := fun e => eva_108 (Sum.inl_injective e)
  set V' := Function.update (Sum.elim Z X) (Sum.inl α)
    (Sum.elim Z X (Sum.inl α) + algebraic_relation_of_cofinite_specializations u • Sum.elim Z X (Sum.inl γ)) with h_arg_12536
  have hV' : R.prime_residue_bounds V' _ :=
    FiniteAverages_3.prime_residue_bounds_update hV hαγ (by filter_upwards [h_arg_8816] with i hi; simpa [algebraic_relation_of_cofinite_specializations] using hi)
  have hF := Inv_100.invariant_siegel_family_of_specialization hV
  have hF' := Inv_100.invariant_siegel_family_of_specialization hV'
  set A : (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun p => Sum.elim (fun β => y (β, p.2)) (fun _ => 0) p.1
  set B : Fin m → (σ ⊕ Fin m) × Fin R.n → ℝ≥0 :=
    fun l p => if p.1 = Sum.inr l then y (α, p.2) else 0 with h_arg_4920
  have hA : ∀ {Y : σ ⊕ Fin m → prime_residue_family}, Inv_100 R Y → W.K Y A = W.K (Y ∘ Sum.inl) y := fun hY => by
    rw [W.toEquivariantCone.restrict_weights_to_embedding _ Function.Embedding.inl A hY.1 hY.2 (by
      rintro ⟨β | l, j⟩ hβ
      · exact absurd ⟨β, rfl⟩ hβ
      · rfl)]
    rfl
  have h_loc_13920 : V' ∘ Sum.inl = Function.update Z α (Z α + algebraic_relation_of_cofinite_specializations u • Z γ) := by
    funext β
    rw [h_arg_12536, Function.comp_apply]
    by_cases hβ : β = α
    · subst hβ
      rw [Function.update_self, Function.update_self]
      rfl
    · rw [Function.update_of_ne fun e => hβ (Sum.inl_injective e), Function.update_of_ne hβ]
      rfl
  have hip : ∀ l l', matrix_family_bilinear_form (W.K V' (B l)) (W.K V' (B l')) = if l = l' then
      ∑ j : Fin R.n, ∑ j' : Fin R.n, (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ)
      else 0 := fun l l' => by
    rw [EquivariantCone.bilinear_form_eq_sum_min W.toEquivariantCone hF']
    split_ifs with hl
    · subst hl
      rw [Finset.sum_eq_single (Sum.inr l) (fun δ _ hδ => by simp [B, hδ]) (by simp)]
      simp [B]
    · refine Finset.sum_eq_zero fun δ _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
      by_cases hδ : δ = Sum.inr l
      · subst hδ; simp [B, hl]
      · simp [B, hδ]
  refine ⟨σ ⊕ Fin m, inferInstance, V', Sum.elim Z X, A, A, B, B, hF', hF,
    valuation_sequence_of_positive_depth W hn h hd V' _ hV' fun _ => Set.mem_univ _,
    valuation_sequence_of_positive_depth W hn h hd _ _ hV fun _ => Set.mem_univ _,
    by rw [hA hF', h_loc_13920], by rw [hA hF]; rfl, fun l => ?_, fun l => ?_, fun l l' hll' => ?_, fun l => ?_⟩
  ·
    refine EquivariantCone.kernel_congr_on_support W.toEquivariantCone hF' hF (B l) ?_
    rintro β ⟨j, hj⟩
    have hβ : β = Sum.inr l := by
      by_contra hβ
      simp [B, hβ] at hj
    rw [hβ, h_arg_12536, Function.update_of_ne Sum.inr_ne_inl]
  · have hsq := hip l l
    rw [ite_eq_left rfl, ← MetricConeWithPairing.norm_sq_eq_step_sum] at hsq
    rw [← hsq, Real.sqrt_sq dist_nonneg]
  · change matrix_family_bilinear_form _ _ = 0
    rw [hip, ite_eq_right hll']
  · rw [h_arg_12536, prime_residue_bound_distinct_indices W hn h hd hV hαγ Sum.inl_ne_inr Sum.inr_ne_inl (ξ := Sum.inr l)
      (Eventually.of_forall fun i => rfl) h1 h2 _ (by simpa [A, B] using hI) (fun j => by simp [A, B]),
      dist_self]
end ValuedEquivariantCone

end Ari_102.number_field_zeta_condition
