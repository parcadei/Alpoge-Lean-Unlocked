module

public import P.ValuationSequenceOfPositiveDepth_M53224
import P.PeriodIsogenySplit_M25638

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition

open EquivariantCone

private theorem valuation_condition_log_gap {R : UltrafilterScale} {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (hw : R.max_valuation_eq_pow_mul_max_valuation w) (hw' : R.max_valuation_eq_pow_mul_max_valuation w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    R.max_valuation_eq_pow_mul_max_valuation (fun i => w' i + 2 * Real.log (R.J i)) ∧
      R.max_valuation_eq_pow_mul_max_valuation (fun i => w' i + 2 * Real.log (R.J i) + Real.log (u i)) ∧
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (w' i + 2 * Real.log (R.J i)) ≤ Real.exp (w i)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  have blo_104 := (UltrafilterScale.index_tendsto_at_top (R := R)).eventually_ge_atTop 1
  have exists_valuation_unit_family : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) ∧ 0 ≤ Real.log (u i) :=
    blo_104.mono fun i hi => ⟨Real.log_nonneg hi, Real.log_natCast_nonneg _⟩
  refine ⟨FiniteAverages_3.valuation_condition_squeeze hw hw' ?_, FiniteAverages_3.valuation_condition_squeeze hw hw' ?_, ?_, ?_⟩
  · filter_upwards [exists_valuation_unit_family, h2] with i h₀ h₂ using ⟨by linarith, by linarith⟩
  · filter_upwards [exists_valuation_unit_family, h2] with i h₀ h₂ using ⟨by linarith, by linarith⟩
  · filter_upwards [blo_104, exists_valuation_unit_family, h2] with i h₁ h₀ h₂
    nth_rw 1 [← Real.exp_log (one_pos.trans_le h₁)]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · filter_upwards [blo_104, hu, exists_valuation_unit_family, h2] with i h₁ hu h₀ h₂
    rw [← Real.exp_log (one_pos.trans_le h₁), ← Real.exp_log (x := u i) (by positivity), ← Real.exp_add,
      ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)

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

private theorem prime_residue_bound_distinct_indices (hn : 0 < R.n) {u : ℕ → ℕ} (h : (PadicComplexValuation.fin u).AffineRelationSystem R) (hd : 0 < (PadicComplexValuation.fin u).depth R) {σ : Type}
    [Fintype σ] [DecidableEq σ] {V : σ → prime_residue_family} {v} (hV : R.prime_residue_bounds V v) {α γ ξ : σ} (indices_ne : α ≠ γ) (h_arg_2256 : α ≠ ξ)
    (h_arg_10721 : ξ ≠ γ) (hξ : v ξ = fun i => v γ i + 2 * Real.log (R.J i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ v γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), v γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ v α i)
    {w : σ × Fin R.n → ℝ≥0} (hw : weight_vector_condition (fun j => w (α, j)) fun j => w (γ, j)) (sta_101 : ∀ j, w (ξ, j) = w (α, j)) :
    W.ν (.fin u) (W.K (Function.update V α (V α + algebraic_relation_of_cofinite_specializations u • V γ)) w) = W.ν (.fin u) (W.K V w) := by
  obtain ⟨-, h_arg_2888, h_arg_5000, h_arg_3312⟩ := valuation_condition_log_gap (u := u) h.1 (hV.2.1 α) (hV.2.1 γ) h2
  have hx : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ v γ i := h1.mono fun i hi => ⟨congrFun hξ i, hi⟩
  have h_loc_17191 : R.max_valuation_eq_pow_mul_max_valuation fun i => v ξ i + Real.log (u i) := by rwa [hξ]
  have hw' : weight_vector_condition (fun j => w (ξ, j)) fun j => w (γ, j) := by simpa only [sta_101] using hw
  have levels : ∀ l, norm_kronecker_eq_mul (fun j => w (α, j)) l ≤ norm_kronecker_eq_mul (fun j => w (ξ, j)) l := fun l => by simp only [sta_101, le_rfl]
  have one : ∀ᶠ i in (R.U : Filter ℕ), (1 : prime_measure_index_1) i ≠ 0 := by simp
  have h_loc_16002 := FiniteAverages_3.prime_residue_bounds_update hV h_arg_2256 (χ := -1) (by simpa [hξ] using h_arg_5000)
  have h_loc_16071 := FiniteAverages_3.prime_residue_bounds_update hV indices_ne (χ := algebraic_relation_of_cofinite_specializations u) (by simpa using h_arg_3312)
  set V₁ := Function.update V α (V α + (-1 : prime_measure_index_1) • V ξ) with hV₁
  set V₂ := Function.update V α (V α + algebraic_relation_of_cofinite_specializations u • V γ) with hV₂
  have size₁ : R.locus_weight_bound ((1 : prime_measure_index_1) • V α + (-1 : prime_measure_index_1) • V ξ) (v α) := by simpa [hV₁] using h_loc_16002.specialization_add_smul α
  have size₂ : R.locus_weight_bound (V α + algebraic_relation_of_cofinite_specializations u • V γ) (v α) := by simpa [hV₂] using h_loc_16071.specialization_add_smul α
  have pro_100 := (Inv_100.invariant_siegel_family_of_specialization h_loc_16002).finite_polynomial_system_estimate h_arg_10721 (β := 1) (χ := algebraic_relation_of_cofinite_specializations u) (UltrafilterScale.finite_family_count_const 1) one
    ⟨_, by simpa using (FiniteAverages_3.prime_residue_log_separation (u := u) h_loc_16002 h_arg_10721 h.1 hd hx h_loc_17191).weighted_bound_of_sequence_relations ()⟩
  rw [one_smul] at pro_100
  set V₃ := Function.update V₁ ξ (V₁ ξ + algebraic_relation_of_cofinite_specializations u • V₁ γ) with hV₃
  have sum : (1 : prime_measure_index_1) • V₃ α + (1 : prime_measure_index_1) • V₃ ξ = V α + algebraic_relation_of_cofinite_specializations u • V γ := by
    simp [hV₃, hV₁, h_arg_2256, h_arg_2256.symm, indices_ne.symm]
  have last : Function.update V₃ α (V α + algebraic_relation_of_cofinite_specializations u • V γ) = Function.update V₂ ξ (V₂ ξ + algebraic_relation_of_cofinite_specializations u • V₂ γ) := by
    simp [hV₃, hV₁, hV₂, h_arg_2256.symm, indices_ne.symm, Function.update_comm h_arg_2256]
  have h_loc_14469 := W.distinct_residue_family_estimate V α ξ 1 (-1) w h_arg_2256 (Inv_100.invariant_siegel_family_of_specialization hV).1 hV.residue_family_of_bounds (UltrafilterScale.finite_family_count_const 1)
    (UltrafilterScale.finite_family_count_const (-1)) one ⟨_, size₁⟩ levels
  have h_loc_19752 := W.distinct_residue_family_estimate V₃ α ξ 1 1 w h_arg_2256 pro_100.1 pro_100.2 (UltrafilterScale.finite_family_count_const 1) (UltrafilterScale.finite_family_count_const 1) one
    ⟨_, sum ▸ size₂⟩ levels
  rw [one_smul] at h_loc_14469
  rw [sum, last] at h_loc_19752
  calc W.ν (.fin u) (W.K V₂ w) = W.ν _ (W.K (Function.update V₂ ξ (V₂ ξ + algebraic_relation_of_cofinite_specializations u • V₂ γ)) w) :=
        (W.eventual_coordinate_separation hn h hd h_loc_16071 h_arg_10721 hx h_loc_17191 w hw').symm
    _ = W.ν _ (W.K V₃ w) := by rw [h_loc_19752]
    _ = W.ν _ (W.K V₁ w) := W.eventual_coordinate_separation hn h hd h_loc_16002 h_arg_10721 hx h_loc_17191 w hw'
    _ = W.ν _ (W.K V w) := by rw [h_loc_14469]

theorem finite_place_weight_comparison (hn : 0 < R.n) {u : ℕ → ℕ} (h : (PadicComplexValuation.fin u).AffineRelationSystem R) (hd : 0 < (PadicComplexValuation.fin u).depth R) {w w' : ℕ → ℝ}
    (hw : R.max_valuation_eq_pow_mul_max_valuation w) (hw' : R.max_valuation_eq_pow_mul_max_valuation w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toEquivariantCone.SiegelGeneratorStep (.fin u) Set.univ w w' := by
  intro σ _ _ Z z α γ y eva_108 int_109 hα hγ _ hy
  subst hα hγ
  obtain ⟨measure_condition_3, -, -, h_arg_3312⟩ := valuation_condition_log_gap (u := u) h.1 hw hw' h2
  refine dist_le_zero.1 (W.toEquivariantCone.exists_invariant_siegel_families h _ _ 0
    √(∑ j : Fin R.n, ∑ j' : Fin R.n, (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨X, -, -, hX⟩ := UltrafilterScale.exists_residue_family_realization int_109.1 (w := fun _ : Fin m => fun i => z γ i + 2 * Real.log (R.J i))
    fun _ => measure_condition_3
  have finite_index_condition_3 := hX (fun δ _ x => x δ) z int_109
  have h_loc_2387 := FiniteAverages_3.prime_residue_bounds_update finite_index_condition_3 (α := .inl α) (γ := .inl γ) (by simpa) (χ := algebraic_relation_of_cofinite_specializations u) (by simpa using h_arg_3312)
  set V := Sum.elim (fun δ i ω => Z δ i ω) X with hV
  set V' := Function.update V (.inl α) (V (.inl α) + algebraic_relation_of_cofinite_specializations u • V (.inl γ)) with hV'
  have pro_100 := Inv_100.invariant_siegel_family_of_specialization finite_index_condition_3
  have normalized_inverse_invariant_family := Inv_100.invariant_siegel_family_of_specialization h_loc_2387
  let A : (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun p => Sum.elim (fun δ => y (δ, p.2)) 0 p.1
  let B : Fin m → (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun l p => if p.1 = .inr l then y (α, p.2) else 0
  have h_loc_8220 : ∀ p : (σ ⊕ Fin m) × Fin R.n, p.1 ∉ Set.range (Function.Embedding.inl : σ ↪ σ ⊕ Fin m) → A p = 0 := by
    rintro ⟨δ | l, j⟩ hp
    exacts [absurd ⟨δ, rfl⟩ hp, rfl]
  have restrict : V' ∘ Function.Embedding.inl = Function.update Z α (Z α + algebraic_relation_of_cofinite_specializations u • Z γ) :=
    Function.update_comp_eq_of_injective _ Sum.inl_injective _ _
  refine ⟨σ ⊕ Fin m, inferInstance, V', V, A, A, B, B, normalized_inverse_invariant_family, pro_100, W.valuation_sequence_of_positive_depth hn h hd _ _ h_loc_2387 fun _ => trivial,
    W.valuation_sequence_of_positive_depth hn h hd _ _ finite_index_condition_3 fun _ => trivial, ?_, W.restrict_weights_to_embedding V _ A pro_100.1 pro_100.2 h_loc_8220, fun l => ?_, fun l => ?_,
    fun l l' hl => ?_, fun l => ?_⟩
  · rw [W.restrict_weights_to_embedding V' _ A normalized_inverse_invariant_family.1 normalized_inverse_invariant_family.2 h_loc_8220, restrict]
    rfl
  · rw [W.toEquivariantCone.kernel_single_coordinate normalized_inverse_invariant_family (.inr l) fun j => y (α, j), W.toEquivariantCone.kernel_single_coordinate pro_100 (.inr l) fun j => y (α, j)]
    simp [hV']
  · rw [W.toEquivariantCone.kernel_single_coordinate normalized_inverse_invariant_family (.inr l) fun j => y (α, j)]
    refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [MetricConeWithPairing.norm_sq_eq_step_sum, W.toEquivariantCone.bilinear_form_eq_sum_min (Inv_100.invariant_siegel_family_of_specialization (h_loc_2387.specialization_add_smul (.inr l))), Fintype.sum_unique]
  · refine (W.toEquivariantCone.bilinear_form_eq_sum_min normalized_inverse_invariant_family _ _).trans (Finset.sum_eq_zero fun δ _ => ?_)
    by_cases hδ : δ = .inr l
    · simp [B, hδ, hl]
    · simp [B, hδ]
  · refine (dist_eq_zero.2 (prime_residue_bound_distinct_indices W hn h hd finite_index_condition_3 (α := .inl α) (γ := .inl γ) (ξ := .inr l) (by simpa)
      (by simp) (by simp) rfl h1 h2 ?_ fun j => ?_)).le
    · simpa [A, B] using hy
    · simp [A, B]
end ValuedEquivariantCone

end Ari_102.number_field_zeta_condition
