module
public import P.DerivWeierstrassPPrime_M97123
public import P.FiniteSetCriterion_M42331
public import P.NumberFieldIntermediateFieldCriterion_M50582
public import P.RelativeDegreeFormula_M07783
public import P.IntermediateFieldCondition_M24541
public import P.ResidueMatrixFiberSmul_M39631
public import P.ComplexCastZmodVal_M36582
public import P.ExistsEigenvalueOfResidueFiber_M23026
public import P.AuxiliaryPolynomialCoeffFormula_M46885
public import P.NumberFieldExtensionCriterion_M85549
public import P.WeightedScaleLowerBound_M08922
public import P.LogExpEstimate_M29844

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1

open AbcStatement_1 Real Module Matrix Complex ArchimedeanEmbeddings ArchimedeanEmbeddings.relative_degree_bound_3
  ArchimedeanEmbeddings.relative_degree_condition_1 ArchimedeanEmbeddings.period_ratio_lattice_norm_bounds ArchimedeanEmbeddings.bounded_representative_same_line_stabilizer
  ArchimedeanEmbeddings.subfield_embedding_condition_1 ArchimedeanEmbeddings.relative_trace_condition
  ArchimedeanEmbeddings.field_compositum_condition_2 ArchimedeanEmbeddings.relative_norm_condition_1

private theorem compositum_relative_norm_transfer (h_arg_7605 : relative_degree_bound_3) (h_loc_667 : lattice_fourth_power_sum_by_cosets)
    (h_arg_5239 : number_field_extension_condition_12) (h_arg_1597 : relative_degree_condition_1) (polynomial_support_condition_holds_4 : period_ratio_lattice_norm_bounds)
    (h_loc_20957 : bounded_representative_same_line_stabilizer) (h_arg_8304 : subfield_embedding_condition_1) (hAlg : relative_trace_condition)
    (h_arg_5375 : field_compositum_condition_2) (h_le_7042 : dedekind_local_bound_condition) (h_loc_693 : relative_norm_condition_1)
    (h_loc_20711 : intermediate_field_arithmetic_condition_3) (h_arg_2371 : weierstrass_field_condition_1) (h_arg_7951 : weierstrass_height_condition_3) :
    prime_lt_residue_vector_norm_pow_four := by
  intro p _ L _ j Λ ν h_loc_10644 hν h_loc_19729 hp
  by_contra hM
  push Not at hM
  have hpp : p.Prime := Fact.out
  set l := eval_weighted_homogeneous_scale (finrank ℚ L) (ht j) p with hl
  have hh := h_le_7042 L j
  obtain ⟨hp3, exc_100⟩ := h_loc_693 p (finrank ℚ L) (ht j) hpp hh hp
  obtain ⟨finset_spec, ν₁, α, β, dif_105, hmax, eva_108, h_arg_7551⟩ := h_loc_20957 p ν hν
  rw [← h_arg_7551] at h_loc_19729
  obtain ⟨Λ', h1, h2, hmem, hdist, hIm⟩ := h_arg_1597 Λ p finset_spec ν₁ α β hpp dif_105
  obtain ⟨hτ, hω, -⟩ := h_arg_7951 p L j Λ _ l hp3 h_loc_10644 h_loc_19729 rfl
  have h_ne_zero_1223 : finset_spec ≠ 0 ∨ ν₁ ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at dif_105
    simp at dif_105
  obtain ⟨hN1, hN2⟩ := polynomial_support_condition_holds_4 Λ l (max finset_spec.natAbs ν₁.natAbs) finset_spec ν₁ h_loc_10644 exc_100 hτ (le_max_left _ _)
    (le_max_right _ _) h_ne_zero_1223
  have hnot : Λ'.ω₂ / 2 ∉ Λ'.lattice := Λ'.ω₂_div_two_notMem_lattice
  have hcos := h_arg_5239 h_arg_7605 h_loc_667 Λ Λ' p Λ'.ω₁ (Λ'.ω₂ / 2) hmem hdist hnot
  have hper : ∀ z, ∀ ω ∈ Λ.lattice, (6 * Λ.weierstrassP (z + ω) ^ 2 - Λ.g₂ / 2) =
      6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2 := by
    intro z ω hω
    rw [Λ.weierstrassP_add_coe z ⟨ω, hω⟩]
  have twisted_real_part_cosine_bound := h_arg_8304 Λ p finset_spec ν₁ α β (fun z => 6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2) hper
  obtain ⟨γ, hγ⟩ := hAlg p L j Λ ![(finset_spec : ZMod p), ν₁] ![(α : ZMod 2), β] eva_108 h_loc_19729
  have hsum : 6 * Λ'.weierstrassP (Λ'.ω₂ / 2) ^ 2 - Λ'.g₂ / 2 = ((γ : Algebraic_1) : ℂ) := by
    rw [hcos, hγ, ← twisted_real_part_cosine_bound, h1, h2]
  obtain ⟨h_ne_zero_207, h_loc_18716⟩ := h_arg_2371 Λ'
  have h_ne_zero_669 : γ ≠ 0 := by
    rintro rfl
    apply h_ne_zero_207
    rw [hsum]
    simp
  have hei_109 := h_arg_5375 h_arg_7951 p L j Λ _ _ γ hp3 h_loc_10644 h_loc_19729 hγ h_ne_zero_669
  have h_loc_968 : Λ.ω₁ ≠ 0 := by
    intro h0
    have := Λ.indep.ne_zero 0
    simp [h0] at this
  have hMp : max finset_spec.natAbs ν₁.natAbs ^ 4 ≤ p :=
    le_trans (Nat.pow_le_pow_left hmax 4) hM
  refine h_loc_20711 p (finrank ℚ L) (max finset_spec.natAbs ν₁.natAbs) (ht j) ‖((γ : Algebraic_1) : ℂ)‖ ‖Λ.ω₁‖
    ‖Λ'.ω₁‖ |(Λ.ω₂ / Λ.ω₁).im| (‖(finset_spec : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ^ 2) |(Λ'.ω₂ / Λ'.ω₁).im| hh hp hMp
    ?_ (norm_pos_iff.mpr h_loc_968) (abs_nonneg _) ?_ hIm hN2 (by simpa using hei_109) hω ?_ ?_
  · rw [norm_pos_iff]
    intro h0
    apply h_ne_zero_669
    exact_mod_cast h0
  · nlinarith
  · have hpos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    rw [h1, norm_div, Complex.norm_natCast, mul_div_cancel₀ _ hpos.ne']
    have : (finset_spec : ℂ) * Λ.ω₁ + ν₁ * Λ.ω₂ = Λ.ω₁ * ((finset_spec : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)) := by
      field_simp
    rw [this, norm_mul]
    nlinarith [norm_nonneg Λ.ω₁]
  · intro hY
    rw [← hsum]
    exact h_loc_18716 hY

theorem weierstrass_residue_condition : elliptic_torsion_bound := fun h_arg_2371 h_arg_7951 =>
  compositum_relative_norm_transfer relative_degree_bound finite_set_criterion_5 number_field_intermediate_field_criterion
    relative_degree_formula intermediate_field_condition_119 field_extension_property subfield_embedding relative_trace_condition_1
    field_compositum_condition_1 number_field_extension_criterion_8 relative_norm_estimate log_exp_estimate h_arg_2371 h_arg_7951

end Corollaries_1.zilber_pink_conjecture_1
