import P.ValuationPatchCover_M24180
import P.IdealEstimateLinearIndependence_M77753
import P.VolumeLtFundamentalDomain_M56225
import P.LocalSubspaceMap_M00756
import P.PrimeOperatorMono_M22051
import P.LogCeilExpLe_M95654

namespace w_arith.AllDegreesForm_1
open InnerProductSpace Module Submodule

theorem ring_of_integers_estimate : integral_local_model_of_linear_independence := by
  intro exists_unimodular_congr_lower_bound_of_diag upper lower _ E _ _ n b ρ ρ' hb stable_subspace_of_commuting_span h_loc_16134
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨b, rfl, fun j => j.elim0, fun _ i => i.elim0⟩
  obtain ⟨b₁, hb₁, hlo_136, h_loc_22265⟩ := exists_unimodular_congr_lower_bound_of_diag E n b hb
  have h_loc_21557 : span ℝ (Set.range b₁) = span ℝ (Set.range b) := by
    rw [← span_span_of_tower ℤ ℝ (Set.range b₁), hlo_136, span_span_of_tower]
  have height_linear_forms_le : ∀ k, ‖gramSchmidt ℝ b₁ k‖ ≤ n * ρ' :=
    upper E n b₁ ρ' hb₁ h_loc_22265 fun y hy hy0 hy' => h_loc_16134 y (h_loc_21557 ▸ hy) hy0 (hlo_136 ▸ hy')
  set Λ := Real.exp (Real.log n * (1 + Real.log n / 2))
  have h_lt_1291 : 0 < Λ := Real.exp_pos _
  have h0 := gramSchmidt_def'' ℝ b₁ ⟨0, hn⟩
  rw [Finset.sum_eq_zero fun i hi => absurd (Fin.lt_def.1 (Finset.mem_Iio.1 hi))
      (Nat.not_lt_zero _), add_zero] at h0
  have h1 : 1 ≤ ρ * ‖gramSchmidt ℝ b₁ ⟨0, hn⟩‖ := by
    rw [← h0]
    exact stable_subspace_of_commuting_span _ (hlo_136 ▸ subset_span ⟨⟨0, hn⟩, rfl⟩) (hb₁.ne_zero _)
  have hρ : 0 < ρ := by
    by_contra h
    nlinarith [norm_nonneg (gramSchmidt ℝ b₁ ⟨0, hn⟩)]
  have hei_109 : ∀ k, 1 / (ρ * Λ) ≤ ‖gramSchmidt ℝ b₁ k‖ := by
    intro k
    have h2 := lower E n b₁ hb₁ h_loc_22265 ⟨0, hn⟩ k (Fin.le_def.2 (Nat.zero_le _))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hρ.le]
  obtain ⟨U, hU, height_bihomogeneous_le, h_loc_18213⟩ := exists_normalizing_integer_matrix b₁ (by positivity) height_linear_forms_le hei_109
  set L := span ℤ (Set.range b₁)
  have int_109 : LinearIndependent ℤ b₁ := hb₁.restrict_scalars' ℤ
  obtain ⟨ω, hω⟩ := lattice_bound_of_linear_independent L.subtype.toAddMonoidHom Subtype.val_injective
    (Basis.span int_109) b₁ hb₁ (by congr 2; funext i; exact (Basis.coe_span_apply int_109 i).symm) U hU
  have hrows : (fun i => ∑ j, (U i j : ℝ) • b₁ j) = L.subtype ∘ ω := funext fun i => (hω i).symm
  refine ⟨fun i => ∑ j, (U i j : ℝ) • b₁ j, ?_, fun j => ?_, fun c i => ?_⟩
  · rw [hrows, Set.range_comp, ← map_span, ω.span_eq, map_subtype_top, hlo_136]
  · calc ‖∑ k, (U j k : ℝ) • b₁ k‖ ≤ n * (n : ℝ) ^ Nat.clog 2 n * (n * ρ') := height_bihomogeneous_le j
      _ = (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ' := by ring
  · calc |c i| ≤ n * (n : ℝ) ^ Nat.clog 2 n * ‖∑ k, c k • ∑ j,
          (U k j : ℝ) • b₁ j‖ / (1 / (ρ * Λ)) := h_loc_18213 c i
      _ = (n : ℝ) ^ (Nat.clog 2 n + 1) * Λ * ρ * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b₁ j‖ := by
        field_simp
        ring

end w_arith.AllDegreesForm_1

section

open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module

namespace w_arith.AllDegreesForm_1

variable {F : Type} [Field F] [NumberField F]

theorem ideal_condition_of_not_mem_region {J : FractionalIdeal (𝓞 F)⁰ F} {x : mixedSpace F} {ε : ℝ}
    (hε : 0 < ε)
    (hD : √|(discr F : ℝ)| ≤ (6 / ε) ^ finrank ℚ F) (hx : x ∉ fractional_ideal_region J ε) :
        fractional_ideal_approximation x ε J := by
  intro a ha b hb hab
  by_cases ha0 : a = 0
  · subst ha0
    have analytic_polynomial_condition_of_special_linear : b ≠ 0 := hab.resolve_left (by simp)
    obtain ⟨w, hw⟩ := exists_place_norm_le_pow hb analytic_polynomial_condition_of_special_linear
    refine ⟨w, ?_⟩
    simp only [map_zero, mul_zero, add_zero, normAtPlace_apply]
    calc √|(discr F : ℝ)| * ((FractionalIdeal.absNorm J : ℚ) : ℝ) ≤
          (6 / ε) ^ finrank ℚ F * w b ^ finrank ℚ F :=
          mul_le_mul hD hw (by exact_mod_cast FractionalIdeal.absNorm_nonneg J) (by positivity)
      _ = (6 * (w b / ε)) ^ finrank ℚ F := by rw [← mul_pow]; ring_nf
      _ ≤ (6 * max 0 (w b / ε)) ^ finrank ℚ F := by gcongr; exact le_max_right _ _
  · by_contra h
    push Not at h
    exact hx ⟨a, ha, ha0, b, hb, h⟩

theorem exists_joint_fractional_ideal_approximation : simultaneous_fractional_ideal_approximation := by
  intro F _ _ I I' hI hI'
  obtain ⟨ε₁, hε₁, h₁⟩ := volume_lt_fundamental_domain hI
  obtain ⟨ε₂, hε₂, h₂⟩ := volume_lt_fundamental_domain hI'
  set s := √|(discr F : ℝ)|
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  set ε := min ε₁ (min ε₂ (6 / (s + 1)))
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ (by positivity))
  have hD : s ≤ (6 / ε) ^ finrank ℚ F := by
    have abv_100 : s + 1 ≤ 6 / ε := by
      rw [le_div_iff₀ hε]
      calc (s + 1) * ε ≤ (s + 1) * (6 / (s + 1)) := by
            gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
        _ = 6 := by field_simp
    calc s ≤ 6 / ε := by linarith
      _ ≤ (6 / ε) ^ finrank ℚ F := le_self_pow₀ (by linarith) finrank_pos.ne'
  set D := fundamentalDomain (latticeBasis F)
  have hA := h₁ ε hε (min_le_left _ _)
  have hB := h₂ ε hε ((min_le_right _ _).trans (min_le_left _ _))
  have hlt : volume ((fractional_ideal_region I ε ∪ fractional_ideal_region I' ε) ∩ D) < volume D := by
    have hle : volume ((fractional_ideal_region I ε ∪ fractional_ideal_region I' ε) ∩ D) ≤
        volume (fractional_ideal_region I ε ∩ D) + volume (fractional_ideal_region I' ε ∩ D) := by
      rw [Set.union_inter_distrib_right]; exact measure_union_le _ _
    refine hle.trans_lt ?_
    have h_loc_9617 : volume D ≠ ⊤ := (fundamentalDomain_isBounded (latticeBasis F)).measure_lt_top.ne
    have hA' : volume (fractional_ideal_region I ε ∩ D) ≠ ⊤ :=
        ne_top_of_le_ne_top h_loc_9617 (measure_mono Set.inter_subset_right)
    have hB' : volume (fractional_ideal_region I' ε ∩ D) ≠ ⊤ :=
        ne_top_of_le_ne_top h_loc_9617 (measure_mono Set.inter_subset_right)
    rw [← ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.2 ⟨hA', hB'⟩) h_loc_9617,
        ENNReal.toReal_add hA' hB']
    rw [← ENNReal.toReal_lt_toReal (by finiteness) h_loc_9617, ENNReal.toReal_mul] at hA hB
    norm_num at hA hB
    linarith
  obtain ⟨x, hxD, hx⟩ : ∃ x ∈ D, x ∉ fractional_ideal_region I ε ∪ fractional_ideal_region I' ε := by
    by_contra h
    push Not at h
    exact (lt_irrefl _) (hlt.trans_le (measure_mono fun y hy => ⟨h y hy, hy⟩))
  rw [Set.mem_union, not_or] at hx
  exact ⟨x, ε, hε, ideal_condition_of_not_mem_region hε hD hx.1,
      ideal_condition_of_not_mem_region hε hD hx.2⟩

end w_arith.AllDegreesForm_1

end

namespace w_arith.AllDegreesForm_1

theorem local_matrix_contraction_of_integral_basis : valuation_patch_integral_extension_condition := fun _ _ _ _ _ _ h =>
  ⟨fun ℓ _ _ _ _ t X Y => h.local_integral_basis_consequence ℓ t X Y, fun ℓ _ _ _ t t' S n h_loc_16547 hn =>
      h.integral_basis_local_prime_bound ℓ t t' S n h_loc_16547 hn,
    fun ℓ y hy => h.integral_basis_local_residue_bound ℓ y hy⟩

end w_arith.AllDegreesForm_1

noncomputable section
namespace w_arith.AllDegreesForm_1

theorem exists_integral_basis_data : number_field_integrality_condition_1 := fun _A d _F _ _ _ω e _B he exists_uniform_valuation_bound_of_is_algebraic =>
  ⟨NumberFieldMatrices_1.local_model_degree_of_bound exists_uniform_valuation_bound_of_is_algebraic.toIntegralBasisRealization e d he,
      NumberFieldMatrices_1.subspace_degree_local_bound d exists_uniform_valuation_bound_of_is_algebraic he⟩

end w_arith.AllDegreesForm_1

end
