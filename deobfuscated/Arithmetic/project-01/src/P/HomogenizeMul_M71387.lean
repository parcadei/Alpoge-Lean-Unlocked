module
public import P.LiftOfValuationAndNonresonance_M38405
public import P.FormallyEtaleDerivationExtension_M66320
public import P.AlgebraHomExtOfGenerators_M93846
public import P.AlgebraicIndependenceCriterion_M38666
public import P.AlgebraMapCompatibility_M53568
public import P.SymmAlgebraMap_M69801
public import P.ExteriorProductBasisNeZero_M92683
public import P.ThetaArithmeticHypothesisHolds_M57321
public import P.NumberFieldDedekindHypothesisHolds_M19880
public import P.StableUnderBaseChangedEndomorphism_M99292
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual.regular_model_uniqueness

open Module NumberField

section DifferentialExactness

variable {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

theorem homogenize_mul_1 (u φ : F) (x : Fin g → F) : gram_form_eq_quadratic_of_sum L (u * φ) x = u • gram_form_eq_quadratic_of_sum L φ x := mul_smul _ _ _

theorem gram_form_ne_zero_of_algebraic_independent [CharZero L] (hB : intermediate_valuation_restriction) {φ : F} {x : Fin g → F} (hx : AlgebraicIndependent L x)
    (hφ : φ ≠ 0) : gram_form_eq_quadratic_of_sum L φ x ≠ 0 := by
  rw [← mul_one φ, homogenize_mul_1]
  exact smul_ne_zero hφ ((hB L F g x).2.1.1 hx)

end DifferentialExactness

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra base_field F]
  {a : L →+* base_field} {ψ : K →+* F} {g : ℕ}

theorem exists_preimage_of_image_in_base_field (hc : ProperFlatModel a ψ) {h : K} {c : base_field} (e : ψ h = algebraMap base_field F c) :
    ∃ l : L, algebraMap L K l = h := by
  obtain ⟨-, lin, -⟩ := hc
  have adjoint_intertwining_2 (x : Fin 2 → K) (hx : ∀ s t : L, algebraMap L K s * x 0 + algebraMap L K t * x 1 = 0 → s = 0 ∧ t = 0)
      (s t : base_field) (hst : algebraMap base_field F s * ψ (x 0) + algebraMap base_field F t * ψ (x 1) = 0) : s = 0 ∧ t = 0 := by
    letI : Algebra L K := (algebraMap L K).toAlgebra
    letI : Algebra base_field F := (algebraMap base_field F).toAlgebra
    have k := lin 2 x (Fintype.linearIndependent_iff.2 fun v wed_100 i => by
      rw [Fin.sum_univ_two] at wed_100
      have := hx (v 0) (v 1) wed_100
      fin_cases i
      exacts [this.1, this.2])
    have := Fintype.linearIndependent_iff.1 k ![s, t] (by rw [Fin.sum_univ_two]; exact hst)
    exact ⟨by simpa using this 0, by simpa using this 1⟩
  by_contra hn
  push_neg at hn
  have z := adjoint_intertwining_2 ![1, h] (fun s t hst => by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one] at hst
    by_cases ht : t = 0
    · subst ht
      exact ⟨by simpa using hst, rfl⟩
    · have t0 : algebraMap L K t ≠ 0 := by simpa using ht
      refine (hn (-s / t) ?_).elim
      rw [map_div₀, map_neg, div_eq_iff t0]
      linear_combination -hst) c (-1) (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, mul_one, e, map_neg]
    ring)
  exact absurd z.2 (by simp)

theorem ramification_form_expansion (hM : gram_sum_zero_base_change) (hc : ProperFlatModel a ψ) {φ φ' : K} {x x' : Fin g → K}
    (h : gram_form_eq_quadratic_of_sum L φ x = gram_form_eq_quadratic_of_sum L φ' x') : gram_form_eq_quadratic_of_sum base_field (ψ φ) (ψ ∘ x) = gram_form_eq_quadratic_of_sum base_field (ψ φ') (ψ ∘ x') := by
  have neg {L F : Type} [Field L] [Field F] [Algebra L F] (u : F) (y : Fin g → F) : gram_form_eq_quadratic_of_sum L (-u) y = -gram_form_eq_quadratic_of_sum L u y :=
    neg_smul _ _
  have k := (hM L K base_field F a ψ g 2 ![φ, -φ'] ![x, x'] hc.1).1 (by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h, neg, add_neg_cancel])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at k
  rwa [map_neg, neg, add_neg_eq_zero] at k

theorem gram_form_ne_zero (hB : intermediate_valuation_restriction) (m : AffineFunctionFieldModel L K g) : m.gram_form_eq_quadratic_of_sum ≠ 0 :=
  gram_form_ne_zero_of_algebraic_independent hB m.isTranscendenceBasis.1 fun h => m.coeff_ne_zero (Subtype.ext h)

variable {φ₀ : F} {x₀ : Fin g → F}

theorem map_quadratic_form (hB : intermediate_valuation_restriction) (hA : additive_lattice_condition) (hAB : integral_subgroup_condition) (hS : extends_number_field_embedding) (hc : ProperFlatModel a ψ)
    (commuting_matrix_polynomial_relation : field_point_condition_1 φ₀ x₀) (m : AffineFunctionFieldModel L K g) : m.Regular_1 ↔ ∃ c : base_field, c ≠ 0 ∧
      gram_form_eq_quadratic_of_sum base_field (ψ m.coeff) (ψ ∘ fun j => (m.coord j : K)) = gram_form_eq_quadratic_of_sum base_field (algebraMap base_field F c * φ₀) x₀ := by
  obtain ⟨basis, norm⟩ := (hA L K g).1 m
  have eva_108 : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have base := hAB L K F a ψ hc g (m.coeff : K) (fun j => (m.coord j : K))
  have hb : Dua_100 base_field (ψ ∘ fun j => (m.coord j : K)) := base.1.1 basis
  have hn : ψ m.coeff ≠ 0 := (map_ne_zero ψ).2 eva_108
  have arch (σ : base_field →+* ℂ) :
      archimedean_height σ (ψ m.coeff) (ψ ∘ fun j => (m.coord j : K)) = m.archimedean_contribution (σ.comp a) := by
    rw [base.2 basis eva_108 σ, norm]
  constructor
  · intro r
    obtain ⟨c, e⟩ := (commuting_matrix_polynomial_relation.2.2 _ _).1 ⟨hb, hn, fun σ => by rw [arch]; exact r _⟩
    refine ⟨c, fun c0 => gram_form_ne_zero_of_algebraic_independent hB hb.1 hn ?_, e⟩
    rw [e, c0, map_zero, zero_mul]
    exact zero_smul _ _
  · rintro ⟨c, c0, e⟩ s
    obtain ⟨σ, rfl⟩ := (hS L a).2.2.1 s
    rw [← arch, (commuting_matrix_polynomial_relation.2.2 _ _).2 c hb hn e σ]
    have p := commuting_matrix_polynomial_relation.1.2.2 σ
    refine ⟨ENNReal.mul_pos ?_ p.1.ne', ENNReal.mul_lt_top (by simp) p.2⟩
    simpa using c0

theorem gram_form_scalar_extension (hB : intermediate_valuation_restriction) (hM : gram_sum_zero_base_change) (hA : additive_lattice_condition) (hAB : integral_subgroup_condition) (hS : extends_number_field_embedding)
    (hc : ProperFlatModel a ψ) (commuting_matrix_polynomial_relation : field_point_condition_1 φ₀ x₀) {m m' : AffineFunctionFieldModel L K g} {l : L} (hl : l ≠ 0)
    (e : m.gram_form_eq_quadratic_of_sum = algebraMap L K l • m'.gram_form_eq_quadratic_of_sum) (r : m'.Regular_1) : m.Regular_1 := by
  obtain ⟨c, c0, e'⟩ := (map_quadratic_form hB hA hAB hS hc commuting_matrix_polynomial_relation m').1 r
  refine (map_quadratic_form hB hA hAB hS hc commuting_matrix_polynomial_relation m).2 ⟨a l * c, mul_ne_zero ((map_ne_zero a).2 hl) c0, ?_⟩
  have k := ramification_form_expansion hM hc (φ := (m.coeff : K)) (φ' := algebraMap L K l * m'.coeff)
    (x := fun j => (m.coord j : K)) (x' := fun j => (m'.coord j : K)) (by rw [homogenize_mul_1]; exact e)
  have hl' : ψ (algebraMap L K l) = algebraMap base_field F (a l) := RingHom.congr_fun hc.1 l
  rw [k, map_mul, hl', homogenize_mul_1, e', ← homogenize_mul_1, ← mul_assoc, ← map_mul]

theorem projective_torus_dependence (hB : intermediate_valuation_restriction) (hM : gram_sum_zero_base_change) (hA : additive_lattice_condition) (hAB : integral_subgroup_condition) (hS : extends_number_field_embedding)
    (hc : ProperFlatModel a ψ) (commuting_matrix_polynomial_relation : field_point_condition_1 φ₀ x₀) {m m' : AffineFunctionFieldModel L K g} (r : m.Regular_1)
    (r' : m'.Regular_1) : ∃ l : L, l ≠ 0 ∧ m.gram_form_eq_quadratic_of_sum = algebraMap L K l • m'.gram_form_eq_quadratic_of_sum := by
  obtain ⟨c, c0, e⟩ := (map_quadratic_form hB hA hAB hS hc commuting_matrix_polynomial_relation m).1 r
  obtain ⟨c', h_loc_2249, e'⟩ := (map_quadratic_form hB hA hAB hS hc commuting_matrix_polynomial_relation m').1 r'
  have basis' := ((hA L K g).1 m').1
  have hne' : (m'.coeff : K) ≠ 0 := fun h => m'.coeff_ne_zero (Subtype.ext h)
  obtain ⟨h, hh, -⟩ := ((hB L K g fun j => (m'.coord j : K)).2.2 basis').1 m.gram_form_eq_quadratic_of_sum
  obtain ⟨u, hu⟩ : ∃ u, h = u * m'.coeff := ⟨h / m'.coeff, (div_mul_cancel₀ h hne').symm⟩
  have k := ramification_form_expansion hM hc (φ := (m.coeff : K)) (φ' := h) (x := fun j => (m.coord j : K))
    (x' := fun j => (m'.coord j : K)) hh
  have k' : algebraMap base_field F c • gram_form_eq_quadratic_of_sum base_field φ₀ x₀ = (ψ u * algebraMap base_field F c') • gram_form_eq_quadratic_of_sum base_field φ₀ x₀ := by
    rw [← homogenize_mul_1, ← homogenize_mul_1, ← e, mul_assoc, homogenize_mul_1 (ψ u), ← e', ← homogenize_mul_1, ← map_mul, ← hu]
    exact k
  have mul_106 := smul_left_injective F (gram_form_ne_zero_of_algebraic_independent (L := base_field) hB commuting_matrix_polynomial_relation.1.1.1 commuting_matrix_polynomial_relation.1.2.1) k'
  obtain ⟨l, hl⟩ := exists_preimage_of_image_in_base_field hc (h := u) (c := c / c') (by
    rw [map_div₀, eq_div_iff ((map_ne_zero _).2 h_loc_2249), ← mul_106])
  refine ⟨l, fun analytic_at_of_local_condition => c0 ?_, ?_⟩
  · rw [analytic_at_of_local_condition, map_zero] at hl
    rw [← hl, map_zero, zero_mul] at mul_106
    exact (map_eq_zero _).1 mul_106
  · rw [hh, hl, hu, homogenize_mul_1]
    rfl

theorem exists_projective_data_at_blowup_stage (h_loc_24748 : proper_flat_model_field_range_extension) (hc : ProperFlatModel a ψ) (S : Finset F) :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (_ : IsGalois L L')
      (_ : FiniteDimensional L L') (a' : L' →+* base_field) (K' : Type) (_ : Field K') (_ : Algebra L' K')
      (_ : Algebra K K') (ψ' : K' →+* F), IsCompositum_1 (algebraMap L L') (algebraMap L K) (algebraMap L' K')
        (algebraMap K K') ∧ ProperFlatModel a' ψ' ∧ (S : Set F) ⊆ Set.range ψ' := by
  obtain ⟨L₁, _, -, bounded_relation_complexity_of_section_coordinate, hS⟩ := (h_loc_24748 L K F a ψ hc).1 S ∅
  let L₂ := IntermediateField.normalClosure ℚ L₁ base_field
  have le : L₁ ≤ L₂ := IntermediateField.le_normalClosure L₁
  haveI : NumberField L₂ := { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ L₂).injective }
  let b : L →+* L₂ := a.codRestrict L₂.toSubfield fun x => le (bounded_relation_complexity_of_section_coordinate ⟨x, rfl⟩)
  letI : Algebra L L₂ := b.toAlgebra
  have hb : (algebraMap L₂ base_field).comp (algebraMap L L₂) = a := by ext; rfl
  obtain ⟨⟨K', _, _, _, hK'⟩, com_108⟩ := (h_loc_24748 L K F a ψ hc).2 L₂ (algebraMap L L₂) (algebraMap L₂ base_field) hb
  obtain ⟨ψ', hc', -, hrange⟩ := com_108 K' hK'
  haveI : IsGalois L L₂ := IsGalois.tower_top_of_isGalois ℚ L L₂
  haveI : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
  refine ⟨L₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, algebraMap L₂ base_field, K',
    inferInstance, inferInstance, inferInstance, ψ', hK', hc', fun y hy => ?_⟩
  rw [← RingHom.coe_fieldRange, hrange]
  exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono
    (show (L₁ : Set base_field) ⊆ Set.range (algebraMap L₂ base_field) from fun z hz => ⟨⟨z, le hz⟩, rfl⟩)))
    (hS hy)

end w_arith.AbelianHeights_1.Dual.regular_model_uniqueness

namespace w_arith.AbelianHeights_1.Dual

open regular_model_uniqueness

theorem number_field_descent_2 : core_condition_beth := by
  classical
  intro hB hM hA hAB hS h_loc_24748 L K F _ _ _ _ _ _ a ψ hc g φ₀ x₀ commuting_matrix_polynomial_relation
  have h_loc_19437 : theta_field_estimate := finite_place_condition_holds_4 number_field_base_change_1
    (exists_scalar_mul_mem_range_of_galois_action algebraic_independence_criterion dedekind_arithmetic_hypothesis_holds) field_algebra_transport
    intermediate_field_algebra_property_1 theta_arithmetic_hypothesis_holds
  obtain ⟨L', _, _, _, _, _, a', K', _, _, _, ψ', hK', hc', hsub⟩ :=
    exists_projective_data_at_blowup_stage h_loc_24748 hc (insert φ₀ (Finset.univ.image x₀))
  obtain ⟨φ₁, hφ₁⟩ := hsub (Finset.mem_insert_self _ _)
  choose x₁ hx₁ using fun j => hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x₀ (Finset.mem_univ j)))
  have hx : ψ' ∘ x₁ = x₀ := funext hx₁
  have h_loc_1813 : Dua_100 L' x₁ := ((hAB L' K' F a' ψ' hc' g φ₁ x₁).1).2 (hx ▸ commuting_matrix_polynomial_relation.1.1)
  have h_ne_zero_683 : φ₁ ≠ 0 := fun h => commuting_matrix_polynomial_relation.1.2.1 (by rw [← hφ₁, h, map_zero])
  obtain ⟨m₁, h_arg_2331, h_arg_1613⟩ := ((hA L' K' g).2 φ₁ x₁ h_loc_1813 h_ne_zero_683).1
  have h_loc_16189 : m₁.Regular_1 := (map_quadratic_form hB hA hAB hS hc' commuting_matrix_polynomial_relation m₁).2 ⟨1, one_ne_zero, by
    rw [map_one, one_mul, h_arg_2331, hφ₁, ← hx]
    congr 1
    exact funext fun j => by simp [h_arg_1613]⟩
  obtain ⟨m, h_arg_4269, -⟩ := h_loc_19437 g L L' K K' (algebraMap K K') hK'
    (fun _ _ r r' => projective_torus_dependence hB hM hA hAB hS hc' commuting_matrix_polynomial_relation r r')
    (fun _ _ _ analytic_at_of_local_condition e r' => gram_form_scalar_extension hB hM hA hAB hS hc' commuting_matrix_polynomial_relation analytic_at_of_local_condition e r') ⟨m₁, h_loc_16189⟩
    (number_field_dedekind_hypothesis_holds g L L' K K' (algebraMap K K') hK' ⟨m₁⟩)
  refine ⟨m, h_arg_4269, fun m' => ⟨fun r' => ?_, fun ⟨l, e⟩ => ?_⟩⟩
  · obtain ⟨l, -, e⟩ := projective_torus_dependence hB hM hA hAB hS hc commuting_matrix_polynomial_relation r' h_arg_4269
    exact ⟨l, e⟩
  · have analytic_at_of_local_condition : l ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_smul] at e
      exact gram_form_ne_zero hB m' e
    exact gram_form_scalar_extension hB hM hA hAB hS hc commuting_matrix_polynomial_relation analytic_at_of_local_condition e h_arg_4269

end w_arith.AbelianHeights_1.Dual
