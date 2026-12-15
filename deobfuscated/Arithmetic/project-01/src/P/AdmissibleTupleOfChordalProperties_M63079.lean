import Mathlib
import P.ExistsIntermediateFieldWithIndepGenera_M07519
set_option autoImplicit false

namespace SiegelGeometry.F
open MvPolynomial

private theorem exists_countable_alg_closed_subfield (S : Set ℂ) (hS : S.Countable) :
    ∃ K' : Subfield ℂ, IsAlgClosed K' ∧ (K' : Set ℂ).Countable ∧ S ⊆ K' := by
  let L := Subfield.closure S
  refine ⟨(algebraicClosure L ℂ).toSubfield, ?_, ?_, ?_⟩
  · exact IsAlgClosure.isAlgClosed (R := L) (K := algebraicClosure L ℂ)
  · have hL : Countable L := by
      rw [← Cardinal.mk_le_aleph0_iff]
      exact (Subfield.cardinalMk_closure_le_max S).trans
        (max_le (Cardinal.mk_le_aleph0_iff.mpr hS.to_subtype) le_rfl)
    have hA : Countable {x : ℂ // IsAlgebraic L x} := by
      rw [← Cardinal.mk_le_aleph0_iff]
      exact (Algebraic.cardinalMk_le_max L ℂ).trans
        (max_le (Cardinal.mk_le_aleph0_iff.mpr hL) le_rfl)
    have h_loc_4613 : (((algebraicClosure L ℂ).toSubfield : Subfield ℂ) : Set ℂ) = {x | IsAlgebraic L x} := by
      ext x
      exact mem_algebraicClosure_iff
    rw [h_loc_4613]
    exact Set.countable_coe_iff.mp hA
  · intro x hx
    exact (algebraicClosure L ℂ).algebraMap_mem ⟨x, Subfield.subset_closure hx⟩

private theorem complex_point_set_mono_2 {A κ : Type} (θ : A → κ → ℂ) {K₁ K₂ : Set ℂ} (h : K₁ ⊆ K₂) :
    complex_point_set θ K₁ ⊆ complex_point_set θ K₂ := by
  rintro f ⟨k, P, hP, hc, rfl⟩
  exact ⟨k, P, hP, fun m => h (hc m), rfl⟩

end SiegelGeometry.F

theorem SiegelGeometry.F.admissible_tuple_of_chordal_properties : SiegelGeometry.F.exists_symplectic_action_with_shift → SiegelGeometry.F.coordinate_field → SiegelGeometry.F.projective_image_homogenization_principle → SiegelGeometry.F.zilber_pink_height_conjecture → SiegelGeometry.F.BinaryPolynomial_1 → SiegelGeometry.F.finite_place_chordal_distance_properties → SiegelGeometry.F.is_admissible_complex_tuple := by
  open SiegelGeometry.F MvPolynomial in
  intro hN1 _ _ h_loc_5254 hP2 h_loc_4302 A κ _ X θ 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ hM hS K hKc h_le_8262 V hV p hp h_loc_20420 c₀ j hc₀ hind
  rintro ⟨W, hW, hpW, hWV, h_loc_4118, commuting_matrix_polynomial_relation⟩
  have h_loc_17949 : (K : Set ℂ).Countable := Set.countable_coe_iff.mp hKc
  obtain ⟨K', h_arg_2821, h_loc_18231, hsub⟩ := SiegelGeometry.F.exists_countable_alg_closed_subfield
    ((K : Set ℂ) ∪ Set.range (exists_intermediate_field_with_indep_generators θ c₀ p ∘ j)) (h_loc_17949.union (Set.countable_range _))
  have hKK' : (K : Set ℂ) ⊆ K' := fun x hx => hsub (Or.inl hx)
  obtain ⟨h_loc_20993, -⟩ := h_loc_5254 A κ X θ 𝒯 hM
  obtain ⟨-, -, -, hmono, -⟩ := hN1 A X (exists_valuation_comparison_family θ) h_loc_20993
  obtain ⟨hgen, hloc⟩ := hP2 A κ X θ 𝒯 hM
  obtain ⟨-, h_loc_20176, -⟩ := h_loc_4302 A κ X θ 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ hM hS
  have hQb : ideal_locus_condition θ Alg_100 X := (hS.sub X hS.top).2
  obtain ⟨p', h_mem_7, h_loc_20003⟩ := hgen W (K' : Set ℂ) hW h_loc_18231
  have h_mem_2466 : p ∈ exists_column_choice_for_det_product X θ (K' : Set ℂ) p' := h_loc_20003 hpW
  have h_mem_1206 : p' ∈ X := (h_loc_20003 h_mem_7).1
  have h_loc_17017 : θ p' c₀ ≠ 0 := by
    intro h0
    have complex_function_pairing : (fun τ => eval (θ τ) (MvPolynomial.X c₀ : MvPolynomial κ ℂ)) ∈ complex_point_set θ (K' : Set ℂ) := by
      refine ⟨1, MvPolynomial.X c₀, isHomogeneous_X ℂ c₀, fun m => ?_, rfl⟩
      classical
      rw [coeff_X]
      split_ifs
      exacts [K'.one_mem, K'.zero_mem]
    apply hc₀
    simpa using h_mem_2466.2 _ complex_function_pairing (by simpa using h0)
  have log_height_rat_cast_le_1 : ∀ i, exists_intermediate_field_with_indep_generators θ c₀ p' (j i) = exists_intermediate_field_with_indep_generators θ c₀ p (j i) := by
    intro i
    have h := (hWV h_mem_7).2 i
    simp only [exists_intermediate_field_with_indep_generators] at h ⊢
    rw [h]
    field_simp
  obtain ⟨j', hj'⟩ := ((hloc hQb K' h_arg_2821 p' h_mem_1206).2 c₀ h_loc_17017).2 (dim X (exists_valuation_comparison_family θ) W) |>.mp
    (hmono W _ h_loc_20003)
  have hle : K ≤ K' := fun x hx => hKK' hx
  let _ : Algebra K K' := (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower K K' ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx : AlgebraicIndependent K (exists_intermediate_field_with_indep_generators θ c₀ p' ∘ j) := by
    convert hind using 1
    funext i
    exact log_height_rat_cast_le_1 i
  have hrange : Set.range (exists_intermediate_field_with_indep_generators θ c₀ p' ∘ j) ⊆ Set.range (algebraMap K' ℂ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨_, hsub (Or.inr ⟨i, rfl⟩)⟩, (log_height_rat_cast_le_1 i).symm⟩
  have hsum := (hx.sumElim_of_tower hrange hj').comp finSumFinEquiv.symm finSumFinEquiv.symm.injective
  have blo_104 : AlgebraicIndependent K (exists_intermediate_field_with_indep_generators θ c₀ p' ∘ (Sum.elim j' j ∘ finSumFinEquiv.symm)) := by
    convert hsum using 1
    funext i
    simp only [Function.comp_apply]
    generalize finSumFinEquiv.symm i = s
    cases s <;> rfl
  have hdim := ((hloc hQb K h_le_8262 p' h_mem_1206).2 c₀ h_loc_17017).2 _ |>.mpr ⟨_, blo_104⟩
  have hpp' : exists_column_choice_for_det_product X θ K p ⊆ exists_column_choice_for_det_product X θ K p' := by
    rintro τ ⟨h_loc_22393, hτ⟩
    exact ⟨h_loc_22393, fun f hf h_finite_100 => hτ f hf (h_mem_2466.2 f (SiegelGeometry.F.complex_point_set_mono_2 θ hKK' hf) h_finite_100)⟩
  have hss : exists_column_choice_for_det_product X θ K p ⊂ exists_column_choice_for_det_product X θ K p' := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨hpp', fun h => ?_⟩
    rw [← h] at hdim
    omega
  have h_subset_77 : exists_column_choice_for_det_product X θ K p' ⊆ V := by
    obtain ⟨T, hT, h_loc_21031⟩ := hV
    have h_mem_565 : p' ∈ V := (hWV h_mem_7).1
    rw [h_loc_21031] at h_mem_565 ⊢
    rintro τ ⟨h_loc_22393, hτ⟩
    exact ⟨h_loc_22393, fun f hf => hτ f (hT hf) (h_mem_565.2 f hf)⟩
  have hlt := h_loc_20420.2.2 _ (hloc hQb K h_le_8262 p' h_mem_1206).1 hss h_subset_77
  have hd := (h_loc_20176 K h_le_8262 p hp).2 (exists_column_choice_for_det_product X θ K p) ⟨hp, fun _ _ h => h⟩ subset_rfl
  have hd' := (h_loc_20176 K h_le_8262 p' h_mem_1206).2 (exists_column_choice_for_det_product X θ K p') ⟨h_mem_1206, fun _ _ h => h⟩ subset_rfl
  have hj := commuting_matrix_polynomial_relation p' h_mem_7
  omega
