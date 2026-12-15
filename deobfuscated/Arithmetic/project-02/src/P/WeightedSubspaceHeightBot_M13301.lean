import P.CommonValuationCriteria_M26430
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2

open Module
open scoped NNReal

namespace SubmoduleGenerators_1

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω}

theorem weighted_subspace_height_bot (hI : PositivePlaceFunctional (mul_volume_ball_le_lintegral_of_circle_average (L := L) (t := t))) (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) :
    weighted_subspace_height ν (⊥ : Submodule Ω V) = 0 := by
  have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω V))) := by rw [finrank_bot]; infer_instance
  have wed_100 : ∀ b, compact_chart_density_gluing Ω (ν b) (exists_valuation_adapted_coordinates (⊥ : Submodule Ω V)) = 1 := fun b => by
    simp only [compact_chart_density_gluing, Finset.univ_eq_empty, Finset.prod_empty, ciInf_const]
  unfold weighted_subspace_height
  simp only [wed_100, multiplier_one]
  exact hI.exists_bounded_local_ideal_expansion

theorem positive_place_functional_bound (hI : PositivePlaceFunctional (mul_volume_ball_le_lintegral_of_circle_average (L := L) (t := t))) :
    mul_volume_ball_le_lintegral_of_circle_average (fun _ : AbsoluteValueExtensionPoint L t => eta_100 1) = 0 := by
  simp only [multiplier_one]
  exact hI.exists_bounded_local_ideal_expansion

end SubmoduleGenerators_1

open SubmoduleGenerators_1 in
theorem intermediate_field_valuation_condition_68 : valuation_chain_condition := by
  intro _ hM hS _ hP _ hL L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν A B hAB
  have hI := (hM L Ω t hb).valuation_extension_condition_77
  have hA : is_bounded_subspace ν A := hS L Ω t hb V V V ν (A ⊔ B) A hAB le_sup_left
  have hB : is_bounded_subspace ν B := hS L Ω t hb V V V ν (A ⊔ B) B hAB le_sup_right
  obtain ⟨hW, h_le_1⟩ := hP L Ω t hb V V V ν ν A B hA hB
  set μ : AbsoluteValueExtensionPoint L t → V × V → ℝ≥0 := fun b p => ν b p.1 ⊔ ν b p.2
  let f : V × V →ₗ[Ω] V := LinearMap.coprod LinearMap.id LinearMap.id
  have hf : ∀ p : V × V, f p = p.1 + p.2 := fun p => by simp [f]
  have is_unit_of_matrix_base_change : (A.prod B).map f = A ⊔ B := by
    rw [LinearMap.map_coprod_prod, Submodule.map_id, Submodule.map_id]
  have h_loc_14836 : Isn_100 (fun _ : AbsoluteValueExtensionPoint L t => eta_100 1) := by simp only [multiplier_one]; exact nonsingular_zero_1
  have hsum : ∀ b, ∀ v ∈ A.prod B, ν b (f v) ≤ 1 * μ b v := by
    rintro b ⟨x, y⟩ wed_100
    obtain ⟨hx, hy⟩ := Submodule.mem_prod.mp wed_100
    obtain ⟨r, e, hs, hon⟩ := hAB.1 b
    rw [one_mul, hf]
    exact hon.lev_100 (hs ▸ Submodule.mem_sup_left hx) (hs ▸ Submodule.mem_sup_right hy)
  have h1 := hL L Ω t hb (V × V) V V'' μ ν f (A.prod B) (fun _ => 1) hW (is_unit_of_matrix_base_change ▸ hAB)
    (fun _ => one_pos) h_loc_14836 hsum
  set K := A.prod B ⊓ LinearMap.ker f
  have hKW : is_bounded_subspace μ K := hS L Ω t hb (V × V) V V μ (A.prod B) K hW inf_le_left
  have h_loc_10324 : K.map (LinearMap.fst Ω V V) = A ⊓ B := by
    ext x
    constructor
    · rintro ⟨⟨x', y⟩, wed_100, rfl⟩
      obtain ⟨wed_100, hk⟩ := Submodule.mem_inf.mp wed_100
      obtain ⟨hx, hy⟩ := Submodule.mem_prod.mp wed_100
      have hxy : x' = -y := eq_neg_of_add_eq_zero_left (by rw [LinearMap.mem_ker, hf] at hk; exact hk)
      refine Submodule.mem_inf.mpr ⟨hx, ?_⟩
      simp only [LinearMap.fst_apply]
      rw [hxy]
      exact B.neg_mem hy
    · intro hx
      obtain ⟨hxA, hxB⟩ := Submodule.mem_inf.mp hx
      refine ⟨(x, -x), Submodule.mem_inf.mpr ⟨Submodule.mem_prod.mpr ⟨hxA, B.neg_mem hxB⟩, ?_⟩, rfl⟩
      rw [LinearMap.mem_ker, hf, add_neg_cancel]
  have h_loc_4688 : K ⊓ LinearMap.ker (LinearMap.fst Ω V V) = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨x, y⟩ wed_100
    obtain ⟨wed_100, h0⟩ := Submodule.mem_inf.mp wed_100
    have hk := (Submodule.mem_inf.mp wed_100).2
    rw [LinearMap.mem_ker, hf] at hk
    rw [LinearMap.mem_ker, LinearMap.fst_apply] at h0
    simp only at hk h0
    subst h0
    rw [zero_add] at hk
    subst hk
    exact Submodule.zero_mem _
  have hfst : ∀ b, ∀ v ∈ K, ν b (LinearMap.fst Ω V V v) ≤ 1 * μ b v := fun b v _ => by
    rw [one_mul]
    exact le_sup_left
  have h2 := hL L Ω t hb (V × V) V V'' μ ν (LinearMap.fst Ω V V) K (fun _ => 1) hKW
    (h_loc_10324 ▸ hS L Ω t hb V V V ν (A ⊔ B) (A ⊓ B) hAB inf_le_sup) (fun _ => one_pos) h_loc_14836 hfst
  rw [is_unit_of_matrix_base_change, positive_place_functional_bound hI, mul_zero, add_zero] at h1
  rw [h_loc_10324, h_loc_4688, weighted_subspace_height_bot hI, positive_place_functional_bound hI, mul_zero, add_zero, sub_zero] at h2
  linarith

end w_arith.IntermediateFieldIndependence_2
