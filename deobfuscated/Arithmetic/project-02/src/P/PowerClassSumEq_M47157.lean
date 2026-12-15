import P.CommonValuationCriteria_M26430
import P.FgAdjoinAndIsTranscendenceBasis_M44677
import P.GeneratorIndex_M39399
import P.ExistsUnitBallGenerators_M84444

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2

open IntermediateField Module

namespace FieldCoordinates_1

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem coordinate_dichotomy_eq (N : IterateUpperBound L t) {b b' : AbsoluteValueExtensionPoint L t} (h : AbsoluteValueExtensionPoint.SamePowerClasses N b b') :
    b.exists_adjoin_coeffs_of_valuation_cover N = b'.exists_adjoin_coeffs_of_valuation_cover N := by
  unfold AbsoluteValueExtensionPoint.exists_adjoin_coeffs_of_valuation_cover
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, he⟩
    exact ⟨hs, w, hw, by rw [← h w hw, he]⟩
  · rintro ⟨hs, w, hw, he⟩
    exact ⟨hs, w, hw, by rw [h w hw, he]⟩

theorem same_power_classes_congr_right (N : IterateUpperBound L t) (c : AbsoluteValueExtensionPoint L t) {b b' : AbsoluteValueExtensionPoint L t} (h : AbsoluteValueExtensionPoint.SamePowerClasses N b b') :
    AbsoluteValueExtensionPoint.SamePowerClasses N c b ↔ AbsoluteValueExtensionPoint.SamePowerClasses N c b' := by
  constructor
  · intro hc a ha
    rw [hc a ha, h a ha]
  · intro hc a ha
    rw [hc a ha, h a ha]

theorem nonsingular_coordinate_system_smul {φ : AbsoluteValueExtensionPoint L t → ℝ} (hφ : Isn_100 φ) (c : ℝ) : Isn_100 (c • φ) := by
  obtain ⟨⟨N, h⟩, a, ha, hp⟩ := hφ
  exact ⟨⟨N, fun b b' hs => by simp [h b b' hs]⟩, a, ha, fun b hb => by simp [hp b hb]⟩

open Classical in
theorem power_class_sum_eq (hO : ∀ (N : IterateUpperBound L t) (b : AbsoluteValueExtensionPoint L t), uniform_extension_property fun b' => ¬AbsoluteValueExtensionPoint.SamePowerClasses N b b')
    (N : IterateUpperBound L t) (c : AbsoluteValueExtensionPoint L t) :
    Isn_100 fun b => if AbsoluteValueExtensionPoint.SamePowerClasses N c b then c.exists_adjoin_coeffs_of_valuation_cover N else 0 := by
  classical
  refine ⟨⟨N, fun b b' hs => ?_⟩, ?_⟩
  · simp only [propext (same_power_classes_congr_right N c hs)]
  · obtain ⟨a, ha, hp⟩ := hO N c
    exact ⟨a, ha, fun b hb => by simp [hp b hb]⟩

theorem uniform_extension_of_positive_functional (hA : ∀ p q : AbsoluteValueExtensionPoint L t → Prop, uniform_extension_property p → uniform_extension_property q → uniform_extension_property fun b => p b ∧ q b)
    (hI : PositivePlaceFunctional (mul_volume_ball_le_lintegral_of_circle_average (L := L) (t := t)))
    (hO : ∀ (N : IterateUpperBound L t) (b : AbsoluteValueExtensionPoint L t), uniform_extension_property fun b' => ¬AbsoluteValueExtensionPoint.SamePowerClasses N b b')
    (N : IterateUpperBound L t) (π : AbsoluteValueExtensionPoint L t → Place_1 L N.1) (hπ : place_projection_condition N π) (ψ : Place_1 L N.1 →₀ ℝ) :
    Isn_100 (fun b => ψ (π b) * b.exists_adjoin_coeffs_of_valuation_cover N) ∧
      mul_volume_ball_le_lintegral_of_circle_average (fun b => ψ (π b) * b.exists_adjoin_coeffs_of_valuation_cover N) = ψ.sum (fun _ x => x) / finrank L⟮t⟯ N.1 := by
  classical
  obtain ⟨hsurj, hiff, -⟩ := hπ
  choose σ hσ using hsurj
  have homogeneous_component_eq_self_1 : ∀ b, AbsoluteValueExtensionPoint.SamePowerClasses N (σ (π b)) b := fun b => (hiff _ _).mp (hσ (π b))
  let ι : Place_1 L N.1 → AbsoluteValueExtensionPoint L t → ℝ := fun P b => if AbsoluteValueExtensionPoint.SamePowerClasses N (σ P) b then (σ P).exists_adjoin_coeffs_of_valuation_cover N else 0
  have hι : ∀ P, Isn_100 (ι P) := fun P => power_class_sum_eq hO N (σ P)
  have heq : (fun b => ψ (π b) * b.exists_adjoin_coeffs_of_valuation_cover N) = ∑ P ∈ ψ.support, ψ P • ι P := by
    funext b
    rw [Finset.sum_apply]
    by_cases hb : π b ∈ ψ.support
    · rw [Finset.sum_eq_single (π b)]
      · simp [ι, homogeneous_component_eq_self_1 b, coordinate_dichotomy_eq N (homogeneous_component_eq_self_1 b)]
      · intro P _ hP
        have hn : ¬AbsoluteValueExtensionPoint.SamePowerClasses N (σ P) b := fun hs => hP (by rw [← (hiff _ _).mpr hs, hσ P])
        simp [ι, hn]
      · exact fun h => absurd hb h
    · rw [Finsupp.notMem_support_iff.mp hb, zero_mul]
      refine (Finset.sum_eq_zero fun P hP => ?_).symm
      have hn : ¬AbsoluteValueExtensionPoint.SamePowerClasses N (σ P) b := fun hs => hb (by rw [← (hiff _ _).mpr hs, hσ P]; exact hP)
      simp [ι, hn]
  obtain ⟨hs, hm⟩ := hI.pol_100 hA ψ.support (fun P => ψ P • ι P)
    fun P _ => nonsingular_coordinate_system_smul (hι P) (ψ P)
  refine ⟨heq ▸ hs, ?_⟩
  rw [heq, hm, Finsupp.sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [hI.smul (ψ P) (ι P) (hι P), hI.place N (σ P), mul_one_div]

end FieldCoordinates_1

theorem sum_of_terms_decomposition : is_sum_of_terms := by
  intro c hR hU hO hM L Ω _ _ _ t hb N π hπ ψ
  exact FieldCoordinates_1.uniform_extension_of_positive_functional (valuation_extension_result_1 c generator_index hR hU L Ω t hb) (hM L Ω t hb) (hO L Ω t hb) N π hπ ψ

end w_arith.IntermediateFieldIndependence_2
