module
public import P.FractionalLinearDifference_M62941

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

open Complex IntegralPolynomialModules

private theorem distance_condition_isometry_iff {α β : Type} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (e : α ≃ᵢ β) {g : ℕ} {p q : α} : distance_condition g (e p) (e q) ↔ distance_condition g p q := by
  simp only [distance_condition, e.dist_eq]

private theorem finite_condition_of_preimage {α β : Type} [PseudoMetricSpace α]
    [PseudoMetricSpace β] (e : α ≃ᵢ β) {n g b : ℕ} {S Γ : Set β}
    (h : relative_counting_condition n g b (e ⁻¹' S) (e ⁻¹' Γ)) : relative_counting_condition n g b S Γ := by
  rintro u w ⟨hu, h_subset_95, h_loc_1141⟩ hw h_loc_23872 hwu z hz i
  have hbase : bounded_polynomial_configuration g (e ⁻¹' S ∩ e ⁻¹' Γ) (e.symm ∘ u) :=
    ⟨e.symm.injective.comp hu, fun i ↦ by simpa using h_subset_95 i,
      fun i j ↦ by simpa [distance_condition_isometry_iff] using (distance_condition_isometry_iff e.symm).2 (h_loc_1141 i j)⟩
  have h_loc_19040 : bounded_tuple_condition g (Set.range (e.symm ∘ w)) (e.symm ∘ u) := by
    rintro _ ⟨j, rfl⟩ i
    exact (distance_condition_isometry_iff e.symm).2 (hwu (w j) ⟨j, rfl⟩ i)
  have key := h (e.symm ∘ u) (e.symm ∘ w) hbase (e.symm.injective.comp hw)
    (fun j ↦ by simpa using h_loc_23872 j) h_loc_19040 (e.symm z) (by simpa using hz) i
  simpa using (distance_condition_isometry_iff e.symm).1 key

theorem dedekind_field_estimate_10 : dedekind_height_condition_43 := by
  intro G
  let e : ℂ ≃ᵢ EuclideanSpace ℝ (Fin 2) := orthonormalBasisOneI.repr.toIsometryEquiv
  have hS {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : planar_set_condition_1 S) :
      complex_set_condition_1 (e ⁻¹' S) := by
    intro z hz w hw
    obtain ⟨t, ht⟩ := hS _ hz _ hw
    exact ⟨t, by rw [← dist_eq_norm, ← e.dist_eq, ht]⟩
  refine ⟨fun hL g S hRS a b c hab ↦ ?_, fun hC g S hRS c r hr ↦ ?_⟩
  · have h_loc_17868 : e ⁻¹' planar_region a b c = complex_region_1 a b c := by
      ext z
      simp [planar_region, complex_region_1, e]
    exact finite_condition_of_preimage e (h_loc_17868 ▸ hL g _ (hS hRS) a b c hab)
  · have h_mem_2355 : e ⁻¹' Metric.sphere c r = Metric.sphere (e.symm c) r := by
      ext z
      rw [Set.mem_preimage, Metric.mem_sphere, Metric.mem_sphere, ← e.dist_eq,
        e.apply_symm_apply]
    exact finite_condition_of_preimage e (h_mem_2355 ▸ hC g _ (hS hRS) (e.symm c) r hr)

end Corollaries_1.NumberFieldPolynomials_4
