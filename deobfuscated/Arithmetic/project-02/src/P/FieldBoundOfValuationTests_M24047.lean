import P.ExistsValuationAdaptedCoordinates_M64661

noncomputable section
namespace w_arith.UniformTestBounds
open has_bounded_polynomial_representation.V Polynomial SmoothCurve_1 CategoryTheory AlgebraicGeometry KaehlerDifferential AffineCoordinates

theorem field_bound_of_valuation_tests (h : NumberFieldValuationTests) : number_field_valuation_restriction := by
  intro K L _ _ _ _ _ _ m Q d k A S _ pos
  let w : AnalyticLocalSection K L m → L := fun c => d c.φ / c.val (derivative c.G)
  have good : ∀ j ∈ A.J, ∀ b, ∀ c ∈ (A.Δ j).exists_curve_derivation_bound b, c.Num_100 (hypersurface_of_finite_trdeg A.ρ j) Q ∧ d c.φ ≠ 0 ∧ w c ≠ 0 ∧
      ∀ y, c.ring (hypersurface_of_finite_trdeg A.ρ j) ≤ S.X.Pol_101 y → subring_pair_condition (c.ring (hypersurface_of_finite_trdeg A.ρ j)) (S.X.Pol_101 y) := fun j hj b c hc => by
    obtain ⟨e, g, -, i, u⟩ := (A.good j hj).exists_chart_for_parameter_fiber b c hc
    have n : d c.φ ≠ 0 := fun z => u.1 (by simp [AnalyticLocalSection.log_abs_eq_neg_weight_mul_ord, z, pos.ne'])
    refine ⟨g, n, div_ne_zero n (h.coordinate_fiber K L m Q _ c g).2.1, fun y le => ?_⟩
    have le' : (A.Δ j).ring (hypersurface_of_finite_trdeg A.ρ j) b ≤ c.ring (hypersurface_of_finite_trdeg A.ρ j) :=
      gen_mono_of_span_le.2 ⟨fun _ => algebra_map_mem_gen_1, Set.range_subset_iff.2 i⟩
    have hU := (S.exists_chart_for_parameter_fiber j hj).2.1 b
    exact (atlas_condition_of_smooth_coordinates hU ((hU.2.2.2 y).2 (le'.trans le))).mono le' le
  have cmp : ∀ j ∈ A.J, ∀ b, ∀ c ∈ (A.Δ j).exists_curve_derivation_bound b, ∀ j' ∈ A.J, ∀ b', ∀ c' ∈ (A.Δ j').exists_curve_derivation_bound b', ∀ y,
      c.ring (hypersurface_of_finite_trdeg A.ρ j) ≤ S.X.Pol_101 y → c'.ring (hypersurface_of_finite_trdeg A.ρ j') ≤ S.X.Pol_101 y → subring_element_condition (S.X.Pol_101 y) (w c / w c') :=
    fun j hj b c hc j' hj' b' c' hc' y le le' => by
      obtain ⟨g, n, z, l⟩ := good j hj b c hc
      obtain ⟨g', n', z', l'⟩ := good j' hj' b' c' hc'
      exact ⟨div_ne_zero z z', log_height_embedding_le h.coordinate_fiber h.affine_chart_to_sections g g' (l y le) (l' y le') d n',
        inv_div (w c) (w c') ▸ log_height_embedding_le h.coordinate_fiber h.affine_chart_to_sections g' g (l' y le') (l y le) d n⟩
  choose j hj b c hc O mem le exists_chart_for_parameter_fiber using S.local_sq_error_cutoff_estimate
  have on : ∀ y, ∀ z ∈ O y, (c y).ring (hypersurface_of_finite_trdeg A.ρ (j y)) ≤ S.X.Pol_101 z := fun y z => ((exists_chart_for_parameter_fiber y).2.2.2 z).1
  obtain ⟨f, -, lie_generators_eq_smul⟩ := on (genericPoint _) _ (mem _) (coordinate_mem_generated_field (.inl rfl))
  have ne : d (S.X.ι f) ≠ 0 := lie_generators_eq_smul ▸ (good _ (hj _) _ _ (hc _)).2.1
  have ex : ∀ y, ∃ e, regular_differential_on S.π (O y) (e • D _ _ f) ∧
      subring_element_condition ((c y).ring (hypersurface_of_finite_trdeg A.ρ (j y))) (d (S.X.ι f) * S.X.ι e / w (c y)) := fun y => by
    obtain ⟨g, n, -⟩ := good _ (hj y) _ _ (hc y)
    obtain ⟨⟨δ, h₁, h₂, u⟩, -⟩ := h.affine_chart_to_sections K L m Q _ _ g
    have u' := u ⟨_, coordinate_mem_generated_field (.inl rfl)⟩ rfl
    obtain ⟨hV, -, sup⟩ := S.exists_chart_for_parameter_fiber _ (hj y)
    obtain ⟨e, e₁, e₂⟩ := derivation_in_smooth_local_coordinates S hV (exists_chart_for_parameter_fiber y) ((le y).trans (by rw [sup]; cases b y <;> simp)) h₁ h₂ _
      (div_ne_zero_iff.1 u'.1).1 f ne
    refine ⟨e, e₁, ?_⟩
    convert order_zero_inv u' using 1
    rw [e₂]
    simp only [w]
    field_simp
  choose e nodal unit using ex
  have mat : S.PolynomialBaseCompatibility (d (S.X.ι f)) e w := fun j' hj' b' c' hc' y le' => by
    convert place_condition_mul_unit (subring_element_mono (unit y) (on y y (mem y)))
      (cmp _ (hj y) _ _ (hc y) j' hj' b' c' hc' y (on y y (mem y)) le') using 1
    rw [div_mul_div_cancel₀ (good _ (hj y) _ _ (hc y)).2.2.1]
  refine ⟨D _ _ f, e, d (S.X.ι f), fun z => ne ?_, fun y => ⟨O y, e y, mem y, nodal y, fun z hz => ?_⟩, mat⟩
  · obtain ⟨l, l₁, l₂⟩ := exists_common_number_field S
    rw [← l₂, z, ← zero_smul S.X.X.functionField (0 : Ω[S.X.X.functionField⁄Base S.π]), l₁, map_zero, zero_mul]
  · rw [← is_unit_at_iff_valuation_eq_one, map_div₀]
    convert place_condition_mul_unit (subring_element_mono (unit y) (on y z hz)) (order_zero_inv (mat _ (hj y) _ _ (hc y) z (on y z hz))) using 1
    have := (good _ (hj y) _ _ (hc y)).2.2.1
    field_simp

end w_arith.UniformTestBounds
