module
public import P.PointedFieldExtensionSpecialization_M97422
public import P.ExistsOfIndependentPowersAndDet_M98567
public import P.HomogeneousSystemFieldExtension_M23747

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

theorem pointed_extension_fintype_condition {k : Type} [Field k] [NumberField k] {r : ℕ} {h_arg_4678 : Type}
    {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k} (ω : HomogeneousMatrixFamily ρ) (o : Fin (r + 1)) (Z : PointedFieldExtension k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} [Fintype ι] (T : Finset ι)
    (coordinate_polynomials_1 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : w_arith.V.EffectiveForm_1.polynomial_coordinate_family_condition T coordinate_polynomials_1 x)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_mem_1890 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (coordinate_polynomials_1 i) = 0) (definable_exists_of_reindexing : Fin (r + 1) → ι)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (h_loc_1763 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (I₀ : Fin Z.n → Fin ω.g)
    (complex_function_pairing : ∀ a s, e (Z.gram_form_eq_quadratic_of_sum ω a (Z.D s)) = algebraMap _ _ (coordinate_power_series ω o w definable_exists_of_reindexing a (ν s)))
    (h_loc_12721 : ∀ I, e (Z.tangent_minor_cross_identity ω I₀ I) = algebraMap _ _ (indexed_power_series ω o w definable_exists_of_reindexing ν I₀ I))
    (h₀ : MvPowerSeries.constantCoeff (period_coordinate_series ω o w definable_exists_of_reindexing ν I₀) ≠ 0) {c d : ℕ}
    (R : Fin c → Fin Z.n → Fin ω.g) (C : Fin c ⊕ Fin d ≃ Fin Z.n)
    (exists_det_difference_representation : ∀ δ : Derivation ℚ Z.K Z.K, (∀ i, δ (Z.tangent_minor_cross_identity ω I₀ (R i)) = 0) →
      ∀ I, δ (Z.tangent_minor_cross_identity ω I₀ I) = 0)
    (hμ : MvPowerSeries.constantCoeff (Matrix.of fun i j =>
      MvPowerSeries.pderiv (ν (C (.inl j))) (indexed_power_series ω o w definable_exists_of_reindexing ν I₀ (R i))).det ≠ 0) :
    ∃ (P : Fin d → Fin ω.g) (V : Fin d → Derivation ℚ Z.K Z.K)
      (h_loc_11205 : Fin d → T → MvPowerSeries T F),
      (∀ j t, formal_series_relation x w (h_loc_11205 j t)) ∧
      (∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
        e (V j y) = algebraMap _ _ (∑ t, h_loc_11205 j t * MvPowerSeries.pderiv t Y)) ∧
      (∀ j I, V j (Z.tangent_minor_cross_identity ω I₀ I) = 0) ∧
      ∀ i j, Z.gram_form_eq_quadratic_of_sum ω (P i) (V j) = if i = j then 1 else 0 := by
  classical
  obtain ⟨V', commuting_span_involution_bound, h_le_1258, hV', h_arg_9904, h_arg_5473, hδ⟩ := pointed_field_extension_specialization ω o Z T coordinate_polynomials_1 x hx w hw0 h_mem_1890 hw
    definable_exists_of_reindexing e ν h_loc_1763 I₀ complex_function_pairing h_loc_12721 h₀ R C exists_det_difference_representation hμ
  obtain ⟨P, hP⟩ := exists_of_independent_powers_and_det
    (fun a t => MvPowerSeries.constantCoeff (coordinate_power_series ω o w definable_exists_of_reindexing a t)) I₀ ν
    (by rw [period_coordinate_series, RingHom.map_det] at h₀; exact h₀) C
    (fun j t => MvPowerSeries.constantCoeff (commuting_span_involution_bound j t)) (fun j j' => by rw [hδ]; split_ifs <;> simp)
  refine ⟨P, homogeneous_system_field_extension ω o Z T coordinate_polynomials_1 x hx w hw0 h_mem_1890 hw definable_exists_of_reindexing e I₀ V' commuting_span_involution_bound h_le_1258 hV' h_arg_9904
    h_arg_5473 P ?_⟩
  rw [RingHom.map_det]
  convert hP using 2
  ext i j
  simp [map_sum]

end Corollaries_1.GeneratedCotangent_1
