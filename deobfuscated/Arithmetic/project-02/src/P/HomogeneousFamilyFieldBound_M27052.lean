module
public import P.CotangentSpanEqTop_M60912
public import P.GramFormBasisExpansion_M29318
public import P.HomogeneousMatrixNormalizedBound_M58616
public import P.HomogeneousFamilyFieldBound_M17258

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial GeneratedCotangent_1

theorem HomogeneousCoefficientSystem.homogeneous_family_field_bound (h_loc_23403 : dedekind_number_field_condition_5)
    {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {h_arg_4678 : Type}
    {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k} (ω : HomogeneousCoefficientSystem ρ) (hω : ω.Closed_1)
    (hD : GeneratedCotangent_1.effective_coset_condition_1 g θ _ ω.generated_cotangent_of_homogeneous_system)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1))
    (h_ne_208 : z o = 1) (hΛ : ω.Λ o = ∅) {ι : Type} [Fintype ι] (T : Finset ι)
    (coordinate_polynomials_1 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : w_arith.V.EffectiveForm_1.polynomial_coordinate_family_condition T coordinate_polynomials_1 x) (m : ℕ)
    (hm : ∀ i ∉ T, w_arith.V.EffectiveForm_1.Bounded_1 m (coordinate_polynomials_1 i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (definable_exists_of_reindexing : Fin (r + 1) → ι) (h_mem_467 : ι) (hxc : ∀ l, x (definable_exists_of_reindexing l) = z l) (h_loc_6906 : x h_mem_467 = algebraMap k F θ)
    (hcov : ∀ i, i = h_mem_467 ∨ ∃ l, i = definable_exists_of_reindexing l)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_mem_1890 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (coordinate_polynomials_1 i) = 0) (h_loc_4089 : w h_mem_467 = algebraMap F (MvPowerSeries T F) (x h_mem_467))
    (Z : PointedFieldExtension k r) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (h_mem_190 : Z.o = o) (h_loc_16558 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (definable_exists_of_reindexing l)))
    (h_loc_1763 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (h_loc_1613 : ∀ i, aeval Z.ξ (ρ i) = 0) (I₀ : Fin Z.n → Fin ω.g)
    (hI₀ : Z.row_100 (fun a i => Z.gram_form_eq_quadratic_of_sum ω.generated_cotangent_of_homogeneous_system a (Z.D i)) I₀ ≠ 0)
    (hnew : ∀ h : MvPolynomial ι ℤ, w_arith.V.EffectiveForm_1.Bounded_1 (EffectiveForm_1.size_parameter m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    (hnot : ¬ (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.row_100 (fun a i => Z.gram_form_eq_quadratic_of_sum ω.generated_cotangent_of_homogeneous_system a (Z.D i)) I / Z.row_100 (fun a i => Z.gram_form_eq_quadratic_of_sum ω.generated_cotangent_of_homogeneous_system a (Z.D i)) I₀))
        (Z.ξ l))) :
    ω.dyadic_derivation_condition fun l => algebraMap F (AlgebraicClosure F) (z l) := by
  classical
  have hinj : Function.Injective
      (algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))) :=
    IsFractionRing.injective _ _
  have he : Function.Injective e := (e : Z.K →+* FractionRing (MvPowerSeries T F)).injective
  have int_109 : ω.projective_chart_condition_1 Z.o Z.ξ := ⟨by rw [h_mem_190]; exact hΛ, Z.one, h_loc_1613⟩
  have hnot' : ¬ ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Z.tangent_minor_cross_identity ω.generated_cotangent_of_homogeneous_system I₀))) (Z.ξ l) :=
    hnot
  obtain ⟨c, d, R, C, hd, hμK, exists_det_difference_representation, h_loc_17349⟩ :=
    cotangent_frame_of_det_ne_zero (ω := ω.generated_cotangent_of_homogeneous_system) (Z := Z) h_loc_23403 (ω.cotangent_bracket_identity hω Z int_109) I₀ hI₀ hnot'
  have complex_function_pairing := homogeneous_matrix_chart_bound ω.generated_cotangent_of_homogeneous_system o Z T w definable_exists_of_reindexing e h_mem_190 h_loc_16558 ν h_loc_1763
  have hf₀ : period_coordinate_series ω.generated_cotangent_of_homogeneous_system o w definable_exists_of_reindexing ν I₀ ≠ 0 := by
    intro h
    apply hI₀
    apply he
    rw [homogeneous_family_at_point ω.generated_cotangent_of_homogeneous_system o Z T w definable_exists_of_reindexing e h_mem_190 h_loc_16558 ν h_loc_1763, h, map_zero, map_zero]
  have h₀ := effective_coset_point_condition ω.generated_cotangent_of_homogeneous_system hD o T coordinate_polynomials_1 x hx m hm hcard hgm definable_exists_of_reindexing h_mem_467 h_loc_6906 w hw0
    h_mem_1890 hw h_loc_4089 hnew ν I₀ hf₀
  have h_loc_12721 := fun I => pointed_extension_finite_family_condition ω.generated_cotangent_of_homogeneous_system o Z T w definable_exists_of_reindexing e h_mem_190 h_loc_16558 ν h_loc_1763 I₀ I h₀
  have hμ0 : (Matrix.of fun i j =>
      MvPowerSeries.pderiv (ν (C (.inl j))) (indexed_power_series ω.generated_cotangent_of_homogeneous_system o w definable_exists_of_reindexing ν I₀ (R i))).det ≠ 0 := by
    intro h
    apply hμK
    apply he
    rw [map_zero, AlgHom.map_det]
    have hM : e.mapMatrix (Matrix.of fun i j => Z.D (C (.inl j)) (Z.tangent_minor_cross_identity ω.generated_cotangent_of_homogeneous_system I₀ (R i))) =
        (algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))).mapMatrix
          (Matrix.of fun i j =>
            MvPowerSeries.pderiv (ν (C (.inl j))) (indexed_power_series ω.generated_cotangent_of_homogeneous_system o w definable_exists_of_reindexing ν I₀ (R i))) := by
      ext i j
      exact h_loc_1763 _ _ _ (h_loc_12721 _)
    rw [hM, ← RingHom.map_det, h, map_zero]
  have hμ := effective_coset_coordinate_condition ω.generated_cotangent_of_homogeneous_system hD o T coordinate_polynomials_1 x hx m hm hcard hgm definable_exists_of_reindexing h_mem_467
    h_loc_6906 w hw0 h_mem_1890 hw h_loc_4089 hnew ν I₀ h₀ R (fun j => ν (C (.inl j))) hμ0
  obtain ⟨P, V, h_loc_11205, hcU, hV, h_loc_1771, h_loc_17346⟩ :=
    pointed_extension_fintype_condition ω.generated_cotangent_of_homogeneous_system o Z T coordinate_polynomials_1 x hx w hw0 h_mem_1890 hw definable_exists_of_reindexing e ν h_loc_1763 I₀ complex_function_pairing h_loc_12721 h₀ R C exists_det_difference_representation hμ
  obtain ⟨hcomm, hconst⟩ := h_loc_17349 P V h_loc_1771 h_loc_17346
  have h_loc_16179 := power_series_fraction_field_embedding_condition Z T w definable_exists_of_reindexing e h_loc_16558 h_mem_467 hcov x h_mem_1890 h_loc_4089 V h_loc_11205 hV hcomm
  let U : Fin d → Derivation F (MvPowerSeries T F) (MvPowerSeries T F) :=
    fun j => ∑ t, h_loc_11205 j t • MvPowerSeries.pderiv t
  have hU (j : Fin d) (f : MvPowerSeries T F) : U j f = ∑ t, h_loc_11205 j t * MvPowerSeries.pderiv t f := by
    simp [U]
  have hUc : ∀ i j f, U i (U j f) = U j (U i f) := commute_of_pderiv_compatibility h_loc_11205 h_loc_16179
  let ε : MvPowerSeries T F →ₐ[F] AlgebraicClosure F :=
    { (algebraMap F (AlgebraicClosure F)).comp MvPowerSeries.constantCoeff with
      commutes' := fun a => by simp [MvPowerSeries.algebraMap_apply] }
  obtain ⟨Φ, h_loc_3015, h_mem_943⟩ := exists_taylor_hom_of_commuting_derivations U hUc ε
  have h_loc_3196 : ∀ i j, ∑ t, h_loc_11205 j t * MvPowerSeries.pderiv t (indexed_power_series ω.generated_cotangent_of_homogeneous_system o w definable_exists_of_reindexing ν I₀ (R i)) = 0 := by
    intro i j
    apply hinj
    rw [← hV j _ _ (h_loc_12721 _), h_loc_1771, map_zero, map_zero]
  have hP : ∀ i j, ∑ t, h_loc_11205 j t * coordinate_power_series ω.generated_cotangent_of_homogeneous_system o w definable_exists_of_reindexing (P i) t = if i = j then 1 else 0 := by
    intro i j
    apply hinj
    rw [← homogeneous_family_over_extension ω.generated_cotangent_of_homogeneous_system o Z T w definable_exists_of_reindexing e h_mem_190 h_loc_16558 (V j) (h_loc_11205 j) (hV j), h_loc_17346]
    split_ifs <;> simp
  have hκ : ∀ i j a,
      ∑ t, h_loc_11205 i t * MvPowerSeries.pderiv t (∑ t', h_loc_11205 j t' * coordinate_power_series ω.generated_cotangent_of_homogeneous_system o w definable_exists_of_reindexing a t') = 0 := by
    intro i j a
    apply hinj
    rw [← hV i _ _ (homogeneous_family_over_extension ω.generated_cotangent_of_homogeneous_system o Z T w definable_exists_of_reindexing e h_mem_190 h_loc_16558 (V j) (h_loc_11205 j) (hV j) a), hconst,
      map_zero, map_zero]
  have h_loc_345 : ∀ i, aeval (fun l => w (definable_exists_of_reindexing l)) (ρ i) = 0 := by
    intro i
    apply hinj
    have h1 := MvPolynomial.comp_aeval_apply (fun l => w (definable_exists_of_reindexing l))
      (IsScalarTower.toAlgHom k (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))) (ρ i)
    have h2 := MvPolynomial.comp_aeval_apply Z.ξ e (ρ i)
    rw [IsScalarTower.coe_toAlgHom'] at h1
    rw [map_zero, h1, ← map_zero e, ← h_loc_1613 i, h2]
    simp only [h_loc_16558]
  have hwo : w (definable_exists_of_reindexing o) = 1 := by
    apply hinj
    rw [map_one, ← h_loc_16558, ← h_mem_190, Z.one, map_one]
  exact ω.homogeneous_matrix_normalized_bound z o h_ne_208 hΛ T coordinate_polynomials_1 x hx definable_exists_of_reindexing h_mem_467 hxc hcov w hw0 h_mem_1890 hw h_loc_4089 hwo h_loc_345 hd (C.trans ν)
    h_loc_11205 hcU Φ (fun f => h_loc_3015 f) (fun j f => by rw [h_mem_943, hU])
    (fun i => indexed_power_series ω.generated_cotangent_of_homogeneous_system o w definable_exists_of_reindexing ν I₀ (R i))
    (fun i => formal_series_relation_of_nonzero ω.generated_cotangent_of_homogeneous_system o hx hw0 h_mem_1890 hw definable_exists_of_reindexing ν I₀ (R i) h₀) h_loc_3196 hμ P hP hκ

end Corollaries_1.LogCotangent_1
