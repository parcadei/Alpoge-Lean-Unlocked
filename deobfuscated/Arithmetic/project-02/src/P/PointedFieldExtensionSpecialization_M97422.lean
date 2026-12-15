module
public import P.CoordinateSeriesRelation_M34349
public import P.DetNeZeroOfUnitImage_M07685
public import P.IsUnitDetOfConstantCoeffNeZero_M40648
public import P.FinsetSumDerivationApply_M25785


@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

theorem pointed_field_extension_specialization {k : Type} [Field k] [NumberField k] {r : ℕ} {h_arg_4678 : Type}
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
    ∃ (V' : Fin d → Derivation ℚ Z.K Z.K) (commuting_span_involution_bound : Fin d → T → MvPowerSeries T F),
      (∀ j t, formal_series_relation x w (commuting_span_involution_bound j t)) ∧
      (∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
        e (V' j y) = algebraMap _ _ (∑ t, commuting_span_involution_bound j t * MvPowerSeries.pderiv t Y)) ∧
      (∀ j a, e (Z.gram_form_eq_quadratic_of_sum ω a (V' j)) =
        algebraMap _ _ (∑ t, commuting_span_involution_bound j t * coordinate_power_series ω o w definable_exists_of_reindexing a t)) ∧
      (∀ j I, V' j (Z.tangent_minor_cross_identity ω I₀ I) = 0) ∧
      ∀ j j', commuting_span_involution_bound j (ν (C (.inr j'))) = if j = j' then 1 else 0 := by
  classical
  let A : Matrix (Fin c) (Fin c ⊕ Fin d) Z.K := Matrix.of fun i b => Z.D (C b) (Z.tangent_minor_cross_identity ω I₀ (R i))
  let M : Matrix (Fin c) (Fin c ⊕ Fin d) (MvPowerSeries T F) :=
    Matrix.of fun i b => MvPowerSeries.pderiv (ν (C b)) (indexed_power_series ω o w definable_exists_of_reindexing ν I₀ (R i))
  have h_mem_1466 : ∀ i b, e (A i b) = algebraMap _ _ (M i b) := fun i b => h_loc_1763 _ _ _ (h_loc_12721 _)
  have h_loc_386 : ∀ i b, formal_series_relation x w (M i b) := fun i b =>
    formal_series_relation.bounded_of_pderiv_relations hx hw0 h_mem_1890 hw (formal_series_relation_of_nonzero ω o hx hw0 h_mem_1890 hw definable_exists_of_reindexing ν I₀ (R i) h₀) _
  let scale_dominates_family : Matrix (Fin c) (Fin c) Z.K := Matrix.of fun i j => A i (.inl j)
  let signed_level_action_growth_bounds : Matrix (Fin c) (Fin c) (MvPowerSeries T F) := Matrix.of fun i j => M i (.inl j)
  have h_loc_7084 : ∀ i j,
      (e : Z.K →+* FractionRing (MvPowerSeries T F)) (scale_dominates_family i j) = algebraMap _ _ (signed_level_action_growth_bounds i j) :=
    fun i j => h_mem_1466 i (.inl j)
  have h_ne_zero_114 : MvPowerSeries.constantCoeff signed_level_action_growth_bounds.det ≠ 0 := hμ
  have h_loc_12762 : IsUnit signed_level_action_growth_bounds.det := is_unit_det_of_constant_coeff_ne_zero h_ne_zero_114
  have h_ne_zero_922 : scale_dominates_family.det ≠ 0 := det_ne_zero_of_unit_image _ h_loc_7084 h_loc_12762
  have hinv : ∀ i j, e (scale_dominates_family⁻¹ i j) = algebraMap _ _ (signed_level_action_growth_bounds⁻¹ i j) :=
    map_inverse_entry_eq _ h_loc_7084 h_loc_12762
  have h_loc_11881 : ∀ i j, formal_series_relation x w (signed_level_action_growth_bounds⁻¹ i j) :=
    formal_series_relation.formal_relation_matrix_inv hw0 (fun i j => h_loc_386 i (.inl j)) h_ne_zero_114
  let v : Fin d → Fin c ⊕ Fin d → Z.K := fun j =>
    Sum.elim (-(scale_dominates_family⁻¹.mulVec fun i => A i (.inr j))) (Pi.single j 1)
  let U : Fin d → Fin c ⊕ Fin d → MvPowerSeries T F := fun j =>
    Sum.elim (-(signed_level_action_growth_bounds⁻¹.mulVec fun i => M i (.inr j))) (Pi.single j 1)
  have hvU : ∀ j b, e (v j b) = algebraMap _ _ (U j b) := by
    intro j b
    rcases b with i | j'
    · simp only [v, U, Sum.elim_inl, Pi.neg_apply, Matrix.mulVec, dotProduct, map_neg, map_sum,
        map_mul, hinv, h_mem_1466]
    · simp only [v, U, Sum.elim_inr, Pi.single_apply]
      split_ifs <;> simp
  have h_loc_23221 : ∀ (p : Prop) [Decidable p],
      formal_series_relation x w (if p then 1 else 0 : MvPowerSeries T F) := fun p _ => by
    simpa [apply_ite] using formal_relation_constant (x := x) (w := w) (if p then 1 else 0)
  have h_loc_248 : ∀ j b, formal_series_relation x w (U j b) := by
    intro j b
    rcases b with i | j'
    · simp only [U, Sum.elim_inl, Pi.neg_apply, Matrix.mulVec, dotProduct]
      exact (formal_series_relation.pol_100 _ fun l _ => (h_loc_11881 i l).mul (h_loc_386 l (.inr j))).exi_106
    · simpa only [U, Sum.elim_inr, Pi.single_apply] using h_loc_23221 _
  let V' : Fin d → Derivation ℚ Z.K Z.K := fun j => ∑ b, v j b • Z.D (C b)
  let commuting_span_involution_bound : Fin d → T → MvPowerSeries T F := fun j t => ∑ b, U j b * (if t = ν (C b) then 1 else 0)
  refine ⟨V', commuting_span_involution_bound, ?_, ?_, ?_, ?_, ?_⟩
  · intro j t
    exact formal_series_relation.pol_100 _ fun b _ => (h_loc_248 j b).mul (h_loc_23221 _)
  · intro j y Y hy
    exact derivation_sum_formal_coordinates Z (fun b y Y hy => power_series_coordinate_derivation Z h_loc_1763 (C b) hy) (hvU j) hy
  · intro j a
    exact power_series_derivation_linear_combination Z ω (fun b a => coordinate_power_series_partial_derivative Z ω complex_function_pairing a (C b)) (hvU j) a
  · intro j
    refine exists_det_difference_representation (V' j) fun i => ?_
    have h := congrFun (mul_vec_block_kernel A h_ne_zero_922 j) i
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at h
    rw [← h]
    simp only [V']
    rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Derivation.coeFn_coe, Derivation.smul_apply, smul_eq_mul, mul_comm]
    rfl
  · intro j j'
    simp only [commuting_span_involution_bound, ν.apply_eq_iff_eq, C.apply_eq_iff_eq, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, U, Sum.elim_inr, Pi.single_apply]
    exact if_congr eq_comm rfl rfl

end Corollaries_1.GeneratedCotangent_1
