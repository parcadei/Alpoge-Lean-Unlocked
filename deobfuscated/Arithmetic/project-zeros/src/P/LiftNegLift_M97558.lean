module

public import P.CoordinateExtensionVectorEstimate_M66060
public import P.BlockMatrixActionOutsideRange_M18455
public import P.MatrixFactorZero_M50049
public import P.UniformizationRowSum_M01645
public import P.ExistsIntegralReindexing_M68406
public import P.FiniteUnionLeSum_M19182
public import P.ScaledEntropyErrorLeInvPow_M44968
public import P.MapFinsetSum_M10057
public import P.ExistsDerivationOverAlgebraicExtension_M42796
import P.EntropyLeOfObservable_M67268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.MatrixMeasure_9.RootEnumerationCertificate

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem lift_neg_lift {R : Type*} [CommRing R] {r : ℕ} (s : R) (y : Fin (r + 1) → R) :
    PrimeMeasureTheory.exists_unique_power_series_lift (-s) (PrimeMeasureTheory.exists_unique_power_series_lift s y) = y := by
  unfold PrimeMeasureTheory.exists_unique_power_series_lift
  rw [Matrix.mulVec_mulVec, PrimeMeasureTheory.matrix_family_mul, neg_add_cancel, PrimeMeasureTheory.matrix_factor_zero, Matrix.one_mulVec]

def coordinate_reindex_equiv {R : Type*} [CommRing R] {κ Λ : Type*} {r : ℕ} (s : R) :
    ((κ × Fin (r + 1)) × Λ → R) ≃ ((κ × Fin (r + 1)) × Λ → R) where
  toFun z x := PrimeMeasureTheory.exists_unique_power_series_lift s (fun l => z ((x.1.1, l), x.2)) x.1.2
  invFun z x := PrimeMeasureTheory.exists_unique_power_series_lift (-s) (fun l => z ((x.1.1, l), x.2)) x.1.2
  left_inv z := funext fun x => congrFun (lift_neg_lift s fun l => z ((x.1.1, l), x.2)) x.1.2
  right_inv z := funext fun x => by
    have h := congrFun (lift_neg_lift (-s) fun l => z ((x.1.1, l), x.2)) x.1.2
    rw [neg_neg] at h
    exact h

theorem prime_power_coordinate_exception_bound (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (n : ℕ) {q : ℕ}
    (Z : characteristic_locus → mem_of_coordinate_extension w.D q) (F₀ : characteristic_locus → w.D → ZMod ((P : ℕ) ^ n)) (Q : characteristic_locus → w.D → Fin (q / (P : ℕ) ^ n))
    (hX : ∀ j, thi_100 (fun o => (((Z o j).val : ℕ) : ℤ) ≠
      (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q)
    (τ' : L ≃ₐ[ℚ] L) :
    thi_100 (fun o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (fun τ : L ≃ₐ[ℚ] L =>
             (w.prime_power_reduction P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) (F₀ o) τ' ≠
             w.pow_100 P n (τ' • w.conjugate_integer_family 1 Z o)) ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q := by
  classical
  have hrd : ∀ a, w.pow_100 P n a = w.prime_power_reduction P hP n a := fun a => by rw [FlatUltrafilterModel.pow_100, dif_pos hP]; rfl
  have hsub : ∀ o, real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (fun τ : L ≃ₐ[ℚ] L =>
        (w.prime_power_reduction P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) (F₀ o) τ' ≠
        w.pow_100 P n (τ' • w.conjugate_integer_family 1 Z o) →
      ∃ j : w.D, (((Z o j).val : ℕ) : ℤ) ≠ (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ) := by
    intro o ho
    by_contra hc
    push_neg at hc
    apply ho
    have h_loc_9511 : F₀ o = fun j => ((((Z o j).val : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
      funext j
      have h := congrArg (fun z : ℤ => (z : ZMod ((P : ℕ) ^ n))) (hc j)
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val] at h
      rw [Int.cast_natCast]
      exact h.symm
    rw [h_loc_9511, hrd]
    simp only [real_linear_of_complex_matrix, FlatUltrafilterModel.conjugate_integer_family, com_125.Field.exists_uniform_adjoint_residual_bound, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
      Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm τ' (((Z o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
  calc _ ≤ thi_100 (fun o => ∃ j : w.D, (((Z o j).val : ℕ) : ℤ) ≠
          (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ)) :=
        MeasureTheory.measureReal_mono (fun o ho => hsub o ho)
    _ ≤ ∑ j : w.D, thi_100 (fun o => (((Z o j).val : ℕ) : ℤ) ≠
          (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ)) := GlobalMeasure.finite_union_le_sum _
    _ ≤ ∑ _j : w.D, (((P : ℕ) ^ n : ℕ) : ℝ) / q := Finset.sum_le_sum fun j _ => hX j
    _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

theorem galois_special_linear_bound {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ]
    (hcard : (Fintype.card ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {q₂ : ℕ} [NeZero q₂]
    (h_loc_15676 : ContainsSpecialLinear_1 ω S n q₂) {P : Nat.Primes} (hP : P ∈ ω.S) (h_le_6114 : (n : ℝ) * Real.log P ≤ S)
    (Z : κ × Fin (r + 1) → characteristic_locus → mem_of_coordinate_extension w.D q₂)
    (F₀ : κ × Fin (r + 1) → characteristic_locus → w.D → ZMod ((P : ℕ) ^ n))
    (Q : κ × Fin (r + 1) → characteristic_locus → w.D → Fin (q₂ / (P : ℕ) ^ n))
    {m : ℕ} [NeZero m] (U : κ × Fin (r + 1) → characteristic_locus → mem_of_coordinate_extension w.D m)
    (h_loc_3372 : siegel_uniformization_1 (exi_114 (exi_114 (fun o x => F₀ x o) fun o x => Q x o) fun o ν => U ν o))
    (hX : ∀ x j, thi_100 (fun o => (((Z x o j).val : ℕ) : ℤ) ≠
      (((F₀ x o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q₂)
    (v : ℤ) (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ ν : κ × Fin (r + 1) × w.D, com_125.nonnegative_function_family_bound n (A ν.1 ν.2.1)) (ϱ : ℝ≥0)
    (h_le_309 : (ϱ : ℝ) ≤ S) (h_loc_1054 : ∀ (ν : κ × Fin (r + 1) × w.D) μ, A ν.1 ν.2.1 0 μ ≤ ϱ)
    (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n))
    (hE : w.prime_power_approximation_1 P n (local_component_lifting S) E fun ν => w.conjugate_integer_family 1 (Z ν)) :
    dist (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
          PrimeMeasureTheory.exists_unique_power_series_lift (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1))
      (galois_residue_profile w P n A (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E) ≤ S ^ (-5 : ℝ) := by
  classical
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hPs : P ∈ w.GermExpressionBound := hreg.2.1 hP
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · unfold galois_residue_profile com_125.FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt com_125.FlatUltrafilterModel.con_100
    simp only [dif_neg h7]
    rw [PrimeIndexedMeasures.finset_sum_character_zero (fun _ _ => rfl), PrimeIndexedMeasures.finset_sum_character_zero (fun _ _ => rfl), dist_self]
    exact Real.rpow_nonneg hS0.le _
  haveI := (w.core P).dense
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h_le_2458 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Module.finrank_eq_card_basis (w.is_transcendence_basis_sum_elim 1), NumberField.RingOfIntegers.rank, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  let eq : (L ≃ₐ[ℚ] L) ≃ w.D := Fintype.equivOfCardEq h_le_2458
  let coordinate_polynomials_1 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod ((P : ℕ) ^ n) := fun τ' =>
    (w.prime_power_reduction P hPs n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1) := w.reduction_comp_galois hPs n
  let h_loc_12532 : mem_of_coordinate_extension w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) := Equiv.ofBijective _ hb
  let adjoint_translation_formula : (κ × Fin (r + 1) → mem_of_coordinate_extension w.D ((P : ℕ) ^ n)) ≃ ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    ((Equiv.piCongrRight fun _ => h_loc_12532).trans (Equiv.curry _ _ _).symm).trans (coordinate_reindex_equiv (v : ZMod ((P : ℕ) ^ n)))
  let T1 : (κ × Fin (r + 1) → mem_of_coordinate_extension w.D ((P : ℕ) ^ n)) ≃ ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    ((Equiv.piCongrRight fun _ => eq.symm.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _).symm).trans
      (coordinate_reindex_equiv (v : ZMod ((P : ℕ) ^ n)))
  have hF0 : siegel_uniformization_1 fun o x => F₀ x o := h_loc_3372.exists_level_three_translate.exists_level_three_translate
  have hG : siegel_uniformization_1 fun o => adjoint_translation_formula (fun y => F₀ y o) := hF0.comp (uniform_fibers_of_equiv adjoint_translation_formula)
  have dimension_eq : siegel_uniformization_1 fun o => T1 (fun y => F₀ y o) := hF0.comp (uniform_fibers_of_equiv T1)
  have number_field_polynomial_4 : siegel_uniformization_1 fun o (y : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) => E y o := by convert hE.1
  have hX2 : siegel_uniformization_1 fun o => coordinate_reindex_equiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) :=
    number_field_polynomial_4.comp (uniform_fibers_of_equiv (coordinate_reindex_equiv (v : ZMod ((P : ℕ) ^ n))))
  have hA' : ∀ x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L), com_125.nonnegative_function_family_bound n (A x.1.1 x.1.2) :=
    fun x => hA (x.1.1, x.1.2, eq x.2)
  have h_loc_5433 : ∀ x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L), ∀ μ ∈ Ari_102.Pri_101.ima_100 (P : ℕ), A x.1.1 x.1.2 0 μ ≤ ϱ :=
    fun x μ _ => h_loc_1054 (x.1.1, x.1.2, eq x.2) μ
  let e1 : κ × Fin (r + 1) × w.D ≃ (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) :=
    (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (Equiv.refl _) eq.symm)
  have twisted_real_part_cosine_bound := com_125.FlatUltrafilterModel.prime_weights_reindex w.exists_derivation_over_algebraic_extension P n e1 hA' (E := fun x o => T1 (fun y => F₀ y o) x) dimension_eq
  have hLHS : w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1)
      (fun (ν : κ × Fin (r + 1) × w.D) o => PrimeMeasureTheory.exists_unique_power_series_lift (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1) =
      w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2)
        (fun x o => T1 (fun y => F₀ y o) x) := by
    refine Eq.trans ?_ twisted_real_part_cosine_bound
    congr 1
    funext ν o
    obtain ⟨k, i, j⟩ := ν
    show _ = PrimeMeasureTheory.exists_unique_power_series_lift (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (k, l) o (eq (eq.symm j))) i
    rw [Equiv.apply_symm_apply]
  have h_loc_15115 : galois_residue_profile w P n A (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E =
      w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2)
        (fun x o => coordinate_reindex_equiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) x) := rfl
  have h_loc_6740 : ∀ F : characteristic_locus → (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n),
      w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2) (fun x o => F o x) =
        (w.exists_derivation_over_algebraic_extension.core P).exi_102 (com_125.Cone.homogeneous_mem_span_of_degree_gt (w.exists_derivation_over_algebraic_extension.sys P h7) n (fun x => A x.1.1 x.1.2) F) := by
    intro F
    simp only [com_125.FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt, com_125.Cone.homogeneous_mem_span_of_degree_gt, com_125.map_finset_sum_2]
    congr 1
    funext i
    simp only [com_125.FlatUltrafilterModel.con_100, dif_pos h7]
  have h_loc_19995 := h_loc_6740 fun o => T1 (fun y => F₀ y o)
  have h_loc_9570 := h_loc_6740 fun o => coordinate_reindex_equiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o)
  beta_reduce at h_loc_19995 h_loc_9570
  rw [hLHS, h_loc_15115, h_loc_19995, h_loc_9570, (w.exists_derivation_over_algebraic_extension.core P).coordinate_map_isometry.dist_eq]
  let g : Matrix (L ≃ₐ[ℚ] L) (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ n)) := fun τ' τ'' => coordinate_polynomials_1 τ' (w.is_transcendence_basis_sum_elim 1 (eq τ''))
  have h_loc_6259 : ∀ y : mem_of_coordinate_extension w.D ((P : ℕ) ^ n), Matrix.mulVec g (fun τ'' => y (eq τ'')) = h_loc_12532 y := by
    intro y
    funext τ'
    simp only [Matrix.mulVec, dotProduct, g, h_loc_12532, Equiv.ofBijective_apply, real_linear_of_complex_matrix]
    exact (Finset.sum_congr rfl fun x _ => mul_comm _ _).trans
      (Equiv.sum_comp eq (fun j => y j * coordinate_polynomials_1 τ' (w.is_transcendence_basis_sum_elim 1 j)))
  have hgu : IsUnit g := Matrix.mulVec_surjective_iff_isUnit.1 fun t =>
    ⟨fun τ'' => h_loc_12532.symm t (eq τ''), by rw [h_loc_6259 (h_loc_12532.symm t), Equiv.apply_symm_apply]⟩
  have hgl := ExtendedRiemannHypothesis_1.DiscreteScaleBounds.uniformization_matrix_action (w.exists_derivation_over_algebraic_extension.sys P h7) (b := fun k : κ × Fin (r + 1) => A k.1 k.2)
    (fun k => hA (k.1, k.2, eq 1)) hgu.unit dimension_eq
  have h_le_7478 : ∀ o (x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)),
      ∑ d, g x.2 d * T1 (fun y => F₀ y o) (x.1, d) = adjoint_translation_formula (fun y => F₀ y o) x := by
    rintro o ⟨⟨k, i⟩, τ'⟩
    show ∑ d, g τ' d * PrimeMeasureTheory.exists_unique_power_series_lift (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (k, l) o (eq d)) i =
      PrimeMeasureTheory.exists_unique_power_series_lift (v : ZMod ((P : ℕ) ^ n)) (fun l => h_loc_12532 (F₀ (k, l) o) τ') i
    simp only [PrimeMeasureTheory.exists_unique_power_series_lift, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← h_loc_6259 (F₀ (k, l) o)]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  have h_loc_11510 : com_125.Cone.homogeneous_mem_span_of_degree_gt (w.exists_derivation_over_algebraic_extension.sys P h7) n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2)
      (fun o => T1 (fun y => F₀ y o)) =
      com_125.Cone.homogeneous_mem_span_of_degree_gt (w.exists_derivation_over_algebraic_extension.sys P h7) n (fun x => A x.1.1 x.1.2) (fun o => adjoint_translation_formula (fun y => F₀ y o)) := by
    rw [← hgl, IsUnit.unit_spec]
    congr 1
    funext o x
    exact h_le_7478 o x
  rw [h_loc_11510]
  refine (com_125.Cone.dist_homogeneous_span_le_entropy (w.exists_derivation_over_algebraic_extension.sys P h7) hA' h_loc_5433 hG hX2).trans ?_
  set u : ℝ := S⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hS0
  have hu1 : u ≤ 1 / 100 := by rw [hu]; exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hS)
  have h_ne_zero_275 : S * u = 1 := mul_inv_cancel₀ hS0.ne'
  have h_loc_6126 : local_component_lifting S = u ^ 20 := by simp only [com_125.local_component_lifting, hu]
  have hd : (Fintype.card w.D : ℝ) ≤ S := FlatUltrafilterModel.UltrafilterScale.elliptic_relation_descent w hreg
  have rat_norm_inv_two_le_one : (0 : ℝ) < q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₂)
  have parabolic_lie_automorphism_iff_real : (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ u ^ 80 := by
    rw [div_le_iff₀ rat_norm_inv_two_le_one]
    calc (((P : ℕ) ^ n : ℕ) : ℝ) = ((P : ℕ) : ℝ) ^ n * (S * u) ^ 80 := by
          rw [h_ne_zero_275, one_pow, mul_one, Nat.cast_pow]
      _ = u ^ 80 * (((P : ℕ) : ℝ) ^ n * S ^ 80) := by ring
      _ ≤ u ^ 80 * q₂ := mul_le_mul_of_nonneg_left (h_loc_15676 P hP) (by positivity)
  have hc0 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ + local_component_lifting S ≤ 2 * u ^ 20 := by
    have h1 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ S * u ^ 80 := by
      rw [mul_div_assoc]; exact mul_le_mul hd parabolic_lie_automorphism_iff_real (by positivity) hS0.le
    have h2 : S * u ^ 80 ≤ u ^ 20 := by
      calc S * u ^ 80 = (S * u) * u ^ 79 := by ring
        _ = u ^ 79 := by rw [h_ne_zero_275, one_mul]
        _ ≤ u ^ 20 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    linarith
  have height_bihomogeneous_le : ∀ y : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L),
      thi_100 (fun o => h_loc_12532 (F₀ y.1 o) y.2 ≠ E y o) ≤
        (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ + local_component_lifting S := by
    intro y
    have h1 := prime_power_coordinate_exception_bound w hPs n (Z y.1) (F₀ y.1) (Q y.1) (hX y.1) y.2
    have h2 := hE.2 y.1 y.2
    calc thi_100 (fun o => h_loc_12532 (F₀ y.1 o) y.2 ≠ E y o)
        ≤ thi_100 (fun o => h_loc_12532 (F₀ y.1 o) y.2 ≠ w.pow_100 P n (y.2 • w.conjugate_integer_family 1 (Z y.1) o)) +
          thi_100 (fun o => E (y.1, y.2) o ≠ w.pow_100 P n (y.2 • w.conjugate_integer_family 1 (Z y.1) o)) := by
          refine (MeasureTheory.measureReal_mono ?_).trans (MeasureTheory.measureReal_union_le _ _)
          intro o ho
          by_contra hc
          simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
          exact ho (hc.1.trans hc.2.symm)
      _ ≤ _ := add_le_add h1 h2
  have hp : thi_100 (fun o => adjoint_translation_formula (fun y => F₀ y o) - coordinate_reindex_equiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) ≠ 0) ≤
      2 * u ^ 19 := by
    have hsub : thi_100 (fun o => adjoint_translation_formula (fun y => F₀ y o) - coordinate_reindex_equiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) ≠ 0) ≤
        thi_100 (fun o => ∃ y : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L), h_loc_12532 (F₀ y.1 o) y.2 ≠ E y o) := by
      refine MeasureTheory.measureReal_mono ?_
      intro o ho
      by_contra hc
      simp only [Set.mem_setOf_eq, not_exists, not_not] at hc
      apply ho
      rw [sub_eq_zero]
      exact congrArg (coordinate_reindex_equiv (v : ZMod ((P : ℕ) ^ n))) (funext hc)
    refine (hsub.trans (GlobalMeasure.finite_union_le_sum _)).trans ((Finset.sum_le_sum fun y _ => height_bihomogeneous_le y).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc _ ≤ S * (2 * u ^ 20) := mul_le_mul hcard hc0 (by rw [h_loc_6126]; positivity) hS0.le
      _ = 2 * u ^ 19 * (S * u) := by ring
      _ = 2 * u ^ 19 := by rw [h_ne_zero_275, mul_one]
  have hD : Loc fun o => adjoint_translation_formula (fun y => F₀ y o) - coordinate_reindex_equiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) :=
    (Loc.exi_114 hG.1 hX2.1).comp fun z => z.1 - z.2
  have exh_100 : Real.log (Fintype.card ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) : ℝ) ≤ S * S := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow]
    have h0 : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    exact mul_le_mul hcard h_le_6114 h0 hS0.le
  have hp0 : 0 ≤ thi_100 (fun o => adjoint_translation_formula (fun y => F₀ y o) - coordinate_reindex_equiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) ≠ 0) := by
    unfold thi_100; exact measureReal_nonneg
  have h_loc_5853 : 2 * u ^ 19 ≤ u ^ 18 := by
    have e : 2 * u ^ 19 = (2 * u) * u ^ 18 := by ring
    rw [e]; exact mul_le_of_le_one_left (by positivity) (by linarith)
  have h_loc_10850 : Real.binEntropy (thi_100 fun o => adjoint_translation_formula (fun y => F₀ y o) - coordinate_reindex_equiv (v : ZMod ((P : ℕ) ^ n))
      (fun y => E y o) ≠ 0) ≤ 3 * u ^ 13 := by
    refine (bin_entropy_le_three_mul_rpow hp0
      (hp.trans (h_loc_5853.trans (pow_le_one₀ hu0.le (by linarith))))).trans ?_
    have h1 := Real.rpow_le_rpow hp0 (hp.trans h_loc_5853) (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have h2 : (u ^ 18) ^ ((3 : ℝ) / 4) ≤ u ^ 13 := by
      rw [← Real.rpow_natCast u 18, ← Real.rpow_mul hu0.le, ← Real.rpow_natCast u 13]
      exact Real.rpow_le_rpow_of_exponent_ge hu0 (by linarith) (by norm_num)
    linarith
  have h_loc_24104 : H (fun o => adjoint_translation_formula (fun y => F₀ y o) - coordinate_reindex_equiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o)) ≤
      (u ^ 6 / 4) ^ 2 := by
    have hH := entropy_le_bin_entropy_add_mul_log hD 0
    have mat_106 := mul_le_mul hp exh_100 (Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)) (by positivity)
    have h_le_6009 : 2 * u ^ 19 * (S * S) = 2 * u ^ 17 := by
      calc 2 * u ^ 19 * (S * S) = 2 * u ^ 17 * ((S * u) * (S * u)) := by ring
        _ = 2 * u ^ 17 := by rw [h_ne_zero_275]; ring
    have h_loc_7572 : u ^ 17 ≤ u ^ 13 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have hfin : 5 * u ^ 13 ≤ (u ^ 6 / 4) ^ 2 := by
      have e1 : (u ^ 6 / 4) ^ 2 = u ^ 12 / 16 := by ring
      have e2 : 5 * u ^ 13 = (5 * u) * u ^ 12 := by ring
      rw [e1, e2]
      have h_loc_23698 : 0 ≤ u ^ 12 := by positivity
      nlinarith
    linarith
  have hsq : √(H (fun o => adjoint_translation_formula (fun y => F₀ y o) - coordinate_reindex_equiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o))) ≤
      u ^ 6 / 4 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ u ^ 6 / 4)]
    exact Real.sqrt_le_sqrt h_loc_24104
  have integral_polynomial_hypothesis_of_aux_conditions : S ^ (-5 : ℝ) = u ^ 5 := by
    rw [Real.rpow_neg hS0.le, hu, inv_pow]; norm_cast
  rw [integral_polynomial_hypothesis_of_aux_conditions]
  calc 4 * (ϱ : ℝ) * √(H fun o => adjoint_translation_formula (fun y => F₀ y o) - coordinate_reindex_equiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o))
      ≤ 4 * S * (u ^ 6 / 4) := mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) (by linarith)
    _ = (S * u) * u ^ 5 := by ring
    _ = u ^ 5 := by rw [h_ne_zero_275, one_mul]

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.MatrixMeasure_9.RootEnumerationCertificate
