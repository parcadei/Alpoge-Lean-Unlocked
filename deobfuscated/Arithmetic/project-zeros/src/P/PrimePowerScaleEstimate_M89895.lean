module

public import P.PolynomialLocusNormSumBound_M98809
public import P.FiniteUnionLeSum_M19182
public import P.LocalComponentLifting_M51577
public import P.UniformTraceCoordinates_M88897
public import P.PrimeModulusTraceEstimate_M10266
public import P.MapFinsetSum_M10057
public import P.AnnihilatorRelationIdentity_M92601

@[expose] public section

open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem prime_power_scale_estimate (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} [NeZero ((P : ℕ) ^ n)]
    {ν Θ : Type} [Fintype ν] [DecidableEq ν] [Fintype Θ] {S : ℝ} (hS : 100 ≤ S) {q₁ : ℕ} [NeZero q₁]
    (hq₁ : ((P : ℕ) : ℝ) ^ n * S ^ 80 ≤ q₁)
    (hcard : (Fintype.card ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    (X : Fin (r + 1) × ν → characteristic_locus → mem_of_coordinate_extension w.D q₁) {T : characteristic_locus → Θ} (hU : siegel_uniformization_1 (exi_114 (fun o x => X x o) T))
    (hH : H (exi_114 (fun o x => X x o) T) ≤ S ^ 2) (B : Fin (r + 1) → FilteredNilpotentGenerators)
    (hB : ∀ l, (B l).Is (exi_114 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o))
    (hoff : ∀ l, (B l).filtered_generator_condition fun o (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => X x o) :
    ∃ (F : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n))
      (Q : Fin (r + 1) × ν → characteristic_locus → w.D → Fin (q₁ / (P : ℕ) ^ n)),
      w.prime_power_approximation_1 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q₁) F (fun x => w.conjugate_integer_family 1 (X x)) ∧
      siegel_uniformization_1 (exi_114 (exi_114 (fun o i => F i o) fun o x => Q x o) T) ∧
      ∀ (A : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0), (∀ i, nonnegative_function_family_bound n (A i)) →
      ∀ ϱ : ℝ≥0, (ϱ : ℝ) ≤ S → (∀ i, ∀ μ ∈ Ari_102.Pri_101.ima_100 (P : ℕ), A i 0 μ ≤ ϱ) →
      ∀ (u : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
        (φ : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → Θ → ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →
          (Fin (r + 1) × ν → w.D → Fin (q₁ / (P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n)),
        (∀ i t (Y Y' : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n))
          (R R' : Fin (r + 1) × ν → w.D → Fin (q₁ / (P : ℕ) ^ n)),
          (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → (∀ x, x.1 < i.1.1 → R x = R' x) → φ i t Y R = φ i t Y' R') →
        dist (filtered_field_element (w.A.res P) B ϱ (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n A fun i o =>
            (u i : ZMod ((P : ℕ) ^ n)) * F i o + φ i (T o) (fun j => F j o) fun x => Q x o))
          (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n A F) ≤ 6 * (r + 1) * S ^ (-13 : ℝ) := by
  classical
  haveI := (w.core P).dense
  set m : ℕ := (P : ℕ) ^ n with hm
  have h_loc_21846 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ (by linarith)
  have parabolic_lie_automorphism_iff_real : m ≤ q₁ := by
    have h : (m : ℝ) ≤ q₁ := by
      calc (m : ℝ) = ((P : ℕ) : ℝ) ^ n := by simp [hm]
        _ ≤ ((P : ℕ) : ℝ) ^ n * S ^ 80 := le_mul_of_one_le_right (by positivity) h_loc_21846
        _ ≤ q₁ := hq₁
    exact_mod_cast h
  obtain ⟨F₀, Q, h_loc_3372, hX⟩ := uniform_trace_coordinates (ι := Fin (r + 1) × ν) (D := w.D) (m := m) parabolic_lie_automorphism_iff_real hU
  let coordinate_polynomials_1 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.prime_power_reduction P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1) := w.reduction_comp_galois hP n
  let h_loc_12532 : mem_of_coordinate_extension w.D m ≃ ((L ≃ₐ[ℚ] L) → ZMod m) := Equiv.ofBijective _ hb
  refine ⟨fun i o => h_loc_12532 (F₀ i.1 o) i.2, Q, ⟨?_, ?_⟩, ?_, ?_⟩
  · convert uniformization_of_basis_residues (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 hb h_loc_3372.exists_level_three_translate.exists_level_three_translate using 1 <;> first | rfl | exact Subsingleton.elim _ _ | skip
  · intro α τ'
    have hrd : ∀ a, w.pow_100 P n a = w.prime_power_reduction P hP n a := fun a => by rw [FlatUltrafilterModel.pow_100, dif_pos hP]; rfl
    have hsub : ∀ o, h_loc_12532 (F₀ α o) τ' ≠ w.pow_100 P n (τ' • w.conjugate_integer_family 1 (X α) o) →
        ∃ j : w.D, (((X α o j).val : ℕ) : ℤ) ≠ (((F₀ α o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q α o j : ℕ) : ℤ) := by
      intro o ho
      by_contra hc
      push_neg at hc
      apply ho
      have h_loc_9511 : F₀ α o = fun j => ((((X α o j).val : ℕ) : ℤ) : ZMod m) := by
        funext j
        have h := congrArg (fun z : ℤ => (z : ZMod m)) (hc j)
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero,
          ZMod.natCast_zmod_val] at h
        rw [Int.cast_natCast]
        exact h.symm
      show real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (F₀ α o) τ' = _
      rw [h_loc_9511, hrd]
      simp only [real_linear_of_complex_matrix, coordinate_polynomials_1, FlatUltrafilterModel.conjugate_integer_family, com_125.Field.exists_uniform_adjoint_residual_bound, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
        Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm τ' (((X α o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
    calc thi_100 (fun o => h_loc_12532 (F₀ α o) τ' ≠ w.pow_100 P n (τ' • w.conjugate_integer_family 1 (X α) o))
        ≤ thi_100 (fun o => ∃ j : w.D, (((X α o j).val : ℕ) : ℤ) ≠
            (((F₀ α o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q α o j : ℕ) : ℤ)) :=
          MeasureTheory.measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ j : w.D, thi_100 (fun o => (((X α o j).val : ℕ) : ℤ) ≠
            (((F₀ α o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q α o j : ℕ) : ℤ)) := GlobalMeasure.finite_union_le_sum _
      _ ≤ ∑ _j : w.D, (m : ℝ) / q₁ := Finset.sum_le_sum fun j _ => hX α j
      _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q₁ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  · let upper_half_plane_twist : (Fin (r + 1) × ν → mem_of_coordinate_extension w.D m) ≃ ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod m) :=
      (Equiv.piCongrRight fun _ => h_loc_12532).trans (Equiv.curry _ _ _).symm
    have h := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_3372 ((upper_half_plane_twist.prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _))
    convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
  · intro A hA ϱ h_le_309 h_loc_1054 u φ hφ
    have h_loc_6740 : ∀ E : characteristic_locus → (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod m,
        w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n A (fun i o => E o i) = (w.exists_derivation_over_algebraic_extension.core P).exi_102 (com_125.Cone.homogeneous_mem_span_of_degree_gt (w.exists_derivation_over_algebraic_extension.sys P h7) n A E) := by
      intro E
      simp only [com_125.FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt, com_125.Cone.homogeneous_mem_span_of_degree_gt, com_125.map_finset_sum_2]
      congr 1
      funext i
      simp only [com_125.FlatUltrafilterModel.con_100, dif_pos h7]
    have hL : ∀ l : Fin (r + 1), Loc (exi_114 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o) :=
      fun l => hU.1.comp (fun z : (Fin (r + 1) × ν → mem_of_coordinate_extension w.D q₁) × Θ =>
        (z.2, fun x : {x : Fin (r + 1) × ν // x.1 < l} => z.1 x.1))
    have e1 := h_loc_6740 fun o i =>
      (u i : ZMod m) * h_loc_12532 (F₀ i.1 o) i.2 + φ i (T o) (fun j => h_loc_12532 (F₀ j.1 o) j.2) fun x => Q x o
    have e2 := h_loc_6740 fun o i => h_loc_12532 (F₀ i.1 o) i.2
    simp only [] at e1 e2 ⊢
    rw [e1, e2]
    erw [← CoreScaleBounds.transport_field_bound (w.exists_derivation_over_algebraic_extension.core P) B hB hL, (w.exists_derivation_over_algebraic_extension.core P).coordinate_map_isometry.dist_eq]
    exact prime_modulus_trace_estimate (w.exists_derivation_over_algebraic_extension.sys P h7) hS hq₁ hcard X hU hH B hB hoff F₀ Q h_loc_3372 hX h_loc_12532 A hA ϱ h_le_309 h_loc_1054 u φ hφ

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
