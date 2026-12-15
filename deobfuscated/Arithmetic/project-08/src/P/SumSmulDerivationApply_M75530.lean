module

public import P.AdmissibleMultiIndex_M34581

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
open AbcStatement_1 MvPolynomial Module

namespace bombieri_lang_height_bound_4

variable {K : Type} [Field K] [CharZero K]

theorem is_algebraic_adjoin_of_alg_of_size {ι : Type} {g : ℕ} {y : ι → K} (hy : AlgebraicIndependent ℚ y) {a : K}
    (ha : Alg_102 g y a) : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, h_ne_zero_173, -, hH⟩ := ha
  by_contra hna
  have hind : AlgebraicIndependent ℚ fun o : Option ι => o.elim a y :=
    AlgebraicIndependent.option_iff.2 ⟨hy, hna⟩
  have is_unit_of_matrix_base_change : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    (algebraicIndependent_iff.1 hind) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hH)
  exact h_ne_zero_173 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using is_unit_of_matrix_base_change))

theorem is_transcendence_basis_of_independent {g : ℕ} (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (hP : height_index_condition g P T) :
    IsTranscendenceBasis ℚ (P.x ∘ T) := by
  obtain ⟨-, hind, halg, -⟩ := hP
  refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set L := IntermediateField.adjoin ℚ (Set.range (P.x ∘ T))
  set E := IntermediateField.adjoin L (Set.range P.x)
  have hE : Algebra.IsAlgebraic L E := by
    refine (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic L P.K).2 ?_
    rintro _ ⟨b, rfl⟩
    exact IntermediateField.isAlgebraic_adjoin_iff.2 (is_algebraic_adjoin_of_alg_of_size hind (halg b))
  have hle : IntermediateField.adjoin ℚ (Set.range P.x) ≤ E.restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin L _)
  refine ⟨fun z => ?_⟩
  have hz : z ∈ E := (IntermediateField.mem_restrictScalars ℚ).1 (hle (P.integral_comparison_eq ▸ IntermediateField.mem_top))
  exact (hE.isAlgebraic ⟨z, hz⟩).algHom E.val

theorem sum_smul_derivation_apply_1 {n : ℕ} (c : Fin n → K) (D : Fin n → Derivation ℚ K K) (z : K) :
    (∑ l, c l • D l) z = ∑ l, c l * D l z := by
  simp

theorem exists_dual_derivation_basis_2 (hD : number_field_arithmetic_condition_7) (hE : FieldExtensionData.absolute_value_valuation_condition_1) {n : ℕ} {t : Fin n → K}
    (ht : IsTranscendenceBasis ℚ t) : ∃ b : Basis (Fin n) K (Derivation ℚ K K),
      (∀ i j, b i (t j) = if i = j then 1 else 0) ∧ ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • b l := by
  have hbot := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 ht
  obtain ⟨D, -, h_loc_9617⟩ := hD K ⊥ n t hbot
  have hsum : ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • D l := by
    intro d
    refine (sub_eq_zero.1 (hE K ⊥ K (Fin n) t hbot _ (fun z hz => ?_) fun j => ?_))
    · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hz
      rw [Derivation.sub_apply, sum_smul_derivation_apply_1]
      simp only [Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, sub_zero]
    · simp [h_loc_9617]
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    simpa [sum_smul_derivation_apply_1, h_loc_9617] using congrArg (fun d : Derivation ℚ K K => d (t i)) hc
  have commuting_matrix_polynomial_relation : ⊤ ≤ Submodule.span K (Set.range D) := fun d _ => by
    rw [hsum d]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  refine ⟨Basis.mk hli commuting_matrix_polynomial_relation, fun i j => by rw [Basis.mk_apply]; exact h_loc_9617 i j, fun d => ?_⟩
  simp only [Basis.mk_apply]
  exact hsum d

theorem derivation_complement_of_bracket {n : ℕ} {t : Fin n → K} (aev_100 b : Basis (Fin n) K (Derivation ℚ K K))
    (hbt : ∀ i j, b i (t j) = if i = j then 1 else 0) : (Matrix.of fun l j => aev_100 j (t l)).det ≠ 0 := by
  intro h0
  have hmul : (Matrix.of fun l j => aev_100.repr (b l) j) * Matrix.transpose (Matrix.of fun l j => aev_100 j (t l)) = 1 := by
    ext l i
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
    rw [← hbt l i, ← sum_smul_derivation_apply_1, aev_100.sum_repr]
  have := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_one] at this
  exact zero_ne_one this

theorem log_derivative_det_eq {n : ℕ} {t : Fin n → K} (aev_100 b : Basis (Fin n) K (Derivation ℚ K K))
    (hb : ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • b l) (u : Fin n → K) :
    (Matrix.of fun i j => aev_100 j (u i) / u i).det =
      (Matrix.of fun i j => b j (u i) / u i).det * (Matrix.of fun l j => aev_100 j (t l)).det := by
  rw [← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [DFunLike.congr_fun (hb (aev_100 j)) (u i), sum_smul_derivation_apply_1, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

end bombieri_lang_height_bound_4

theorem polynomial_arithmetic_condition_holds : faltings_coset_height_reduction := by
  intro hD hE G hV g P T m k N f 𝒞 p q hP h𝒞 hp hq F _ _ y hy
  obtain ⟨b, hbt, hb⟩ := bombieri_lang_height_bound_4.exists_dual_derivation_basis_2 hD hE (bombieri_lang_height_bound_4.is_transcendence_basis_of_independent P T hP)
  have hδ := bombieri_lang_height_bound_4.derivation_complement_of_bracket P.aev_100 b hbt
  set δ := (Matrix.of fun l j => P.aev_100 j ((P.x ∘ T) l)).det
  let P' : Pair := { P with aev_100 := b }
  have h_loc_2086 : ∀ u, P.der_117 u = P'.der_117 u * δ := fun u => bombieri_lang_height_bound_4.log_derivative_det_eq P.aev_100 b hb u
  let 𝒞' : AffineRatioCover.SeparatingFormFamily P' m k fun i => f i / δ ^ m :=
    { compact_product_measure_estimate := 𝒞.compact_product_measure_estimate, valuation_monomial_lt_comparison := 𝒞.valuation_monomial_lt_comparison, exists_chart_for_parameter_fiber := 𝒞.exists_chart_for_parameter_fiber, s := 𝒞.s, r := 𝒞.r, den := 𝒞.den,
      den_pos := 𝒞.den_pos, partition := 𝒞.partition, c := 𝒞.c, u := 𝒞.u, unit := 𝒞.unit,
      expand := fun t i => by
        have h := 𝒞.expand t i
        simp only [h_loc_2086, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
        change AffineRatioCover.generic_point_compatibility P (𝒞.exists_chart_for_parameter_fiber t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.exists_chart_for_parameter_fiber t) ^ k) = _
        rw [show AffineRatioCover.generic_point_compatibility P (𝒞.exists_chart_for_parameter_fiber t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.exists_chart_for_parameter_fiber t) ^ k) =
          AffineRatioCover.generic_point_compatibility P (𝒞.exists_chart_for_parameter_fiber t) (𝒞.s t) * (f i / P.x (𝒞.exists_chart_for_parameter_fiber t) ^ k) / δ ^ m by ring, h, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_assoc, mul_div_assoc, div_self (pow_ne_zero _ hδ), mul_one]
        rfl }
  refine hV g P' T m k N _ 𝒞' p (q * δ ^ m) (fun i j => ?_) hP h𝒞 hp (fun i => ?_) F y hy
  · change b j (P.x (T i)) = _
    rw [show P.x (T i) = (P.x ∘ T) i from rfl, hbt]
    exact if_congr eq_comm rfl rfl
  · change q * δ ^ m * (f i / δ ^ m) = aeval P.x (p i)
    rw [← hq i]
    field_simp

end w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
