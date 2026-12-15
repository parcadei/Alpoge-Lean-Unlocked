module
public import P.EffectiveFormBoundMono_M83746
public import P.FiniteTypeFieldCondition_M09392

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition
open AbcStatement_1 MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1

section Helpers
variable {K : Type} [Field K] [CharZero K]

private theorem is_algebraic_adjoin_of_alg_of_size {ι : Type} {g : ℕ} {y : ι → K}
    (hy : AlgebraicIndependent ℚ y) {a : K} (ha : Alg_102 g y a) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, h_ne_zero_173, -, hH⟩ := ha
  by_contra hna
  have hind : AlgebraicIndependent ℚ fun o : Option ι => o.elim a y :=
    AlgebraicIndependent.option_iff.2 ⟨hy, hna⟩
  have is_unit_of_matrix_base_change : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    (algebraicIndependent_iff.1 hind) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hH)
  exact h_ne_zero_173 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using is_unit_of_matrix_base_change))

private theorem is_transcendence_basis_of_independent {g : ℕ} (P : Pair) (T : Fin P.n → Fin (P.M + 1))
    (hP : height_index_condition g P T) :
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
  have hz : z ∈ E :=
    (IntermediateField.mem_restrictScalars ℚ).1 (hle (P.integral_comparison_eq ▸ IntermediateField.mem_top))
  exact (hE.isAlgebraic ⟨z, hz⟩).algHom E.val

private theorem sum_smul_derivation_apply_1 {n : ℕ} (c : Fin n → K) (D : Fin n → Derivation ℚ K K) (z : K) :
    (∑ l, c l • D l) z = ∑ l, c l * D l z := by
  simp

private theorem exists_dual_derivation_basis_2 (hD : number_field_arithmetic_condition_7) (hE : FieldExtensionData.absolute_value_valuation_condition_1) {n : ℕ}
    {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t) : ∃ b : Basis (Fin n) K (Derivation ℚ K K),
      (∀ i j, b i (t j) = if i = j then 1 else 0) ∧
        ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • b l := by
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

private theorem derivation_complement_of_bracket {n : ℕ} {t : Fin n → K} (aev_100 b : Basis (Fin n) K (Derivation ℚ K K))
    (hbt : ∀ i j, b i (t j) = if i = j then 1 else 0) :
    (Matrix.of fun l j => aev_100 j (t l)).det ≠ 0 := by
  intro h0
  have hmul : (Matrix.of fun l j => aev_100.repr (b l) j) *
      Matrix.transpose (Matrix.of fun l j => aev_100 j (t l)) = 1 := by
    ext l i
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
    rw [← hbt l i, ← sum_smul_derivation_apply_1, aev_100.sum_repr]
  have := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_one] at this
  exact zero_ne_one this

private theorem log_derivative_det_eq {n : ℕ} {t : Fin n → K} (aev_100 b : Basis (Fin n) K (Derivation ℚ K K))
    (hb : ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • b l) (u : Fin n → K) :
    (Matrix.of fun i j => aev_100 j (u i) / u i).det =
      (Matrix.of fun i j => b j (u i) / u i).det * (Matrix.of fun l j => aev_100 j (t l)).det := by
  rw [← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [DFunLike.congr_fun (hb (aev_100 j)) (u i), sum_smul_derivation_apply_1, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

end Helpers

abbrev pair_with_derivation_basis (P : Pair) (b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)) : Pair :=
  { P with aev_100 := b }

theorem exists_derivation_basis_jacobian {g : ℕ} (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (hP : height_index_condition g P T) :
    ∃ (b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)) (δ : P.K),
      δ ≠ 0 ∧ GeometricAuxiliaryHypotheses.admissible_multi_index (pair_with_derivation_basis P b) T ∧
        ∀ u : Fin P.n → P.K, P.der_117 u = (pair_with_derivation_basis P b).der_117 u * δ := by
  obtain ⟨b, hbt, hb⟩ :=
    exists_dual_derivation_basis_2 FieldExtensionData.finite_type_field_condition FieldExtensionData.integral_extension_principle (is_transcendence_basis_of_independent P T hP)
  refine ⟨b, (Matrix.of fun l j => P.aev_100 j ((P.x ∘ T) l)).det, derivation_complement_of_bracket P.aev_100 b hbt,
    fun i j => ?_, fun u => log_derivative_det_eq P.aev_100 b hb u⟩
  change b j (P.x (T i)) = _
  rw [show P.x (T i) = (P.x ∘ T) i from rfl, hbt]
  exact if_congr eq_comm rfl rfl

theorem jacobian_scaling_height {g m k N : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {f : Fin N → P.K} {b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)} {δ : P.K}
    (h_loc_2086 : ∀ u : Fin P.n → P.K, P.der_117 u = (pair_with_derivation_basis P b).der_117 u * δ)
    (h : height_pair_condition_1 g P T m k f) : height_pair_condition_1 g (pair_with_derivation_basis P b) T m k fun i => f i / δ ^ m := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun i => ?_⟩
  change Quo_100 g P.x (f i / δ ^ m / (pair_with_derivation_basis P b).der_117 (P.x ∘ T) ^ m)
  have e : f i / δ ^ m / (pair_with_derivation_basis P b).der_117 (P.x ∘ T) ^ m =
      f i / P.der_117 (P.x ∘ T) ^ m := by
    rw [h_loc_2086 (P.x ∘ T)]
    ring
  rw [e]
  exact h3 i

theorem matrix_convexity_change_basis {g m k N : ℕ} {P : Pair} {f : Fin N → P.K}
    {b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)} {δ : P.K}
    (h_loc_2086 : ∀ u : Fin P.n → P.K, P.der_117 u = (pair_with_derivation_basis P b).der_117 u * δ)
    (h : MatrixNormConvexity g P m k f) : MatrixNormConvexity g (pair_with_derivation_basis P b) m k fun i => f i / δ ^ m := by
  obtain ⟨t, ht, u, hu, hF⟩ := h
  refine ⟨t, ht, u, hu, fun O c hq hc => ?_⟩
  obtain ⟨I, hI, hmem, hunit⟩ := hF O c hq hc
  have blo_104 := h_loc_2086 (u ∘ I)
  refine ⟨I, fun h0 => hI (by rw [blo_104]; exact mul_eq_zero_of_left h0 δ), fun i => ?_, hunit⟩
  change f i / δ ^ m / (P.x c ^ k * (pair_with_derivation_basis P b).der_117 (u ∘ I) ^ m) ∈ O
  have e : f i / δ ^ m / (P.x c ^ k * (pair_with_derivation_basis P b).der_117 (u ∘ I) ^ m) =
      f i / (P.x c ^ k * P.der_117 (u ∘ I) ^ m) := by
    rw [blo_104]
    ring
  rw [e]
  exact hmem i

end w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition
