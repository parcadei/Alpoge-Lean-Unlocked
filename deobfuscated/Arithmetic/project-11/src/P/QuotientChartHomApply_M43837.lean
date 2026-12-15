import P.DerivationEmbeddingInvariance_M77914
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open _root_.NumberField NumberField.mixedEmbedding Matrix Finset MeasureTheory
open scoped Classical Kronecker

section affine_ratio_cover_point_coordinates

variable (K : Type) [Field K] [NumberField K] (n : ℕ)

def quotient_chart_hom : (Fin n → K) →+ (index K × Fin n → ℝ) where
  toFun z p := (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (z p.2)) p.1
  map_zero' := by funext p; simp
  map_add' z z' := by funext p; simp

theorem quotient_chart_hom_apply (z : Fin n → K) (p : index K × Fin n) :
    quotient_chart_hom K n z p = (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (z p.2)) p.1 := rfl

private def integral_basis_index_equiv : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ index K :=
  Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank,
      ← NumberField.mixedEmbedding.finrank (K :=
          K), Module.finrank_eq_card_basis (mixedEmbedding.stdBasis K)])

private def archimedean_matrix : Matrix (index K) (index K) ℝ :=
  (mixedEmbedding.stdBasis K).toMatrix ((latticeBasis K).reindex (integral_basis_index_equiv K))

private theorem archimedean_determinant_formula :
    |(archimedean_matrix K).det| = (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * Real.sqrt |(discr K : ℝ)| := by
  have h := ZSpan.measure_fundamentalDomain ((latticeBasis K).reindex (integral_basis_index_equiv K))
    volume (mixedEmbedding.stdBasis K)
  rw [ZSpan.fundamentalDomain_reindex, volume_fundamentalDomain_latticeBasis,
    volume_fundamentalDomain_stdBasis, mul_one] at h
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at h2
  rw [archimedean_matrix, ← Module.Basis.det_apply, ← h2, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm,
    Int.norm_eq_abs]

private theorem archimedean_matrix_det_ne_zero : (archimedean_matrix K).det ≠ 0 := by
  intro h
  have h1 := archimedean_determinant_formula K
  rw [h, abs_zero] at h1
  have hD : (0 : ℝ) < |(discr K : ℝ)| :=
    abs_pos.2 (by exact_mod_cast NumberField.discr_ne_zero (K := K))
  have h2 : 0 < (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * Real.sqrt |(discr K : ℝ)| :=
    mul_pos (pow_pos (by norm_num) _) (Real.sqrt_pos.2 hD)
  linarith

private def indexed_coordinate_vector (p : index K × Fin n) : index K × Fin n → ℝ :=
  quotient_chart_hom K n (Pi.single p.2 (integralBasis K ((integral_basis_index_equiv K).symm p.1)))

private theorem coordinate_matrix_eq_kronecker :
    Matrix.of (indexed_coordinate_vector K n) = (archimedean_matrix K)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext ⟨τ, k⟩ ⟨τ', k'⟩
  simp only [Matrix.of_apply, indexed_coordinate_vector, quotient_chart_hom_apply, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.one_apply, archimedean_matrix, Module.Basis.toMatrix_apply,
    Module.Basis.reindex_apply,
    latticeBasis_apply, Pi.single_apply]
  by_cases h : k' = k
  · subst h
    simp
  · simp [h, Ne.symm h]

private theorem indexed_coordinate_determinant : (Matrix.of (indexed_coordinate_vector K n)).det = (archimedean_matrix K).det ^ n := by
  rw [coordinate_matrix_eq_kronecker, det_kronecker, det_transpose, det_one, one_pow, mul_one, Fintype.card_fin]

private def real_coordinate_basis : Module.Basis (index K × Fin n) ℝ (index K × Fin n → ℝ) :=
  (Pi.basisFun ℝ _).map (Matrix.toLinearEquiv' (Matrix.of (indexed_coordinate_vector K n))ᵀ
    (Matrix.invertibleOfIsUnitDet _ (by
      rw [det_transpose, indexed_coordinate_determinant]
      exact (pow_ne_zero _ (archimedean_matrix_det_ne_zero K)).isUnit)))

private theorem real_coordinate_basis_apply (p : index K × Fin n) : real_coordinate_basis K n p = indexed_coordinate_vector K n p := by
  rw [real_coordinate_basis, Module.Basis.map_apply, Pi.basisFun_apply]
  change Matrix.toLin' (Matrix.of (indexed_coordinate_vector K n))ᵀ (Pi.single p 1) = _
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  simp

private theorem coordinate_lattice_covolume_eq_det_pow :
    ZLattice.covolume (Submodule.span ℤ (Set.range (real_coordinate_basis K n))) = |(archimedean_matrix K).det| ^ n := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain (real_coordinate_basis K n) volume), ZSpan.volume_real_fundamentalDomain]
  have h : Matrix.of ⇑(real_coordinate_basis K n) = Matrix.of (indexed_coordinate_vector K n) := by
    ext p q
    rw [Matrix.of_apply, Matrix.of_apply, real_coordinate_basis_apply]
  rw [h, indexed_coordinate_determinant, abs_pow]

private def integral_lattice_embedding : (Fin n → 𝓞 K) →ₗ[ℤ] (index K × Fin n → ℝ) :=
  ((quotient_chart_hom K n).comp ((algebraMap (𝓞 K) K).toAddMonoidHom.compLeft (Fin n))).toIntLinearMap

private theorem integral_lattice_embedding_eq (y : Fin n → 𝓞 K) :
    integral_lattice_embedding K n y = quotient_chart_hom K n fun k => algebraMap (𝓞 K) K (y k) := rfl

private theorem integral_lattice_embedding_injective : Function.Injective (integral_lattice_embedding K n) := by
  refine (injective_iff_map_eq_zero (integral_lattice_embedding K n)).2 fun y hy => ?_
  funext k
  have h_loc_6512 : mixedEmbedding K (algebraMap (𝓞 K) K (y k)) = 0 := by
    apply (mixedEmbedding.stdBasis K).repr.injective
    ext τ
    have := congrFun hy (τ, k)
    simpa [integral_lattice_embedding_eq, quotient_chart_hom_apply] using this
  have h0 : algebraMap (𝓞 K) K (y k) = 0 := by
    rwa [map_eq_zero_iff _ (mixedEmbedding K).injective] at h_loc_6512
  exact (FaithfulSMul.algebraMap_eq_zero_iff (𝓞 K) K).1 h0

omit [NumberField K] in
private theorem map_single_coordinate (k : Fin n) (x : 𝓞 K) :
    (fun j => algebraMap (𝓞 K) K ((Pi.single k x : Fin n → 𝓞 K) j)) =
      Pi.single k (algebraMap (𝓞 K) K x) := by
  funext j
  by_cases h : j = k
  · subst h; simp
  · simp [h]

private theorem lattice_range_eq_span :
    LinearMap.range (integral_lattice_embedding K n) = Submodule.span ℤ (Set.range (real_coordinate_basis K n)) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    let unit_subspace := Pi.basis fun _ : Fin n => RingOfIntegers.basis K
    rw [← unit_subspace.sum_repr y, map_sum]
    refine Submodule.sum_mem _ fun q _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(integral_basis_index_equiv K q.2, q.1), ?_⟩)
    rw [real_coordinate_basis_apply, indexed_coordinate_vector, integral_lattice_embedding_eq, Pi.basis_apply, map_single_coordinate,
      Equiv.symm_apply_apply, integralBasis_apply]
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    refine ⟨Pi.single p.2 (RingOfIntegers.basis K ((integral_basis_index_equiv K).symm p.1)), ?_⟩
    rw [real_coordinate_basis_apply, indexed_coordinate_vector, integral_lattice_embedding_eq, map_single_coordinate, integralBasis_apply]

end affine_ratio_cover_point_coordinates

section h_arg_9159

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private def matrix_of_integral_entries (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j, IsIntegral ℤ (M i j)) :
    Matrix (Fin n) (Fin n) (𝓞 K) :=
  Matrix.of fun i j => ⟨M i j, hM i j⟩

omit [NumberField K] in
private theorem integral_matrix_map_eq_original (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j, IsIntegral ℤ (M i j)) :
    (matrix_of_integral_entries M hM).map (algebraMap (𝓞 K) K) = M := by
  ext i j
  rfl

private def theta_reduction_map (A : DerivationEmbeddingInvariance K n) (a : FinitePlace K → Fin n → ℕ)
    (hA : ∀ v ∈ A.T, ∀ i j, IsIntegral ℤ (A.fin v i j)) :
    (Fin n → 𝓞 K) →+ ((p : A.T × Fin n) → 𝓞 K ⧸ p.1.1.maximalIdeal.asIdeal ^ a p.1.1 p.2) where
  toFun z p := Ideal.Quotient.mk _ ((matrix_of_integral_entries (A.fin p.1.1) (hA p.1.1 p.1.2) *ᵥ z) p.2)
  map_zero' := by funext p; simp
  map_add' z z' := by funext p; simp [Matrix.mulVec_add]

private theorem valuation_le_of_mem_ideal_pow (v : FinitePlace K) (y : 𝓞 K) (a : ℕ)
    (hy : y ∈ v.maximalIdeal.asIdeal ^ a) :
    v (algebraMap (𝓞 K) K y) ≤ finite_place_weight v ^ (-(a : ℤ)) := by
  have he : (1 : NNReal) < (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) :=
    NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding_int]
  have h1 : v.maximalIdeal.intValuation y ≤ WithZero.exp (-(a : ℤ)) :=
    (v.maximalIdeal.intValuation_le_pow_iff_mem y a).2 hy
  have h2 := (WithZeroMulInt.toNNReal_strictMono he).monotone h1
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.toAdd_unzero_eq_log,
    WithZero.log_exp] at h2
  unfold finite_place_weight
  exact_mod_cast h2

private theorem kernel_image_mem_lattice (A : DerivationEmbeddingInvariance K n) (a : FinitePlace K → Fin n → ℕ)
    (hA : ∀ v ∈ A.T, ∀ i j, IsIntegral ℤ (A.fin v i j)) (z : Fin n → 𝓞 K)
    (hz : z ∈ (theta_reduction_map A a hA).ker) : (fun k => algebraMap (𝓞 K) K (z k)) ∈ exists_kernel_vector_or_bounded_multiplier A a := by
  refine ⟨fun j => RingOfIntegers.isIntegral_coe (z j), fun v wed_100 i => ?_⟩
  have h := congrFun ((theta_reduction_map A a hA).mem_ker.1 hz) ⟨⟨v, wed_100⟩, i⟩
  simp only [theta_reduction_map, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at h
  have hmem : (matrix_of_integral_entries (A.fin v) (hA v wed_100) *ᵥ z) i ∈ v.maximalIdeal.asIdeal ^ a v i :=
    Ideal.Quotient.eq_zero_iff_mem.1 h
  have h_cont_63 : (A.fin v *ᵥ fun k => algebraMap (𝓞 K) K (z k)) i =
      algebraMap (𝓞 K) K ((matrix_of_integral_entries (A.fin v) (hA v wed_100) *ᵥ z) i) := by
    rw [RingHom.map_mulVec, integral_matrix_map_eq_original]
    rfl
  rw [h_cont_63]
  exact valuation_le_of_mem_ideal_pow v _ _ hmem

private theorem card_quotient_ideal_pow (v : FinitePlace K) (e : ℕ) :
    Nat.card (𝓞 K ⧸ v.maximalIdeal.asIdeal ^ e) = Ideal.absNorm v.maximalIdeal.asIdeal ^ e := by
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, map_pow]

private theorem finite_quotient_ideal_pow (v : FinitePlace K) (e : ℕ) :
    Finite (𝓞 K ⧸ v.maximalIdeal.asIdeal ^ e) :=
  Nat.finite_of_card_ne_zero (by
    rw [card_quotient_ideal_pow]
    exact pow_ne_zero _ (mt Ideal.absNorm_eq_zero_iff.mp v.maximalIdeal.ne_bot))

private theorem kernel_index_le_norm_product (A : DerivationEmbeddingInvariance K n) (a : FinitePlace K → Fin n → ℕ)
    (hA : ∀ v ∈ A.T, ∀ i j, IsIntegral ℤ (A.fin v i j)) :
    (theta_reduction_map A a hA).ker.index ≤ ∏ v ∈ A.T, ∏ i, Ideal.absNorm v.maximalIdeal.asIdeal ^ a v i := by
  have hfin : ∀ p : A.T × Fin n, Finite (𝓞 K ⧸ p.1.1.maximalIdeal.asIdeal ^ a p.1.1 p.2) :=
    fun p => finite_quotient_ideal_pow _ _
  rw [AddSubgroup.index_ker]
  calc Nat.card (theta_reduction_map A a hA).range ≤
        Nat.card ((p : A.T × Fin n) → 𝓞 K ⧸ p.1.1.maximalIdeal.asIdeal ^ a p.1.1 p.2) :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = ∏ p : A.T × Fin n, Ideal.absNorm p.1.1.maximalIdeal.asIdeal ^ a p.1.1 p.2 := by
        rw [Nat.card_pi]
        exact prod_congr rfl fun p _ => card_quotient_ideal_pow _ _
    _ = ∏ v ∈ A.T, ∏ i, Ideal.absNorm v.maximalIdeal.asIdeal ^ a v i := by
        rw [Fintype.prod_prod_type]
        exact prod_coe_sort A.T fun v => ∏ i, Ideal.absNorm v.maximalIdeal.asIdeal ^ a v i

private theorem kernel_index_ne_zero (A : DerivationEmbeddingInvariance K n) (a : FinitePlace K → Fin n → ℕ)
    (hA : ∀ v ∈ A.T, ∀ i j, IsIntegral ℤ (A.fin v i j)) :
    (theta_reduction_map A a hA).ker.index ≠ 0 := by
  have hfin : ∀ p : A.T × Fin n, Finite (𝓞 K ⧸ p.1.1.maximalIdeal.asIdeal ^ a p.1.1 p.2) :=
    fun p => finite_quotient_ideal_pow _ _
  rw [AddSubgroup.index_ker]
  have : Finite (theta_reduction_map A a hA).range := Finite.of_injective _ Subtype.val_injective
  exact Nat.card_pos.ne'

theorem exists_discrete_integral_lattice (A : DerivationEmbeddingInvariance K n) (a : FinitePlace K → Fin n → ℕ)
    (hA : ∀ v ∈ A.T, ∀ i j, IsIntegral ℤ (A.fin v i j)) :
    ∃ L : Submodule ℤ (index K × Fin n → ℝ), ∃ _ : DiscreteTopology L, ∃ _ : IsZLattice ℝ L,
      (∀ y ∈ L, ∃ z ∈ exists_kernel_vector_or_bounded_multiplier A a, y = quotient_chart_hom K n z) ∧
      ZLattice.covolume L ≤
        (∏ v ∈ A.T, ∏ i, finite_place_weight v ^ a v i) * Real.sqrt |(discr K : ℝ)| ^ n := by
  set L₂ := Submodule.span ℤ (Set.range (real_coordinate_basis K n)) with hL₂
  set Λ₀ := (theta_reduction_map A a hA).ker with h_le_7423
  set L₁ := Λ₀.toIntSubmodule.map (integral_lattice_embedding K n) with hL₁
  have hle : L₁ ≤ L₂ := by
    rw [hL₁, hL₂, ← lattice_range_eq_span]
    exact LinearMap.map_le_range
  haveI hd : DiscreteTopology L₁ := DiscreteTopology.of_continuous_injective
    (f := Submodule.inclusion hle) (continuous_subtype_val.subtype_mk _)
    (Submodule.inclusion_injective hle)
  have hidx := kernel_index_ne_zero A a hA
  haveI hz : IsZLattice ℝ L₁ := ⟨by
    refine eq_top_iff.2 ?_
    rw [← (IsZLattice.span_top : Submodule.span ℝ (L₂ : Set (index K × Fin n → ℝ)) = ⊤)]
    refine Submodule.span_le.2 fun x hx => ?_
    have hx' : x ∈ LinearMap.range (integral_lattice_embedding K n) := by rw [lattice_range_eq_span]; exact hx
    obtain ⟨y, rfl⟩ := hx'
    have hmem : (Λ₀.index : ℝ) • integral_lattice_embedding K n y ∈
        Submodule.span ℝ (L₁ : Set (index K × Fin n → ℝ)) := by
      apply Submodule.subset_span
      refine Submodule.mem_map.2 ⟨Λ₀.index • y, Λ₀.nsmul_index_mem y, ?_⟩
      rw [map_nsmul, Nat.cast_smul_eq_nsmul]
    have h2 := Submodule.smul_mem _ ((Λ₀.index : ℝ)⁻¹) hmem
    rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hidx), one_smul] at h2⟩
  refine ⟨L₁, hd, hz, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    exact ⟨_, kernel_image_mem_lattice A a hA x hx, integral_lattice_embedding_eq K n x⟩
  · have hrel : L₁.toAddSubgroup.relIndex L₂.toAddSubgroup = Λ₀.index := by
      have h2 : L₂.toAddSubgroup = (⊤ : AddSubgroup (Fin n → 𝓞 K)).map
          (integral_lattice_embedding K n).toAddMonoidHom := by
        rw [hL₂, ← lattice_range_eq_span]
        ext x
        simp [LinearMap.mem_range]
      rw [h2]
      show (Λ₀.map (integral_lattice_embedding K n).toAddMonoidHom).relIndex _ = _
      rw [AddSubgroup.relIndex_map_map_of_injective _ _ (integral_lattice_embedding_injective K n),
        AddSubgroup.relIndex_top_right]
    have hcov := ZLattice.covolume_div_covolume_eq_relIndex L₁ L₂ hle
    rw [hrel, div_eq_iff (ZLattice.covolume_pos L₂ volume).ne'] at hcov
    rw [hcov, hL₂, coordinate_lattice_covolume_eq_det_pow, archimedean_determinant_formula]
    have h_loc_1243 : (Λ₀.index : ℝ) ≤ ∏ v ∈ A.T, ∏ i, finite_place_weight v ^ a v i := by
      have := kernel_index_le_norm_product A a hA
      unfold finite_place_weight
      exact_mod_cast this
    have hD : ((2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * Real.sqrt |(discr K : ℝ)|) ^ n ≤
        Real.sqrt |(discr K : ℝ)| ^ n := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
    exact mul_le_mul h_loc_1243 hD (by positivity)
      (prod_nonneg fun v _ => prod_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg _) _)

end h_arg_9159

end ExplicitBounds_1.EffectiveSubspace_1
