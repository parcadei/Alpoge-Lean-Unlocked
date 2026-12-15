import P.ArithmeticVectorSubgroup_M13966

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField NumberField.mixedEmbedding Matrix MeasureTheory
open w_arith.Roth_1.Subspace_1 (quotient_chart_hom quotient_chart_hom_apply)
open scoped Classical Kronecker

namespace covolume_index_bound

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

def integral_basis_index_equiv : Module.Free.ChooseBasisIndex ℤ (𝓞 F) ≃ index F :=
  Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank,
      ← NumberField.mixedEmbedding.finrank (K := F),
      Module.finrank_eq_card_basis (mixedEmbedding.stdBasis F)])

def archimedean_matrix : Matrix (index F) (index F) ℝ :=
  (mixedEmbedding.stdBasis F).toMatrix ((latticeBasis F).reindex (integral_basis_index_equiv F))

theorem archimedean_determinant_formula :
    |(archimedean_matrix F).det| = (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces F * Real.sqrt |(discr F : ℝ)| := by
  have h := ZSpan.measure_fundamentalDomain ((latticeBasis F).reindex (integral_basis_index_equiv F))
    volume (mixedEmbedding.stdBasis F)
  rw [ZSpan.fundamentalDomain_reindex, volume_fundamentalDomain_latticeBasis,
    volume_fundamentalDomain_stdBasis, mul_one] at h
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at h2
  rw [archimedean_matrix, ← Module.Basis.det_apply, ← h2, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm,
    Int.norm_eq_abs]

theorem archimedean_matrix_det_ne_zero : (archimedean_matrix F).det ≠ 0 := by
  intro h
  have h1 := archimedean_determinant_formula F
  rw [h, abs_zero] at h1
  have hD : (0 : ℝ) < |(discr F : ℝ)| :=
    abs_pos.2 (by exact_mod_cast NumberField.discr_ne_zero (K := F))
  have h2 : 0 < (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces F * Real.sqrt |(discr F : ℝ)| :=
    mul_pos (pow_pos (by norm_num) _) (Real.sqrt_pos.2 hD)
  linarith

def indexed_coordinate_vector (p : index F × Fin n) : index F × Fin n → ℝ :=
  quotient_chart_hom F n (Pi.single p.2 (integralBasis F ((integral_basis_index_equiv F).symm p.1)))

theorem coordinate_matrix_eq_kronecker :
    Matrix.of (indexed_coordinate_vector F n) = (archimedean_matrix F)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext ⟨τ, k⟩ ⟨τ', k'⟩
  simp only [Matrix.of_apply, indexed_coordinate_vector, quotient_chart_hom_apply, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.one_apply, archimedean_matrix, Module.Basis.toMatrix_apply,
    Module.Basis.reindex_apply, latticeBasis_apply, Pi.single_apply]
  by_cases h : k' = k
  · subst h
    simp
  · simp [h, Ne.symm h]

theorem indexed_coordinate_determinant : (Matrix.of (indexed_coordinate_vector F n)).det = (archimedean_matrix F).det ^ n := by
  rw [coordinate_matrix_eq_kronecker, det_kronecker, det_transpose, det_one, one_pow, mul_one, Fintype.card_fin]

def real_coordinate_basis : Module.Basis (index F × Fin n) ℝ (index F × Fin n → ℝ) :=
  (Pi.basisFun ℝ _).map (Matrix.toLinearEquiv' (Matrix.of (indexed_coordinate_vector F n))ᵀ
    (Matrix.invertibleOfIsUnitDet _ (by
      rw [det_transpose, indexed_coordinate_determinant]
      exact (pow_ne_zero _ (archimedean_matrix_det_ne_zero F)).isUnit)))

theorem real_coordinate_basis_apply (p : index F × Fin n) : real_coordinate_basis F n p = indexed_coordinate_vector F n p := by
  rw [real_coordinate_basis, Module.Basis.map_apply, Pi.basisFun_apply]
  change Matrix.toLin' (Matrix.of (indexed_coordinate_vector F n))ᵀ (Pi.single p 1) = _
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  simp

theorem coordinate_lattice_covolume_eq_det_pow :
    ZLattice.covolume (Submodule.span ℤ (Set.range (real_coordinate_basis F n))) = |(archimedean_matrix F).det| ^ n := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain (real_coordinate_basis F n) volume), ZSpan.volume_real_fundamentalDomain]
  have h : Matrix.of ⇑(real_coordinate_basis F n) = Matrix.of (indexed_coordinate_vector F n) := by
    ext p q
    rw [Matrix.of_apply, Matrix.of_apply, real_coordinate_basis_apply]
  rw [h, indexed_coordinate_determinant, abs_pow]

def integral_lattice_embedding : (Fin n → 𝓞 F) →ₗ[ℤ] (index F × Fin n → ℝ) :=
  ((quotient_chart_hom F n).comp ((algebraMap (𝓞 F) F).toAddMonoidHom.compLeft (Fin n))).toIntLinearMap

theorem integral_lattice_embedding_eq (y : Fin n → 𝓞 F) :
    integral_lattice_embedding F n y = quotient_chart_hom F n fun k => algebraMap (𝓞 F) F (y k) := rfl

omit [NumberField F] in
theorem map_single_coordinate (k : Fin n) (x : 𝓞 F) :
    (fun j => algebraMap (𝓞 F) F ((Pi.single k x : Fin n → 𝓞 F) j)) =
      Pi.single k (algebraMap (𝓞 F) F x) := by
  funext j
  by_cases h : j = k
  · subst h; simp
  · simp [h]

theorem lattice_range_eq_span :
    LinearMap.range (integral_lattice_embedding F n) = Submodule.span ℤ (Set.range (real_coordinate_basis F n)) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    let unit_subspace := Pi.basis fun _ : Fin n => RingOfIntegers.basis F
    rw [← unit_subspace.sum_repr y, map_sum]
    refine Submodule.sum_mem _ fun q _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(integral_basis_index_equiv F q.2, q.1), ?_⟩)
    rw [real_coordinate_basis_apply, indexed_coordinate_vector, integral_lattice_embedding_eq, Pi.basis_apply, map_single_coordinate,
      Equiv.symm_apply_apply, integralBasis_apply]
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    refine ⟨Pi.single p.2 (RingOfIntegers.basis F ((integral_basis_index_equiv F).symm p.1)), ?_⟩
    rw [real_coordinate_basis_apply, indexed_coordinate_vector, integral_lattice_embedding_eq, map_single_coordinate, integralBasis_apply]

theorem quotient_chart_hom_injective : Function.Injective (quotient_chart_hom F n) := by
  refine (injective_iff_map_eq_zero (quotient_chart_hom F n)).2 fun z hz => ?_
  funext k
  have h_loc_6512 : mixedEmbedding F (z k) = 0 := by
    apply (mixedEmbedding.stdBasis F).repr.injective
    ext τ
    have := congrFun hz (τ, k)
    simpa [quotient_chart_hom_apply] using this
  simpa using (map_eq_zero_iff _ (mixedEmbedding F).injective).1 h_loc_6512

theorem chart_subgroup_eq_map :
    (Submodule.span ℤ (Set.range (real_coordinate_basis F n))).toAddSubgroup =
      (arithmetic_vector_subgroup F n).map (quotient_chart_hom F n) := by
  rw [← lattice_range_eq_span]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun k => algebraMap (𝓞 F) F (x k), fun k => (x k).isIntegral_coe, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨fun k => ⟨z k, hz k⟩, rfl⟩

end covolume_index_bound

open covolume_index_bound in
theorem covolume_le_index_bound : covolume_index_bound := by
  intro F _ _ n Λ N hN hle hden
  set L₀ := Submodule.span ℤ (Set.range (real_coordinate_basis F n)) with h_lt_952
  set L := (Λ.map (quotient_chart_hom F n)).toIntSubmodule with hL
  have h_le_8232 : L₀ ≤ L := by
    intro y hy
    have hy' : y ∈ L₀.toAddSubgroup := hy
    rw [h_lt_952, chart_subgroup_eq_map] at hy'
    exact AddSubgroup.map_mono hle hy'
  have hmul : ∀ y ∈ L, (N : ℤ) • y ∈ L₀ := by
    rintro _ ⟨z, hz, rfl⟩
    have h : (N : ℤ) • quotient_chart_hom F n z ∈ L₀.toAddSubgroup := by
      rw [h_lt_952, chart_subgroup_eq_map, ← map_zsmul]
      refine ⟨(N : ℤ) • z, fun k => ?_, rfl⟩
      simpa [Pi.smul_apply, zsmul_eq_mul] using hden z hz k
    exact h
  have : DiscreteTopology L := by
    refine DiscreteTopology.of_continuous_injective
      (f := fun y : L => (⟨(N : ℤ) • (y : index F × Fin n → ℝ), hmul y y.2⟩ : L₀))
      ((continuous_const_smul _).comp continuous_subtype_val |>.subtype_mk _) ?_
    intro y y' h
    have h' : (N : ℤ) • (y : index F × Fin n → ℝ) = (N : ℤ) • (y' : index F × Fin n → ℝ) :=
      congrArg Subtype.val h
    exact Subtype.ext (smul_right_injective _ (by exact_mod_cast hN.ne') h')
  have : IsZLattice ℝ L := ⟨by
    refine eq_top_iff.2 ?_
    rw [← (IsZLattice.span_top : Submodule.span ℝ (L₀ : Set (index F × Fin n → ℝ)) = ⊤)]
    exact Submodule.span_mono h_le_8232⟩
  refine ⟨L, inferInstance, inferInstance, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · have hrel : L₀.toAddSubgroup.relIndex L.toAddSubgroup =
        ((arithmetic_vector_subgroup F n).addSubgroupOf Λ).index := by
      rw [chart_subgroup_eq_map]
      exact AddSubgroup.relIndex_map_map_of_injective _ _ (quotient_chart_hom_injective F n)
    have hcov := ZLattice.covolume_div_covolume_eq_relIndex L₀ L h_le_8232
    rw [hrel, div_eq_iff (ZLattice.covolume_pos L volume).ne'] at hcov
    rw [mul_comm, ← hcov, coordinate_lattice_covolume_eq_det_pow, archimedean_determinant_formula]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))

end w_arith.FixedDegree_1
