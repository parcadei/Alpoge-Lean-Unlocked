import P.ModularScaleParameters_M54040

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

end

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Matrix

namespace uniform_denominator

variable {F : Type} [Field F] [NumberField F]

theorem valuation_le_one_of_is_integral (w : FinitePlace F) {u : F} (hu : IsIntegral ℤ u) : w u ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) (⟨u, hu⟩ : 𝓞 F)

theorem integral_of_finite_places_le_one_1 {u : F} (hu : ∀ w : FinitePlace F, w u ≤ 1) :
    IsIntegral ℤ u := by
  obtain ⟨a, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one F u
    fun v => by
      have h := hu (FinitePlace.mk v)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', NNReal.coe_le_one] at h
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).1 h
  exact RingOfIntegers.isIntegral_coe a

theorem nat_cast_le_one_of_nonarchimedean_2 (w : FinitePlace F) (n : ℕ) : w (n : F) ≤ 1 := by
  simpa using valuation_le_one_of_is_integral w (isIntegral_algebraMap (R := ℤ) (A := F) (x := (n : ℤ)))

theorem valuation_sum_mul_pow_le_one {κ : Type} (w : FinitePlace F) (t : Finset κ) (f : κ → F)
    (hf : ∀ j ∈ t, w (f j) ≤ 1) : w (∑ j ∈ t, f j) ≤ 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.sum_insert hj]
    refine (FinitePlace.add_le w _ _).trans (max_le (hf j (Finset.mem_insert_self j t)) ?_)
    exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

theorem exists_pos_integral_multiplier (t : Finset F) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ t, IsIntegral ℤ ((N : F) * x) := by
  obtain ⟨y, hy, h⟩ := exists_integral_multiples ℤ ℚ t
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy, fun x hx => ?_⟩
  have hyx : IsIntegral ℤ ((y : F) * x) := by simpa [zsmul_eq_mul] using h x hx
  rcases Int.natAbs_eq y with e | e
  · rw [e] at hyx
    simpa using hyx
  · rw [e] at hyx
    simpa using hyx.neg

omit [NumberField F] in
theorem exists_left_inverse_of_injective_mul_vec {ι : Type} [Fintype ι] [DecidableEq ι] {s : ℕ} (V : Matrix ι (Fin s) F)
    (hV : Function.Injective V.mulVec) : ∃ U : Matrix (Fin s) ι F, ∀ a, U *ᵥ (V *ᵥ a) = a := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' V)
    (LinearMap.ker_eq_bot.2 fun x y h => hV (by simpa [Matrix.toLin'_apply] using h))
  refine ⟨LinearMap.toMatrix' g, fun a => ?_⟩
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  simpa [Matrix.toLin'_apply] using LinearMap.congr_fun hg a

theorem integral_scaled_inverse_entries {ι : Type} [Fintype ι] [DecidableEq ι] {s : ℕ}
    {V : Matrix ι (Fin s) F} {Φ : FinitePlace F → Matrix ι ι F} {S : Finset (FinitePlace F)}
    (hst : ModularScaleParameters V Φ S) {N : ℕ} (hN : ∀ w ∈ S, ∀ i j, IsIntegral ℤ ((N : F) * (Φ w)⁻¹ i j))
    {a : Fin s → F} (ha : a ∈ finite_place_lattice V Φ) (w : FinitePlace F) (l : ι) :
    w ((N : F) * (V *ᵥ a) l) ≤ 1 := by
  have ha' : ∀ (w : FinitePlace F) l, w (((Φ w * V) *ᵥ a) l) ≤ 1 := ha
  obtain ⟨dif_105, -, hS⟩ := hst.2 w
  by_cases hw : w ∈ S
  · have e : V *ᵥ a = (Φ w)⁻¹ *ᵥ ((Φ w * V) *ᵥ a) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 dif_105), Matrix.one_mul]
    have hb : ∀ j, w (((Φ w * V) *ᵥ a) j) ≤ 1 := ha' w
    rw [e]
    generalize (Φ w * V) *ᵥ a = b at hb ⊢
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine valuation_sum_mul_pow_le_one w _ _ fun j _ => ?_
    rw [← mul_assoc, map_mul]
    simpa using mul_le_mul (valuation_le_one_of_is_integral w (hN w hw l j)) (hb j) (apply_nonneg w _)
      zero_le_one
  · have h1 := ha' w l
    rw [hS hw, Matrix.one_mul] at h1
    rw [map_mul]
    simpa using mul_le_mul (nat_cast_le_one_of_nonarchimedean_2 w N) h1 (apply_nonneg w _) zero_le_one

end uniform_denominator

open uniform_denominator in
theorem uniform_denominator_exists : uniform_denominator := by
  intro F ι _ _ _ _ s V Φ S hst
  classical
  obtain ⟨U, hU⟩ := exists_left_inverse_of_injective_mul_vec V hst.1
  obtain ⟨N, lie_103, hN⟩ := exists_pos_integral_multiplier
    (Finset.univ.image (fun p : Fin s × ι => U p.1 p.2) ∪
      S.biUnion fun w => Finset.univ.image fun p : ι × ι => (Φ w)⁻¹ p.1 p.2)
  refine ⟨N * N, Nat.mul_pos lie_103 lie_103, fun a ha k => ?_⟩
  have polynomial_degree_condition_holds_11 : ∀ l, IsIntegral ℤ ((N : F) * (V *ᵥ a) l) := fun l =>
    integral_of_finite_places_le_one_1 fun w => integral_scaled_inverse_entries hst
      (fun w hw i j => hN _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨w, hw, Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩⟩))) ha w l
  have h_loc_10156 : ∀ l, IsIntegral ℤ ((N : F) * U k l) := fun l =>
    hN _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(k, l), Finset.mem_univ _, rfl⟩))
  have e : ((N * N : ℕ) : F) * a k = ∑ l, ((N : F) * U k l) * ((N : F) * (V *ᵥ a) l) := by
    conv_lhs => rw [← hU a]
    generalize V *ᵥ a = b
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Nat.cast_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e]
  exact IsIntegral.sum _ fun l _ => (h_loc_10156 l).mul (polynomial_degree_condition_holds_11 l)

end w_arith.FixedDegree_1

end

namespace w_arith.FixedDegree_1
open NumberField Module

private lemma log_abs_number_field_discr_nonneg_1 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

private lemma logarithmic_parameter_bound {n : ℕ} (hn : 0 < n) :
    Real.log (2 * n * n * 2 ^ n) ≤ 2 * n + 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have h2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_le_4945 : Real.log n ≤ n / 2 - 1 + Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / 2 by positivity)
    rw [Real.log_div hn'.ne' (by norm_num)] at h
    linarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.log (2 * n * n * 2 ^ n) =
      Real.log 2 + Real.log n + Real.log n + n * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hn'.ne',
      Real.log_mul (by norm_num) hn'.ne', Real.log_pow]
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
  nlinarith

theorem log_discr_estimate_of_field_height : absolute_value_product_condition_6 := by
  intro F _ _ n m hn hnm
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with h_arg_11332
  set number_field_log_bound : ℝ := Real.log |(NumberField.discr F : ℝ)| with h_le_8600
  have hd : (1 : ℝ) ≤ d := by
    have : 0 < finrank ℚ F := finrank_pos
    rw [h_arg_11332]; exact_mod_cast this
  have h_le_6383 : 0 ≤ Real.log d := Real.log_nonneg hd
  have hD : 0 ≤ number_field_log_bound := log_abs_number_field_discr_nonneg_1 F
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have height_bound_scaled_monomial := logarithmic_parameter_bound hn
  have hK : (n : ℝ) * Real.log (2 * n * n * 2 ^ n) ≤ 2 * ((m : ℝ) + 1) ^ 2 := by
    have : (n : ℝ) * Real.log (2 * n * n * 2 ^ n) ≤ n * (2 * n + 1) :=
      mul_le_mul_of_nonneg_left height_bound_scaled_monomial (by linarith)
    nlinarith
  have hA : (n : ℝ) / 2 * number_field_log_bound ≤ 2 * ((m : ℝ) + 1) ^ 2 * number_field_log_bound :=
    mul_le_mul_of_nonneg_right (by nlinarith) hD
  have hB : d * ((n : ℝ) * Real.log (2 * n * n * 2 ^ n)) ≤ d * (2 * ((m : ℝ) + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left hK (by linarith)
  have hC : 0 ≤ 2 * ((m : ℝ) + 1) ^ 2 * (d * Real.log d) := by positivity
  have hrhs : d * (2 * ((m : ℝ) + 1) ^ 2 * w_arith.AllDegreesForm_1.logarithmic_field_height F) =
      d * (2 * ((m : ℝ) + 1) ^ 2) + 2 * ((m : ℝ) + 1) ^ 2 * (d * Real.log d) +
        2 * ((m : ℝ) + 1) ^ 2 * number_field_log_bound := by
    simp only [w_arith.AllDegreesForm_1.logarithmic_field_height, w_arith.AllDegreesForm_1.log_discriminant]
    rw [← h_arg_11332, ← h_le_8600]
    field_simp
  rw [hrhs]
  linarith

end w_arith.FixedDegree_1

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module Matrix
open scoped Classical

namespace integral_matrix_reduction_1

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {n : ℕ}

theorem finite_place_matrix_entry_le_one {M : Matrix ι (Fin n) F} {Φ : FinitePlace F → Matrix ι ι F}
    (hunit : ∀ k, Pi.single k 1 ∈ finite_place_lattice M Φ) (w : FinitePlace F) (i : ι)
    (l : Fin n) : w ((Φ w * M) i l) ≤ 1 := by
  have h := hunit l w i
  simpa [mulVec_single_one] using h

variable [DecidableEq ι]

omit [NumberField F] in
theorem subgroup_index_nonzero_of_inclusion {G G' : AddSubgroup (Fin n → F)} (hle : G' ≤ G)
    (eva_108 : ((arithmetic_vector_subgroup F n).addSubgroupOf G).index ≠ 0) :
    ((arithmetic_vector_subgroup F n).addSubgroupOf G').index ≠ 0 :=
  fun h => eva_108 (AddSubgroup.relIndex_eq_zero_of_le_right hle h)

theorem modular_scale_of_coordinate_units (h_mem_1815 : is_archimedean_place) (hfin : lattice_index_finite)
    (h_loc_6107 : exp_neg_le_subgroup_index_of_minor_bounds) (h_arg_5750 : lattice_index_product_bound) {M : Matrix ι (Fin n) F}
    {Φ : FinitePlace F → Matrix ι ι F} {S : Finset (FinitePlace F)} (hst : ModularScaleParameters M Φ S)
    (hunit : ∀ k, Pi.single k 1 ∈ finite_place_lattice M Φ) (G : AddSubgroup (Fin n → F))
    (hG : (G : Set (Fin n → F)) = finite_place_lattice M Φ) (o : FinitePlace F → ℝ) :
    ∀ T : Finset (FinitePlace F),
      (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
      ∀ G' : AddSubgroup (Fin n → F), (G' : Set (Fin n → F)) = finite_place_constraint_set M Φ T →
        Real.exp (-∑ w ∈ T, o w) ≤ ((arithmetic_vector_subgroup F n).addSubgroupOf G').index := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ G' hG'
    obtain ⟨_, hle', eva_108⟩ := hfin F ι n M Φ S ∅ G G' hst hunit hG hG'
    have h1 : (1 : ℝ) ≤ ((arithmetic_vector_subgroup F n).addSubgroupOf G').index := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (subgroup_index_nonzero_of_inclusion hle' eva_108)
    simpa using h1
  | insert w T hw ih =>
    intro ho G₃ h_loc_14710
    obtain ⟨G₁, hG₁⟩ := (h_mem_1815 F ι n M Φ T).2
    obtain ⟨G₂, hG₂⟩ := (h_mem_1815 F ι n M Φ {w}).2
    have h₁ := ih (fun v wed_100 => ho v (Finset.mem_insert_of_mem wed_100)) G₁ hG₁
    have h₂ := h_loc_6107 F ι n M Φ G₂ w (o w) hG₂ hst.1 (hst.2 w).1 (finite_place_matrix_entry_le_one hunit w)
      (ho w (Finset.mem_insert_self w T))
    obtain ⟨_, hle', eva_108⟩ := hfin F ι n M Φ S (insert w T) G G₃ hst hunit hG h_loc_14710
    have h₃ := h_arg_5750 F ι n M Φ T w G₁ G₂ G₃ hw (fun v _ => finite_place_matrix_entry_le_one hunit v) hG₁ hG₂
      h_loc_14710 (subgroup_index_nonzero_of_inclusion hle' eva_108)
    have h₃' : (((arithmetic_vector_subgroup F n).addSubgroupOf G₁).index : ℝ) *
        ((arithmetic_vector_subgroup F n).addSubgroupOf G₂).index ≤ ((arithmetic_vector_subgroup F n).addSubgroupOf G₃).index := by
      exact_mod_cast h₃
    rw [Finset.sum_insert hw, neg_add, Real.exp_add, mul_comm]
    exact (mul_le_mul h₁ h₂ (Real.exp_pos _).le (Nat.cast_nonneg _)).trans h₃'

end integral_matrix_reduction_1

open integral_matrix_reduction_1 in
theorem integral_matrix_reduction_holds : integral_matrix_reduction_1 := by
  intro hden h_mem_1815 hfin h_loc_6107 h_arg_5750 hcov F ι _ _ _ _ n M Φ S hst hunit T o ho
  obtain ⟨⟨G, hG⟩, G', hG'⟩ := h_mem_1815 F ι n M Φ T
  obtain ⟨N, hN, h_loc_17631⟩ := hden F ι n M Φ S hst
  obtain ⟨hint, hle', eva_108⟩ := hfin F ι n M Φ S T G G' hst hunit hG hG'
  obtain ⟨L, hdisc, h_loc_3002, hmem, hvol⟩ := hcov F n G N hN (hint.trans hle')
    (fun a ha k => h_loc_17631 a (hG ▸ ha) k)
  refine ⟨L, hdisc, h_loc_3002, fun y hy => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hmem y hy
    exact ⟨z, hG ▸ hz, rfl⟩
  · have hloc := modular_scale_of_coordinate_units h_mem_1815 hfin h_loc_6107 h_arg_5750 hst hunit G hG o T ho G' hG'
    have hmono : (((arithmetic_vector_subgroup F n).addSubgroupOf G').index : ℝ) ≤
        ((arithmetic_vector_subgroup F n).addSubgroupOf G).index := by
      exact_mod_cast AddSubgroup.relIndex_le_of_le_right hle' eva_108
    have hpos := ZLattice.covolume_pos L
    have hs := Real.exp_pos (∑ w ∈ T, o w)
    have key : ZLattice.covolume L * Real.exp (-∑ w ∈ T, o w) ≤
        Real.sqrt |(NumberField.discr F : ℝ)| ^ n :=
      (mul_le_mul_of_nonneg_left (hloc.trans hmono) hpos.le).trans hvol
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hs] at key
    exact key

end w_arith.FixedDegree_1

end
