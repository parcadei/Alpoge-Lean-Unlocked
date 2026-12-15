import Mathlib
import P.ExistsAevalCompatibleSpecialization_M00242
import P.ConjugateDualListCriterion_M65216
import P.LatticeFourierSummation_M97677
import P.GaussianDecayTranslateBound_M41402
import P.IntegralLatticeTranslate_M27044
import P.ExistsFractionalIdealBasisExpansion_M36336
import P.MixedEmbeddingPairingEqTrace_M81140

namespace Deduction_1.graded_family_bound_2.reindexed_weighted_element

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem integrable_of_gaussian_decay (g : mixedSpace K → ℂ) (hg : Continuous g) (C c : ℝ)
    (hc : 0 < c) (hgd : ∀ z, ‖g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) : Integrable g := by
  have h : Integrable (fun z : mixedSpace K ↦ Real.exp (-c * ‖z‖ ^ 2)) := by
    refine (integrable_fun_norm_addHaar (volume : Measure (mixedSpace K))
      (f := fun y : ℝ ↦ Real.exp (-c * y ^ 2))).2 ?_
    have := integrableOn_rpow_mul_exp_neg_mul_sq hc
      (s := ((Module.finrank ℝ (mixedSpace K) - 1 : ℕ) : ℝ))
      (by have := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ (mixedSpace K) - 1); linarith)
    refine this.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    simp [Real.rpow_natCast]
  exact (h.const_mul C).mono' hg.aestronglyMeasurable (ae_of_all _ hgd)

private theorem mixed_pairing_comm_1 (x y : mixedSpace K) : conjugate_dual_list_criterion K x y = conjugate_dual_list_criterion K y x := by
  unfold conjugate_dual_list_criterion
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm (x.2 _)]

private theorem mixed_pairing_zero_left (y : mixedSpace K) : conjugate_dual_list_criterion K 0 y = 0 := by
  simp [conjugate_dual_list_criterion]

private theorem injective_integer_basis_sum {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K) :
    Function.Injective fun k : ι → ℤ ↦ ∑ j, (k j : ℚ) • v j := by
  intro k k' h
  have h' : v.equivFun.symm (fun j ↦ (k j : ℚ)) = v.equivFun.symm (fun j ↦ (k' j : ℚ)) := by
    simpa [Module.Basis.equivFun_symm_apply] using h
  funext j
  exact_mod_cast congrFun (v.equivFun.symm.injective h') j

private noncomputable def integer_lattice_equiv {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K)
    (S : Set K) (hS : ∀ x, x ∈ S ↔ ∃ k : ι → ℤ, x = ∑ j, (k j : ℚ) • v j) : (ι → ℤ) ≃ S :=
  Equiv.ofBijective (fun k ↦ ⟨∑ j, (k j : ℚ) • v j, (hS _).2 ⟨k, rfl⟩⟩)
    ⟨fun k k' h ↦ injective_integer_basis_sum v (congrArg Subtype.val h),
     fun x ↦ by obtain ⟨k, hk⟩ := (hS x).1 x.2; exact ⟨k, Subtype.ext hk.symm⟩⟩

private theorem coe_lattice_combination {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K)
    (S : Set K) (hS : ∀ x, x ∈ S ↔ ∃ k : ι → ℤ, x = ∑ j, (k j : ℚ) • v j) (k : ι → ℤ) :
    ((integer_lattice_equiv v S hS k : S) : K) = ∑ j, (k j : ℚ) • v j := rfl

private theorem exists_integer_coordinates_fractional_ideal (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0) (x : K) :
    x ∈ (M : Set K) ↔ ∃ k : Module.Free.ChooseBasisIndex ℤ (Units.mk0 M hM) → ℤ,
      x = ∑ j, (k j : ℚ) • basisOfFractionalIdeal K (Units.mk0 M hM) j := by
  rw [← show x ∈ ((Units.mk0 M hM : FractionalIdeal (𝓞 K)⁰ K) : Set K) ↔ x ∈ (M : Set K) from
    Iff.rfl, ← mem_span_basisOfFractionalIdeal, Submodule.mem_span_range_iff_exists_fun]
  simp_rw [← Int.cast_smul_eq_zsmul ℚ]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

private theorem mixed_embedding_sum_int_smul {ι : Type*} [Fintype ι] (v : ι → K) (k : ι → ℤ) :
    mixedEmbedding K (∑ j, (k j : ℚ) • v j) = ∑ j, (k j : ℝ) • mixedEmbedding K (v j) := by
  simp only [map_sum, Int.cast_smul_eq_zsmul, map_zsmul]

private theorem trace_mul_dual_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Module.Basis ι ℚ K) (i : ι) (k : ι → ℤ) :
    Algebra.trace ℚ K (v i * ∑ j, (k j : ℚ) • v.traceDual j) = k i := by
  simp [Finset.mul_sum, mul_smul_comm, map_sum, Module.Basis.trace_mul_traceDual]

private noncomputable def mixed_linear_combination {ι : Type*} [Fintype ι] (w : ι → mixedSpace K) :
    (ι → ℝ) →ₗ[ℝ] mixedSpace K where
  toFun t := ∑ j, t j • w j
  map_add' s t := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a t := by simp [Finset.smul_sum, smul_smul]

private theorem mixed_linear_combination_apply {ι : Type*} [Fintype ι] (w : ι → mixedSpace K) (t : ι → ℝ) :
    mixed_linear_combination w t = ∑ j, t j • w j := rfl

theorem gaussian_decay_transform_bound (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0)
    (g : mixedSpace K → ℂ) (hg : Continuous g) (C c : ℝ) (hc : 0 < c)
    (hgd : ∀ z, ‖g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2))
    (h_loc_3046 : ∀ z, ‖mixed_space_transform K g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) (r : K) :
    (Summable fun m : (M : Set K) ↦ g (mixedEmbedding K (r + m))) ∧
    (Summable fun b : Deduction_1.graded_family_bound_2.curve_integrality_corollary (M : Set K) ↦ mixed_space_transform K g (mixedEmbedding K b)) ∧
    ∑' m : (M : Set K), g (mixedEmbedding K (r + m)) =
      ((ZLattice.covolume (mixedEmbedding.idealLattice K (Units.mk0 M hM)) : ℝ) : ℂ)⁻¹ *
        ∑' b : Deduction_1.graded_family_bound_2.curve_integrality_corollary (M : Set K), mixed_space_transform K g (mixedEmbedding K b) *
          exp (((2 * Real.pi * ((Algebra.trace ℚ K (r * b) : ℚ) : ℝ) : ℝ) : ℂ) * I) := by
  set J : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 M hM with blo_104
  set augmented_witt_coordinate := basisOfFractionalIdeal K J with h_le_7069
  set e := fractionalIdealLatticeBasis K J with he
  set cd := augmented_witt_coordinate.traceDual with hcd
  have lie_bracket_eq_zero_of_ne : ∀ i, e i = mixedEmbedding K (augmented_witt_coordinate i) := fun i ↦ fractionalIdealLatticeBasis_apply K J i
  set anticommutation_unique := integer_lattice_equiv augmented_witt_coordinate (M : Set K) (exists_integer_coordinates_fractional_ideal M hM) with h_arg_5007
  set definable_hypersurface_equality := integer_lattice_equiv cd (Deduction_1.graded_family_bound_2.curve_integrality_corollary (M : Set K)) (exists_fractional_ideal_basis_expansion M hM)
    with h_arg_6133
  set β : (Module.Free.ChooseBasisIndex ℤ J → ℤ) → mixedSpace K :=
    fun k ↦ mixedEmbedding K (∑ j, (k j : ℚ) • cd j) with h_arg_7427
  set ψ := mixed_linear_combination (fun j ↦ mixedEmbedding K (cd j)) with h_loc_18013
  have h_loc_23639 : ∀ k, ψ (fun i ↦ (k i : ℝ)) = β k := by
    intro k
    simp only [h_loc_18013, mixed_linear_combination_apply, h_arg_7427, mixed_embedding_sum_int_smul]
  have h_loc_7902 : ∀ t i, conjugate_dual_list_criterion K (ψ t) (e i) = t i := by
    intro t i
    have h := conjugate_pairing_affine_sum (K := K) 0 (e i) t (fun j ↦ mixedEmbedding K (cd j))
    rw [zero_add, mixed_pairing_zero_left, zero_add] at h
    rw [h_loc_18013, mixed_linear_combination_apply, h]
    simp only [lie_bracket_eq_zero_of_ne, mixed_embedding_pairing_eq_trace, hcd, Module.Basis.trace_traceDual_mul]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp
  have h_inj_116 : Function.Injective ψ := by
    intro t t' h
    funext i
    rw [← h_loc_7902 t i, ← h_loc_7902 t' i, h]
  have h_le_2881 : ∀ k i, conjugate_dual_list_criterion K (e i) (β k) = k i := by
    intro k i
    rw [lie_bracket_eq_zero_of_ne, h_arg_7427, mixed_embedding_pairing_eq_trace, hcd, trace_mul_dual_sum]
    simp
  have hgi : Integrable g := integrable_of_gaussian_decay g hg C c hc hgd
  set F : (Module.Free.ChooseBasisIndex ℤ J → ℝ) → ℂ :=
    fun t ↦ g (mixedEmbedding K r + ∑ i, t i • e i) with h_loc_13165
  have hFc : Continuous F :=
    hg.comp (continuous_const.add (continuous_finsetSum _ fun i _ ↦
      (continuous_apply i).smul continuous_const))
  obtain ⟨C', hC'⟩ := gaussian_decay_translate_bound e.equivFun.symm.toLinearMap
    e.equivFun.symm.injective C c hc (mixedEmbedding K r) g hgd
  have h_mem_2065 : ∀ t, ‖F t‖ ≤ C' * ∏ i, ((1 + |t i|) ^ 2)⁻¹ := by
    intro t
    simpa [h_loc_13165, Module.Basis.equivFun_symm_apply] using hC' t
  have hsF : Summable fun k : Module.Free.ChooseBasisIndex ℤ J → ℤ ↦ ‖F (fun i ↦ (k i : ℝ))‖ := by
    have := gaussian_decay_linear_bound e.equivFun.symm.toLinearMap
      e.equivFun.symm.injective C c hc (mixedEmbedding K r) g hgd
    simpa [h_loc_13165, Module.Basis.equivFun_symm_apply] using this
  have h_loc_4270 : Summable fun k : Module.Free.ChooseBasisIndex ℤ J → ℤ ↦ ‖mixed_space_transform K g (β k)‖ := by
    have := gaussian_decay_linear_bound ψ h_inj_116 C c hc 0 (mixed_space_transform K g) h_loc_3046
    simp only [zero_add, h_loc_23639] at this
    exact this
  set compact_chart_density_gluing : ℝ := (volume (ZSpan.fundamentalDomain e)).toReal with h_arg_11952
  have hint : ∀ n : Module.Free.ChooseBasisIndex ℤ J → ℤ,
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I) =
        (compact_chart_density_gluing : ℂ)⁻¹ * exp (((2 * Real.pi * conjugate_dual_list_criterion K (mixedEmbedding K r) (β n) : ℝ) : ℂ) * I) *
          mixed_space_transform K g (β n) := by
    intro n
    exact integral_lattice_translate e g hgi (mixedEmbedding K r) (β n) n (h_le_2881 n)
  have hs : Summable fun n : Module.Free.ChooseBasisIndex ℤ J → ℤ ↦
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I) := by
    simp_rw [hint]
    refine Summable.of_norm_bounded (h_loc_4270.mul_left ‖(compact_chart_density_gluing : ℂ)⁻¹‖) fun n ↦ ?_
    rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have hP := lattice_fourier_summation F hFc C' h_mem_2065 hs 0
  simp only [zero_add, Pi.zero_apply, mul_zero, Finset.sum_const_zero, ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one] at hP
  have h_irred_35 : ∀ k, g (mixedEmbedding K (r + (anticommutation_unique k : K))) = F (fun i ↦ (k i : ℝ)) := by
    intro k
    rw [h_arg_5007, coe_lattice_combination, map_add, mixed_embedding_sum_int_smul, h_loc_13165]
    simp only [lie_bracket_eq_zero_of_ne]
  have hvol : compact_chart_density_gluing = ZLattice.covolume (mixedEmbedding.idealLattice K J) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice K J),
      measureReal_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [← anticommutation_unique.summable_iff]
    refine Summable.of_norm ?_
    simpa only [Function.comp_apply, h_irred_35] using hsF
  · rw [← definable_hypersurface_equality.summable_iff]
    refine Summable.of_norm ?_
    simpa only [Function.comp_apply, h_arg_6133, coe_lattice_combination, h_arg_7427] using h_loc_4270
  · rw [← anticommutation_unique.tsum_eq, ← definable_hypersurface_equality.tsum_eq]
    simp only [h_irred_35]
    rw [hP, ← hvol, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [hint]
    simp only [h_arg_7427, mixed_embedding_pairing_eq_trace]
    rw [mul_assoc, mul_comm (cexp _)]
    rfl

end Deduction_1.graded_family_bound_2.reindexed_weighted_element
