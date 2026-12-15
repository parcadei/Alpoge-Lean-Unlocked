module
public import P.HomogeneousKernelPresentationCondition_M15964

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.curve_open_pair_data

open MvPolynomial TensorProduct GradedFreeComplex

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {ι B : Type u} [CommRing B]

private theorem decompose_eq_homogeneous_component (p : MvPolynomial ι B) (n : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule ι B) p n : MvPolynomial ι B) =
      homogeneousComponent n p :=
  decomposition.decompose'_apply p n

private theorem homogeneous_component_mul_left {p : MvPolynomial ι B} {n : ℕ}
    (hp : p.IsHomogeneous n) (q : MvPolynomial ι B) (m : ℕ) :
    homogeneousComponent m (p * q) = if n ≤ m then p * homogeneousComponent (m - n) q else 0 := by
  have h := DirectSum.coe_decompose_mul_of_left_mem (homogeneousSubmodule ι B) (b := q) m
    ((mem_homogeneousSubmodule n p).2 hp)
  simpa only [decompose_eq_homogeneous_component] using h

private def graded_vector_transform {κ : Type*} (t : κ → ℤ) (d : ℤ) (u : κ → MvPolynomial ι B) :
    κ → MvPolynomial ι B :=
  fun l => if 0 ≤ d - t l then homogeneousComponent (d - t l).toNat (u l) else 0

namespace GradedFreeComplex

variable (C : GradedFreeComplex ι B)

private theorem twisted_polynomial_mem_cutoff (j : ℕ) (d : ℤ)
    (u : Fin (C.rank j) → MvPolynomial ι B) :
    graded_vector_transform (C.twist j) d u ∈ C.local_sq_error_cutoff_estimate j d := by
  refine Submodule.mem_pi.2 fun l _ => ?_
  simp only [graded_vector_transform]
  split_ifs
  · exact homogeneousComponent_mem _ _
  · exact Submodule.zero_mem _

private theorem differential_component_eq {j : ℕ} {d : ℤ} {v : Fin (C.rank j) → MvPolynomial ι B}
    (wed_100 : v ∈ C.local_sq_error_cutoff_estimate j d) (u : Fin (C.rank (j + 1)) → MvPolynomial ι B)
    (hu : (C.diff j).mulVec u = v) : (C.diff j).mulVec (graded_vector_transform (C.twist (j + 1)) d u) = v := by
  ext k : 1
  have h_loc_4643 := Submodule.mem_pi.1 wed_100 k (Set.mem_univ _)
  subst hu
  by_cases hk : 0 ≤ d - C.twist j k
  · simp only [hk, ↓reduceIte, mem_homogeneousSubmodule] at h_loc_4643
    rw [← homogeneousComponent_eq_self h_loc_4643]
    simp only [Matrix.mulVec, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hD : C.diff j k l = 0
    · simp [hD]
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l hD
    rw [homogeneous_component_mul_left hh, graded_vector_transform]
    split_ifs with hl hnm hnm
    · rw [show (d - C.twist (j + 1) l).toNat = (d - C.twist j k).toNat - n by omega]
    · omega
    · omega
    · rw [mul_zero]
  · simp only [hk, ↓reduceIte, Submodule.mem_bot] at h_loc_4643
    rw [h_loc_4643]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hD : C.diff j k l = 0
    · simp [hD]
    obtain ⟨n, hn, -⟩ := C.homogeneous j k l hD
    simp only [graded_vector_transform, show ¬0 ≤ d - C.twist (j + 1) l by omega, ↓reduceIte, mul_zero]

variable [Fintype ι]

private def cutoff_transition_map (h : eventual_exactness_criterion.{u}) (j : ℕ) (d : ℤ) :
    C.local_sq_error_cutoff_estimate (j + 1) d →ₗ[B] C.local_sq_error_cutoff_estimate j d :=
  LinearMap.codRestrict _
    ((Matrix.mulVecLin (C.diff j)).restrictScalars B ∘ₗ (C.local_sq_error_cutoff_estimate (j + 1) d).subtype)
    fun v => (h ι B C j).1 d v v.2

private theorem differential_apply_eq_mul_vec (h : eventual_exactness_criterion.{u}) (j : ℕ) (d : ℤ) (v : C.local_sq_error_cutoff_estimate (j + 1) d) :
    (C.cutoff_transition_map h j d v : Fin (C.rank j) → MvPolynomial ι B) = (C.diff j).mulVec v :=
  rfl

private theorem range_eq_ker_graded_differential (h : eventual_exactness_criterion.{u}) {j : ℕ} {d₀ d : ℤ}
    (hC : C.signed_degree_admissible j d₀) (hd : d₀ ≤ d) : LinearMap.range (C.cutoff_transition_map h (j + 1) d) =
      LinearMap.ker (C.cutoff_transition_map h j d) := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    refine Subtype.ext ?_
    simp [differential_apply_eq_mul_vec, Matrix.mulVec_mulVec, C.diff_mul_diff]
  · intro wed_100
    have height_cons_one_le_sum : (C.diff j).mulVec v = 0 := congrArg Subtype.val wed_100
    obtain ⟨w, hw, hwv⟩ := ((h ι B C j).2 d₀).1 hC d hd v v.2 height_cons_one_le_sum
    exact ⟨⟨w, hw⟩, Subtype.ext hwv⟩

private theorem range_eq_comap_differential_range (h : eventual_exactness_criterion.{u}) (d : ℤ) :
    LinearMap.range (C.cutoff_transition_map h 0 d) =
      (LinearMap.range ((Matrix.mulVecLin (C.diff 0)).restrictScalars B)).comap
        (C.local_sq_error_cutoff_estimate 0 d).subtype := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w, rfl⟩
  · rintro ⟨w, hw⟩
    exact ⟨⟨_, C.twisted_polynomial_mem_cutoff 1 d w⟩, Subtype.ext (C.differential_component_eq v.2 w hw)⟩

end GradedFreeComplex

theorem projective_polynomial_condition_14 : projective_polynomial_criterion_5.{u} := by
  intro hme_109 hbc hmul exists_square_parameter_configuration ι B B' _ _ _ _ C d₀ k h_loc_22401 exists_chain_preimage j hj d hd v wed_100 height_cons_one_le_sum
  choose e he using fun i => hbc ι B B' C i d
  have hfl : ∀ i, Module.Flat B (C.local_sq_error_cutoff_estimate i d) := fun i =>
    have := (hme_109 ι B C i d).1
    inferInstance
  have hex : ∀ i < k, LinearMap.range (C.cutoff_transition_map hmul (i + 1) d) =
      LinearMap.ker (C.cutoff_transition_map hmul i d) := fun i hi => C.range_eq_ker_graded_differential hmul (h_loc_22401 i hi) hd
  have height_linear_forms_le : ∀ i < k, Module.Flat B (C.local_sq_error_cutoff_estimate i d ⧸ LinearMap.range (C.cutoff_transition_map hmul i d)) →
      Module.Flat B (C.local_sq_error_cutoff_estimate (i + 1) d ⧸ LinearMap.range (C.cutoff_transition_map hmul (i + 1) d)) ∧
        LinearMap.range ((C.cutoff_transition_map hmul (i + 1) d).baseChange B') =
          LinearMap.ker ((C.cutoff_transition_map hmul i d).baseChange B') := fun i hi hM =>
    have := hfl (i + 1)
    have := hfl i
    have h := exists_square_parameter_configuration B _ _ _ _ _ (hex i hi) inferInstance inferInstance hM
    ⟨h.1, h.2 B'⟩
  have h_loc_8363 : ∀ i ≤ k,
      Module.Flat B (C.local_sq_error_cutoff_estimate i d ⧸ LinearMap.range (C.cutoff_transition_map hmul i d)) := by
    intro i hi
    induction i with
    | zero =>
      have := exists_chain_preimage d hd
      exact Module.Flat.of_linearEquiv (Submodule.quotEquivOfEq _ _ (C.range_eq_comap_differential_range hmul d))
    | succ i ih => exact (height_linear_forms_le i (by omega) (ih (by omega))).1
  have hcomm : ∀ i, (e i).toLinearMap ∘ₗ (C.cutoff_transition_map hmul i d).baseChange B' =
      (C.stable_under_base_changed_endomorphism (algebraMap B B')).cutoff_transition_map hmul i d ∘ₗ (e (i + 1)).toLinearMap := by
    intro i
    refine TensorProduct.AlgebraTensorModule.ext fun a x => ?_
    rw [← mul_one a, ← smul_eq_mul, ← smul_tmul', map_smul, map_smul]
    refine congrArg _ (Subtype.ext (funext fun (l : Fin (C.rank i)) => ?_))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul]
    rw [he, GradedFreeComplex.differential_apply_eq_mul_vec, GradedFreeComplex.differential_apply_eq_mul_vec, RingHom.map_mulVec]
    congr 1
    exact funext fun l => (he (i + 1) x l).symm
  have ht :
      (e (j + 1)).symm ⟨v, wed_100⟩ ∈ LinearMap.ker ((C.cutoff_transition_map hmul j d).baseChange B') := by
    rw [LinearMap.mem_ker, ← (e j).map_eq_zero_iff]
    have := LinearMap.congr_fun (hcomm j) ((e (j + 1)).symm ⟨v, wed_100⟩)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    rw [this, LinearEquiv.apply_symm_apply]
    exact Subtype.ext height_cons_one_le_sum
  rw [← (height_linear_forms_le j hj (h_loc_8363 j hj.le)).2] at ht
  obtain ⟨s, hs⟩ := ht
  refine ⟨(e (j + 2) s).1, ?_⟩
  have := congrArg Subtype.val (LinearMap.congr_fun (hcomm (j + 1)) s)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hs, LinearEquiv.apply_symm_apply,
    GradedFreeComplex.differential_apply_eq_mul_vec] at this
  exact this.symm

end w_arith.AbelianHeights_1.curve_open_pair_data
