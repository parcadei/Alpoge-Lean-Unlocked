module
public import P.HomogeneousKernelPresentationCondition_M15964

public section

noncomputable section

universe u

namespace w_arith.AbelianHeights_1.curve_open_pair_data

open MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem homogeneous_component_mul_left {σ R : Type*} [CommRing R]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) (q : MvPolynomial σ R) (m : ℕ) :
    homogeneousComponent m (p * q) = if n ≤ m then p * homogeneousComponent (m - n) q else 0 := by
  classical
  have h := DirectSum.coe_decompose_mul_of_left_mem (𝒜 := homogeneousSubmodule σ R) (b := q) m
    ((mem_homogeneousSubmodule n p).2 hp)
  rwa [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]

namespace GradedFreeComplex

variable {ι R : Type*} [CommRing R] (C : GradedFreeComplex ι R)

private def graded_vector_transform (j : ℕ) (d : ℤ) (v : Fin (C.rank j) → MvPolynomial ι R) :
    Fin (C.rank j) → MvPolynomial ι R :=
  fun l => if 0 ≤ d - C.twist j l then homogeneousComponent (d - C.twist j l).toNat (v l) else 0

private theorem graded_component_mem (j : ℕ) (d : ℤ) (v : Fin (C.rank j) → MvPolynomial ι R) :
    C.graded_vector_transform j d v ∈ C.local_sq_error_cutoff_estimate j d := by
  refine Submodule.mem_pi.2 fun l _ => ?_
  by_cases h : 0 ≤ d - C.twist j l <;>
    simp only [graded_vector_transform, h, ↓reduceIte, homogeneousComponent_mem, Submodule.zero_mem]

private theorem graded_component_eq_self {j : ℕ} {d : ℤ} {v : Fin (C.rank j) → MvPolynomial ι R}
    (wed_100 : v ∈ C.local_sq_error_cutoff_estimate j d) : C.graded_vector_transform j d v = v := by
  funext l
  have hl := Submodule.mem_pi.1 wed_100 l (Set.mem_univ l)
  by_cases h : 0 ≤ d - C.twist j l
  · simp only [h, ↓reduceIte] at hl
    simp only [graded_vector_transform, h, ↓reduceIte,
      homogeneousComponent_eq_self ((mem_homogeneousSubmodule _ _).1 hl)]
  · simp only [h, ↓reduceIte, Submodule.mem_bot] at hl
    simp only [graded_vector_transform, h, ↓reduceIte, hl]

private theorem differential_component_eq (j : ℕ) (d : ℤ) (u : Fin (C.rank (j + 1)) → MvPolynomial ι R) :
    (C.diff j).mulVec (C.graded_vector_transform (j + 1) d u) = C.graded_vector_transform j d ((C.diff j).mulVec u) := by
  funext k
  simp only [Matrix.mulVec, dotProduct, graded_vector_transform]
  by_cases hk : 0 ≤ d - C.twist j k
  · simp only [hk, ↓reduceIte, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hD : C.diff j k l = 0
    · simp [hD]
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l hD
    rw [homogeneous_component_mul_left hh]
    by_cases hl : 0 ≤ d - C.twist (j + 1) l
    · simp only [hl, ↓reduceIte, show n ≤ (d - C.twist j k).toNat by omega,
        show (d - C.twist (j + 1) l).toNat = (d - C.twist j k).toNat - n by omega]
    · simp only [hl, ↓reduceIte, show ¬n ≤ (d - C.twist j k).toNat by omega, mul_zero]
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hD : C.diff j k l = 0
    · simp [hD]
    obtain ⟨n, hn, -⟩ := C.homogeneous j k l hD
    simp only [show ¬0 ≤ d - C.twist (j + 1) l by omega, ↓reduceIte, mul_zero]

private theorem differential_mem_graded_piece {j : ℕ} {d : ℤ} {v : Fin (C.rank (j + 1)) → MvPolynomial ι R}
    (wed_100 : v ∈ C.local_sq_error_cutoff_estimate (j + 1) d) : (C.diff j).mulVec v ∈ C.local_sq_error_cutoff_estimate j d := by
  rw [← C.graded_component_eq_self wed_100, differential_component_eq]
  exact C.graded_component_mem j d _

private def cutoff_transition_map (d : ℤ) : C.local_sq_error_cutoff_estimate 1 d →ₗ[R] C.local_sq_error_cutoff_estimate 0 d :=
  LinearMap.codRestrict _
    ((Matrix.mulVecLin (C.diff 0)).restrictScalars R ∘ₗ (C.local_sq_error_cutoff_estimate 1 d).subtype)
    fun v => C.differential_mem_graded_piece v.2

private abbrev degree_zero_submodule (d : ℤ) : Submodule R (C.local_sq_error_cutoff_estimate 0 d) :=
  (LinearMap.range ((Matrix.mulVecLin (C.diff 0)).restrictScalars R)).comap (C.local_sq_error_cutoff_estimate 0 d).subtype

private theorem range_eq_ker_graded_differential (d : ℤ) : LinearMap.range (C.cutoff_transition_map d) = C.degree_zero_submodule d := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.1, rfl⟩
  · rintro ⟨u, hu⟩
    refine ⟨⟨C.graded_vector_transform 1 d u, C.graded_component_mem 1 d u⟩, Subtype.ext ?_⟩
    change (C.diff 0).mulVec (C.graded_vector_transform 1 d u) = x.1
    rw [differential_component_eq, show (C.diff 0).mulVec u = x.1 from hu, C.graded_component_eq_self x.2]

end GradedFreeComplex

open GradedFreeComplex

theorem projective_polynomial_criterion_2 : projective_coordinate_criterion.{u} := by
  intro hbase _ ι B B' _ _ _ C d
  set C' := C.stable_under_base_changed_endomorphism (algebraMap B B')
  obtain ⟨e, he⟩ := hbase ι B B' C 0 d
  obtain ⟨e₁, he₁⟩ := hbase ι B B' C 1 d
  have hcomm : e.toLinearMap ∘ₗ (C.cutoff_transition_map d).baseChange B' =
      C'.cutoff_transition_map d ∘ₗ e₁.toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun a v => ?_
    have h1 : e (1 ⊗ₜ C.cutoff_transition_map d v) = C'.cutoff_transition_map d (e₁ (1 ⊗ₜ v)) := by
      refine Subtype.ext (funext fun k => (he _ k).trans ?_)
      change MvPolynomial.map (algebraMap B B') ((C.diff 0).mulVec v.1 k) =
        ((C.diff 0).map (MvPolynomial.map (algebraMap B B'))).mulVec (e₁ (1 ⊗ₜ v)).1 k
      exact (RingHom.map_mulVec (MvPolynomial.map (algebraMap B B')) (C.diff 0) v.1 k).trans
        (congrArg (fun w => Matrix.mulVec _ w k) (funext fun l => (he₁ v l).symm))
    have ha : ∀ {M : Type u} [AddCommGroup M] [Module B M] (m : M),
        a ⊗ₜ[B] m = a • (1 ⊗ₜ[B] m : B' ⊗[B] M) := fun m => by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe]
    rw [ha, ha, map_smul, map_smul, map_smul, h1]
  have hc : ∀ s, e ((C.cutoff_transition_map d).baseChange B' s) = C'.cutoff_transition_map d (e₁ s) :=
    fun s => LinearMap.congr_fun hcomm s
  have hex : Function.Exact ((C.cutoff_transition_map d).baseChange B')
      ((C.degree_zero_submodule d).mkQ.baseChange B') := by
    rw [LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor]
    exact lTensor_exact B' (LinearMap.exact_iff.2 (by rw [Submodule.ker_mkQ, range_eq_ker_graded_differential]))
      (Submodule.mkQ_surjective _)
  let ψ := (C.degree_zero_submodule d).mkQ.baseChange B' ∘ₗ e.symm.toLinearMap
  have hψ : Function.Surjective ψ := by
    have h0 : Function.Surjective ((C.degree_zero_submodule d).mkQ.baseChange B') := by
      rw [LinearMap.baseChange_eq_ltensor]
      exact LinearMap.lTensor_surjective B' (Submodule.mkQ_surjective _)
    exact h0.comp e.symm.surjective
  have exists_det_difference_representation : LinearMap.ker ψ = C'.degree_zero_submodule d := by
    ext x
    rw [LinearMap.mem_ker, ← C'.range_eq_ker_graded_differential d]
    refine (hex (e.symm x)).trans ⟨fun ⟨s, hs⟩ => ⟨e₁ s, ?_⟩, fun ⟨t, ht⟩ => ⟨e₁.symm t, ?_⟩⟩
    · rw [← hc, hs, LinearEquiv.apply_symm_apply]
    · apply e.injective
      rw [LinearEquiv.apply_symm_apply, hc, LinearEquiv.apply_symm_apply, ht]
  exact ⟨(Submodule.quotEquivOfEq _ _ exists_det_difference_representation.symm).trans (ψ.quotKerEquivOfSurjective hψ)⟩

end w_arith.AbelianHeights_1.curve_open_pair_data
