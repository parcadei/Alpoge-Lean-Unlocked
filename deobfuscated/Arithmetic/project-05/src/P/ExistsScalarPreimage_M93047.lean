module
public import P.AlgebraicIndependentIffRat_M57073

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open w_arith.V.EffectiveForm_1

namespace valued_point_condition

variable {S : SmoothHomogeneousPresentation} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

private theorem exists_scalar_preimage (σ : Ω ≃ₐ[S.k] Ω) (e : S.E) :
    ∃ e', algebraMap S.E Ω e' = σ (algebraMap S.E Ω e) := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hint : IsIntegral S.k e := Algebra.IsIntegral.isIntegral e
  have eq_zero_of_rat_mul_integral : (minpoly S.k e).map (algebraMap S.k S.E) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
  refine Polynomial.Splits.mem_range_of_isRoot (IsAlgClosed.splits _) eq_zero_of_rat_mul_integral ?_
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.IsRoot, Polynomial.eval_map_algebraMap,
    Polynomial.aeval_algHom_apply, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero, map_zero]

private def galois_derivation_action (σ : Ω ≃ₐ[S.k] Ω) (D : Derivation S.E Ω Ω) : Derivation S.E Ω Ω where
  toFun x := σ.symm (D (σ x))
  map_add' x y := by simp only [map_add]
  map_smul' c x := by
    obtain ⟨c', hc'⟩ := exists_scalar_preimage σ c
    have h1 : σ.symm (algebraMap S.E Ω c') = algebraMap S.E Ω c := by rw [hc', AlgEquiv.symm_apply_apply]
    simp only [Algebra.smul_def, map_mul, RingHom.id_apply, ← hc']
    rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def, map_mul, h1]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    show σ.symm (D (σ (x * y))) = x * σ.symm (D (σ y)) + y * σ.symm (D (σ x))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.symm_apply_apply]

private theorem conjugate_derivation_apply_2 (σ : Ω ≃ₐ[S.k] Ω) (D : Derivation S.E Ω Ω) (x : Ω) :
    galois_derivation_action σ D x = σ.symm (D (σ x)) := rfl

private theorem conjugate_point_derivation_coordinate (σ : Ω ≃ₐ[S.k] Ω) (D : Derivation S.E Ω Ω) (Q : S.G.FieldValuedPoint Ω)
    (b : Fin S.ω.g) :
    S.point_derivation_coordinate D (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) Q) b = σ (S.point_derivation_coordinate (galois_derivation_action σ D) Q b) :=
  S.G.base_change_of_compatible_maps S.homogeneous (σ : Ω →ₐ[S.k] Ω) b ((galois_derivation_action σ D).restrictScalars S.k)
    (D.restrictScalars S.k) (fun t => by
      show D (σ t) = σ (σ.symm (D (σ t)))
      rw [AlgEquiv.apply_symm_apply]) Q

private theorem exists_linear_combination_of_kernel_inclusion_1 {E : Type} [Field E] {p g : ℕ} (lam : Fin p → Fin g → E) (h_loc_24045 : Fin g → E)
    (h : ∀ v : Fin g → E, (∀ i, ∑ b, lam i b * v b = 0) → ∑ b, h_loc_24045 b * v b = 0) :
    ∃ c : Fin p → E, ∀ b, h_loc_24045 b = ∑ i, c i * lam i b := by
  let L : Fin p → (Fin g → E) →ₗ[E] E := fun i => ∑ b, lam i b • LinearMap.proj b
  let K : (Fin g → E) →ₗ[E] E := ∑ b, h_loc_24045 b • LinearMap.proj b
  have hL : ∀ i v, L i v = ∑ b, lam i b * v b := fun i v => by simp [L]
  have hK : ∀ v, K v = ∑ b, h_loc_24045 b * v b := fun v => by simp [K]
  have hLK : ⨅ i, LinearMap.ker (L i) ≤ LinearMap.ker K := fun v wed_100 => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, hL] at wed_100
    rw [LinearMap.mem_ker, hK]
    exact h v wed_100
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 (mem_span_of_iInf_ker_le_ker hLK)
  refine ⟨c, fun b => ?_⟩
  have := LinearMap.congr_fun hc (Pi.single b 1)
  rw [hK, LinearMap.sum_apply] at this
  simp only [LinearMap.smul_apply, hL, smul_eq_mul] at this
  simpa [Pi.single_apply] using this.symm

theorem point_coordinate_extension_1 {S : SmoothHomogeneousPresentation} {g : ℕ} {θ : S.k} {Ω C : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Field C] [Algebra C Ω] {P : S.G.FieldValuedPoint Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (Γ : S.FieldPointCoordinateData g θ P o ξ C) (σ : Ω ≃ₐ[S.k] Ω) (hσ : ∀ l, σ (ξ l) = ξ l)
    (a : S.G.FieldValuedPoint Ω)
    (ha : ∀ (D : Derivation S.E Ω Ω) i, ∑ b, Γ.lam i b • S.point_derivation_coordinate D a b = ∑ b, Γ.lam i b • S.point_derivation_coordinate D P b)
    (D : Derivation S.E Ω Ω) (i : Fin Γ.p) :
    ∑ b, Γ.lam i b • S.point_derivation_coordinate D (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) a) b =
      ∑ b, Γ.lam i b • S.point_derivation_coordinate D P b := by
  classical
  have hP : S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) P = P := by
    have h := S.G.base_change_compatibility_map S.homogeneous (σ : Ω →ₐ[S.k] Ω) Γ.is_unit_of_invertible_change
    have e : (fun l => (σ : Ω →ₐ[S.k] Ω) (ξ l)) = ξ := funext fun l => hσ l
    rw [e] at h
    exact h.ext Γ.is_unit_of_invertible_change
  choose μ hμ using exists_scalar_preimage (S := S) σ.symm
  choose ν hν using exists_scalar_preimage (S := S) σ
  have hconj : ∀ Q : S.G.FieldValuedPoint Ω, ∑ b, Γ.lam i b • S.point_derivation_coordinate D (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) Q) b =
      σ (∑ b, μ (Γ.lam i b) • S.point_derivation_coordinate (galois_derivation_action σ D) Q b) := by
    intro Q
    simp only [conjugate_point_derivation_coordinate, Algebra.smul_def, map_sum, map_mul, hμ, AlgEquiv.apply_symm_apply]
  have exists_det_difference_representation : ∀ v : Fin S.ω.g → S.E, (∀ j, ∑ b, Γ.lam j b * v b = 0) → ∑ b, μ (Γ.lam i b) * v b = 0 := by
    intro v wed_100
    obtain ⟨D₀, h_loc_8654⟩ := (Γ.constant v).1 wed_100
    have hlo_120 : galois_derivation_action σ (galois_derivation_action σ.symm D₀) = D₀ :=
      Derivation.ext fun x => by simp [conjugate_derivation_apply_2]
    have hv' : ∀ j, ∑ b, Γ.lam j b * ν (v b) = 0 := by
      refine (Γ.constant _).2 ⟨galois_derivation_action σ.symm D₀, funext fun b => ?_⟩
      rw [← hP, conjugate_point_derivation_coordinate, hlo_120, h_loc_8654, hν]
    apply (algebraMap S.E Ω).injective
    apply σ.injective
    calc σ (algebraMap S.E Ω (∑ b, μ (Γ.lam i b) * v b)) = algebraMap S.E Ω (∑ b, Γ.lam i b * ν (v b)) := by
          simp only [map_sum, map_mul, hμ, hν, AlgEquiv.apply_symm_apply]
      _ = σ (algebraMap S.E Ω 0) := by rw [hv' i]; simp
  obtain ⟨c, hc⟩ := exists_linear_combination_of_kernel_inclusion_1 Γ.lam (fun b => μ (Γ.lam i b)) exists_det_difference_representation
  have coefficient_linear_map_3 : ∀ w : Fin S.ω.g → Ω, ∑ b, μ (Γ.lam i b) • w b = ∑ j, c j • ∑ b, Γ.lam j b • w b := by
    intro w
    simp only [hc, Finset.sum_smul, mul_smul, Finset.smul_sum]
    exact Finset.sum_comm
  have hPc := hconj P
  rw [hP] at hPc
  rw [hconj, hPc, coefficient_linear_map_3, coefficient_linear_map_3]
  simp only [ha]

end valued_point_condition

end Corollaries_1.LogCotangent_1
