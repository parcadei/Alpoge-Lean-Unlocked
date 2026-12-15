module
public import P.JacobianPowMulMemIdealOfVanishing_M51566
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Unramified.Field

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial
open scoped TensorProduct

namespace JacobianSystem

variable {ι : Type} [DecidableEq ι] (V : JacobianSystem ι) (K : Type) [Field K]

private abbrev free_ring_criterion : Type := MvPolynomial {l : ι // l ∉ V.dependent} K

private abbrev smooth_presentation_type : Type := MvPolynomial (V.dependent ⊕ Unit) (V.free_ring_criterion K)

private def exists_geometric_bound_of_generators (l : ι) : V.smooth_presentation_type K :=
  if h : l ∈ V.dependent then X (Sum.inl ⟨l, h⟩) else C (X ⟨l, h⟩)

private def lift : MvPolynomial ι K →ₐ[K] V.smooth_presentation_type K := aeval (V.exists_geometric_bound_of_generators K)

private def dependent_coordinate_family : V.dependent ⊕ Unit → V.smooth_presentation_type K :=
  Sum.elim (fun i => V.lift K (map (Int.castRingHom K) (V.eqn i)))
    (fun _ => X (Sum.inr ()) * V.lift K (map (Int.castRingHom K) V.Δ) - 1)

private abbrev exists_factor_cyclic_quotient : Type := V.smooth_presentation_type K ⧸ Ideal.span (Set.range (V.dependent_coordinate_family K))

private theorem pderiv_lifted_generator (a : V.dependent) (l : ι) :
    pderiv (Sum.inl a) (V.exists_geometric_bound_of_generators K l) = V.lift K (pderiv (a : ι) (X l)) := by
  unfold exists_geometric_bound_of_generators
  split_ifs with h
  · rw [pderiv_X, pderiv_X]
    by_cases dependent_of_height_axioms : (a : ι) = l
    · have : a = ⟨l, h⟩ := Subtype.ext dependent_of_height_axioms
      subst this
      simp
    · have : a ≠ ⟨l, h⟩ := fun e => dependent_of_height_axioms (by rw [e])
      simp [Ne.symm dependent_of_height_axioms, Ne.symm this]
  · have dependent_of_height_axioms : (a : ι) ≠ l := fun e => h (e ▸ a.2)
    rw [pderiv_C, pderiv_X]
    simp [Ne.symm dependent_of_height_axioms]

private theorem pderiv_lift (a : V.dependent) (g : MvPolynomial ι K) :
    pderiv (Sum.inl a) (V.lift K g) = V.lift K (pderiv (a : ι) g) := by
  induction g using MvPolynomial.induction_on with
  | C k => simp [lift]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p l hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, map_add]
    rw [show V.lift K (X l) = V.exists_geometric_bound_of_generators K l from aeval_X _ _, V.pderiv_lifted_generator K a l]

private theorem pderiv_lift_eq_zero (g : MvPolynomial ι K) :
    pderiv (Sum.inr ()) (V.lift K g) = 0 := by
  induction g using MvPolynomial.induction_on with
  | C k => simp [lift]
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p l hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, mul_zero, add_zero]
    rw [show V.lift K (X l) = V.exists_geometric_bound_of_generators K l from aeval_X _ _]
    unfold exists_geometric_bound_of_generators
    split_ifs with h
    · simp [pderiv_X]
    · simp

private def quotient_presubmersive_presentation : Algebra.PreSubmersivePresentation (V.free_ring_criterion K) (V.exists_factor_cyclic_quotient K)
    (V.dependent ⊕ Unit) (V.dependent ⊕ Unit) :=
  Algebra.PreSubmersivePresentation.naive (v := V.dependent_coordinate_family K) id Function.injective_id

private theorem jacobian_entry_eq_partial_derivative (i j : V.dependent ⊕ Unit) :
    (V.quotient_presubmersive_presentation K).jacobiMatrix i j = pderiv i (V.dependent_coordinate_family K j) :=
  Algebra.PreSubmersivePresentation.jacobiMatrix_naive _ _ _ _ i j

private theorem jacobi_det_eq_lift_mul : (V.quotient_presubmersive_presentation K).jacobiMatrix.det =
    V.lift K (map (Int.castRingHom K)
      (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det) *
      V.lift K (map (Int.castRingHom K) V.Δ) := by
  set M := (V.quotient_presubmersive_presentation K).jacobiMatrix
  have h21 : M.toBlocks₂₁ = 0 := by
    refine Matrix.ext fun u b => ?_
    cases u
    simp [M, Matrix.toBlocks₂₁, jacobian_entry_eq_partial_derivative, dependent_coordinate_family, pderiv_lift_eq_zero]
  rw [← Matrix.fromBlocks_toBlocks M, h21, Matrix.det_fromBlocks_zero₂₁]
  congr 1
  · have : M.toBlocks₁₁ =
        ((V.lift K).toRingHom.comp (MvPolynomial.map (Int.castRingHom K))).mapMatrix
          (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).transpose := by
      refine Matrix.ext fun a b => ?_
      simp [M, Matrix.toBlocks₁₁, jacobian_entry_eq_partial_derivative, dependent_coordinate_family, pderiv_lift, pderiv_map]
    rw [this, ← RingHom.map_det, Matrix.det_transpose]
    rfl
  · rw [Matrix.det_unique]
    simp [M, Matrix.toBlocks₂₂, jacobian_entry_eq_partial_derivative, dependent_coordinate_family, pderiv_lift_eq_zero, pderiv_X]

private theorem lifted_discriminant_map : IsUnit (algebraMap (V.smooth_presentation_type K) (V.exists_factor_cyclic_quotient K)
    (V.lift K (map (Int.castRingHom K) V.Δ))) := by
  refine isUnit_iff_exists_inv.mpr ⟨algebraMap (V.smooth_presentation_type K) (V.exists_factor_cyclic_quotient K) (X (Sum.inr ())), ?_⟩
  rw [← map_mul, mul_comm, ← map_one (algebraMap (V.smooth_presentation_type K) (V.exists_factor_cyclic_quotient K)),
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨Sum.inr (), rfl⟩

private def submersive_presentation : Algebra.SubmersivePresentation (V.free_ring_criterion K) (V.exists_factor_cyclic_quotient K)
    (V.dependent ⊕ Unit) (V.dependent ⊕ Unit) where
  __ := V.quotient_presubmersive_presentation K
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, V.jacobi_det_eq_lift_mul K,
      map_mul]
    refine IsUnit.mul_iff.mpr ⟨isUnit_of_dvd_unit ?_ (V.lifted_discriminant_map K), V.lifted_discriminant_map K⟩
    exact map_dvd _ (map_dvd _ (map_dvd _ V.mul_right_compatibility))

private theorem cyclic_quotient_reduced : IsReduced (V.exists_factor_cyclic_quotient K) := by
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (V.free_ring_criterion K) (V.exists_factor_cyclic_quotient K) :=
    (V.submersive_presentation K).isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  let L := FractionRing (V.free_ring_criterion K)
  have : IsReduced (L ⊗[V.free_ring_criterion K] V.exists_factor_cyclic_quotient K) :=
    Algebra.FormallyUnramified.isReduced_of_field L _
  let f := Algebra.TensorProduct.includeRight (R := V.free_ring_criterion K) (A := L) (B := V.exists_factor_cyclic_quotient K)
  have hf : Function.Injective f := by
    have : ⇑f = (LinearMap.rTensor (V.exists_factor_cyclic_quotient K) (Algebra.ofId (V.free_ring_criterion K) L).toLinearMap).comp
        (Algebra.TensorProduct.lid (V.free_ring_criterion K) (V.exists_factor_cyclic_quotient K)).symm.toLinearMap := by
      ext x; simp [f]
    rw [this]
    exact (Module.Flat.rTensor_preserves_injective_linearMap _
      (IsFractionRing.injective (V.free_ring_criterion K) L)).comp
      (Algebra.TensorProduct.lid _ _).symm.injective
  exact isReduced_of_injective f hf

private theorem ideal_membership_of_rename_span (f : MvPolynomial ι K)
    (hmem : V.lift K f ∈ Ideal.span (Set.range (V.dependent_coordinate_family K))) :
    ∃ s : ℕ, map (Int.castRingHom K) V.Δ ^ s * f ∈
      Ideal.span (Set.range fun i => map (Int.castRingHom K) (V.eqn i)) := by
  set δ := map (Int.castRingHom K) V.Δ
  set J := Ideal.span (Set.range fun i => map (Int.castRingHom K) (V.eqn i))
  let h_loc_22691 : V.free_ring_criterion K →+* Localization.Away δ :=
    eval₂Hom (algebraMap K (Localization.Away δ))
      (fun l => algebraMap (MvPolynomial ι K) (Localization.Away δ) (X (l : ι)))
  let χ : V.smooth_presentation_type K →+* Localization.Away δ := eval₂Hom h_loc_22691
    (Sum.elim (fun a => algebraMap (MvPolynomial ι K) (Localization.Away δ) (X (a : ι)))
      (fun _ => IsLocalization.Away.invSelf δ))
  have hχ : ∀ g, χ (V.lift K g) = algebraMap (MvPolynomial ι K) (Localization.Away δ) g := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C k =>
      simp [χ, h_loc_22691, lift,
        IsScalarTower.algebraMap_apply K (MvPolynomial ι K) (Localization.Away δ)]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p l hp =>
      simp only [map_mul, hp]
      congr 1
      rw [show V.lift K (X l) = V.exists_geometric_bound_of_generators K l from aeval_X _ _]
      unfold exists_geometric_bound_of_generators
      split_ifs with h <;> simp [χ, h_loc_22691]
  have hIJ : Ideal.span (Set.range (V.dependent_coordinate_family K)) ≤
      Ideal.comap χ (Ideal.map (algebraMap (MvPolynomial ι K) (Localization.Away δ)) J) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rcases j with i | u
    · simp only [dependent_coordinate_family, Sum.elim_inl, SetLike.mem_coe, Ideal.mem_comap, hχ]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
    · simp only [dependent_coordinate_family, Sum.elim_inr, SetLike.mem_coe, Ideal.mem_comap, map_sub, map_mul,
        map_one, hχ]
      have : χ (X (Sum.inr ())) = IsLocalization.Away.invSelf δ := by simp [χ]
      rw [this, mul_comm, IsLocalization.Away.mul_invSelf, sub_self]
      exact Ideal.zero_mem _
  have hf' := hIJ hmem
  rw [Ideal.mem_comap, hχ,
    IsLocalization.mem_map_algebraMap_iff (Submonoid.powers δ) (Localization.Away δ)] at hf'
  obtain ⟨⟨⟨a, ha⟩, ⟨m, k, rfl⟩⟩, h⟩ := hf'
  rw [← map_mul, IsLocalization.eq_iff_exists (Submonoid.powers δ) (Localization.Away δ)] at h
  obtain ⟨⟨c, j, rfl⟩, hc⟩ := h
  refine ⟨j + k, ?_⟩
  have : δ ^ (j + k) * f = δ ^ j * a := by
    simp only at hc
    rw [← hc]; ring
  rw [this]
  exact J.mul_mem_left _ ha

end JacobianSystem

private theorem exists_field_map_ker_le_prime {A : Type} [CommRing A] (𝔭 : Ideal A) [𝔭.IsPrime] :
    ∃ (S : Type) (_ : Field S) (φ : A →+* S), ∀ a, φ a = 0 → a ∈ 𝔭 :=
  ⟨FractionRing (A ⧸ 𝔭), inferInstance, (algebraMap _ _).comp (Ideal.Quotient.mk 𝔭),
    fun a h => Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective (A ⧸ 𝔭) (FractionRing (A ⧸ 𝔭)) (by simpa using h))⟩

open JacobianSystem in
theorem polynomial_lifting_theorem : jacobian_pow_mul_mem_ideal_of_vanishing := by
  intro ι _ _ V K _ f hf
  have hrel : ∀ j, Ideal.Quotient.mk (Ideal.span (Set.range (V.dependent_coordinate_family K)))
      (V.dependent_coordinate_family K j) = 0 :=
    fun j => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
  have h0 : Ideal.Quotient.mk (Ideal.span (Set.range (V.dependent_coordinate_family K))) (V.lift K f) = 0 := by
    have := V.cyclic_quotient_reduced K
    refine IsNilpotent.eq_zero ?_
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro 𝔭 h_prime_4
    have : 𝔭.IsPrime := h_prime_4
    obtain ⟨S, _, φ, hφ⟩ := exists_field_map_ker_le_prime 𝔭
    let ψ : V.smooth_presentation_type K →+* S := φ.comp (Ideal.Quotient.mk _)
    let : Algebra K S := (ψ.comp (algebraMap K (V.smooth_presentation_type K))).toAlgebra
    have hψ : ∀ g : MvPolynomial ι K, aeval (fun l => ψ (V.exists_geometric_bound_of_generators K l)) g = ψ (V.lift K g) := by
      intro g
      rw [lift, aeval_def, aeval_def, eval₂_comp_left]
      rfl
    have hz : ∀ g : MvPolynomial ι ℤ, aeval (fun l => ψ (V.exists_geometric_bound_of_generators K l)) g =
        ψ (V.lift K (map (Int.castRingHom K) g)) := by
      intro g
      rw [← hψ, ← algebraMap_int_eq, aeval_map_algebraMap]
    have h_loc_24539 : ∀ j, ψ (V.dependent_coordinate_family K j) = 0 := fun j => by
      simp only [ψ, RingHom.comp_apply, hrel, map_zero]
    have heq : ∀ i, aeval (fun l => ψ (V.exists_geometric_bound_of_generators K l)) (V.eqn i) = 0 := fun i => by
      rw [hz]; exact h_loc_24539 (Sum.inl i)
    have hΔ : aeval (fun l => ψ (V.exists_geometric_bound_of_generators K l)) V.Δ ≠ 0 := by
      rw [hz]
      intro h
      have := h_loc_24539 (Sum.inr ())
      simp [dependent_coordinate_family, h] at this
    have hfx := hf S _ heq hΔ
    rw [hψ] at hfx
    exact hφ _ hfx
  have hmem : V.lift K f ∈ Ideal.span (Set.range (V.dependent_coordinate_family K)) :=
    Ideal.Quotient.eq_zero_iff_mem.mp h0
  exact V.ideal_membership_of_rename_span K f hmem

end w_arith.AbelianHeights_1
