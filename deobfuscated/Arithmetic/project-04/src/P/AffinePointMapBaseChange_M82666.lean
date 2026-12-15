module
public import P.WeierstrassPeriodData_M22421
import P.ExistsTorsionBasisChange_M25966
import P.CombinedArithmeticConditions_M53852
import P.ExistsClosureAutomorphism_M97793

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

open Classical in
private theorem affine_point_map_base_change {F A B : Type} [Field F] [Field A] [Field B] [Algebra F A] [Algebra F B]
    (W : WeierstrassCurve F) (f : A →ₐ[F] B) (P : (W.baseChange A).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) f P).xRep 0 = f (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · exact (map_one f).symm
  · rfl

private theorem torsion_matrix_sign_constraint {G : Type} [AddCommGroup G] {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ G) (he : Function.Injective e) (φ : G →+ G)
    (M J : Matrix (Fin 2) (Fin 2) (ZMod p)) (hM : ∀ v, φ (e v) = e (M *ᵥ v)) (s : ℤˣ)
    (hs : ∀ a b, φ (e a) = e b → φ (e (a ᵥ* J)) = (s : ℤ) • e (b ᵥ* J)) :
    M * Jᵀ = ((s : ℤ) : ZMod p) • (Jᵀ * M) := by
  have key : ∀ a, (M * Jᵀ) *ᵥ a = (((s : ℤ) : ZMod p) • (Jᵀ * M)) *ᵥ a := by
    intro a
    have h1 := hs a (M *ᵥ a) (hM a)
    rw [hM, ← map_zsmul] at h1
    have h2 := he h1
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, h2, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, Int.cast_smul_eq_zsmul]
  exact Matrix.toLin'.injective (LinearMap.ext fun a => by simpa only [Matrix.toLin'_apply] using key a)

private theorem eq_zero_of_mul_vec_eq_zero {p : ℕ} [Fact p.Prime] {A : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hA : A.det ≠ 0) {w : Fin 2 → ZMod p} (hw : A *ᵥ w = 0) : w = 0 := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  rw [← Matrix.one_mulVec w, ← Matrix.nonsing_inv_mul A hu, ← Matrix.mulVec_mulVec, hw,
    Matrix.mulVec_zero]

open Classical in
theorem torsion_specialization_under_prime_reduction {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (p : ℕ) [Fact p.Prime] (hN : weierstrass_reduction_condition_at_nat W p) (σ₀ : F →+* ℂ) (τ : ℍ)
    (e : (Fin 2 → ZMod p) →+ (W.map σ₀).toAffine.Point) (he : Function.Injective e)
    (szp_100 : ∀ T, p • T = 0 → T ∈ e.range)
    (hτ : ∀ k v, v ≠ 0 → modular_torsion_coordinate k p v τ = weierstrass_component k (σ₀ W.c₄) (σ₀ W.c₆) (σ₀ W.b₂) ((e v).xRep 0)) :
    ∃ J : Matrix (Fin 2) (Fin 2) (ZMod p), zmod_two_by_two_matrix_condition J ∧ ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (σ₀ x) = σ₀ x) →
      ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det ≠ 0 ∧ modular_galois_compatibility σ τ τ S ∧
        (S * J = J * S ∨ S * J = -(J * S)) := by
  obtain ⟨e₀, J₁, ⟨he₀, h_arg_7822⟩, ⟨trace_bound_of_entry_bounds, dif_105⟩, h_loc_25190⟩ := hN
  let _ : Algebra F ℂ := σ₀.toAlgebra
  let f : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  let φ : weierstrass_representation_space W →+ (W.map σ₀).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := W.toAffine) f
  have hφ : Function.Injective φ := WeierstrassCurve.Affine.Point.map_injective (W' := W.toAffine) f
  have h_loc_20884 : ∀ Q, (φ Q).xRep 0 = f (Q.xRep 0) := affine_point_map_base_change W f
  obtain ⟨P, h_loc_8370, hP⟩ := exists_torsion_basis_change_1 p (φ.comp e₀) e (hφ.comp he₀) he szp_100
  have h_loc_14659 : IsUnit P.det := isUnit_iff_ne_zero.mpr h_loc_8370
  have h_loc_16544 : IsUnit P := P.isUnit_iff_isUnit_det.mpr h_loc_14659
  have conj : ∀ A B : Matrix (Fin 2) (Fin 2) (ZMod p),
      (P * A * P⁻¹) * (P * B * P⁻¹) = P * (A * B) * P⁻¹ := by
    intro A B
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left P _ h_loc_14659]
  refine ⟨P * J₁ᵀ * P⁻¹, ⟨?_, ?_⟩, fun σ hσ => ?_⟩
  · rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul P h_loc_14659, Matrix.one_mul, Matrix.trace_transpose, trace_bound_of_entry_bounds]
  · rw [Matrix.det_conj h_loc_16544, Matrix.det_transpose]
    exact dif_105
  have hσ' : (σ : ℂ →+* ℂ).comp σ₀ = σ₀ := RingHom.ext hσ
  obtain ⟨g, hg⟩ := exists_closure_automorphism σ₀ (f : AlgebraicClosure F →+* ℂ) f.comp_algebraMap σ hσ'
  have hgi : Function.Injective (galois_action_on_points W g) := WeierstrassCurve.Affine.Point.map_injective _
  obtain ⟨M, hMdet, hM⟩ :=
    exists_torsion_basis_change_1 p ((galois_action_on_points W g).comp e₀) e₀ (hgi.comp he₀) he₀ h_arg_7822
  obtain ⟨s, hs⟩ := h_loc_25190 g
  have h_loc_9014 := torsion_matrix_sign_constraint e₀ he₀ (galois_action_on_points W g) M J₁ hM s hs
  refine ⟨P * M * P⁻¹, ?_, ?_, ?_⟩
  · rwa [Matrix.det_conj h_loc_16544]
  · intro k v
    obtain ⟨w, rfl⟩ : ∃ w, P *ᵥ w = v :=
      ⟨P⁻¹ *ᵥ v, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P h_loc_14659, Matrix.one_mulVec]⟩
    have h_loc_24510 : (P * M * P⁻¹) *ᵥ (P *ᵥ w) = P *ᵥ (M *ᵥ w) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul_cancel_right P _ h_loc_14659, Matrix.mulVec_mulVec]
    rw [h_loc_24510]
    by_cases hw : w = 0
    · subst hw
      simp only [Matrix.mulVec_zero, modular_torsion_coordinate_zero_1, map_zero]
    have wed_100 : P *ᵥ w ≠ 0 := fun h => hw (eq_zero_of_mul_vec_eq_zero h_loc_8370 h)
    have h_ne_zero_263 : P *ᵥ (M *ᵥ w) ≠ 0 := fun h =>
      hw (eq_zero_of_mul_vec_eq_zero hMdet (eq_zero_of_mul_vec_eq_zero h_loc_8370 h))
    rw [hτ k _ wed_100, hτ k _ h_ne_zero_263, ← hP, ← hP, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h_loc_20884,
      h_loc_20884]
    have hgx : g ((e₀ w).xRep 0) = (e₀ (M *ᵥ w)).xRep 0 := by
      rw [← hM w, AddMonoidHom.comp_apply]
      exact (affine_point_map_base_change W (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e₀ w)).symm
    refine (map_invariant_coordinate (σ : ℂ →+* ℂ) k _ _ _ _).trans ?_
    have h4 : (σ : ℂ →+* ℂ) (σ₀ W.c₄) = σ₀ W.c₄ := hσ _
    have abv_100 : (σ : ℂ →+* ℂ) (σ₀ W.c₆) = σ₀ W.c₆ := hσ _
    have h2 : (σ : ℂ →+* ℂ) (σ₀ W.b₂) = σ₀ W.b₂ := hσ _
    have hx : (σ : ℂ →+* ℂ) (f ((e₀ w).xRep 0)) = f ((e₀ (M *ᵥ w)).xRep 0) := by
      rw [← hgx]
      exact (hg _).symm
    rw [h4, abv_100, h2, hx]
  · rcases Int.units_eq_one_or s with rfl | rfl
    · left
      rw [conj, conj, h_loc_9014, Units.val_one, Int.cast_one, one_smul]
    · right
      rw [conj, conj, h_loc_9014, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul,
        Matrix.mul_neg, Matrix.neg_mul]

end Corollaries_1.SubspaceDegree
