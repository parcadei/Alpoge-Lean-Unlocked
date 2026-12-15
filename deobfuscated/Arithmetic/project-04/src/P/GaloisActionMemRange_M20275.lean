module
public import P.IsScalarMatrix_M39924

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open Corollaries_1 AbcStatement_1 NumberField Module Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve F}
  {e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W}

lemma prime_smul_residue_vector (v : Fin 2 → ZMod p) : p • v = 0 := by
  ext i
  simp [nsmul_eq_mul]

lemma galois_action_one_1 (P : weierstrass_representation_space W) : galois_action_on_points W 1 P = P := by
  cases P <;> rfl

lemma galois_action_mul_1 (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : weierstrass_representation_space W) :
    galois_action_on_points W (σ * τ) P = galois_action_on_points W σ (galois_action_on_points W τ P) := by
  cases P <;> rfl

lemma galois_action_mem_range (he : torsion_basis_condition_1 W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    galois_action_on_points W σ (e v) ∈ e.range :=
  he.2 _ (by rw [← map_nsmul, ← map_nsmul, prime_smul_residue_vector, map_zero, map_zero])

noncomputable def torsion_galois_action_1 (he : torsion_basis_condition_1 W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) : Fin 2 → ZMod p :=
  (AddMonoidHom.mem_range.mp (galois_action_mem_range he σ v)).choose

lemma torsion_basis_galois_equivariant (he : torsion_basis_condition_1 W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    e (torsion_galois_action_1 he σ v) = galois_action_on_points W σ (e v) :=
  (AddMonoidHom.mem_range.mp (galois_action_mem_range he σ v)).choose_spec

noncomputable def torsion_galois_add_hom (he : torsion_basis_condition_1 W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) where
  toFun := torsion_galois_action_1 he σ
  map_zero' := he.1 (by simp [torsion_basis_galois_equivariant])
  map_add' v w := he.1 (by simp [torsion_basis_galois_equivariant])

noncomputable def torsion_galois_matrix (he : torsion_basis_condition_1 W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  LinearMap.toMatrix' ((torsion_galois_add_hom he σ).toZModLinearMap p)

lemma galois_action_eq_matrix_mul_vec (he : torsion_basis_condition_1 W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    galois_action_on_points W σ (e v) = e (torsion_galois_matrix he σ *ᵥ v) := by
  rw [torsion_galois_matrix, LinearMap.toMatrix'_mulVec]
  exact (torsion_basis_galois_equivariant he σ v).symm

lemma torsion_matrix_eq_of_action (he : torsion_basis_condition_1 W p e)
    {σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} {A : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ v, galois_action_on_points W σ (e v) = e (A *ᵥ v)) : torsion_galois_matrix he σ = A :=
  Matrix.toLin'.injective <| LinearMap.ext fun v => by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    exact he.1 (by rw [← galois_action_eq_matrix_mul_vec, h])

noncomputable def torsion_galois_representation (he : torsion_basis_condition_1 W p e) :
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun := torsion_galois_matrix he
  map_one' := torsion_matrix_eq_of_action he fun v => by rw [galois_action_one_1, Matrix.one_mulVec]
  map_mul' σ τ := torsion_matrix_eq_of_action he fun v => by
    rw [galois_action_mul_1, galois_action_eq_matrix_mul_vec he τ, galois_action_eq_matrix_mul_vec he σ, Matrix.mulVec_mulVec]

noncomputable def torsion_galois_representation_2 (he : torsion_basis_condition_1 W p e) : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p) :=
  (torsion_galois_representation he).toHomUnits

theorem torsion_representation_apply (he : torsion_basis_condition_1 W p e) (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (v : Fin 2 → ZMod p) :
    galois_action_on_points W σ (e v) = e ((torsion_galois_representation_2 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) :=
  galois_action_eq_matrix_mul_vec he σ v

theorem torsion_galois_representation_eq_of_action (he : torsion_basis_condition_1 W p e) {σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)}
    {g : GL (Fin 2) (ZMod p)} (h : ∀ v, galois_action_on_points W σ (e v) = e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v)) :
    torsion_galois_representation_2 he σ = g :=
  Units.ext (torsion_matrix_eq_of_action he h)

theorem torsion_bound_of_serre_uniformity (he : torsion_basis_condition_1 W p e)
    (h : ∀ g : SL(2, ZMod p), (g : GL (Fin 2) (ZMod p)) ∈ (torsion_galois_representation_2 he).range) : mod_prime_surjectivity W p := by
  refine ⟨e, he, fun g => ?_⟩
  obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.mp (h g)
  exact ⟨σ, fun v => by rw [torsion_representation_apply he, hσ]; rfl⟩

end Corollaries_1.SubspaceDegree
