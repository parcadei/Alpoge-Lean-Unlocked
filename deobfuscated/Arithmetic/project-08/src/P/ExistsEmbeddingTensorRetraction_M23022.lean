module
public import P.LocalRepresentationCondition_M94832

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 IntermediateField
open scoped Classical

namespace local_representation_of_serre_uniformity

variable {F : Type} [Field F] (W : WeierstrassCurve F)

noncomputable def exists_embedding_tensor_retraction : Corollaries_1.weierstrass_representation_space W → Finset (AlgebraicClosure F)
  | WeierstrassCurve.Affine.Point.zero => ∅
  | WeierstrassCurve.Affine.Point.some x y _ => {x, y}

theorem fixes_point_iff_fixes_coordinates (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : Corollaries_1.weierstrass_representation_space W) : galois_action_on_points W σ T = T ↔ ∀ a ∈ exists_embedding_tensor_retraction W T, σ a = a := by
  cases T with
  | zero => simp [exists_embedding_tensor_retraction]; rfl
  | some x y h =>
    show WeierstrassCurve.Affine.Point.some (σ x) (σ y) _ = _ ↔ _
    simp only [exists_embedding_tensor_retraction, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    constructor
    · intro hxy
      injection hxy with h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨hx, hy⟩
      simp only [hx, hy]

theorem galois_mem_embedding_retraction (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : Corollaries_1.weierstrass_representation_space W) (a : AlgebraicClosure F) (ha : a ∈ exists_embedding_tensor_retraction W T) :
    σ a ∈ exists_embedding_tensor_retraction W (galois_action_on_points W σ T) := by
  cases T with
  | zero => simp [exists_embedding_tensor_retraction] at ha
  | some x y h =>
    show σ a ∈ ({σ x, σ y} : Finset _)
    simp only [exists_embedding_tensor_retraction, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl <;> simp

end local_representation_of_serre_uniformity

open local_representation_of_serre_uniformity in
theorem weierstrass_reduction : local_representation_of_serre_uniformity := by
  intro hbasis F _ _ W p _ hΔ hp
  obtain ⟨e, ⟨-, he⟩, -⟩ := hbasis F W p hΔ hp
  set S : Finset (AlgebraicClosure F) := Finset.univ.biUnion (fun v => exists_embedding_tensor_retraction W (e v)) with h_loc_17124
  have hS : ∀ a, a ∈ S ↔ ∃ T : Corollaries_1.weierstrass_representation_space W, p • T = 0 ∧ a ∈ exists_embedding_tensor_retraction W T := by
    intro a
    simp only [h_loc_17124, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, wed_100⟩
      refine ⟨e v, ?_, wed_100⟩
      rw [← map_nsmul]
      convert e.map_zero
      ext i
      simp
    · rintro ⟨T, hT, ha⟩
      obtain ⟨v, rfl⟩ := he T hT
      exact ⟨v, ha⟩
  have hfin : FiniteDimensional F (adjoin F (S : Set (AlgebraicClosure F))) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨adjoin F (S : Set (AlgebraicClosure F)), hfin, ?_, fun σ => ?_⟩
  · refine isGalois_iff.2 ⟨inferInstance, normal_iff_forall_map_le'.2 fun σ => ?_⟩
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨T, hT, h_loc_10277⟩ := (hS a).1 ha
    refine subset_adjoin F _ (Finset.mem_coe.2 ((hS _).2 ⟨galois_action_on_points W σ T, ?_, galois_mem_embedding_retraction W σ T a h_loc_10277⟩))
    rw [← map_nsmul, hT, map_zero]
  · rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro hσ T hT
      rw [fixes_point_iff_fixes_coordinates]
      exact fun a ha => hσ a (subset_adjoin F _ (Finset.mem_coe.2 ((hS a).2 ⟨T, hT, ha⟩)))
    · intro hσ x hx
      induction hx using adjoin_induction with
      | mem x hx =>
        obtain ⟨T, hT, ha⟩ := (hS x).1 hx
        exact (fixes_point_iff_fixes_coordinates W σ T).1 (hσ T hT) x ha
      | algebraMap x => exact σ.commutes x
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | inv x _ hx => rw [map_inv₀, hx]
      | mul x y _ _ hx hy => rw [map_mul, hx, hy]

end w_arith.Variants_1.is_surjective_mod_prime
