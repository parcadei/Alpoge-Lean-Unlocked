module

public import P.ExistsBoundAfterMatrixMap_M80787

@[expose] public section

noncomputable section
namespace Ari_102.MatrixSubmodules
open int_102 Function
universe u
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R]

structure SubmoduleRealization (M : int_102.{u} R) (F : Type u) [AddCommGroup F] [Module R F] where
  ψ : ∀ {ι : Type}, M.Sub ι → Submodule R (ι → F)
  map_inf_2 : ∀ {ι} [Fintype ι] (A B : M.Sub ι), ψ (A ⊓ B) = ψ A ⊓ ψ B
  map_matrix_comap_1 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ), ψ (B.exi_108 t) = (ψ B).comap (arithmeticAction_1 F t)
  matrix_submodule_compatibility_2 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    ψ (A.map t) ≤ (ψ A).map (arithmeticAction_1 F t) ⊔ ψ (⊥ : M.Sub κ)

namespace SubmoduleRealization
variable {M : int_102.{u} R} {F : Type u} [AddCommGroup F] [Module R F] (P : SubmoduleRealization M F)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem psi_mono_1 {A B : M.Sub ι} (h : A ≤ B) : P.ψ A ≤ P.ψ B := by
  rw [← inf_eq_left, ← P.map_inf_2, inf_eq_left.2 h]

theorem psi_top : P.ψ (⊤ : M.Sub ι) = ⊤ := by
  rw [← Sub.matrix_preimage_zero (κ := ι) ⊥, P.map_matrix_comap_1, arithmetic_action_zero, Submodule.comap_zero]

def local_bound_matrix_image : Submodule R F := (P.ψ (⊥ : M.Sub Unit)).comap (LinearMap.pi fun _ => LinearMap.id)

theorem mem_image_iff_coordinates {v : ι → F} : v ∈ P.ψ (⊥ : M.Sub ι) ↔ ∀ i, v i ∈ P.local_bound_matrix_image := by
  rw [← Sub.bot_pow_1, Sub.weighted_pow_eq_aeval,
    Finset.apply_inf_eq_inf_comp (fun A : M.Sub ι => P.ψ A) P.map_inf_2 P.psi_top, Submodule.mem_finsetInf]
  simp only [Finset.mem_univ, forall_const, comp_apply, P.map_matrix_comap_1, Submodule.mem_comap, action_select_eq_comp]
  rfl

abbrev W : Type u := F ⧸ P.local_bound_matrix_image

def q (α : Type) : (α → F) →ₗ[R] (α → P.W) := P.local_bound_matrix_image.mkQ.compLeft α

theorem quotient_surjective (α : Type) : Surjective (P.q α) := fun w => by
  choose v wed_100 using fun i => P.local_bound_matrix_image.mkQ_surjective (w i)
  exact ⟨v, funext wed_100⟩

theorem ker_quotient_eq_image_bot : LinearMap.ker (P.q ι) = P.ψ (⊥ : M.Sub ι) := by
  ext v
  rw [mem_image_iff_coordinates, LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun i => Submodule.Quotient.mk_eq_zero _

theorem quadratic_form_change_basis (t : Matrix κ ι R) (v : ι → F) : P.q κ (arithmeticAction_1 F t v) = arithmeticAction_1 P.W t (P.q ι v) := by
  funext k
  change P.local_bound_matrix_image.mkQ (arithmeticAction_1 F t v k) = _
  simp only [binary_map_apply_eq_sum, map_sum, map_smul]
  rfl

def φ {α : Type} (A : M.Sub α) : Submodule R (α → P.W) := (P.ψ A).map (P.q α)

theorem comap_image_eq_lift (A : M.Sub ι) : (P.φ A).comap (P.q ι) = P.ψ A := by
  rw [φ, Submodule.comap_map_eq, ker_quotient_eq_image_bot, sup_eq_left.2 (P.psi_mono_1 bot_le)]

theorem quotient_mem_phi_iff {A : M.Sub ι} {v : ι → F} : P.q ι v ∈ P.φ A ↔ v ∈ P.ψ A := by
  rw [← comap_image_eq_lift, Submodule.mem_comap]

theorem image_order_iff {A B : M.Sub ι} : P.φ A ≤ P.φ B ↔ P.ψ A ≤ P.ψ B := by
  rw [φ, Submodule.map_le_iff_le_comap, comap_image_eq_lift]

theorem image_bot : P.φ (⊥ : M.Sub ι) = ⊥ := by
  rw [φ, ← ker_quotient_eq_image_bot, eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot]

theorem map_top_1 : P.φ (⊤ : M.Sub ι) = ⊤ := by
  rw [φ, psi_top, Submodule.map_top, LinearMap.range_eq_top.2 (P.quotient_surjective ι)]

theorem map_inf_1 (A B : M.Sub ι) : P.φ (A ⊓ B) = P.φ A ⊓ P.φ B := by
  ext w
  obtain ⟨v, rfl⟩ := P.quotient_surjective ι w
  simp only [Submodule.mem_inf, quotient_mem_phi_iff, P.map_inf_2]

theorem map_matrix_comap (t : Matrix κ ι R) (B : M.Sub κ) : P.φ (B.exi_108 t) = (P.φ B).comap (arithmeticAction_1 P.W t) := by
  ext w
  obtain ⟨v, rfl⟩ := P.quotient_surjective ι w
  simp only [Submodule.mem_comap, ← quadratic_form_change_basis, quotient_mem_phi_iff, P.map_matrix_comap_1]

theorem map_submodule_image (t : Matrix κ ι R) (A : M.Sub ι) : P.φ (A.map t) = (P.φ A).map (arithmeticAction_1 P.W t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, wed_100, rfl⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 (P.matrix_submodule_compatibility_2 t A wed_100)
    rw [← ker_quotient_eq_image_bot, LinearMap.mem_ker] at hz
    exact ⟨P.q ι a, P.quotient_mem_phi_iff.2 ha, by rw [map_add, hz, add_zero, quadratic_form_change_basis]⟩
  · rw [Submodule.map_le_iff_le_comap, ← map_matrix_comap, image_order_iff]
    exact P.psi_mono_1 (Sub.map_le_iff_le_comap_2.1 le_rfl)

theorem _root_.Ari_102.MatrixSubmodules.sum_index_map_from_cols {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι]
    (A B : Submodule R (ι → W)) : A ⊔ B = (sum_index_submodule A B).map (arithmeticAction_1 W (Matrix.fromCols (1 : Matrix ι ι R) 1)) := by
  ext x
  simp only [Submodule.mem_sup, Submodule.mem_map, arithmetic_action_from_cols, one_matrix_action, mem_sum_index_submodule]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨y, ⟨ha, hb⟩, rfl⟩
    exact ⟨_, ha, _, hb, rfl⟩

theorem phi_sup (A B : M.Sub ι) : P.φ (A ⊔ B) = P.φ A ⊔ P.φ B := by
  classical
  have e : A ⊔ B = (A.sum_index_submodule B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) := Subtype.ext (sum_index_map_from_cols A.1 B.1)
  rw [e, map_submodule_image, Sub.sum_index_submodule_eq_inf, map_inf_1, map_matrix_comap, map_matrix_comap, sum_index_map_from_cols, selection_action_eq_precomposition, selection_action_eq_precomposition, sum_index_submodule]

theorem restricted_submodule_family_axioms : SubmoduleFamilyAxioms R P.W fun α => Set.range fun A : M.Sub α => P.φ A where
  bot_mem _ _ := ⟨⊥, P.image_bot⟩
  inf_mem := by rintro ι _ _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A ⊓ B, P.map_inf_1 A B⟩
  sup_mem := by rintro ι _ _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A ⊔ B, P.phi_sup A B⟩
  map_mem := by rintro ι κ _ _ t _ ⟨A, rfl⟩; exact ⟨A.map t, P.map_submodule_image t A⟩
  mem_comap_of_mem_fixed := by rintro ι κ _ _ t _ ⟨B, rfl⟩; exact ⟨B.exi_108 t, P.map_matrix_comap t B⟩

def lifted_constraint_subspace : int_102.{u} R := int_102.reindex_bounded_family P.W _ P.restricted_submodule_family_axioms

def hom : M.Hom P.lifted_constraint_subspace where
  app _ _ :=
    { toFun A := ⟨P.φ A, A, rfl⟩
      map_sup' A B := Subtype.ext (P.phi_sup A B)
      map_inf' A B := Subtype.ext (P.map_inf_1 A B)
      map_top' := Subtype.ext P.map_top_1
      map_bot' := Subtype.ext P.image_bot }
  map_polynomial_action t A := Subtype.ext (P.map_submodule_image t A)
  matrix_identity_2 t B := Subtype.ext (P.map_matrix_comap t B)

theorem hom_app_surjective : Surjective (P.hom.app ι) := fun ⟨_, A, e⟩ => ⟨A, Subtype.ext e⟩

theorem map_le_iff_image_le {A B : M.Sub ι} : P.hom.app ι A ≤ P.hom.app ι B ↔ P.ψ A ≤ P.ψ B := P.image_order_iff

end SubmoduleRealization
end Ari_102.MatrixSubmodules
