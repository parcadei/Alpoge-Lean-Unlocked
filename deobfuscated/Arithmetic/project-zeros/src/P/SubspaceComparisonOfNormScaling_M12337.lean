module
public import P.SubmoduleRankComparison_M78876
public import P.PrincipalPartBasisAndMembership_M57117

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace com_125.Field
open Ari_102

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

section h_arg_9480
variable {R : Type} [CommRing R] {M : RelativeSubmoduleMeasure.{0} R} {ι : Type} [Fintype ι]

theorem rel_sup_right (A B : M.toint_102.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  have h := M.rel_map (1 : Matrix ι ι R) A B
  simpa only [int_102.Sub.map_one_1, int_102.Sub.comap_valuation_eq_one_iff_3] using h

theorem rel_mono_left {A A' : M.toint_102.Sub ι} (h : A ≤ A') (B : M.toint_102.Sub ι) : M.rel A B ≤ M.rel A' B := by
  calc M.rel A B ≤ M.rel A A' + M.rel A' B := M.rel_triangle_1 A A' B
    _ = M.rel A' B := by rw [M.ree_100 h, zero_add]

theorem rel_antitone_right (A : M.toint_102.Sub ι) {B B' : M.toint_102.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  calc M.rel A B' ≤ M.rel A B + M.rel B B' := M.rel_triangle_1 A B B'
    _ = M.rel A B := by rw [M.ree_100 h, add_zero]

theorem rel_sup_le (A A' B : M.toint_102.Sub ι) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B := by
  rw [← rel_sup_right (A ⊔ A') B, sup_assoc, M.rel_add (le_sup_right : B ≤ A' ⊔ B) le_sup_right,
    rel_sup_right, rel_sup_right]
  exact add_le_add (rel_antitone_right A le_sup_right) le_rfl

theorem rel_inf_le (A B B' : M.toint_102.Sub ι) : M.rel A (B ⊓ B') ≤ M.rel A B + M.rel A B' := by
  rw [← M.rel_inf_right A (B ⊓ B')]
  calc M.rel A (A ⊓ (B ⊓ B')) ≤ M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ (B ⊓ B')) := M.rel_triangle_1 _ _ _
    _ = M.rel A B + M.rel (A ⊓ B) B' := by rw [M.rel_inf_right, ← inf_assoc, M.rel_inf_right]
    _ ≤ M.rel A B + M.rel A B' := add_le_add le_rfl (rel_mono_left inf_le_left B')

theorem rel_sup_eq_of_le_1 (A : M.toint_102.Sub ι) {B C : M.toint_102.Sub ι} (h : B ≤ C) : M.rel (A ⊔ B) C = M.rel A C := by
  rw [← rel_sup_right (A ⊔ B) C, sup_assoc, sup_eq_right.2 h, rel_sup_right]

end h_arg_9480

theorem sup_inf_assoc_of_le_1 {R : Type} [CommRing R] {M : int_102.{0} R} {ι : Type} [Fintype ι] {a c : M.Sub ι} (b : M.Sub ι)
    (h : a ≤ c) : (a ⊔ b) ⊓ c = a ⊔ b ⊓ c := by
  apply Subtype.ext
  simp only [int_102.Sub.inf_val, int_102.Sub.val_sup_1]
  exact sup_inf_assoc_of_le _ (int_102.Sub.le_iff_pointwise.1 h)

section Stable
variable (T : Closed_1) (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ]

theorem indexed_submodule_condition_sup {S S' : T.Sub (κ × D)} (h : indexed_submodule_condition T ω S) (h' : indexed_submodule_condition T ω S') :
    indexed_submodule_condition T ω (S ⊔ S') := fun a => by
  unfold scalar_subobject_transform block_matrix_image at *
  rw [int_102.Sub.subspace_correspondence_map_sup]
  exact sup_le_sup (h a) (h' a)

theorem indexed_submodule_condition_inf_1 {S S' : T.Sub (κ × D)} (h : indexed_submodule_condition T ω S) (h' : indexed_submodule_condition T ω S') :
    indexed_submodule_condition T ω (S ⊓ S') := fun a => by
  unfold scalar_subobject_transform block_matrix_image at *
  exact le_inf ((int_102.Sub.map_monomial_1 _ inf_le_left).trans (h a)) ((int_102.Sub.map_monomial_1 _ inf_le_right).trans (h' a))

theorem indexed_condition_bot : indexed_submodule_condition T ω (⊥ : T.Sub (κ × D)) := fun a => by
  unfold scalar_subobject_transform block_matrix_image; rw [int_102.Sub.map_bot_1]

end Stable

namespace SubmoduleRankComparison
variable {T : Closed_1} {ω : Module.Basis D ℤ O} {f : ℕ} (h_ne_99 : SubmoduleRankComparison T ω f) {κ : Type} [Fintype κ]

theorem indexed_submodule_image_1 [DecidableEq κ] (A : h_ne_99.Q.toint_102.Sub κ) : indexed_submodule_condition T ω (h_ne_99.J κ A) :=
  (h_ne_99.product_submodule_compat (h_ne_99.J κ A)).1 ⟨A, rfl⟩

theorem exists_indexed_submodule_preimage [DecidableEq κ] {S : T.Sub (κ × D)} (h : indexed_submodule_condition T ω S) : ∃ A, h_ne_99.J κ A = S :=
  (h_ne_99.product_submodule_compat S).2 h

theorem matrix_subspace_map_sup (A B : h_ne_99.Q.toint_102.Sub κ) : h_ne_99.J κ (A ⊔ B) = h_ne_99.J κ A ⊔ h_ne_99.J κ B := by
  classical
  obtain ⟨X, hX⟩ := h_ne_99.exists_indexed_submodule_preimage (indexed_submodule_condition_sup T ω (h_ne_99.indexed_submodule_image_1 A) (h_ne_99.indexed_submodule_image_1 B))
  apply le_antisymm
  · rw [← hX]
    refine (h_ne_99.J κ).le_iff_le.2 (sup_le ((h_ne_99.J κ).le_iff_le.1 ?_) ((h_ne_99.J κ).le_iff_le.1 ?_)) <;> rw [hX]
    exacts [le_sup_left, le_sup_right]
  · exact sup_le ((h_ne_99.J κ).monotone le_sup_left) ((h_ne_99.J κ).monotone le_sup_right)

theorem matrix_operator_inf (A B : h_ne_99.Q.toint_102.Sub κ) : h_ne_99.J κ (A ⊓ B) = h_ne_99.J κ A ⊓ h_ne_99.J κ B := by
  classical
  obtain ⟨X, hX⟩ := h_ne_99.exists_indexed_submodule_preimage (indexed_submodule_condition_inf_1 T ω (h_ne_99.indexed_submodule_image_1 A) (h_ne_99.indexed_submodule_image_1 B))
  apply le_antisymm
  · exact le_inf ((h_ne_99.J κ).monotone inf_le_left) ((h_ne_99.J κ).monotone inf_le_right)
  · rw [← hX]
    refine (h_ne_99.J κ).le_iff_le.2 (le_inf ((h_ne_99.J κ).le_iff_le.1 ?_) ((h_ne_99.J κ).le_iff_le.1 ?_)) <;> rw [hX]
    exacts [inf_le_left, inf_le_right]

theorem indexed_image_bot : h_ne_99.J κ ⊥ = ⊥ := by
  classical
  obtain ⟨X, hX⟩ := h_ne_99.exists_indexed_submodule_preimage (indexed_condition_bot T ω (κ := κ))
  exact le_antisymm (((h_ne_99.J κ).monotone bot_le).trans hX.le) bot_le

open Classical in
def project_submodule (S : T.Sub (κ × D)) : h_ne_99.Q.toint_102.Sub κ := if h : ∃ A, h_ne_99.J κ A = S then h.choose else ⊥

theorem expand_contract_indexed_submodule [DecidableEq κ] {S : T.Sub (κ × D)} (h : indexed_submodule_condition T ω S) : h_ne_99.J κ (h_ne_99.project_submodule S) = S := by
  have h' := h_ne_99.exists_indexed_submodule_preimage h
  unfold project_submodule
  rw [dif_pos h']
  exact h'.choose_spec

theorem subspace_comparison_of_norm_scaling (hf : 0 < f) (A B : h_ne_99.Q.toint_102.Sub κ) :
    h_ne_99.Q.rel A B = (f : ℝ≥0∞)⁻¹ * T.rel (h_ne_99.J κ A) (h_ne_99.J κ B) := by
  have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
  rw [h_ne_99.rel_map_eq_smul, ← mul_assoc, ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top f), one_mul]

theorem relative_finite_iff_image (hf : 0 < f) (A B : h_ne_99.Q.toint_102.Sub κ) :
    h_ne_99.Q.rel A B ≠ ∞ ↔ T.rel (h_ne_99.J κ A) (h_ne_99.J κ B) ≠ ∞ := by
  have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
  rw [h_ne_99.rel_map_eq_smul]
  constructor
  · intro h
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top f) h
  · intro h h'
    exact h (by rw [h', ENNReal.mul_top h0])

theorem tendsto_rel_zero_of_map {α : Type} {l : Filter α} (hf : 0 < f) (A B : α → h_ne_99.Q.toint_102.Sub κ)
    (h : Tendsto (fun a => T.rel (h_ne_99.J κ (A a)) (h_ne_99.J κ (B a))) l (𝓝 0)) :
    Tendsto (fun a => h_ne_99.Q.rel (A a) (B a)) l (𝓝 0) := by
  simp_rw [h_ne_99.subspace_comparison_of_norm_scaling hf]
  have := ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.inv_ne_top.2 (show (f : ℝ≥0∞) ≠ 0 by exact_mod_cast hf.ne')))
  simpa using this

end SubmoduleRankComparison

end com_125.Field
