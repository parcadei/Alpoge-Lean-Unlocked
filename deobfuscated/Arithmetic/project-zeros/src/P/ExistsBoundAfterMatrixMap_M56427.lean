module

public import P.ExistsBoundAfterMatrixMap_M80787

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.MatrixSubspace_1
open int_102
universe u
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
  {𝒰 : Set (M.Sub Unit)}

def RelatedMatrixImages (𝒰 : Set (M.Sub Unit)) {ι : Type} (A : M.Sub ι) : Prop :=
  ∃ (n m : Type) (_ : Fintype n) (_ : Fintype m) (U : n → M.Sub Unit) (k : Matrix m n R)
    (p : Matrix ι n R),
    (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧
      ∀ y, y ∈ A.1 ↔ ∃ x, (∀ j, (fun _ => x j) ∈ (U j).1) ∧ arithmeticAction_1 M.W k x = 0 ∧ arithmeticAction_1 M.W p x = y

private theorem sum_elim_eq_zero_iff {α β : Type} {f : α → M.W} {g : β → M.W} :
    Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  rw [← Sum.elim_zero_zero, Sum.elim_eq_iff]

theorem RelatedMatrixImages.gen {U} (hU : U ∈ 𝒰) : RelatedMatrixImages 𝒰 U :=
  ⟨Unit, Empty, inferInstance, inferInstance, fun _ => U, 0, 1, fun _ => .inl hU, fun y => by
    simp; exact ⟨fun h _ => h, (· ())⟩⟩

theorem RelatedMatrixImages.box_parametrization_bot : RelatedMatrixImages 𝒰 (⊥ : M.Sub ι) :=
  ⟨Empty, Empty, inferInstance, inferInstance, Empty.elim, 0, 0, (·.elim), fun y => by
    simp [eq_comm]⟩

theorem RelatedMatrixImages.map (t : Matrix κ ι R) {A : M.Sub ι} (h : RelatedMatrixImages 𝒰 A) : RelatedMatrixImages 𝒰 (A.map t) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  exact ⟨n, m, inferInstance, inferInstance, U, k, t * p, hU, fun y => by
    simp [hA, matrix_mul_action_eq_comp_apply, and_assoc]⟩

theorem RelatedMatrixImages.exi_108 (t : Matrix κ ι R) {B : M.Sub κ} (h : RelatedMatrixImages 𝒰 B) : RelatedMatrixImages 𝒰 (B.exi_108 t) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hB⟩ := h
  refine ⟨n ⊕ ι, m ⊕ κ, inferInstance, inferInstance, Sum.elim U fun _ => ⊤,
    Matrix.fromRows (Matrix.fromCols k 0) (Matrix.fromCols p (-t)), complexity_select_option R Sum.inr,
    Sum.forall.2 ⟨hU, fun _ => .inr rfl⟩, fun y => ?_⟩
  simp only [Sub.mem_matrix_preimage_iff, hB, arithmetic_action_from_rows, arithmetic_action_from_cols, zero_matrix_action, arithmetic_action_neg_1, add_zero,
    add_neg_eq_zero, action_select_eq_comp, sum_elim_eq_zero_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Sub.top_carrier, Submodule.mem_top, implies_true, and_true]
  constructor
  · rintro ⟨x, hx, hk, hp⟩
    exact ⟨Sum.elim x y, hx, ⟨hk, hp⟩, Sum.elim_comp_inr _ _⟩
  · rintro ⟨w, hw, ⟨hk, hp⟩, rfl⟩
    exact ⟨_, hw, hk, hp⟩

theorem RelatedMatrixImages.ana_100 {A B : M.Sub ι} (h : RelatedMatrixImages 𝒰 A) (h' : RelatedMatrixImages 𝒰 B) : RelatedMatrixImages 𝒰 (A ⊔ B) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  obtain ⟨n', m', _, _, U', k', p', hU', hB⟩ := h'
  refine ⟨n ⊕ n', m ⊕ m', inferInstance, inferInstance, Sum.elim U U',
    Matrix.fromRows (Matrix.fromCols k 0) (Matrix.fromCols 0 k'), Matrix.fromCols p p',
    Sum.forall.2 ⟨hU, hU'⟩, fun y => ?_⟩
  simp only [Sub.val_sup_1, Submodule.mem_sup, hA, hB, arithmetic_action_from_rows, arithmetic_action_from_cols, zero_matrix_action, add_zero,
    zero_add, sum_elim_eq_zero_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', ⟨hx, hx'⟩, ⟨hk, hk'⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hw'⟩, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨_, hw, hk, rfl⟩, _, ⟨_, hw', hk', rfl⟩, rfl⟩

theorem RelatedMatrixImages.log_quadratic_bound {A B : M.Sub ι} (h : RelatedMatrixImages 𝒰 A) (h' : RelatedMatrixImages 𝒰 B) : RelatedMatrixImages 𝒰 (A ⊓ B) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  obtain ⟨n', m', _, _, U', k', p', hU', hB⟩ := h'
  refine ⟨n ⊕ n', (m ⊕ m') ⊕ ι, inferInstance, inferInstance, Sum.elim U U',
    Matrix.fromRows (Matrix.fromRows (Matrix.fromCols k 0) (Matrix.fromCols 0 k'))
      (Matrix.fromCols p (-p')), Matrix.fromCols p 0, Sum.forall.2 ⟨hU, hU'⟩, fun y => ?_⟩
  simp only [Sub.inf_val, Submodule.mem_inf, hA, hB, arithmetic_action_from_rows, arithmetic_action_from_cols, zero_matrix_action, arithmetic_action_neg_1,
    add_zero, zero_add, add_neg_eq_zero, sum_elim_eq_zero_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨x, hx, hk, rfl⟩, x', hx', hk', hp⟩
    exact ⟨Sum.elim x x', ⟨hx, hx'⟩, ⟨⟨hk, hk'⟩, hp.symm⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hw'⟩, ⟨⟨hk, hk'⟩, hp⟩, rfl⟩
    exact ⟨⟨_, hw, hk, rfl⟩, _, hw', hk', hp.symm⟩

theorem related_images_of_generated_sublattice {A : M.Sub ι} (h : GeneratedSublattice 𝒰 ι A) : RelatedMatrixImages 𝒰 A := by
  induction h with
  | gen hU => exact RelatedMatrixImages.gen hU
  | bot => exact RelatedMatrixImages.box_parametrization_bot
  | inf _ _ ha hb => exact ha.log_quadratic_bound hb
  | sup _ _ ha hb => exact ha.ana_100 hb
  | map t _ ha => exact ha.map t
  | comap t _ hb => exact hb.exi_108 t

theorem RelatedMatrixImages.fin {A : M.Sub ι} (h : RelatedMatrixImages 𝒰 A) :
    ∃ (n m : ℕ) (U : Fin n → M.Sub Unit) (k : Matrix (Fin m) (Unit × Fin n) R)
      (p : Matrix ι (Unit × Fin n) R),
      (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧ A = (Sub.wei_100 U ⊓ Sub.exi_108 k ⊥).map p := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  let e := Fintype.equivFin n
  let e' := Fintype.equivFin m
  let g : n → Unit × Fin (Fintype.card n) := fun j => ((), e j)
  refine ⟨_, _, U ∘ e.symm, complexity_select_option R e'.symm * k * complexity_select_option R g, p * complexity_select_option R g, fun j => hU _, ?_⟩
  ext y
  rw [hA, Sub.variable_pow_eq_sum_iff_map]
  simp only [Sub.inf_val, Submodule.mem_inf, Sub.mem_weighted_product_iff, Sub.mem_matrix_preimage_iff, Sub.bot_val,
    Submodule.mem_bot, matrix_mul_action_eq_comp_apply, action_select_eq_comp]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    exact ⟨fun q => x (e.symm q.2), ⟨fun j => hx _, by simp [g, Function.comp_def, hk]; rfl⟩,
      by simp [g, Function.comp_def]⟩
  · rintro ⟨z, ⟨hz, hk⟩, rfl⟩
    refine ⟨z ∘ g, fun j => by simpa [g] using hz (e j), funext fun j => ?_, rfl⟩
    simpa using congrFun hk (e' j)

end Ari_102.MatrixSubspace_1
