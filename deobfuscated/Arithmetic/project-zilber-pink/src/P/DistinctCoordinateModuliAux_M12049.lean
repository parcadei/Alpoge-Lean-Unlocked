module
public import P.BasisCoordinatesMod_M45971

@[expose] public section

noncomputable section
open scoped BigOperators
namespace com_125.Field.Quantitative_1.subspace_bound_condition.GaloisAction_12
open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field

variable {κ : Type} [Fintype κ] [DecidableEq κ] {D : Type} [Fintype D] [DecidableEq D]

namespace FiniteFields

theorem heq_apply_pointwise {m n : ℕ} (hmn : m = n) {F : characteristic_locus → mem_of_coordinate_extension D m} {G : characteristic_locus → mem_of_coordinate_extension D n} (h : HEq F G) (o : characteristic_locus) :
    HEq (F o) (G o) := by
  subst hmn
  cases eq_of_heq h
  rfl

theorem residual_bound_eq_of_heq {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {m n : ℕ} (hmn : m = n) {x : mem_of_coordinate_extension D m}
    {y : mem_of_coordinate_extension D n} (h : HEq x y) : exists_uniform_adjoint_residual_bound b x = exists_uniform_adjoint_residual_bound b y := by
  subst hmn
  cases eq_of_heq h
  rfl

end FiniteFields

def update_coordinate_family {N : κ → ℕ} (iterated_ratio_closure : ∀ α, characteristic_locus → mem_of_coordinate_extension D (N α)) (α₀ : κ) {M : ℕ} (X : characteristic_locus → mem_of_coordinate_extension D M) :
    ∀ α, characteristic_locus → mem_of_coordinate_extension D (Function.update N α₀ M α) := fun α =>
  if h : α = α₀ then cast (by subst h; rw [Function.update_self]) X
  else cast (by rw [Function.update_of_ne h]) (iterated_ratio_closure α)

def omit_coordinate {N : κ → ℕ} (iterated_ratio_closure : ∀ α, characteristic_locus → mem_of_coordinate_extension D (N α)) (α₀ : κ) : characteristic_locus → ∀ α : {α // α ≠ α₀}, mem_of_coordinate_extension D (N α) :=
  fun o α => iterated_ratio_closure α o

theorem ne_zero_update (N : κ → ℕ) [∀ α, NeZero (N α)] (α₀ : κ) (M : ℕ) [NeZero M] (α : κ) :
    NeZero (Function.update N α₀ M α) := by
  rcases eq_or_ne α α₀ with rfl | h
  · rw [Function.update_self]
    infer_instance
  · rw [Function.update_of_ne h]
    infer_instance

theorem update_field_heq_of_ne {N : κ → ℕ} (iterated_ratio_closure : ∀ α, characteristic_locus → mem_of_coordinate_extension D (N α)) (α₀ : κ) {M : ℕ} (X : characteristic_locus → mem_of_coordinate_extension D M) {α : κ}
    (h : α ≠ α₀) : HEq (update_coordinate_family iterated_ratio_closure α₀ X α) (iterated_ratio_closure α) := by
  simp only [update_coordinate_family, dif_neg h]
  exact cast_heq _ _

theorem coordinate_extension_self_heq {N : κ → ℕ} (iterated_ratio_closure : ∀ α, characteristic_locus → mem_of_coordinate_extension D (N α)) (α₀ : κ) {M : ℕ} (X : characteristic_locus → mem_of_coordinate_extension D M) :
    HEq (update_coordinate_family iterated_ratio_closure α₀ X α₀) X := by
  simp only [update_coordinate_family, dif_pos (rfl : α₀ = α₀)]
  exact cast_heq _ _

theorem ratio_closure_observable {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {N : κ → ℕ} (iterated_ratio_closure : ∀ α, characteristic_locus → mem_of_coordinate_extension D (N α))
    (α₀ : κ) {M : ℕ} (X : characteristic_locus → mem_of_coordinate_extension D M) :
    (fun o => exists_uniform_adjoint_residual_bound b (update_coordinate_family iterated_ratio_closure α₀ X α₀ o)) = fun o => exists_uniform_adjoint_residual_bound b (X o) := by
  funext o
  exact FiniteFields.residual_bound_eq_of_heq b (Function.update_self α₀ M N)
    (FiniteFields.heq_apply_pointwise (Function.update_self α₀ M N) (coordinate_extension_self_heq iterated_ratio_closure α₀ X) o)

theorem distinct_coordinate_moduli_aux {N : κ → ℕ} [∀ α, NeZero (N α)] {iterated_ratio_closure : ∀ α, characteristic_locus → mem_of_coordinate_extension D (N α)} (α₀ : κ)
    (h : siegel_uniformization_1 fun o α => iterated_ratio_closure α o) : siegel_uniformization_1 (exi_114 (iterated_ratio_closure α₀) (omit_coordinate iterated_ratio_closure α₀)) :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv h (Equiv.piSplitAt α₀ fun α => mem_of_coordinate_extension D (N α))

theorem omit_coordinate_trace_identity {N : κ → ℕ} [∀ α, NeZero (N α)] (iterated_ratio_closure : ∀ α, characteristic_locus → mem_of_coordinate_extension D (N α)) (α₀ : κ) {M : ℕ} [NeZero M]
    {X : characteristic_locus → mem_of_coordinate_extension D M} {Γ : Type} [Fintype Γ] {Z : characteristic_locus → Γ} (h : siegel_uniformization_1 (exi_114 (exi_114 X Z) (omit_coordinate iterated_ratio_closure α₀))) :
    haveI := ne_zero_update N α₀ M
    siegel_uniformization_1 fun o => ((fun α => update_coordinate_family iterated_ratio_closure α₀ X α o), Z o) := by
  haveI := ne_zero_update N α₀ M
  have hM : mem_of_coordinate_extension D M = mem_of_coordinate_extension D (Function.update N α₀ M α₀) := by rw [Function.update_self]
  have hO : ∀ α : {α // α ≠ α₀}, mem_of_coordinate_extension D (N α) = mem_of_coordinate_extension D (Function.update N α₀ M α) := fun α => by
    rw [Function.update_of_ne α.2]
  let E : (mem_of_coordinate_extension D M × Γ) × (∀ α : {α // α ≠ α₀}, mem_of_coordinate_extension D (N α)) ≃
      (∀ α, mem_of_coordinate_extension D (Function.update N α₀ M α)) × Γ :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr
        ((Equiv.prodCongr (Equiv.cast hM) (Equiv.piCongrRight fun α => Equiv.cast (hO α))).trans
          (Equiv.piSplitAt α₀ fun α => mem_of_coordinate_extension D (Function.update N α₀ M α)).symm) (Equiv.refl _))))
  have h' := FiniteMeasureModels.siegel_uniformization_comp_equiv h E
  convert h' using 1
  funext o
  refine Prod.ext ?_ rfl
  funext α
  apply eq_of_heq
  by_cases hα : α = α₀
  · subst hα
    refine (FiniteFields.heq_apply_pointwise (Function.update_self α M N) (coordinate_extension_self_heq iterated_ratio_closure α X) o).trans ?_
    simp only [E, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Equiv.prodComm_apply, Equiv.prodAssoc_symm_apply, Prod.map, id, Prod.swap, Equiv.piSplitAt,
      Equiv.coe_fn_symm_mk, Equiv.cast_apply, dif_pos (rfl : α = α)]
    exact (cast_heq _ _).symm
  · refine (FiniteFields.heq_apply_pointwise (Function.update_of_ne hα M N) (update_field_heq_of_ne iterated_ratio_closure α₀ X hα) o).trans ?_
    simp only [E, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Equiv.prodComm_apply, Equiv.prodAssoc_symm_apply, Prod.map, id, Prod.swap, Equiv.piSplitAt,
      Equiv.coe_fn_symm_mk, Equiv.cast_apply, dif_neg hα, Equiv.piCongrRight_apply]
    exact (cast_heq _ _).symm

theorem omit_coordinate_uniformization {N : κ → ℕ} [∀ α, NeZero (N α)] (iterated_ratio_closure : ∀ α, characteristic_locus → mem_of_coordinate_extension D (N α)) (α₀ : κ) {M : ℕ} [NeZero M]
    {X : characteristic_locus → mem_of_coordinate_extension D M} (h : siegel_uniformization_1 (exi_114 X (omit_coordinate iterated_ratio_closure α₀))) :
    haveI := ne_zero_update N α₀ M
    siegel_uniformization_1 fun o α => update_coordinate_family iterated_ratio_closure α₀ X α o := by
  haveI := ne_zero_update N α₀ M
  have int_109 : siegel_uniformization_1 (exi_114 (exi_114 X fun _ => ()) (omit_coordinate iterated_ratio_closure α₀)) := by
    have := FiniteMeasureModels.siegel_uniformization_comp_equiv h
      ((Equiv.prodCongr (Equiv.prodPUnit (mem_of_coordinate_extension D M)).symm (Equiv.refl _)))
    exact this
  have := FiniteMeasureModels.siegel_uniformization_comp_equiv (omit_coordinate_trace_identity iterated_ratio_closure α₀ (Z := fun _ => ()) int_109)
    (Equiv.prodPUnit (∀ α, mem_of_coordinate_extension D (Function.update N α₀ M α)))
  exact this

theorem siegel_uniformization_update {N : κ → ℕ} [∀ α, NeZero (N α)] (iterated_ratio_closure : ∀ α, characteristic_locus → mem_of_coordinate_extension D (N α)) (α₀ : κ)
    {X : characteristic_locus → mem_of_coordinate_extension D (N α₀)} (h : siegel_uniformization_1 (exi_114 X (omit_coordinate iterated_ratio_closure α₀))) :
    siegel_uniformization_1 fun o α => Function.update iterated_ratio_closure α₀ X α o := by
  have h' := FiniteMeasureModels.siegel_uniformization_comp_equiv h (Equiv.piSplitAt α₀ fun α => mem_of_coordinate_extension D (N α)).symm
  convert h' using 1
  funext o α
  by_cases hα : α = α₀
  · subst hα
    simp [Equiv.piSplitAt]
  · simp [Equiv.piSplitAt, hα, omit_coordinate, Function.update_of_ne hα]

end com_125.Field.Quantitative_1.subspace_bound_condition.GaloisAction_12
