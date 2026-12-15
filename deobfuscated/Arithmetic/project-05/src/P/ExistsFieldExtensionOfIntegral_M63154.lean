module

public import P.ArithmeticAction_M64373

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.MatrixSubspace_1
universe u

section Over
variable {R X Y Q X' Y' Q' : Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Q] [Module R Q] [AddCommGroup X'] [Module R X'] [AddCommGroup Y'] [Module R Y']
  [AddCommGroup Q'] [Module R Q']

def exists_field_extension_of_integral (j : X →ₗ[R] Y) (q : X →ₗ[R] Q) (S : Submodule R Q) : Submodule R Y := (S.comap q).map j

variable {j : X →ₗ[R] Y} {q : X →ₗ[R] Q} {j' : X' →ₗ[R] Y'} {q' : X' →ₗ[R] Q'}

theorem valuation_algebra_map_le_one_of_mem (hj : Function.Injective j) (hq : Function.Surjective q) {S T : Submodule R Q} :
    exists_field_extension_of_integral j q S ≤ exists_field_extension_of_integral j q T ↔ S ≤ T := by
  rw [exists_field_extension_of_integral, exists_field_extension_of_integral, Submodule.map_le_map_iff_of_injective hj, Submodule.comap_le_comap_iff_of_surjective hq]

theorem map_inf_of_injective (hj : Function.Injective j) (S T : Submodule R Q) :
    exists_field_extension_of_integral j q (S ⊓ T) = exists_field_extension_of_integral j q S ⊓ exists_field_extension_of_integral j q T := by
  rw [exists_field_extension_of_integral, Submodule.comap_inf, Submodule.map_inf _ hj, exists_field_extension_of_integral, exists_field_extension_of_integral]

theorem extension_of_map_eq_sup (Z : Submodule R X) : exists_field_extension_of_integral j q (Z.map q) = Z.map j ⊔ exists_field_extension_of_integral j q ⊥ := by
  rw [exists_field_extension_of_integral, Submodule.comap_map_eq, Submodule.map_sup, exists_field_extension_of_integral, Submodule.comap_bot]

theorem transfer_sup_1 (hq : Function.Surjective q) (S T : Submodule R Q) :
    exists_field_extension_of_integral j q (S ⊔ T) = exists_field_extension_of_integral j q S ⊔ exists_field_extension_of_integral j q T := by
  have image : S ⊔ T = (S.comap q ⊔ T.comap q).map q := by
    rw [Submodule.map_sup, Submodule.map_comap_eq_of_surjective hq, Submodule.map_comap_eq_of_surjective hq]
  rw [image, extension_of_map_eq_sup, Submodule.map_sup]
  exact sup_eq_left.2 (le_sup_of_le_left (Submodule.map_mono (Submodule.comap_mono bot_le)))

theorem lift_map_comap_eq_inf_sup (Z : Submodule R Y) : exists_field_extension_of_integral j q ((Z.comap j).map q) = Z ⊓ exists_field_extension_of_integral j q ⊤ ⊔ exists_field_extension_of_integral j q ⊥ := by
  rw [extension_of_map_eq_sup, Submodule.map_comap_eq, inf_comm, exists_field_extension_of_integral, exists_field_extension_of_integral, Submodule.comap_top, Submodule.map_top]

variable {a : Q →ₗ[R] Q'} {b : X →ₗ[R] X'} {c : Y →ₗ[R] Y'}

theorem map_submodule_eq_sup_of_surjective (hq : Function.Surjective q) (hab : a ∘ₗ q = q' ∘ₗ b) (hcb : c ∘ₗ j = j' ∘ₗ b)
    (S : Submodule R Q) : exists_field_extension_of_integral j' q' (S.map a) = (exists_field_extension_of_integral j q S).map c ⊔ exists_field_extension_of_integral j' q' ⊥ := by
  have image : S.map a = ((S.comap q).map b).map q' := by
    rw [← Submodule.map_comp, ← hab, Submodule.map_comp, Submodule.map_comap_eq_of_surjective hq]
  rw [image, extension_of_map_eq_sup, ← Submodule.map_comp, ← hcb, Submodule.map_comp, exists_field_extension_of_integral, exists_field_extension_of_integral]

theorem comap_inf_eq (hj' : Function.Injective j') (hab : a ∘ₗ q = q' ∘ₗ b) (hcb : c ∘ₗ j = j' ∘ₗ b)
    (S : Submodule R Q') : exists_field_extension_of_integral j q (S.comap a) = (exists_field_extension_of_integral j' q' S).comap c ⊓ exists_field_extension_of_integral j q ⊤ := by
  have preimage : (S.comap a).comap q = ((exists_field_extension_of_integral j' q' S).comap c).comap j := by
    rw [← Submodule.comap_comp, hab, ← Submodule.comap_comp, hcb, Submodule.comap_comp, Submodule.comap_comp, exists_field_extension_of_integral,
      Submodule.comap_map_eq_of_injective hj']
  rw [exists_field_extension_of_integral, preimage, Submodule.map_comap_eq, inf_comm, exists_field_extension_of_integral, exists_field_extension_of_integral, Submodule.comap_top, Submodule.map_top]
end Over

section ObservableFiltrationHypotheses
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι ι' κ : Type}

def uncurry_submodule_linear_map (A : Submodule R (κ → W)) (ι : Type) : (ι → A) →ₗ[R] (ι × κ → W) where
  toFun y p := (y p.1).1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordinate_submodule_map_injective (A : Submodule R (κ → W)) : Function.Injective (uncurry_submodule_linear_map A ι) :=
  fun _ _ e => funext fun i => Subtype.ext (funext fun k => congrFun e (i, k))

theorem surjective_comp_left {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q] [Module R Q]
    {q : X →ₗ[R] Q} (hq : Function.Surjective q) : Function.Surjective (q.compLeft ι) :=
  hq.comp_left

theorem matrix_action_comp_left [Fintype ι] {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q] [Module R Q]
    (q : X →ₗ[R] Q) (t : Matrix ι' ι R) : arithmeticAction_1 Q t ∘ₗ q.compLeft ι = q.compLeft ι' ∘ₗ arithmeticAction_1 X t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [binary_map_apply_eq_sum]

open Classical in
theorem arithmetic_action_intertwines [Fintype ι] [Fintype κ] (A : Submodule R (κ → W)) (t : Matrix ι' ι R) :
    arithmeticAction_1 W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ∘ₗ uncurry_submodule_linear_map A ι = uncurry_submodule_linear_map A ι' ∘ₗ arithmeticAction_1 A t := by
  refine LinearMap.ext fun x => funext fun p => ?_
  simp [binary_map_apply_eq_sum, uncurry_submodule_linear_map, Fintype.sum_prod_type, Matrix.one_apply]

theorem arithmetic_action_pi_apply [Fintype ι] {I : Type} {V : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    (t : Matrix ι' ι R) (x : ι → ∀ i, V i) (i : I) :
    (fun k => arithmeticAction_1 (∀ i, V i) t x k i) = arithmeticAction_1 (V i) t fun k => x k i := by
  funext k
  simp [binary_map_apply_eq_sum]
end ObservableFiltrationHypotheses

end Ari_102.MatrixSubspace_1
