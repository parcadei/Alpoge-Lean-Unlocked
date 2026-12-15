module

public import P.ArithmeticAction_M64373

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.MatrixSubspace_1
universe u

section Over
variable {R X Y Q X' Y' Q' : Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y] [AddCommGroup Q] [Module R Q] [AddCommGroup X'] [Module R X'] [AddCommGroup Y']
  [Module R Y'] [AddCommGroup Q'] [Module R Q']

def exists_field_extension_of_integral (j : X →ₗ[R] Y) (q : X →ₗ[R] Q) (S : Submodule R Q) : Submodule R Y := (S.comap q).map j

variable {j : X →ₗ[R] Y} {q : X →ₗ[R] Q} {j' : X' →ₗ[R] Y'} {q' : X' →ₗ[R] Q'}

theorem valuation_algebra_map_le_one_of_mem (hj : Function.Injective j) (hq : Function.Surjective q) {S T : Submodule R Q} :
    exists_field_extension_of_integral j q S ≤ exists_field_extension_of_integral j q T ↔ S ≤ T :=
  (Submodule.map_le_map_iff_of_injective hj _ _).trans
    (Submodule.comap_le_comap_iff_of_surjective hq)

theorem map_inf_of_injective (hj : Function.Injective j) (S T : Submodule R Q) :
    exists_field_extension_of_integral j q (S ⊓ T) = exists_field_extension_of_integral j q S ⊓ exists_field_extension_of_integral j q T := by
  simp only [exists_field_extension_of_integral, Submodule.comap_inf]
  exact Submodule.map_inf _ hj

theorem extension_of_map_eq_sup (Z : Submodule R X) : exists_field_extension_of_integral j q (Z.map q) = Z.map j ⊔ exists_field_extension_of_integral j q ⊥ := by
  simp only [exists_field_extension_of_integral, Submodule.comap_map_eq, Submodule.map_sup, Submodule.comap_bot]

theorem transfer_sup_1 (hq : Function.Surjective q) (S T : Submodule R Q) :
    exists_field_extension_of_integral j q (S ⊔ T) = exists_field_extension_of_integral j q S ⊔ exists_field_extension_of_integral j q T := by
  rw [← Submodule.map_sup_comap_of_surjective hq S T, extension_of_map_eq_sup, Submodule.map_sup]
  exact sup_eq_left.2 (le_sup_of_le_left (Submodule.map_mono (Submodule.comap_mono bot_le)))

theorem lift_map_comap_eq_inf_sup (Z : Submodule R Y) :
    exists_field_extension_of_integral j q ((Z.comap j).map q) = Z ⊓ exists_field_extension_of_integral j q ⊤ ⊔ exists_field_extension_of_integral j q ⊥ := by
  rw [extension_of_map_eq_sup, Submodule.map_comap_eq, inf_comm]
  simp only [exists_field_extension_of_integral, Submodule.comap_top, Submodule.map_top]

variable {a : Q →ₗ[R] Q'} {b : X →ₗ[R] X'} {c : Y →ₗ[R] Y'}

theorem map_submodule_eq_sup_of_surjective (hq : Function.Surjective q) (hab : a ∘ₗ q = q' ∘ₗ b) (hcb : c ∘ₗ j = j' ∘ₗ b)
    (S : Submodule R Q) : exists_field_extension_of_integral j' q' (S.map a) = (exists_field_extension_of_integral j q S).map c ⊔ exists_field_extension_of_integral j' q' ⊥ := by
  have hS : S.map a = ((S.comap q).map b).map q' := by
    rw [← Submodule.map_comp, ← hab, Submodule.map_comp,
      Submodule.map_comap_eq_of_surjective hq]
  rw [hS, extension_of_map_eq_sup, ← Submodule.map_comp, ← hcb, Submodule.map_comp]
  rfl

theorem comap_inf_eq (hj' : Function.Injective j') (hab : a ∘ₗ q = q' ∘ₗ b)
    (hcb : c ∘ₗ j = j' ∘ₗ b) (S : Submodule R Q') :
    exists_field_extension_of_integral j q (S.comap a) = (exists_field_extension_of_integral j' q' S).comap c ⊓ exists_field_extension_of_integral j q ⊤ := by
  ext y
  simp only [exists_field_extension_of_integral, Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_map, Submodule.mem_top,
    true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h1 := LinearMap.congr_fun hab x
    have h2 := LinearMap.congr_fun hcb x
    simp only [LinearMap.comp_apply] at h1 h2
    exact ⟨⟨b x, by rw [← h1]; exact hx, h2.symm⟩, x, rfl⟩
  · rintro ⟨⟨z, hz, bounded_integral_weighted_coeff⟩, x, rfl⟩
    have h1 := LinearMap.congr_fun hab x
    have h2 := LinearMap.congr_fun hcb x
    simp only [LinearMap.comp_apply] at h1 h2
    obtain rfl : z = b x := hj' (bounded_integral_weighted_coeff.trans h2)
    exact ⟨x, by rw [h1]; exact hz, rfl⟩
end Over

section ObservableFiltrationHypotheses
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι ι' κ : Type}

def uncurry_submodule_linear_map (A : Submodule R (κ → W)) (ι : Type) : (ι → A) →ₗ[R] (ι × κ → W) where
  toFun y p := (y p.1).1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordinate_submodule_map_injective (A : Submodule R (κ → W)) : Function.Injective (uncurry_submodule_linear_map A ι) :=
  fun _ _ h => funext fun i => Subtype.ext (funext fun k => congrFun h (i, k))

theorem surjective_comp_left {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q]
    [Module R Q] {q : X →ₗ[R] Q} (hq : Function.Surjective q) :
    Function.Surjective (q.compLeft ι) :=
  fun g => ⟨fun i => (hq (g i)).choose, funext fun i => (hq (g i)).choose_spec⟩

theorem matrix_action_comp_left [Fintype ι] {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q]
    [Module R Q] (q : X →ₗ[R] Q) (t : Matrix ι' ι R) :
    arithmeticAction_1 Q t ∘ₗ q.compLeft ι = q.compLeft ι' ∘ₗ arithmeticAction_1 X t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  show ∑ i, t k i • q (x i) = q (∑ i, t k i • x i)
  simp [map_sum]

open Classical in
theorem arithmetic_action_intertwines [Fintype ι] [Fintype κ] (A : Submodule R (κ → W)) (t : Matrix ι' ι R) :
    arithmeticAction_1 W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ∘ₗ uncurry_submodule_linear_map A ι =
      uncurry_submodule_linear_map A ι' ∘ₗ arithmeticAction_1 A t := by
  refine LinearMap.ext fun y => funext fun p => ?_
  obtain ⟨i', k⟩ := p
  simp [binary_map_apply_eq_sum, uncurry_submodule_linear_map, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Finset.sum_apply]

theorem arithmetic_action_pi_apply [Fintype ι] {I : Type} {V : I → Type u} [∀ i, AddCommGroup (V i)]
    [∀ i, Module R (V i)] (t : Matrix ι' ι R) (x : ι → ∀ i, V i) (i : I) :
    (fun k => arithmeticAction_1 (∀ i, V i) t x k i) = arithmeticAction_1 (V i) t fun k => x k i := by
  funext k
  simp [binary_map_apply_eq_sum, Finset.sum_apply]
end ObservableFiltrationHypotheses

end Ari_102.MatrixSubspace_1
