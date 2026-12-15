module

public import P.InvariantSiegelFamily_M48645
public import P.PowUnit_M60539
public import P.Core_M38654

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
namespace weighted_atlas_transform
namespace PolynomialMatrixAction
open int_102.Sub Fin_101
variable {K : Type} [Field K] {M : Fin_101.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem mem_iinf_iff {J : Type} [Fintype J] {A : J → M.Sub ι} {x} : x ∈ (⨅ j, A j).1 ↔ ∀ j, x ∈ (A j).1 := by
  rw [← Finset.inf_univ_eq_iInf]
  exact mem_finset_inf_iff.trans (by simp)

theorem map_isup {J : Type} (t : Matrix κ ι K) (A : J → M.Sub ι) :
    int_102.Sub.map t (⨆ j, A j : M.Sub ι) = (⨆ j, (A j).map t : M.Sub κ) :=
  GaloisConnection.l_iSup (α := M.Sub ι) (β := M.Sub κ) (map_comap_galois_connection t)

theorem eq_of_rank_le {A B : M.Sub ι} (h : A ≤ B) (h' : eta_100 B ≤ eta_100 A) : A = B :=
  Con_101.eq_of_le_of_val_ge (L := M.Sub ι) h h'

theorem map_add_le_sup (s t : Matrix κ ι K) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_adjoin_inv_iff_mul_pow_mem.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, (witt_action_add s t x).symm⟩

theorem map_sum_le_1 {J : Type} (s : Finset J) (t : J → Matrix κ ι K) {A : M.Sub ι} {B : M.Sub κ}
    (h : ∀ j ∈ s, A.map (t j) ≤ B) : A.map (∑ j ∈ s, t j) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (map_add_le_sup _ _ A).trans (sup_le (h j (Finset.mem_insert_self j s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem subspace_bound_of_trivial_kernel {t : Matrix κ ι K} (ht : exi_108 t (⊥ : M.Sub κ) = ⊥) (A : M.Sub ι) :
    eta_100 (M := M) (A.map t) = eta_100 A := by
  rw [weight_eq_map_add_inf_ker t A, ht, inf_bot_eq, bottom_weight_eq_zero, add_zero]

theorem invertible_matrix_map_bot [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) : exi_108 t (⊥ : M.Sub ι) = ⊥ :=
  map_bot_of_left_inverse (Matrix.nonsing_inv_mul t ht.isUnit)

theorem comap_map_of_det_ne_zero [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.map t).exi_108 t = A := by
  rw [inf_comap_map_eq_sup, invertible_matrix_map_bot ht, sup_bot_eq]

theorem matrix_preimage_eq_map_inverse [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    A.exi_108 t = A.map t⁻¹ :=
  (map_eq_comap_of_inverse_2 (Matrix.nonsing_inv_mul t ht.isUnit) (Matrix.mul_nonsing_inv t ht.isUnit) A).symm

theorem map_inverse_image_of_det_ne_zero [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.exi_108 t).map t = A := by
  rw [matrix_preimage_eq_map_inverse ht, ring_map_comp_compatible, Matrix.mul_nonsing_inv t ht.isUnit, int_102.Sub.map_one_1]

theorem ratio_multiplier_invariant {μ : Type} [Fintype μ] {J : Matrix μ κ K} {t : Matrix κ ι K}
    (ht : exi_108 t (⊥ : M.Sub κ) = ⊥) (blo_104 : exi_108 J (⊥ : M.Sub μ) = (⊤ : M.Sub ι).map t) (B : M.Sub κ) :
    eta_100 B = eta_100 (M := M) (B.map J) + eta_100 (M := M) (B.exi_108 t) := by
  rw [weight_eq_map_add_inf_ker J B, blo_104, inf_comm, ← map_inf_preimage_eq, subspace_bound_of_trivial_kernel ht]

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] (f : ∀ j, τ j → ι)

def assemble_subobjects (A : ∀ j, M.Sub (τ j)) : M.Sub ι := ⨅ j, (A j).exi_108 (complexity_select_option K (f j))

theorem mem_coordinate_pullback_iff {A : ∀ j, M.Sub (τ j)} {x} : x ∈ (assemble_subobjects f A).1 ↔ ∀ j, x ∘ f j ∈ (A j).1 := by
  simp only [assemble_subobjects, mem_iinf_iff, mem_selection_preimage_iff]

theorem assemble_inf (A B : ∀ j, M.Sub (τ j)) :
    assemble_subobjects f A ⊓ assemble_subobjects f B = assemble_subobjects f fun j => A j ⊓ B j :=
  ext_apply_of_mem fun x => by simp only [mem_inf_iff_1, mem_coordinate_pullback_iff, forall_and]

theorem map_le_assemble_subobjects {t : Matrix ι κ K} {B : M.Sub κ} {A : ∀ j, M.Sub (τ j)}
    (h : ∀ j, B.map (t.submatrix (f j) id) ≤ A j) : B.map t ≤ assemble_subobjects f A := by
  rintro _ ⟨x, hx, rfl⟩
  exact (mem_coordinate_pullback_iff f).2 fun j => h j ⟨x, hx, rfl⟩

variable {f} (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2)
include hf

omit [Fintype κ] in
theorem matrix_action_eq_sum_submatrix (t : Matrix κ ι K) (x : ι → M.W) :
    arithmeticAction_1 M.W t x = ∑ j, arithmeticAction_1 M.W (t.submatrix id (f j)) (x ∘ f j) := by
  funext k
  rw [Finset.sum_apply, binary_map_apply_eq_sum, ← hf.sum_comp, Fintype.sum_sigma]
  rfl

theorem map_assemble_le {t : Matrix κ ι K} {A : ∀ j, M.Sub (τ j)} {B : M.Sub κ}
    (h : ∀ j, (A j).map (t.submatrix id (f j)) ≤ B) : (assemble_subobjects f A).map t ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [matrix_action_eq_sum_submatrix hf]
  exact B.1.sum_mem fun j _ => h j ⟨_, (mem_coordinate_pullback_iff f).1 hx j, rfl⟩

open Classical in
private theorem assembled_restriction_bound (A : ∀ j, M.Sub (τ j)) (s : Finset J) {j : J} (hj : j ∉ s) :
    eta_100 (assemble_subobjects f fun i => if i ∈ insert j s then A i else ⊥) =
      eta_100 (A j) + eta_100 (assemble_subobjects f fun i => if i ∈ s then A i else ⊥) := by
  rw [weight_eq_map_add_inf_ker (complexity_select_option K (f j))]
  congr 2
  · refine le_antisymm (map_le_iff_le_comap_2.2 fun x hx => mem_selection_preimage_iff.2 ?_) fun y hy => ?_
    · simpa using (mem_coordinate_pullback_iff f).1 hx j
    · let e := Equiv.ofBijective _ hf
      let x : ι → M.W := fun i => Pi.single (M := fun i => τ i → M.W) j y (e.symm i).1 (e.symm i).2
      have hx : ∀ i, x ∘ f i = Pi.single (M := fun i => τ i → M.W) j y i := fun i => funext fun a => by
        have : e.symm (f i a) = ⟨i, a⟩ := e.symm_apply_apply ⟨i, a⟩
        simp only [x, Function.comp_apply]
        rw [this]
      refine mem_map_reindex_iff.2 ⟨x, (mem_coordinate_pullback_iff f).2 fun i => ?_, by rw [hx, Pi.single_eq_same]⟩
      rw [hx]
      by_cases hi : i = j
      · subst hi
        simpa using hy
      · rw [Pi.single_eq_of_ne hi]
        exact Submodule.zero_mem _
  · refine ext_apply_of_mem fun x => ?_
    simp only [mem_inf_iff_1, mem_coordinate_pullback_iff, mem_selection_preimage_iff]
    constructor
    · rintro ⟨h, h'⟩ i
      by_cases hi : i = j
      · subst hi
        simpa [hj] using h'
      · simpa [hi] using h i
    · intro h
      refine ⟨fun i => ?_, by simpa [hj] using h j⟩
      by_cases hi : i = j
      · subst hi
        rw [show x ∘ f i = 0 by simpa [hj] using h i]
        exact Submodule.zero_mem _
      · simpa [hi] using h i

theorem product_measure_eq_sum (A : ∀ j, M.Sub (τ j)) : eta_100 (assemble_subobjects f A) = ∑ j, eta_100 (A j) := by
  classical
  have h : ∀ s : Finset J, eta_100 (assemble_subobjects f fun i => if i ∈ s then A i else ⊥) = ∑ j ∈ s, eta_100 (A j) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      have : (assemble_subobjects f fun i => (⊥ : M.Sub (τ i))) = ⊥ := le_bot_iff.1 fun x hx => mem_bot_of_empty_variables.2 <| funext fun i => by
        obtain ⟨p, rfl⟩ := hf.2 i
        exact congrFun (mem_bot_of_empty_variables.1 ((mem_coordinate_pullback_iff f).1 hx p.1)) p.2
      simp [this, bottom_weight_eq_zero]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, ← ih]
      convert assembled_restriction_bound hf A s hj
  simpa using h Finset.univ
end Blocks

section Hom
variable {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102)
  (hφ : ∀ A : M.Sub Unit, eta_100 (M := N) (φ.app Unit A) = eta_100 A)
include hφ

theorem exists_bounded_ratio_on_subspace (A : M.Sub ι) : eta_100 (M := N) (φ.app ι A) = eta_100 A := by
  classical
  have h : ∀ (s : Finset ι) (A : M.Sub ι), (∀ x ∈ A.1, ∀ i ∉ s, x i = 0) → eta_100 (M := N) (φ.app ι A) = eta_100 A := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro A hA
      have : A = ⊥ := le_bot_iff.1 fun x hx => mem_bot_of_empty_variables.2 (funext fun i => hA x hx i (by simp))
      rw [this, φ.app_bot, bottom_weight_eq_zero, bottom_weight_eq_zero]
    | insert j s _ ih =>
      intro A hA
      rw [weight_eq_map_add_inf_ker (complexity_select_option K fun _ : Unit => j) A, weight_eq_map_add_inf_ker (complexity_select_option K fun _ : Unit => j) (φ.app ι A), ← φ.map_polynomial_action, hφ,
        ← ih (A ⊓ _), φ.app_inf, φ.matrix_identity_2, φ.app_bot]
      intro x hx i hi
      by_cases hij : i = j
      · exact hij ▸ congrFun (mem_bot_of_empty_variables.1 (mem_selection_preimage_iff.1 hx.2)) ()
      · exact hA x hx.1 i (by simp [hi, hij])
  exact h Finset.univ A fun _ _ i hi => absurd (Finset.mem_univ i) hi

theorem app_finite_sup {J : Type} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j : M.Sub ι) = (⨆ j, φ.app ι (A j) : N.Sub ι) := by
  classical
  have hdir : Directed (· ≤ ·) fun s : Finset J => (s.sup A : M.Sub ι) :=
    Monotone.directed_le fun _ _ h => Finset.sup_mono h
  have h := CompleteValuedLattice.map_directed_sup (L := M.Sub ι) (L' := N.Sub ι) (f := φ.app ι) (fun _ _ h => φ.mono h)
    (C := 1) (fun x y _ => by simp only [val_eq_ratio_multiplier, exists_bounded_ratio_on_subspace φ hφ, one_mul, le_refl]) hdir
  have e : ∀ {L : Type} [CompleteLattice L] (B : J → L), ⨆ j, B j = ⨆ s : Finset J, s.sup B := fun B => by
    simp only [Finset.sup_eq_iSup]
    exact iSup_eq_iSup_finset B
  rw [e A, h, e fun j => φ.app ι (A j)]
  exact iSup_congr fun s => map_finset_sup (φ.app ι) s A
end Hom

end PolynomialMatrixAction
end weighted_atlas_transform
end Ari_102
