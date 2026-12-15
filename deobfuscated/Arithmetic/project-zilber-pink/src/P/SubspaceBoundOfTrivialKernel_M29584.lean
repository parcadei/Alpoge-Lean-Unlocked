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
  rw [← Finset.inf_univ_eq_iInf, mem_finset_inf_iff]; simp

theorem map_isup {J : Type} (t : Matrix κ ι K) (A : J → M.Sub ι) :
    int_102.Sub.map t (⨆ j, A j : M.Sub ι) = (⨆ j, (A j).map t : M.Sub κ) := Fin_101.map_isup t A

theorem eq_of_rank_le {A B : M.Sub ι} (h : A ≤ B) (h' : eta_100 B ≤ eta_100 A) : A = B := eq_of_le_of_rank_ge h h'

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
    exact (map_add_le_sup _ _ A).trans (sup_le (h j (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem subspace_bound_of_trivial_kernel {t : Matrix κ ι K} (ht : exi_108 t (⊥ : M.Sub κ) = ⊥) (A : M.Sub ι) :
    eta_100 (M := M) (A.map t) = eta_100 A := by
  rw [eq_comm, weight_eq_map_add_inf_ker t A, ht, inf_bot_eq, bottom_weight_eq_zero, add_zero]

theorem invertible_matrix_map_bot [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) : exi_108 t (⊥ : M.Sub ι) = ⊥ :=
  map_bot_of_left_inverse (Matrix.nonsing_inv_mul t (isUnit_iff_ne_zero.2 ht))

theorem comap_map_of_det_ne_zero [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.map t).exi_108 t = A := by
  rw [inf_comap_map_eq_sup, invertible_matrix_map_bot ht, sup_bot_eq]

theorem matrix_preimage_eq_map_inverse [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    A.exi_108 t = A.map t⁻¹ :=
  (map_eq_comap_of_inverse_2 (Matrix.nonsing_inv_mul t (isUnit_iff_ne_zero.2 ht))
    (Matrix.mul_nonsing_inv t (isUnit_iff_ne_zero.2 ht)) A).symm

theorem map_inverse_image_of_det_ne_zero [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.exi_108 t).map t = A := by
  rw [map_inf_preimage_eq, map_top_of_right_inverse (Matrix.mul_nonsing_inv t (isUnit_iff_ne_zero.2 ht)), top_inf_eq]

theorem ratio_multiplier_invariant {μ : Type} [Fintype μ] {J : Matrix μ κ K} {t : Matrix κ ι K}
    (ht : exi_108 t (⊥ : M.Sub κ) = ⊥) (blo_104 : exi_108 J (⊥ : M.Sub μ) = (⊤ : M.Sub ι).map t) (B : M.Sub κ) :
    eta_100 B = eta_100 (M := M) (B.map J) + eta_100 (M := M) (B.exi_108 t) := by
  rw [weight_eq_map_add_inf_ker J B, blo_104, inf_comm, ← map_inf_preimage_eq, subspace_bound_of_trivial_kernel ht]

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] (f : ∀ j, τ j → ι)

def assemble_subobjects (A : ∀ j, M.Sub (τ j)) : M.Sub ι := ⨅ j, (A j).exi_108 (complexity_select_option K (f j))

theorem mem_coordinate_pullback_iff {A : ∀ j, M.Sub (τ j)} {x} : x ∈ (assemble_subobjects f A).1 ↔ ∀ j, x ∘ f j ∈ (A j).1 :=
  mem_iinf_iff.trans (forall_congr' fun _ => mem_selection_preimage_iff)

theorem assemble_inf (A B : ∀ j, M.Sub (τ j)) :
    assemble_subobjects f A ⊓ assemble_subobjects f B = assemble_subobjects f fun j => A j ⊓ B j :=
  ext_apply_of_mem fun x => by simp only [mem_inf_iff_1, mem_coordinate_pullback_iff, forall_and]

theorem map_le_assemble_subobjects {t : Matrix ι κ K} {B : M.Sub κ} {A : ∀ j, M.Sub (τ j)}
    (h : ∀ j, B.map (t.submatrix (f j) id) ≤ A j) : B.map t ≤ assemble_subobjects f A := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_coordinate_pullback_iff _).2 fun j => ?_
  convert h j ⟨x, hx, rfl⟩ using 1
  funext k; simp [binary_map_apply_eq_sum]

variable {f} (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2)
include hf

omit [Fintype κ] in
theorem matrix_action_eq_sum_submatrix (t : Matrix κ ι K) (x : ι → M.W) :
    arithmeticAction_1 M.W t x = ∑ j, arithmeticAction_1 M.W (t.submatrix id (f j)) (x ∘ f j) := by
  funext k; simp only [binary_map_apply_eq_sum, Finset.sum_apply, Matrix.submatrix_apply, id, Function.comp_apply]
  rw [← (Equiv.ofBijective _ hf).sum_comp, Fintype.sum_sigma]
  rfl

theorem map_assemble_le {t : Matrix κ ι K} {A : ∀ j, M.Sub (τ j)} {B : M.Sub κ}
    (h : ∀ j, (A j).map (t.submatrix id (f j)) ≤ B) : (assemble_subobjects f A).map t ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [matrix_action_eq_sum_submatrix hf]
  exact B.1.sum_mem fun j _ => h j ⟨x ∘ f j, (mem_coordinate_pullback_iff _).1 hx j, rfl⟩

open Classical in
private theorem assembled_restriction_bound (A : ∀ j, M.Sub (τ j)) (s : Finset J) {j : J} (hj : j ∉ s) :
    eta_100 (assemble_subobjects f fun i => if i ∈ insert j s then A i else ⊥) =
      eta_100 (A j) + eta_100 (assemble_subobjects f fun i => if i ∈ s then A i else ⊥) := by
  have inj : ∀ {a b : J} {k : τ a} {l : τ b}, f a k = f b l → a = b ∧ HEq k l := fun e =>
    Sigma.mk.inj_iff.1 (hf.1 e)
  have sta_101 : ∀ i, i ≠ j → (if i ∈ insert j s then A i else ⊥) = (if i ∈ s then A i else ⊥) :=
    fun i hij => by simp [Finset.mem_insert, hij]
  have has_fderiv_at_im_of_has_deriv_at : (assemble_subobjects f fun i => if i ∈ insert j s then A i else ⊥).map (complexity_select_option K (f j)) = A j := by
    refine le_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [action_select_eq_comp]; simpa using (mem_coordinate_pullback_iff _).1 hx j
    let x : ι → M.W := fun i => if h : ∃ k, f j k = i then y h.choose else 0
    have xj : x ∘ f j = y := funext fun k => by
      have h : ∃ k', f j k' = f j k := ⟨k, rfl⟩
      simpa [x, h] using congrArg y (eq_of_heq (inj h.choose_spec).2)
    have x0 : ∀ i, i ≠ j → x ∘ f i = 0 := fun i hij => funext fun k => by
      simp only [x, Function.comp_apply, Pi.zero_apply, dite_eq_right_iff]
      exact fun ⟨_, e⟩ => absurd (inj e).1.symm hij
    refine mem_map_reindex_iff.2 ⟨x, (mem_coordinate_pullback_iff _).2 fun i => ?_, xj⟩
    rcases eq_or_ne i j with rfl | hij
    · simpa [xj] using hy
    · simp [x0 i hij]
  have exists_det_difference_representation : (assemble_subobjects f fun i => if i ∈ insert j s then A i else ⊥) ⊓ exi_108 (complexity_select_option K (f j)) ⊥ =
      assemble_subobjects f fun i => if i ∈ s then A i else ⊥ := by
    refine ext_apply_of_mem fun x => ?_
    simp only [mem_inf_iff_1, mem_coordinate_pullback_iff, mem_selection_preimage_iff, mem_bot_of_empty_variables]
    refine ⟨fun ⟨h, h0⟩ i => ?_, fun h => ⟨fun i => ?_, by simpa [hj] using h j⟩⟩ <;>
      rcases eq_or_ne i j with rfl | hij
    · simp [hj, h0]
    · exact sta_101 i hij ▸ h i
    · simp [show x ∘ f i = 0 by simpa [hj] using h i]
    · exact (sta_101 i hij).symm ▸ h i
  rw [weight_eq_map_add_inf_ker (complexity_select_option K (f j)), has_fderiv_at_im_of_has_deriv_at, exists_det_difference_representation]

theorem product_measure_eq_sum (A : ∀ j, M.Sub (τ j)) : eta_100 (assemble_subobjects f A) = ∑ j, eta_100 (A j) := by
  classical
  have key : ∀ s : Finset J, eta_100 (assemble_subobjects f fun i => if i ∈ s then A i else ⊥) = ∑ j ∈ s, eta_100 (A j) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      have h0 : (assemble_subobjects f fun i => if i ∈ (∅ : Finset J) then A i else ⊥) = ⊥ :=
        bot_unique fun x hx => mem_bot_of_empty_variables.2 <| funext fun i => by
          obtain ⟨⟨a, k⟩, rfl⟩ := hf.2 i
          simpa using congrFun ((mem_coordinate_pullback_iff _).1 hx a) k
      rw [h0, bottom_weight_eq_zero, Finset.sum_empty]
    | insert j s hj ih => rw [assembled_restriction_bound hf A s hj, ih, Finset.sum_insert hj]
  simpa using key Finset.univ
end Blocks

section Hom
variable {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102)
  (hφ : ∀ A : M.Sub Unit, eta_100 (M := N) (φ.app Unit A) = eta_100 A)
include hφ

theorem exists_bounded_ratio_on_subspace (A : M.Sub ι) : eta_100 (M := N) (φ.app ι A) = eta_100 A := by
  classical
  obtain ⟨Z, int_109⟩ : ∃ Z : Finset ι → M.Sub ι,
      ∀ s, Z s = (Finset.univ \ s).inf fun k => exi_108 (complexity_select_option K fun _ : Unit => k) ⊥ := ⟨_, fun _ => rfl⟩
  have key : ∀ s, eta_100 (M := N) (φ.app ι (A ⊓ Z s)) = eta_100 (A ⊓ Z s) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      have h0 : Z ∅ = ⊥ := by
        rw [int_109, Finset.sdiff_empty]
        exact bot_unique fun x hx => mem_bot_of_empty_variables.2 <| funext fun k =>
          congrFun (mem_bot_of_empty_variables.1 (mem_selection_preimage_iff.1 (mem_finset_inf_iff.1 hx k (Finset.mem_univ k)))) ()
      rw [h0, inf_bot_eq, φ.app_bot, bottom_weight_eq_zero, bottom_weight_eq_zero]
    | insert i s hi ih =>
      have hs : Finset.univ \ s = insert i (Finset.univ \ insert i s) := by
        ext k; by_cases hk : k = i <;> simp [hk, hi]
      have hY : A ⊓ Z (insert i s) ⊓ exi_108 (complexity_select_option K fun _ : Unit => i) ⊥ = A ⊓ Z s := by
        rw [int_109 s, hs, Finset.inf_insert, ← int_109, inf_comm (exi_108 _ _) (Z _), inf_assoc]
      calc eta_100 (M := N) (φ.app ι (A ⊓ Z (insert i s)))
          = eta_100 (M := N) (φ.app Unit ((A ⊓ Z (insert i s)).map (complexity_select_option K fun _ : Unit => i))) +
              eta_100 (M := N) (φ.app ι (A ⊓ Z (insert i s) ⊓ exi_108 (complexity_select_option K fun _ : Unit => i) ⊥)) := by
            rw [φ.map_polynomial_action, φ.app_inf (A ⊓ Z (insert i s)), φ.matrix_identity_2, φ.app_bot]; exact weight_eq_map_add_inf_ker _ _
        _ = eta_100 (A ⊓ Z (insert i s)) := by rw [hφ, hY, ih, ← hY, ← weight_eq_map_add_inf_ker]
  simpa [int_109] using key Finset.univ

theorem app_finite_sup {J : Type} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j : M.Sub ι) = (⨆ j, φ.app ι (A j) : N.Sub ι) :=
  Fin_101.is_measure_preserving.app_finite_sup (fun _ _ B => exists_bounded_ratio_on_subspace φ hφ B) A
end Hom

end PolynomialMatrixAction
end weighted_atlas_transform
end Ari_102
