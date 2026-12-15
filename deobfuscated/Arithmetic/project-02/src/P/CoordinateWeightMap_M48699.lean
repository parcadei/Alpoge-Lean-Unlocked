module

public import P.SubspaceBoundOfTrivialKernel_M29584

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
namespace PolynomialGluing
open MetricCone Had_100 weighted_atlas_transform int_102.Sub Fin_101
variable {K : Type} [Field K] {M : Fin_101.{0} K} {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

def prime_coordinate_weight_1 (A : M.Sub ι) : ℝ := eta_100 (⊤ : M.Sub ι) - eta_100 A

theorem prime_coordinate_weight_antitone {A B : M.Sub ι} (h : A ≤ B) : prime_coordinate_weight_1 B ≤ prime_coordinate_weight_1 A := sub_le_sub_left (subspace_measure_strict_mono.monotone h) _

theorem coordinate_weight_map (t : Matrix κ ι K) (B : M.Sub κ) :
    prime_coordinate_weight_1 (M := M) (B.exi_108 t) = prime_coordinate_weight_1 B - prime_coordinate_weight_1 (M := M) (map t ⊤ ⊔ B) := by
  have h₁ := weight_eq_map_add_inf_ker t (⊤ : M.Sub ι)
  have h₂ := weight_eq_map_add_inf_ker (M := M) t (B.exi_108 t)
  have h₃ := weight_sup_add_weight_inf (M := M) (map t ⊤) B
  rw [top_inf_eq] at h₁
  rw [map_inf_preimage_eq, inf_eq_right.2 (monotone_setoid_comap t bot_le)] at h₂
  simp only [prime_coordinate_weight_1]
  linarith

theorem prime_weight_difference_bound_1 {t : Matrix κ ι K} {t' : Matrix κ' ι' K} {J : Matrix κ' κ K} {B : M.Sub κ} {B' : M.Sub κ'}
    (exists_theta_mem_mul_with_smul_identity : map J (⊤ : M.Sub κ) = ⊤) (ht : map J (map t (⊤ : M.Sub ι)) ≤ map t' ⊤) (hB : B.map J ≤ B') :
    prime_coordinate_weight_1 B' - prime_coordinate_weight_1 (M := M) (B'.exi_108 t') ≤ prime_coordinate_weight_1 B - prime_coordinate_weight_1 (M := M) (B.exi_108 t) := by
  have h₁ := coordinate_weight_map (M := M) J (map t' ⊤ ⊔ B')
  have h₂ : prime_coordinate_weight_1 (M := M) (exi_108 J (map t' ⊤ ⊔ B')) ≤ prime_coordinate_weight_1 (M := M) (map t ⊤ ⊔ B) :=
    prime_coordinate_weight_antitone (map_le_iff_le_comap_2.1 (by rw [int_102.Sub.subspace_correspondence_map_sup]; exact sup_le_sup ht hB))
  rw [exists_theta_mem_mul_with_smul_identity, top_sup_eq, prime_coordinate_weight_1.eq_1 ⊤, sub_self, sub_zero] at h₁
  rw [coordinate_weight_map, coordinate_weight_map t]
  linarith

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] {f : ∀ j, τ j → ι}

theorem weight_assemble_eq_sum (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2) (A : ∀ j, M.Sub (τ j)) :
    prime_coordinate_weight_1 (PolynomialMatrixAction.assemble_subobjects f A) = ∑ j, prime_coordinate_weight_1 (A j) := by
  have top : PolynomialMatrixAction.assemble_subobjects f (fun j => (⊤ : M.Sub (τ j))) = ⊤ :=
    top_unique fun _ _ => (PolynomialMatrixAction.mem_coordinate_pullback_iff f).2 fun _ => subfield_condition_top _
  simp only [prime_coordinate_weight_1, Finset.sum_sub_distrib]
  rw [← top, PolynomialMatrixAction.product_measure_eq_sum hf, PolynomialMatrixAction.product_measure_eq_sum hf]

theorem prime_weight_of_submodule_family (A : J → M.Sub ι) : prime_coordinate_weight_1 (M := M) (int_102.Sub.wei_100 A) = ∑ j, prime_coordinate_weight_1 (A j) := by
  have e : int_102.Sub.wei_100 A = PolynomialMatrixAction.assemble_subobjects (fun j i => (i, j)) A :=
    ext_apply_of_mem fun _ => mem_weighted_product_iff.trans (PolynomialMatrixAction.mem_coordinate_pullback_iff _).symm
  rw [e]
  exact weight_assemble_eq_sum ((Equiv.sigmaEquivProd J ι).trans (Equiv.prodComm J ι)).bijective A
end Blocks

theorem matrix_comparison_of_injective_family {L X V τ : Type} [Fintype L] [Fintype X] [Fintype V] [Fintype τ] [DecidableEq X] [DecidableEq τ]
    (E : L → M.Sub ι) (ℓ : X → V → L) (hℓ : ∀ x, Function.Injective (ℓ x)) (J : X → Matrix τ ι K)
    (S : X → Matrix ι τ K) (hS : ∀ x y, J x * S y = if x = y then 1 else 0) (B : X → V → M.Sub τ)
    (hB : ∀ x v, (E (ℓ x v)).map (J x) ≤ B x v) :
    ∑ x, (∑ v, prime_coordinate_weight_1 (B x v) - prime_coordinate_weight_1 (⨅ v, B x v)) ≤ ∑ l, prime_coordinate_weight_1 (E l) - prime_coordinate_weight_1 (⨅ l, E l) := by
  classical
  let 𝒥 : Matrix (τ × X × V) (ι × L) K := .of fun k m => if m.2 = ℓ k.2.1 k.2.2 then J k.2.1 k.1 m.1 else 0
  have h_loc_9574 (F : ι × L → M.W) (φ : X × V) :
      (fun j => arithmeticAction_1 M.W 𝒥 F (j, φ)) = arithmeticAction_1 M.W (J φ.1) fun i => F (i, ℓ φ.1 φ.2) := by
    funext j
    simp [𝒥, binary_map_apply_eq_sum, Fintype.sum_prod_type]
  have key := prime_weight_difference_bound_1 (M := M) (t := complexity_select_option K (Prod.fst : ι × L → ι))
    (t' := complexity_select_option K fun k : τ × X × V => (k.1, k.2.1)) (J := 𝒥) (B := int_102.Sub.wei_100 E)
    (B' := int_102.Sub.wei_100 fun φ : X × V => B φ.1 φ.2) ?_ ?_ ?_
  · have e : exi_108 (complexity_select_option K (Prod.fst : ι × L → ι)) (int_102.Sub.wei_100 E) = (⨅ l, E l : M.Sub ι) :=
      ext_apply_of_mem fun F => mem_selection_preimage_iff.trans (mem_weighted_product_iff.trans (PolynomialMatrixAction.mem_iinf_iff (x := F)).symm)
    have e' : exi_108 (complexity_select_option K fun k : τ × X × V => (k.1, k.2.1)) (int_102.Sub.wei_100 fun φ : X × V => B φ.1 φ.2) =
        int_102.Sub.wei_100 fun x => (⨅ v, B x v : M.Sub τ) := ext_apply_of_mem fun _ => by
      simp only [mem_selection_preimage_iff, mem_weighted_product_iff, PolynomialMatrixAction.mem_iinf_iff, Prod.forall]
      rfl
    rwa [e, e', prime_weight_of_submodule_family, prime_weight_of_submodule_family, prime_weight_of_submodule_family, Fintype.sum_prod_type, ← Finset.sum_sub_distrib] at key
  · refine map_top_of_right_inverse (s := .of fun m k => if m.2 = ℓ k.2.1 k.2.2 then S k.2.1 m.1 k.1 else 0) ?_
    ext ⟨j, x, v⟩ ⟨j', x', v'⟩
    have h := congrFun (congrFun (hS x x') j) j'
    rw [Matrix.mul_apply] at h
    simp only [𝒥, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, h]
    by_cases hx : x = x'
    · subst hx
      simp [(hℓ x).eq_iff, Matrix.one_apply, and_comm, ite_and, @eq_comm _ v']
    · simp [hx]
  · rintro _ ⟨_, ⟨F, -, rfl⟩, rfl⟩
    refine mem_map_reindex_iff.2 ⟨fun k => arithmeticAction_1 M.W (J k.2) F k.1, subfield_condition_top _, funext fun k => ?_⟩
    rw [action_select_eq_comp]
    exact (congrFun (h_loc_9574 (F ∘ Prod.fst) k.2) k.1).symm
  · rintro _ ⟨F, hF, rfl⟩
    exact mem_weighted_product_iff.2 fun φ => h_loc_9574 F φ ▸ hB φ.1 φ.2 ⟨_, mem_weighted_product_iff.1 hF _, rfl⟩

end PolynomialGluing
end Ari_102.PrimeLocalAnalysis
