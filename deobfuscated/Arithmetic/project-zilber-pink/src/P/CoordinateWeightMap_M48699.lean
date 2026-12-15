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

theorem prime_coordinate_weight_antitone {A B : M.Sub ι} (h : A ≤ B) : prime_coordinate_weight_1 B ≤ prime_coordinate_weight_1 A :=
  sub_le_sub_left (Fin_101.subspace_measure_strict_mono.monotone h) _

theorem coordinate_weight_map (t : Matrix κ ι K) (B : M.Sub κ) :
    prime_coordinate_weight_1 (M := M) (B.exi_108 t) = prime_coordinate_weight_1 B - prime_coordinate_weight_1 (M := M) (map t ⊤ ⊔ B) := by
  have h := congrArg ENNReal.toReal (M.rel_map t ⊤ B)
  rw [Fin_101.rel_to_real_eq_sub, Fin_101.rel_to_real_eq_sub] at h
  simp only [Con_101.rel, val_eq_ratio_multiplier, inf_of_le_right (le_sup_right : B ≤ map t ⊤ ⊔ B), top_inf_eq] at h
  simp only [prime_coordinate_weight_1]
  linarith

private theorem coordinate_weight_map_le (J : Matrix κ' κ K) (exists_theta_mem_mul_with_smul_identity : map J (⊤ : M.Sub κ) = ⊤) (C : M.Sub κ) :
    prime_coordinate_weight_1 (C.map J) ≤ prime_coordinate_weight_1 C := by
  have h1 := Fin_101.weight_eq_map_add_inf_ker J (⊤ : M.Sub κ)
  have h2 := Fin_101.weight_eq_map_add_inf_ker J C
  have h3 := Fin_101.subspace_measure_strict_mono.monotone (inf_le_inf_right (int_102.Sub.exi_108 J (⊥ : M.Sub κ')) (le_top (a := C)))
  rw [exists_theta_mem_mul_with_smul_identity] at h1
  simp only [prime_coordinate_weight_1]
  linarith

theorem prime_weight_difference_bound_1 {t : Matrix κ ι K} {t' : Matrix κ' ι' K} {J : Matrix κ' κ K} {B : M.Sub κ} {B' : M.Sub κ'}
    (exists_theta_mem_mul_with_smul_identity : map J (⊤ : M.Sub κ) = ⊤) (ht : map J (map t (⊤ : M.Sub ι)) ≤ map t' ⊤) (hB : B.map J ≤ B') :
    prime_coordinate_weight_1 B' - prime_coordinate_weight_1 (M := M) (B'.exi_108 t') ≤ prime_coordinate_weight_1 B - prime_coordinate_weight_1 (M := M) (B.exi_108 t) := by
  have hC : map J (map t ⊤ ⊔ B) ≤ map t' ⊤ ⊔ B' := by
    rw [int_102.Sub.subspace_correspondence_map_sup]
    exact sup_le_sup ht hB
  have := (prime_coordinate_weight_antitone hC).trans (coordinate_weight_map_le J exists_theta_mem_mul_with_smul_identity _)
  rw [coordinate_weight_map t B, coordinate_weight_map t' B']
  linarith

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] {f : ∀ j, τ j → ι}

theorem weight_assemble_eq_sum (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2) (A : ∀ j, M.Sub (τ j)) :
    prime_coordinate_weight_1 (PolynomialMatrixAction.assemble_subobjects f A) = ∑ j, prime_coordinate_weight_1 (A j) := by
  have htop : PolynomialMatrixAction.assemble_subobjects f (fun j => (⊤ : M.Sub (τ j))) = ⊤ := by
    simp only [PolynomialMatrixAction.assemble_subobjects, int_102.Sub.matrix_comap_top, iInf_top]
  have h := PolynomialMatrixAction.product_measure_eq_sum hf fun j => (⊤ : M.Sub (τ j))
  rw [htop] at h
  simp only [prime_coordinate_weight_1, Finset.sum_sub_distrib, h, PolynomialMatrixAction.product_measure_eq_sum hf A]

theorem prime_weight_of_submodule_family (A : J → M.Sub ι) : prime_coordinate_weight_1 (M := M) (int_102.Sub.wei_100 A) = ∑ j, prime_coordinate_weight_1 (A j) := by
  simp only [prime_coordinate_weight_1, Fin_101.product_dimension_eq_sum, Finset.sum_sub_distrib, Fin_101.rank_top_eq_card, Fintype.card_prod, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  push_cast
  ring
end Blocks

theorem matrix_comparison_of_injective_family {L X V τ : Type} [Fintype L] [Fintype X] [Fintype V] [Fintype τ] [DecidableEq X] [DecidableEq τ]
    (E : L → M.Sub ι) (ℓ : X → V → L) (hℓ : ∀ x, Function.Injective (ℓ x)) (J : X → Matrix τ ι K)
    (S : X → Matrix ι τ K) (hS : ∀ x y, J x * S y = if x = y then 1 else 0) (B : X → V → M.Sub τ)
    (hB : ∀ x v, (E (ℓ x v)).map (J x) ≤ B x v) :
    ∑ x, (∑ v, prime_coordinate_weight_1 (B x v) - prime_coordinate_weight_1 (⨅ v, B x v)) ≤ ∑ l, prime_coordinate_weight_1 (E l) - prime_coordinate_weight_1 (⨅ l, E l) := by
  classical
  let J' : Matrix ((τ × V) × X) (ι × L) K :=
    Matrix.of fun q p => if p.2 = ℓ q.2 q.1.2 then J q.2 q.1.1 p.1 else 0
  let S' : Matrix (ι × L) ((τ × V) × X) K :=
    Matrix.of fun p q => if p.2 = ℓ q.2 q.1.2 then S q.2 p.1 q.1.1 else 0
  have hJ' : ∀ z s v x,
      arithmeticAction_1 M.W J' z ((s, v), x) = arithmeticAction_1 M.W (J x) (fun i => z (i, ℓ x v)) s := by
    intro z s v x
    simp only [binary_map_apply_eq_sum, J', Matrix.of_apply, Fintype.sum_prod_type, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have h_loc_8545 : J' * S' = 1 := by
    ext ⟨⟨s, v⟩, x⟩ ⟨⟨s', v'⟩, x'⟩
    simp only [J', S', Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, mul_ite, zero_mul,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [← Matrix.mul_apply, hS, Matrix.one_apply]
    by_cases hx : x = x'
    · subst hx
      simp only [ite_true, (hℓ x).eq_iff, Matrix.one_apply, Prod.mk.injEq, and_true]
      split_ifs <;> simp_all
    · simp [hx]
  have exists_theta_mem_mul_with_smul_identity : map J' (⊤ : M.Sub (ι × L)) = ⊤ :=
    top_unique (int_102.Sub.le_iff_pointwise.2 fun y _ => ⟨arithmeticAction_1 M.W S' y, trivial, by rw [matrix_action_comp_1, h_loc_8545, one_matrix_action]⟩)
  have ht : map J' (map (complexity_select_option K Prod.fst) (⊤ : M.Sub ι)) ≤ map (complexity_select_option K fun q : (τ × V) × X => (q.1.1, q.2)) ⊤ := by
    rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
    refine ⟨fun p => arithmeticAction_1 M.W (J p.2) w p.1, trivial, funext fun ⟨⟨s, v⟩, x⟩ => ?_⟩
    simp only [action_select_eq_comp, hJ', Function.comp_apply]
  have hB' : (int_102.Sub.wei_100 E).map J' ≤ int_102.Sub.wei_100 fun x => int_102.Sub.wei_100 (B x) := by
    rintro _ ⟨z, hz, rfl⟩
    refine int_102.Sub.mem_weighted_product_iff.2 fun x => int_102.Sub.mem_weighted_product_iff.2 fun v => ?_
    have := int_102.Sub.le_iff_pointwise.1 (hB x v) ⟨_, int_102.Sub.mem_weighted_product_iff.1 hz (ℓ x v), rfl⟩
    simpa only [hJ'] using this
  have h1 : (int_102.Sub.wei_100 E).exi_108 (complexity_select_option K Prod.fst) = ⨅ l, E l := int_102.Sub.ext fun z => by
    simp only [int_102.Sub.mem_selection_preimage_iff, int_102.Sub.mem_weighted_product_iff, PolynomialMatrixAction.mem_iinf_iff, Function.comp_apply]
  have h2 : (int_102.Sub.wei_100 fun x => int_102.Sub.wei_100 (B x)).exi_108 (complexity_select_option K fun q : (τ × V) × X => (q.1.1, q.2)) =
      int_102.Sub.wei_100 fun x => ⨅ v, B x v := int_102.Sub.ext fun z => by
    simp only [int_102.Sub.mem_selection_preimage_iff, int_102.Sub.mem_weighted_product_iff, PolynomialMatrixAction.mem_iinf_iff, Function.comp_apply]
  have key := prime_weight_difference_bound_1 exists_theta_mem_mul_with_smul_identity ht hB'
  rw [h1, h2] at key
  simp only [prime_weight_of_submodule_family] at key
  rw [Finset.sum_sub_distrib]
  linarith

end PolynomialGluing
end Ari_102.PrimeLocalAnalysis
