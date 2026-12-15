module
public import P.IndexedBasisTerm_M94211

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Corollaries_1.Curves_1 Finset

namespace iterated_partial_kernel_identity

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {ι : Type} [DecidableEq ι]
  {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)} (Y : GermEmbedding P)

theorem right_partial_left_coordinate_eq_zero (l : ι) (j : 𝓑.sta_100) (f : K) :
    Y.pd (.inr l) (algebraMap P.L Y.E (P.x (.inl j) f)) = 0 := by
  rw [Y.pd_algebra_map, P.partial_coordinate]
  simp

theorem partial_kernel_zero (l : ι) (j : 𝓑.sta_100) : Y.pd (.inr l) (Y.kernel (.inl j)) = 0 := by
  have hnum : Y.pd (.inr l) (∑ l', P.x (.inl j) (𝓑.dual l') • Y.y (𝓑.ω l')) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun l' _ => ?_
    rw [Algebra.smul_def, Derivation.leibniz, Y.partial_y_eq_zero, right_partial_left_coordinate_eq_zero, smul_zero, smul_zero, add_zero]
  have hden : Y.pd (.inr l) (Y.exists_bounded_homogeneous_reduction (.inl j)) = 0 := by
    rw [GermEmbedding.exists_bounded_homogeneous_reduction, map_sub, Y.partial_y_eq_zero, right_partial_left_coordinate_eq_zero, sub_zero]
  rw [GermEmbedding.kernel, Derivation.leibniz_div, hnum, hden, smul_zero, smul_zero, sub_zero, smul_zero]

theorem coordinate_derivative_scalar_product (p : 𝓑.sta_100 ⊕ ι) (c : P.L) (f : Y.E) :
    Y.pd p (c • f) = c • Y.pd p f + P.pd p c • f := by
  rw [Algebra.smul_def, Derivation.leibniz, Y.pd_algebra_map]
  simp only [smul_eq_mul, Algebra.smul_def]
  ring

theorem iterate_partial_smul_kernel (l : ι) (j : 𝓑.sta_100) (n : ℕ) (c : P.L) :
    (Y.pd (.inr l))^[n] (c • Y.kernel (.inl j)) = (P.pd (.inr l))^[n] c • Y.kernel (.inl j) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, coordinate_derivative_scalar_product, partial_kernel_zero, smul_zero, zero_add, ih]

theorem iterate_map_sum {A F : Type} [AddCommGroup A] [FunLike F A A] [AddMonoidHomClass F A A] (g : F) (n : ℕ) {α : Type} (s : Finset α) (f : α → A) :
    (⇑g)^[n] (∑ a ∈ s, f a) = ∑ a ∈ s, (⇑g)^[n] (f a) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_sum, ih]

theorem iterate_map_sub_1 {A F : Type} [AddCommGroup A] [FunLike F A A] [AddMonoidHomClass F A A] (g : F) (n : ℕ) (a b : A) :
    (⇑g)^[n] (a - b) = (⇑g)^[n] a - (⇑g)^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_sub, ih]

theorem pole_eq_reduction_inv (l : ι) (n : ℕ) : Y.coordinate_pow_mem_of_homogeneous_system l n = ((n.factorial : ℚ)⁻¹) •
    ((Y.pd (.inr l))^[n] (Y.kernel (.inr l)) -
      ∑ j, (P.pd (.inr l))^[n] (derivation_embedding_entry P l j) • Y.kernel (.inl j)) := by
  have h := iterate_map_sub_1 (Y.pd (.inr l)) n (Y.kernel (.inr l))
    (∑ j, derivation_embedding_entry P l j • Y.kernel (.inl j))
  have hs := iterate_map_sum (Y.pd (.inr l)) n Finset.univ
    (fun j => derivation_embedding_entry P l j • Y.kernel (.inl j))
  rw [GermEmbedding.coordinate_pow_mem_of_homogeneous_system, h, hs]
  simp only [iterate_partial_smul_kernel]

variable {Y} {e : ℕ} (Φ : DifferentialMatrixModel Y e)

theorem local_matrix_eq_of_mem {f : Y.E} (hf : f ∈ Φ.O) : Φ.exists_local_integral_matrix f = Φ.mat ⟨f, hf⟩ := by
  simp [DifferentialMatrixModel.exists_local_integral_matrix, hf]

theorem iterate_derivation_mem_1 (p : 𝓑.sta_100 ⊕ ι) (n : ℕ) {f : Y.E} (hf : f ∈ Φ.O) : (Y.pd p)^[n] f ∈ Φ.O := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (Φ.der_100 p f hf)

theorem matrix_iterate_partial (p : 𝓑.sta_100 ⊕ ι) (n : ℕ) {f : Y.E} (hf : f ∈ Φ.O) :
    Φ.exists_local_integral_matrix ((Y.pd p)^[n] f) = (Φ.exists_local_integral_matrix f).map (P.pd p)^[n] := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h : Φ.mat ⟨Y.pd p f, Φ.der_100 p f hf⟩ = (Φ.mat ⟨f, hf⟩).map (P.pd p) := Φ.matrix_entry_eq p ⟨f, hf⟩
    rw [Function.iterate_succ_apply, ih (Φ.der_100 p f hf), local_matrix_eq_of_mem Φ (Φ.der_100 p f hf), local_matrix_eq_of_mem Φ hf, h,
      Matrix.map_map]
    rfl

theorem matrix_of_sub {f g : Y.E} (hf : f ∈ Φ.O) (hg : g ∈ Φ.O) : Φ.exists_local_integral_matrix (f - g) = Φ.exists_local_integral_matrix f - Φ.exists_local_integral_matrix g := by
  rw [local_matrix_eq_of_mem Φ (sub_mem hf hg), local_matrix_eq_of_mem Φ hf, local_matrix_eq_of_mem Φ hg, ← map_sub]
  rfl

theorem local_integral_matrix_smul (c : P.L) {f : Y.E} (hf : f ∈ Φ.O) : Φ.exists_local_integral_matrix (c • f) = c • Φ.exists_local_integral_matrix f := by
  rw [local_matrix_eq_of_mem Φ (Subalgebra.smul_mem _ hf c), local_matrix_eq_of_mem Φ hf, ← map_smul]
  rfl

theorem matrix_of_sum {α : Type} (s : Finset α) (f : α → Y.E) (hf : ∀ a, f a ∈ Φ.O) :
    Φ.exists_local_integral_matrix (∑ a ∈ s, f a) = ∑ a ∈ s, Φ.exists_local_integral_matrix (f a) := by
  have h : (⟨∑ a ∈ s, f a, Subalgebra.sum_mem _ fun a _ => hf a⟩ : Φ.O) = ∑ a ∈ s, ⟨f a, hf a⟩ := by
    ext
    simp
  rw [local_matrix_eq_of_mem Φ (Subalgebra.sum_mem _ fun a _ => hf a), h, map_sum]
  simp only [local_matrix_eq_of_mem Φ (hf _)]

end iterated_partial_kernel_identity

open iterated_partial_kernel_identity in
theorem iterate_partial_kernel : iterated_partial_kernel_identity := by
  intro k K _ _ _ _ 𝓑 ι _ P Y e Φ l n
  have hK := Φ.adjoin_mem
  have hsum : ∀ j, (P.pd (.inr l))^[n] (derivation_embedding_entry P l j) • Y.kernel (.inl j) ∈ Φ.O :=
    fun j => Subalgebra.smul_mem _ (hK _) _
  rw [pole_eq_reduction_inv, ← Rat.cast_smul_eq_qsmul P.L, ← Rat.cast_smul_eq_qsmul P.L,
    local_integral_matrix_smul Φ _ (sub_mem (iterate_derivation_mem_1 Φ _ n (hK _)) (Subalgebra.sum_mem _ fun j _ => hsum j)),
    matrix_of_sub Φ (iterate_derivation_mem_1 Φ _ n (hK _)) (Subalgebra.sum_mem _ fun j _ => hsum j),
    matrix_iterate_partial Φ _ n (hK _), matrix_of_sum Φ _ _ hsum]
  simp only [local_integral_matrix_smul Φ _ (hK _)]

end w_arith.tower_pairing_criterion
