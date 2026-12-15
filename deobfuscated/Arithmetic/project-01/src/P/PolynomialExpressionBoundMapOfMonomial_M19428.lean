import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6.C
open scoped TensorProduct
noncomputable section

structure DualDerivationBasis {T : Type} [CommRing T] (H : Set T) where
  f : T →+ T
  mul : ∀ a b, f (a * b) = a * f b + b * f a
  kill : ∀ c ∈ H, f c = 0

section ring
variable {T I : Type} [CommRing T] {H : Set T}

def det_scaled_evaluations_eq_smul (D : I → DualDerivationBasis H) (l : List I) (g : T) : T := l.foldr (fun i x => (D i).f x) g
@[simp] theorem iterated_derivation_nil_2 (D : I → DualDerivationBasis H) (g : T) : det_scaled_evaluations_eq_smul D [] g = g := rfl
@[simp] theorem iterated_derivation_cons_4 (D : I → DualDerivationBasis H) (i : I) (l : List I) (g : T) : det_scaled_evaluations_eq_smul D (i :: l) g = (D i).f (det_scaled_evaluations_eq_smul D l g) := rfl
theorem iterated_derivation_append (D : I → DualDerivationBasis H) (l l' : List I) (g : T) : det_scaled_evaluations_eq_smul D (l ++ l') g = det_scaled_evaluations_eq_smul D l (det_scaled_evaluations_eq_smul D l' g) := List.foldr_append
theorem linear_coeff_vector_map {J : Type} {H' : Set T} (D : I → DualDerivationBasis H) (D' : J → DualDerivationBasis H') (φ : I → J) (h : ∀ i, (D' (φ i)).f = (D i).f)
    (l : List I) (g : T) : det_scaled_evaluations_eq_smul D' (l.map φ) g = det_scaled_evaluations_eq_smul D l g := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih, h]
theorem DualDerivationBasis.tendsto_of_flat_valuation_transfer (δ : DualDerivationBasis H) : δ.f 1 = 0 := by
  have := δ.mul 1 1
  simpa using this
theorem DualDerivationBasis.expansion_const_mul (δ : DualDerivationBasis H) {c : T} (hc : δ.f c = 0) (a : T) : δ.f (c * a) = c * δ.f a := by
  rw [δ.mul, hc, mul_zero, add_zero]
def DualDerivationBasis.to (δ : DualDerivationBasis H) {H' : Set T} (h : ∀ c ∈ H', δ.f c = 0) : DualDerivationBasis H' := ⟨δ.f, δ.mul, h⟩
def DualDerivationBasis.exists_integral_commutator_expansion (δ ε : DualDerivationBasis H) : DualDerivationBasis H where
  f := δ.f.comp ε.f - ε.f.comp δ.f
  mul a b := by simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, δ.mul, ε.mul, map_add]; ring
  kill c hc := by simp [δ.kill c hc, ε.kill c hc]

def con_101 (D : I → DualDerivationBasis H) (N : Ideal T) : Ideal T where
  carrier := {P | P ∈ N ∧ ∀ i, (D i).f P ∈ N}
  add_mem' h h' := ⟨N.add_mem h.1 h'.1, fun i => by rw [map_add]; exact N.add_mem (h.2 i) (h'.2 i)⟩
  zero_mem' := ⟨N.zero_mem, fun i => by simp⟩
  smul_mem' c P h := ⟨N.smul_mem c h.1, fun i => by
    rw [smul_eq_mul, (D i).mul]; exact N.add_mem (N.mul_mem_left _ (h.2 i)) (N.mul_mem_right _ h.1)⟩
def exists_glued_residue_data (D : I → DualDerivationBasis H) (m : Ideal T) : ℕ → Ideal T
  | 0 => m
  | j + 1 => con_101 D (exists_glued_residue_data D m j)
def cartier_image_condition (T : Type) [CommRing T] : Prop := ∀ n : ℕ, n ≠ 0 → IsUnit (n : T)
def ring_prime_ideal_condition (T : Type) [CommRing T] (t : ℕ) : Prop := ∃ d : Ideal T → ℕ, (∀ p, p.IsPrime → d p ≤ t) ∧
  ∀ p q, p.IsPrime → q.IsPrime → p < q → d q < d p
end ring

section field
variable {E : Type} [Field E]
def Bou_100 (H : Set E) (j : ℕ) {ι : Type} [Fintype ι] (a r : ι → E) : Prop :=
  ∀ l : List (DualDerivationBasis H), l.length ≤ j → ∑ i, r i * det_scaled_evaluations_eq_smul id l (a i) = 0
def DifferentialComparisonFamily (H : Set E) (A : ℕ → Set E) (β : ℕ) : Prop :=
  ∀ (n q : ℕ) (a r : Fin q → E), (∀ i, a i ∈ A n) → Bou_100 H (β * n) a r → ∀ j, Bou_100 H j a r
def filtered_set_condition (H : Set E) (A : ℕ → Set E) (G : Set E) (β : ℕ) : Prop := ∃ c, ∀ n j, j + c ≤ β * n → ∀ g ∈ G,
  ∃ (q : ℕ) (a r : Fin q → E), (∀ i, a i ∈ A n) ∧ Bou_100 H j (Fin.cons g a : Fin (q + 1) → E) (Fin.cons 1 r)
abbrev BoundedProductRing (κ E : Type) [Field κ] [Field E] [Algebra κ E] : Set E := Set.range (algebraMap κ E)
def subgroup_set_condition (K : Set E) (A : ℕ → Set E) (β : ℕ) : Set E := {g | ∀ H, K ⊆ H → DifferentialComparisonFamily H A β → ∀ δ : DualDerivationBasis H, δ.f g = 0}
structure GradedFractionGenerators (κ : Type) [Field κ] [Algebra κ E] (A : ℕ → Set E) : Prop where
  one : ∀ n, 1 ∈ A n
  mul : ∀ n m a b, a ∈ A n → b ∈ A m → a * b ∈ A (n + m)
  gen : ∀ g : E, ∃ n, ∃ b ∈ Submodule.span κ (A n), b ≠ 0 ∧ g * b ∈ Submodule.span κ (A n)
end field

section tensor
variable {κ E : Type} (L : Type) [Field κ] [Field E] [Field L] [Algebra κ E] [Algebra κ L] {H : Set E}
def DualDerivationBasis.polynomial_expression_bound_map_of_monomials (h : BoundedProductRing κ E ⊆ H) (δ : DualDerivationBasis H) : E →ₗ[κ] E where
  toFun := δ.f
  map_add' := map_add δ.f
  map_smul' c a := by simp only [Algebra.smul_def, RingHom.id_apply]; exact δ.expansion_const_mul (δ.kill _ (h ⟨c, rfl⟩)) a
def uniform_points_of_dehomogenization_2 (h : BoundedProductRing κ E ⊆ H) (δ : DualDerivationBasis H) : DualDerivationBasis (∅ : Set (E ⊗[κ] L)) where
  f := ((δ.polynomial_expression_bound_map_of_monomials h).rTensor L).toAddMonoidHom
  mul a b := by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a a' h1 h2 => simp only [add_mul, map_add, h1, h2]; ring
    | tmul r g =>
      induction b using TensorProduct.induction_on with
      | zero => simp
      | add b b' h1 h2 => simp only [mul_add, map_add, h1, h2]; ring
      | tmul r' g' =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.toAddMonoidHom_coe, LinearMap.rTensor_tmul]
        show δ.f (r * r') ⊗ₜ[κ] (g * g') = (r * δ.f r') ⊗ₜ[κ] (g * g') + (r' * δ.f r) ⊗ₜ[κ] (g' * g)
        rw [δ.mul, TensorProduct.add_tmul, mul_comm g' g]
  kill _ h := h.elim
@[simp] theorem tensor_derivation_tmul (h : BoundedProductRing κ E ⊆ H) (δ : DualDerivationBasis H) (r : E) (g : L) : (uniform_points_of_dehomogenization_2 L h δ).f (r ⊗ₜ[κ] g) = δ.f r ⊗ₜ[κ] g := rfl
variable {L}
def ev (F : Type) [Field F] [Algebra κ F] [Algebra F E] [IsScalarTower κ F E] (w : L →ₐ[κ] E) : F ⊗[κ] L →ₐ[F] E :=
  Algebra.TensorProduct.lift (Algebra.ofId F E) w fun _ _ => Commute.all _ _
@[simp] theorem ev_tmul (F : Type) [Field F] [Algebra κ F] [Algebra F E] [IsScalarTower κ F E] (w : L →ₐ[κ] E) (r : F)
    (g : L) : ev F w (r ⊗ₜ[κ] g) = algebraMap F E r * w g := rfl
def tendsto_diagonal_of_uniform (h : BoundedProductRing κ E ⊆ H) (w : L →ₐ[κ] E) (j : ℕ) : Ideal (E ⊗[κ] L) := exists_glued_residue_data (uniform_points_of_dehomogenization_2 L h) (RingHom.ker (ev E w)) j
def V (κ E : Type) [Field κ] [Field E] [Algebra κ E] [Algebra κ L] (A : Set L) : Submodule E (E ⊗[κ] L) :=
  Submodule.span E ((fun a => (1 : E) ⊗ₜ[κ] a) '' A)
def polynomial_sum_range_bound (w : L →ₐ[κ] E) (A : ℕ → Set L) (s : ℕ) : Ideal (E ⊗[κ] L) :=
  Ideal.span {P | ∃ n, P ∈ V κ E (A n) ∧ P ∈ tendsto_diagonal_of_uniform subset_rfl w (s * n)}
def up (F E : Type) [Field F] [Field E] [Algebra κ F] [Algebra κ E] [Algebra F E] [IsScalarTower κ F E] :
    F ⊗[κ] L →ₐ[F] E ⊗[κ] L := Algebra.TensorProduct.map (Algebra.ofId F E) (AlgHom.id κ L)
@[simp] theorem up_tmul (F : Type) [Field F] [Algebra κ F] [Algebra F E] [IsScalarTower κ F E] (r : F) (g : L) :
    up F E (r ⊗ₜ[κ] g) = algebraMap F E r ⊗ₜ[κ] g := rfl
end tensor

end
end ValuedFieldExtensions_6.C
