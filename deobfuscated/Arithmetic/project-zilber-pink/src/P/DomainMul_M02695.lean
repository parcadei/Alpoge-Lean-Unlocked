module
public import P.ExistsAlgClosedValuationExtension_M10891
public import Mathlib
public import P.WeierstrassUniformizationPoint_M79713

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field
open Ari_102

section projective_valuation_matrix_condition
variable {R O : Type} [CommRing R] [CommRing O] [Algebra R O] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D R O) {m n n' p : Type}

theorem equivariant_domain_closed_under_addition (t u : Matrix m n O) : derivation_frame_base_change b (t + u) = derivation_frame_base_change b t + derivation_frame_base_change b u := by
  ext p q
  simp [derivation_frame_base_change, add_mul]

theorem domain_mul [Fintype n] (t : Matrix m n O) (u : Matrix n p O) : derivation_frame_base_change b (t * u) = derivation_frame_base_change b t * derivation_frame_base_change b u := by
  ext ⟨k, a⟩ ⟨j, c⟩
  simp only [derivation_frame_base_change, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul, map_sum, Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc]
  conv_lhs => rw [← b.sum_repr (u i j * b c)]
  rw [Finset.mul_sum, map_sum, Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem equivariant_domain_map_of_growth [DecidableEq m] : derivation_frame_base_change b (1 : Matrix m m O) = 1 := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [derivation_frame_base_change, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : k = i
  · subst h
    by_cases h2 : a = c
    · subst h2
      simp
    · simp [h2, Module.Basis.repr_self, Finsupp.single_apply, Ne.symm h2]
  · simp [h]

end projective_valuation_matrix_condition

section Integers
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  (ω : Module.Basis D ℤ (𝓞 L)) {m n : Type}

theorem base_change_mul_vec_injective [Fintype n] {t : Matrix m n (𝓞 L)} (ht : Function.Injective t.mulVec) :
    Function.Injective (derivation_frame_base_change ω t).mulVec := by
  have key : ∀ (x : n × D → ℤ) (p : m × D),
      (derivation_frame_base_change ω t).mulVec x p = ω.repr (t.mulVec (fun i => ∑ c, x (i, c) • ω c) p.1) p.2 := by
    intro x p
    simp only [Matrix.mulVec, dotProduct, derivation_frame_base_change, Fintype.sum_prod_type]
    rw [map_sum, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, map_sum, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  intro v w hvw
  have hV : (fun i => ∑ c, v (i, c) • ω c) = (fun i => ∑ c, w (i, c) • ω c) := by
    apply ht
    funext k
    apply ω.repr.injective
    ext a
    have h := congrFun hvw (k, a)
    rwa [key, key] at h
  funext ⟨i, c⟩
  have e : ∀ x : n × D → ℤ, ω.repr (∑ c', x (i, c') • ω c') c = x (i, c) := by
    intro x
    have hx := ω.repr_sum_self (fun c' => x (i, c'))
    first
    | exact congrFun hx c
    | exact DFunLike.congr_fun hx c
  rw [← e v, ← e w]
  exact congrArg (fun V => ω.repr (V i) c) hV

variable (b : Module.Basis D ℚ L) (hb : ∀ j, b j = (ω j : L))
include hb

theorem derivation_frame_map_cast (t : Matrix m n (𝓞 L)) : derivation_frame_base_change b (toF t) = (derivation_frame_base_change ω t).map (Int.cast : ℤ → ℚ) := by
  have h1 : ∀ x : 𝓞 L, (x : L) = ∑ e, ((ω.repr x e : ℤ) : ℚ) • b e := by
    intro x
    conv_lhs => rw [← ω.sum_repr x]
    simp [hb, Int.cast_smul_eq_zsmul]
  ext ⟨k, a⟩ ⟨i, c⟩
  have h2 : algebraMap (𝓞 L) L (t k i) * b c = ((t k i * ω c : 𝓞 L) : L) := by
    rw [hb]
    simp
  simp only [derivation_frame_base_change, toF, Matrix.map_apply]
  rw [h2, h1, b.repr_sum_self]

end Integers

end com_125.Field
