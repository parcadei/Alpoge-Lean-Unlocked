import P.ExistsBoundedConjugateCocharacter_M13579

noncomputable section
namespace w_arith.UniformTestBounds.AdjoinBasis
open TensorProduct

variable {K L : Type} [Field K] [Field L] [Algebra K L]

section
variable (R R' : Subring K) [Algebra R R'] (hR : ∀ a : R, (algebraMap R R' a : K) = a)
include hR

omit hR in
theorem coe_generated_inclusion {s t : Set L} (hst : gen R s ≤ gen R t) (x : gen R s) : (generated_measure_inclusion hst x : L) = x := by
  show ((Subring.inclusion hst x : gen R t) : L) = x
  simp

theorem map_conjugate_cocharacter {s t : Set L} (hst : gen R s ≤ gen R t) (x : R' ⊗[R] gen R s) :
    exists_bounded_conjugate_cocharacter R R' hR t (Algebra.TensorProduct.map (AlgHom.id R R') (generated_measure_inclusion (R := R) hst) x) = exists_bounded_conjugate_cocharacter R R' hR s x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a y =>
    rw [Algebra.TensorProduct.map_tmul, scalar_extension_tmul, scalar_extension_tmul, AlgHom.id_apply, coe_generated_inclusion]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem point_degree_of_localization {s t : Set L} (hst : gen R s ≤ gen R t) (h : point_set_degree_condition R R' hR s) {g : L} (hg : g ∈ gen R s)
    (hg0 : g ≠ 0) (hinv : g⁻¹ ∈ gen R t) (hl : ∀ y ∈ gen R t, ∃ n : ℕ, g ^ n * y ∈ gen R s) :
    point_set_degree_condition R R' hR t := by
  let ι := Algebra.TensorProduct.map (AlgHom.id R R') (generated_measure_inclusion (R := R) hst)
  have hι : ∀ x, exists_bounded_conjugate_cocharacter R R' hR t (ι x) = exists_bounded_conjugate_cocharacter R R' hR s x := map_conjugate_cocharacter R R' hR hst
  let G : gen R s := ⟨g, hg⟩
  let u := Algebra.TensorProduct.includeRight (R := R) (A := R') (generated_measure_inclusion (R := R) hst G)
  have hu : ι (Algebra.TensorProduct.includeRight G) = u := by
    simp only [ι, u, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul, map_one]
  have key : ∀ x, ∃ (n : ℕ) (y : R' ⊗[R] gen R s), u ^ n * x = ι y := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | tmul a y =>
      obtain ⟨n, hn⟩ := hl y y.2
      refine ⟨n, a ⊗ₜ ⟨_, hn⟩, ?_⟩
      simp only [u, ι, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_pow, one_pow,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      congr 1
    | add x y hx hy =>
      obtain ⟨n₁, y₁, e₁⟩ := hx; obtain ⟨n₂, y₂, e₂⟩ := hy
      refine ⟨n₁ + n₂, (Algebra.TensorProduct.includeRight G) ^ n₂ * y₁ +
        (Algebra.TensorProduct.includeRight G) ^ n₁ * y₂, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, hu, ← e₁, ← e₂, pow_add, mul_add]
      congr 1 <;> ac_rfl
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨n, y, e⟩ := key x
  have hy : y = 0 := by
    refine (injective_iff_map_eq_zero _).1 h y ?_
    rw [← hι, ← e, map_mul, hx, mul_zero]
  rw [hy, map_zero] at e
  have eva_110 : IsUnit u := by
    refine IsUnit.of_mul_eq_one (Algebra.TensorProduct.includeRight (R := R) (A := R') ⟨g⁻¹, hinv⟩) ?_
    rw [← map_mul, ← map_one (Algebra.TensorProduct.includeRight (R := R) (A := R'))]
    congr 1
    exact Subtype.ext (by simp only [Subring.coe_mul, coe_generated_inclusion, Subring.coe_one]; exact mul_inv_cancel₀ hg0)
  exact (eva_110.pow n).mul_right_eq_zero.1 e

end
end w_arith.UniformTestBounds.AdjoinBasis
