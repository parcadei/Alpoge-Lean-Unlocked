import P.LatticeProductComparison_M42318

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace SubmoduleVolume

private theorem vanishing_on_transcendental_line {n : ℕ} {X : Type} (U : BoundaryClosedFlags X (n + 1)) (L : Space_1 (n + 1) × Space_1 (n + 1))
    (s : Space_1 1) : MvPolynomial.eval s (U.exists_branched_fibers_and_pullback L).Δ = MvPolynomial.eval (L.1 + s 0 • L.2) U.Δ := by
  simp only [BoundaryClosedFlags.exists_branched_fibers_and_pullback, MvPolynomial.aeval_eq_bind₁]
  rw [← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
  simp only [RingHom.coe_coe]
  rw [MvPolynomial.aeval_bind₁]
  congr 2
  funext i
  simp [mul_comm]

private theorem ext_of_eval_eq {n : ℕ} {X : Type} {U V : BoundaryClosedFlags X n} (h₁ : U.Ω = V.Ω) (h₂ : U.p = V.p)
    (h₃ : ∀ z, MvPolynomial.eval z U.Δ = MvPolynomial.eval z V.Δ) : U = V := by
  cases U
  cases V
  simp only [BoundaryClosedFlags.mk.injEq]
  exact ⟨h₁, h₂, MvPolynomial.funext h₃⟩

private theorem zero_add_coord_smul_one (z : Space_1 1) : (0 : Space_1 1) + z 0 • (1 : Space_1 1) = z := by
  funext i
  simp [Subsingleton.elim i 0]

theorem pullback_identity_flag (X : Type) (C : BoundaryClosedFlags X 1) : C.exists_branched_fibers_and_pullback (0, 1) = C := by
  refine ext_of_eval_eq ?_ ?_ fun z => ?_
  · ext x
    exact ⟨fun h => h.1, fun h => ⟨h, (zero_add_coord_smul_one (C.p x)).symm⟩⟩
  · funext x i
    exact congrArg (C.p x) (Subsingleton.elim _ _)
  · rw [vanishing_on_transcendental_line, zero_add_coord_smul_one]

theorem pullback_affine_flag {n : ℕ} (X : Type) (U : BoundaryClosedFlags X (n + 2)) (a : Space_1 (n + 2)) (L : Space_1 (n + 1) × Space_1 (n + 1)) :
    (U.slice a).exists_branched_fibers_and_pullback L =
      U.exists_branched_fibers_and_pullback (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * L.1 i) L.1, Fin.cons (∑ i, a (Fin.succ i) * L.2 i) L.2) := by
  refine ext_of_eval_eq ?_ rfl fun z => ?_
  · ext x
    have e := lattice_comparison_add_smul a L.1 L.2 (U.p x (Fin.last (n + 1)))
    constructor
    · rintro ⟨h₁, h₂⟩
      obtain ⟨h₃, h₄⟩ := (mem_slice_iff U a x).1 h₁
      exact ⟨h₃, (h₄.symm.trans (congrArg (lattice_product_comparison a) h₂)).trans e⟩
    · rintro ⟨h₁, h₂⟩
      have h₃ : U.p x = lattice_product_comparison a (L.1 + U.p x (Fin.last (n + 1)) • L.2) := h₂.trans e.symm
      have h₄ : (U.slice a).p x = L.1 + U.p x (Fin.last (n + 1)) • L.2 :=
        (congrArg Fin.tail h₃).trans (tail_affine_embedding _ _)
      exact ⟨(mem_slice_iff U a x).2 ⟨h₁, by rw [h₄, ← h₃]⟩, h₄⟩
  · rw [vanishing_on_transcendental_line, vanishing_on_transcendental_line, eval_slice_discriminant, lattice_comparison_add_smul]
    rfl

end SubmoduleVolume

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
