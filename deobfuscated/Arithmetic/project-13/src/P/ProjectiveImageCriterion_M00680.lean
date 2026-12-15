import P.ProjectivePointFieldCondition_M65388
import P.FieldValuedPoint_M74411

section

noncomputable section
namespace w_arith.V.ValuationIntegralityCriterion
open NumberFieldPolynomials_2 AbcStatement_1 NumberField Height MvPolynomial Module

structure System : Type 1 where
  σ : Type
  ν : Type
  B : Type
  [h_arg_4229 : Fintype σ]
  [h_arg_6729 : DecidableEq σ]
  [h_arg_4430 : Fintype ν]
  [h_arg_12113 : DecidableEq ν]
  [h_arg_7243 : Fintype B]
  [h_arg_11370 : DecidableEq B]
  β : σ ⊕ ν → B
  ρ : ν → MvPolynomial (σ ⊕ ν) ℤ
  homogeneous : ∀ i, ∃ k : B → ℕ, (ρ i).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k

attribute [instance] System.h_arg_4229 System.h_arg_6729 System.h_arg_4430 System.h_arg_12113 System.h_arg_7243
    System.h_arg_11370

namespace System
variable (S : System)

abbrev IndependentTriple (lead : S.B → S.σ) : Type := {s : S.σ // lead (S.β (.inl s)) ≠ s}

structure ProjectiveImageCriterion (lead : S.B → S.σ) : Type 1 where
  P : Pair
  X : S.σ ⊕ S.ν → P.K
  zero : ∀ i, aeval X (S.ρ i) = 0
  jacobian : (Matrix.of fun i j => aeval X (pderiv (.inr j) (S.ρ i))).det ≠ 0
  lead_mul_upper_triangular : ∀ s, X (.inl (lead (S.β (.inl s)))) = 1
  coordinate_inl_eq_ratio : ∀ b, P.x b = 1 ∨ ∃ l, P.x b = X l
  coord : ∀ l, X l = 0 ∨ ∃ b, P.x b = X l
  free : Fin P.n ≃ S.IndependentTriple lead
  dual : ∀ j s, P.aev_100 j (X (.inl s)) = if (free j).1 = s then 1 else 0

def ProjectiveImageCriterion.gen {S : System} {lead : S.B → S.σ} (M : S.ProjectiveImageCriterion lead) (l : S.σ ⊕ S.ν) :
    Algebra.adjoin ℚ (Set.range M.X) :=
  ⟨M.X l, Algebra.subset_adjoin (Set.mem_range_self l)⟩

end System

open System

end w_arith.V.ValuationIntegralityCriterion
