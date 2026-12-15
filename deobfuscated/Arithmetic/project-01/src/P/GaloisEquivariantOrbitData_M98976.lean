import P.EtaleSolution_M10272
import P.AbelianUniformizationCondition_M17225

namespace is_dependent_over_set

open CategoryTheory AlgebraicGeometry MvPolynomial int_106 PairedCoreHypotheses Topology
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

end

variable {K : Type} [Field K]

structure EquivariantProjectiveCoordinates (k : Equ_100) {G ι : Type} [MulAction (compatible_group_actions k) G] (x : G → ι → Alg_100) : Prop where
  nonempty : Nonempty G
  ne : ∀ a, x a ≠ 0
  inj : ∀ a b (c : Alg_100), x a = c • x b → a = b
  smul : ∀ (g : compatible_group_actions k) a, ∃ c : Alg_100, (fun i => g.1 (x a i)) = c • x (g • a)
  closed : ∀ y : ι → Alg_100, y ≠ 0 → (∀ p : MvPolynomial ι Alg_100,
    (∀ a (c : Alg_100), eval (c • x a) p = 0) → eval y p = 0) → ∃ (a : G) (c : Alg_100), y = c • x a
  minimal_relation_of_independent_eval : ∀ p q : MvPolynomial ι Alg_100, (∀ a (c : Alg_100), eval (c • x a) (p * q) = 0) →
    (∀ a (c : Alg_100), eval (c • x a) p = 0) ∨ ∀ a (c : Alg_100), eval (c • x a) q = 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure Gal_100 (e : Alg_100 →+* ℂ) (Λ : AddSubgroup E) {ι : Type} [Fintype ι] (f : E → ι → ℂ) :
    Prop where
  diff : Differentiable ℂ f
  ne : ∀ z, f z ≠ 0
  inj : ∀ z w, (∃ c : ℂ, f z = c • f w) ↔ z - w ∈ Λ
  scalar_eq_zero_of_tangent_relation : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  exists_finite_valuation_cover_2 : ∃ C : Set E, IsCompact C ∧ ∀ z, ∃ w ∈ C, z - w ∈ Λ
  alg : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ (c : ℂ) (y : ι → Alg_100), f z = c • fun i => e (y i)

def quotient_action_compatible {Λ : AddSubgroup E} {ι : Type} (f : E → ι → ℂ) (σ : RingAut ℂ)
    (φ : E ⧸ Λ →+ E ⧸ Λ) : Prop :=
  ∀ z w : E, φ z = w → ∃ c : ℂ, (fun i => σ (f z i)) = c • f w

structure AbelianUniformization (e : Alg_100 →+* ℂ) {k : Equ_100} (A : Abe_100 k) {ι : Type} (c : SmoothCoordinateFrame A.X ι)
    (Λ : AddSubgroup E) (f : E → ι → ℂ) (u : E →+ WittCoordinateLift A (e.comp (algebraMap k Alg_100))) : Prop where
  surj : Function.Surjective u
  ker : u.ker = Λ
  co : ∀ z, c.EtaleSolution (u z).derivation_compatibility_of_realizations (f z)

end is_dependent_over_set
