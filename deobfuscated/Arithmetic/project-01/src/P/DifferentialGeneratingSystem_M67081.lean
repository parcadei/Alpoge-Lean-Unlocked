import P.ExistsFieldModelOfSaturation_M73817
import P.EventuallyAndOfFieldExtensions_M92074

namespace ind_102

open ind_102.K MvPolynomial

abbrev AnalyticActionHypotheses : Type := integralClosure ℤ Alg_100

def has_primitive_code {α β : Type} [Primcodable α] (d : α → β) (P : β → Prop) : Prop :=
  ∃ T : α → Prop, REPred T ∧ (∃ a, T a) ∧ ∀ a, T a → P (d a)

section
variable {α β : Type} [Primcodable α] {d : α → β} {P Q : β → Prop}

theorem has_primitive_code.differential_elimination_bound (h : has_primitive_code d P) : ∃ b, P b :=
  let ⟨_, _, ⟨a, h₁⟩, h₂⟩ := h
  ⟨d a, h₂ a h₁⟩

theorem has_primitive_code.mono (h : has_primitive_code d P) (k : ∀ b, P b → Q b) : has_primitive_code d Q :=
  let ⟨T, h₁, h₂, h₃⟩ := h
  ⟨T, h₁, h₂, fun a t => k _ (h₃ a t)⟩

theorem has_primitive_code.chain_of_injective_reindexing (h : REPred fun a => P (d a)) (k : ∃ a, P (d a)) : has_primitive_code d P :=
  ⟨_, h, k, fun _ => id⟩

theorem has_primitive_code.val (a : α) (h : P (d a)) : has_primitive_code d P :=
  ⟨(· = a), (val_166.computable_pred_eq Computable.id (Computable.const a)).to_re, ⟨a, rfl⟩, fun _ e => e ▸ h⟩

end

variable [Primcodable Alg_100]

class ComputableRingEnumeration (R : Type) [CommRing R] [Algebra R Alg_100] where
  bounded_polynomial_projection : ℕ → R
  surj : Function.Surjective bounded_polynomial_projection
  comp : Computable fun n => algebraMap R Alg_100 (bounded_polynomial_projection n)
  inj : Function.Injective (algebraMap R Alg_100)

export ComputableRingEnumeration (bounded_polynomial_projection)

noncomputable instance : ComputableRingEnumeration Alg_100 where
  bounded_polynomial_projection n := (Encodable.decode n).getD 0
  surj x := ⟨Encodable.encode x, by simp⟩
  comp := Computable.option_getD Computable.decode (Computable.const 0)
  inj := fun _ _ h => h

variable {R : Type} [CommRing R] [Algebra R Alg_100] [ComputableRingEnumeration R]

def quadratic_growth_remainder_bounds {Ω : Type} [Field Ω] (e : R →+* Ω) (v : ℕ → Ω) (i : ℕ) : Ω :=
  if i % 2 = 0 then v (i / 2) else e (bounded_polynomial_projection (i / 2))

section
variable {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] (e : ∀ i, R →+* Ω i) {A ι : Type}
  [Primcodable A]

def PeriodUniformization (F : A → ∀ i, (ℕ → Ω i) → Ω i) : Prop :=
  ∃ t : A → RingExpr, Computable (fun a => (t a).exists_bounded_projection_code) ∧ ∀ a i v, F a i v = (t a).eval (quadratic_growth_remainder_bounds (e i) v)

def DifferentialGeneratingSystem (P : A → ∀ i, (ℕ → Ω i) → Prop) : Prop :=
  ∃ φ : A → FormalPointLift, Computable (fun a => (φ a).exists_bounded_projection_code) ∧
    ∀ a i v, P a i v ↔ (φ a).PolynomialTraceRealization ∅ ∅ (quadratic_growth_remainder_bounds (e i) v)

def IsTerm (F : A → ∀ i, (ι → Ω i) → Ω i) : Prop :=
  ∀ n : ι → ℕ, PeriodUniformization e fun a i v => F a i fun k => v (n k)

def DerivationPlaceConditions (P : A → ∀ i, (ι → Ω i) → Prop) : Prop :=
  ∀ n : ι → ℕ, DifferentialGeneratingSystem e fun a i v => P a i fun k => v (n k)

end

abbrev EtaleSolution {Ω : Type} [Field Ω] (e : R →+* Ω) : ∀ _ : PUnit.{2}, R →+* Ω := fun _ => e

abbrev DirectSumDecomposition {Ω ι : Type} [Field Ω] (e : R →+* Ω) (Z : (ι → Ω) → Prop) : Prop :=
  DerivationPlaceConditions (Ω := fun _ => Ω) (EtaleSolution e) fun (_ : Unit) _ x => Z x

variable (R) in
structure ChainMatrixConditions : Type 1 where
  Ω : Type
  [exists_bounded_conjugate_fields : Field Ω]
  [cl : IsAlgClosed Ω]
  e : R →+* Ω

attribute [instance] ChainMatrixConditions.exists_bounded_conjugate_fields ChainMatrixConditions.cl

abbrev projections_preserve_neg_eigenspace : Type := List (List ℕ × ℕ)

variable (R) (σ : Type) [Fintype σ]

noncomputable def exists_bounded_monomial_representation (k : ℕ) : MvPolynomial σ R :=
  if h : k < Fintype.card σ then X ((Fintype.equivFin σ).symm ⟨k, h⟩) else 1

noncomputable def cont_diff_and_polynomial_of_linear_generators (m : projections_preserve_neg_eigenspace) : MvPolynomial σ R :=
  (m.map fun t => C (bounded_polynomial_projection t.2) * (t.1.map (exists_bounded_monomial_representation R σ)).prod).sum

open Classical in
noncomputable def mem_of_degree_and_coeff_bounds (L : List projections_preserve_neg_eigenspace) : Finset (MvPolynomial σ R) := (L.map (cont_diff_and_polynomial_of_linear_generators R σ)).toFinset

variable {R σ}

def LieSupportProjector {A : Type} [Primcodable A] (S : A → Finset (MvPolynomial σ R)) : Prop :=
  ∃ L : A → List projections_preserve_neg_eigenspace, Computable L ∧ ∀ a, S a = mem_of_degree_and_coeff_bounds R σ (L a)

end ind_102
