import P.BlockNormalForm_M32315

namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

open Finset Matrix IntegralPolynomialModels_1

variable {s : ℕ} (f : Fin (s + 1) → ℤ)

def rational_extension_matrix : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ := fun i j =>
  if j = Fin.last s then f i else if i.1 = j.1 + 1 then 1 else 0

def GradedCoefficientSystem : Type := Algebra.adjoin ℚ {rational_extension_matrix f}

instance : CommRing (GradedCoefficientSystem f) :=
  { (inferInstance : Ring (Algebra.adjoin ℚ {rational_extension_matrix f})) with
    mul_comm := fun a b => Subtype.ext (Algebra.commute_of_mem_adjoin_singleton_of_commute b.2
      (Algebra.commute_of_mem_adjoin_self a.2).symm) }

instance : Algebra ℚ (GradedCoefficientSystem f) := inferInstanceAs (Algebra ℚ (Algebra.adjoin ℚ {rational_extension_matrix f}))

instance : DecidableEq (GradedCoefficientSystem f) := fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

def coordinate_derivative_of_simple_root : GradedCoefficientSystem f := ⟨rational_extension_matrix f, Algebra.self_mem_adjoin_singleton ℚ _⟩

def graded_coefficients_of_rationals (Q : Finset ℚ) : Finset (GradedCoefficientSystem f) :=
  (Fintype.piFinset fun _ : Fin (s + 1) => Q).image fun v => ∑ i, v i • coordinate_derivative_of_simple_root f ^ i.1

def eq_zero_of_infinite_zeros_fwd_diff (B : ℕ) : Finset (GradedCoefficientSystem f) := {r ∈ graded_coefficients_of_rationals f (bounded_rationals B) | r ^ (s + 1) = ∑ i, f i • r ^ i.1}

variable {f}

def equivariant_period_action (r x : GradedCoefficientSystem f) : GradedCoefficientSystem f := ∑ i, x.1 i 0 • r ^ i.1

def finite_lattice_configuration {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H B : ℕ) (κ : Fin n → GradedCoefficientSystem f) : Prop :=
  (∀ x ∈ graded_coefficients_of_rationals f (bounded_rationals ((2 * (∑ i, (f i).natAbs + 1)) ^ (s + 1))), x = 0 ∨ x.1.det ≠ 0) ∧ #(eq_zero_of_infinite_zeros_fwd_diff f B) = s + 1 ∧
    ((∃ i, κ i ≠ 0) ∧ ∀ i j, κ i * κ j = ∑ k, T i k j • κ k) ∧
      ∀ d ∈ range (H + 1), ∀ P ∈ Fintype.piFinset fun _ : Fin (d + 1) => Icc (-H : ℤ) H, P (Fin.last d) ≠ 0 →
        ∃ r ∈ Fintype.piFinset fun _ : Fin d => graded_coefficients_of_rationals f (bounded_rationals B), ∀ j ∈ range (d + 1),
          ((∑ i, P i * j ^ i.1 : ℤ) : GradedCoefficientSystem f) = P (Fin.last d) * ∏ i, (j - r i)

instance {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H B : ℕ) (κ : Fin n → GradedCoefficientSystem f) :
    Decidable (finite_lattice_configuration T H B κ) := by
  unfold finite_lattice_configuration
  infer_instance

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (Z : Finset (GradedCoefficientSystem f)) (w : ι → ℕ) (z : ι → GradedCoefficientSystem f)

def rational_matrix_weight (k : ℕ) : ℚ := (∑ j : Z → ι with ∑ r, w (j r) = k, ∏ r : Z, equivariant_period_action r (z (j r))).1 0 0

def rooted_direction_relation (u : GradedCoefficientSystem f) : Prop :=
  let a := rational_matrix_weight Z w z
  let a' := rational_matrix_weight Z (fun o : Option ι => o.elim 0 (w · + 1)) fun o => o.elim u z
  let I := range (#Z * (univ.sup w + 1) + 1)
  let Q : ℚ := ∏ k ∈ I, (a k).den * (a' k).den
  (∃ i, z i ≠ 0) ∧ ∀ k ∈ I, (I.gcd fun l => (Q * a l).num) ∣ (Q * a' k).num

instance (u : GradedCoefficientSystem f) : Decidable (rooted_direction_relation Z w z u) := by
  unfold rooted_direction_relation
  infer_instance

def size (x : GradedCoefficientSystem f) : ℕ := (∑ i, ∑ j, (x.1 i j).den).factorial ^ (s + 1) * (x.1.det.num.natAbs + 1)

def graded_coefficient_compatibility (δ u : GradedCoefficientSystem f) : Prop := rooted_direction_relation Z w z (δ ^ ((s + 1) * (size u * ∑ i, size (z i))) * u)

instance (δ u : GradedCoefficientSystem f) : Decidable (graded_coefficient_compatibility Z w z δ u) := inferInstanceAs (Decidable (rooted_direction_relation _ _ _ _))

end

variable (f) in
def exists_denominator_of_polynomial_relation : ℕ := (of fun i j : Fin (s + 1) => (rational_extension_matrix f ^ (i.1 + j.1)).trace).det.num.natAbs

def graded_coefficient_basis (Z : Finset (GradedCoefficientSystem f)) (v : Fin (s + 1) → Fin (exists_denominator_of_polynomial_relation f + 1)) : GradedCoefficientSystem f :=
  let x := ∑ i, ((v i : ℕ) / exists_denominator_of_polynomial_relation f : ℚ) • coordinate_derivative_of_simple_root f ^ i.1
  if rooted_direction_relation Z (fun _ : Unit => 0) (fun _ => 1) x then x else 0

def graded_coefficient_relation {n : ℕ} (Z : Finset (GradedCoefficientSystem f)) (κ : Fin n → GradedCoefficientSystem f) (δ x y : GradedCoefficientSystem f) : Prop :=
  ∀ r ∈ Z, (∀ i, equivariant_period_action r (κ i) = κ i) → equivariant_period_action r x * y = x * equivariant_period_action r y ∨
    graded_coefficient_compatibility Z (fun v => finFunctionFinEquiv v) (fun v => equivariant_period_action r (graded_coefficient_basis Z v) - graded_coefficient_basis Z v) δ 1

instance {n : ℕ} (Z : Finset (GradedCoefficientSystem f)) (κ : Fin n → GradedCoefficientSystem f) (δ x y : GradedCoefficientSystem f) :
    Decidable (graded_coefficient_relation Z κ δ x y) := by
  unfold graded_coefficient_relation
  infer_instance

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
