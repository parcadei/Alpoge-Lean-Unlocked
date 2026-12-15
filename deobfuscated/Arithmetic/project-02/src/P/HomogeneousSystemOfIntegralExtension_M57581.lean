import P.ContainsSpecialLinear_M09540

noncomputable section

namespace w_arith.ValuativeSubspaces.dyadic_derivation_condition

open IntermediateFieldIndependence_2 uniform_ideal_estimate
open scoped Classical

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

def exists_auxiliary_polynomial_degree_bound (D : Derivation k F F) {r : ℕ} (e : Fin r → F) : F := (Matrix.of fun i l : Fin r => D^[i] (e l)).det

def wt (n r : ℕ) : ℕ := n * r + r.choose 2

variable (X : Frame k F)

def padic_matrix_polynomial_condition (n : ℤ) (y : Place_1 k F) (q : F) : Prop := y.finrank_le_sum_local_contributions (1 - n * X.K y) q

def exi_118 (n : ℕ) : Set (Place_1 k F) :=
  {y | ∃ (r : ℕ) (e : Fin r → F), independent_mod_submodule k e (X.R n 0) ∧ padic_matrix_polynomial_condition X (wt n r) y (exists_auxiliary_polynomial_degree_bound X.D e)}

def homogeneous_system_of_integral_extension (T : Finset (Place_1 k F)) : CartierDivisor k F := ∑ y ∈ T, Finsupp.single y 1

def eq_of_coefficient_map_eq (S : Set (Place_1 k F)) : Set F := {q | q ≠ 0 ∧ ∃ T : Finset (Place_1 k F), ↑T ⊆ S ∧ X.R 3 (-homogeneous_system_of_integral_extension T) = k ∙ q}

def product_expansion_of_local_factors (S : Set (Place_1 k F)) : Set k := {c | ∃ q ∈ eq_of_coefficient_map_eq X S, ∃ q' ∈ eq_of_coefficient_map_eq X S, ∃ y ∈ S, ∃ y' ∈ S,
  ¬padic_matrix_polynomial_condition X 3 y q' ∧ ¬padic_matrix_polynomial_condition X 3 y' q ∧ c = y.val (q / q') * y'.val (q' / q)}

variable {k' F' : Type} [Field k'] [Field F'] [Algebra k' F']

structure ScaledFiltrationCompatibility (X' : Frame k' F') (i : k →+* k') (j : F →+* F') (π : Place_1 k F → Place_1 k' F') (u : F') : Prop where
  ne : u ≠ 0
  inj : Function.Injective π
  comm : ∀ a, j (algebraMap k F a) = algebraMap k' F' (i a)
  aev_100 : ∀ f, X'.D (j f) = u * j (X.D f)
  on : ∀ P, X'.K (π P) + (π P).valuation_pow_degree_le_of_total_degree_le u = X.K P ∧ ∀ f, (π P).valuation_pow_degree_le_of_total_degree_le (j f) = P.valuation_pow_degree_le_of_total_degree_le f
  off : ∀ P', P' ∉ Set.range π → X'.K P' + P'.valuation_pow_degree_le_of_total_degree_le u = 0 ∧ ∀ f, P'.valuation_pow_degree_le_of_total_degree_le (j f) = 0
  val : ∀ P f, P.finrank_le_sum_local_contributions 0 f → (π P).val (j f) = i (P.val f)
  filtered_piece_le_homogeneous_image : ∀ (n : ℤ) E, X'.R n (Finsupp.mapDomain π E) = .span k' ((fun q => u ^ n * j q) '' X.R n E)
  indep : ∀ (r : ℕ) (v : Fin r → F), LinearIndependent k v → LinearIndependent k' (j ∘ v)

end

def frame_place_transfer (p : ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (_ : Frame k F) (_ : Frame k' F') (_ : k →+* k'), (Place_1 k F → Place_1 k' F') → Prop) : Prop :=
  ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] [Field k'] [Field F'] [Algebra k' F']
    [IsCurveFunctionField k' F'] (X : Frame k F) (X' : Frame k' F') (i : k →+* k') (j : F →+* F') (π : Place_1 k F → Place_1 k' F')
    (u : F'), ScaledFiltrationCompatibility X X' i j π u → p k F k' F' X X' i π

def SubmoduleDescent (k₀ k F : Type) [Field k₀] [Field k] [Field F] [Algebra k₀ k] [Algebra k F] : Prop :=
  ∃ (F₀ : Type) (_ : Field F₀) (_ : Algebra k₀ F₀) (_ : IsCurveFunctionField k₀ F₀) (j : F₀ →+* F), GeneratingFieldBaseChange (algebraMap k₀ k) j

end w_arith.ValuativeSubspaces.dyadic_derivation_condition
