module
public import P.ValuationReductionInTower_M93535

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial KaehlerDifferential

def intermediate_field_condition_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), AlgebraicIndependent k x →
    IntermediateField.adjoin k (Set.range x) = ⊤ → Function.Bijective (bounded_monomial_sum p x)

def polynomial_extension_condition_41 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E L : Type) [Field E] [Field L] [Algebra E L] [CharP E p]
    [Algebra.IsSeparable E L] (g : ℕ) (x : Fin g → E),
    Function.Bijective (bounded_monomial_sum p x) →
    Function.Bijective (bounded_monomial_sum p fun j => algebraMap E L (x j))

def intermediate_field_condition_31 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), indexed_family_condition k x →
    Function.Bijective (bounded_monomial_sum p x)

def polynomial_field_extension_condition : Prop := intermediate_field_condition_5 → polynomial_extension_condition_41 → intermediate_field_condition_31

def differentials_basis_of_independent_generators : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (x : Fin g → K),
    AlgebraicIndependent k x → IntermediateField.adjoin k (Set.range x) = ⊤ →
    LinearIndependent K (fun j => D k K (x j)) ∧
      Submodule.span K (Set.range fun j => D k K (x j)) = ⊤

def polynomial_subfield_condition_3 : Prop :=
  ∀ (k E L : Type) [Field k] [Field E] [Field L] [Algebra k E] [Algebra E L] [Algebra k L]
    [IsScalarTower k E L] [Algebra.IsSeparable E L] (g : ℕ) (y : Fin g → E),
    LinearIndependent E (fun j => D k E (y j)) →
    Submodule.span E (Set.range fun j => D k E (y j)) = ⊤ →
    LinearIndependent L (fun j => D k L (algebraMap E L (y j))) ∧
      Submodule.span L (Set.range fun j => D k L (algebraMap E L (y j))) = ⊤

def polynomial_relation_condition_105 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (x : Fin g → K),
    indexed_family_condition k x → LinearIndependent K (fun j => D k K (x j)) ∧
      Submodule.span K (Set.range fun j => D k K (x j)) = ⊤

def intermediate_field_polynomial_condition_28 : Prop := differentials_basis_of_independent_generators → polynomial_subfield_condition_3 → polynomial_relation_condition_105

def intermediate_field_polynomial_bound_17 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [CommRing k] [CommRing K] [Algebra k K] (f g : K), (f + g) ^ (p - 1) • D k K (f + g) =
      f ^ (p - 1) • D k K f + g ^ (p - 1) • D k K g +
        D k K (∑ i ∈ Finset.Ioo 0 p, ((p.choose i / p : ℕ) : K) * f ^ i * g ^ (p - i))

def differential_eq_zero_iff_pth_power : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), indexed_family_condition k x →
    ∀ f : K, D k K f = 0 ↔ ∃ h : K, h ^ p = f

def polynomial_field_descent_condition_1 : Prop := intermediate_field_condition_31 → polynomial_relation_condition_105 → differential_eq_zero_iff_pth_power

def exists_cartier_operator_on_monomials : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), indexed_family_condition k x →
    ∃ C : Ω[K⁄k] →+ Ω[K⁄k], CartierOperatorLaws k K p C ∧
      ∀ (j : Fin g) (a : Fin g → ℕ), (∀ i, a i < p) → ∀ c : K,
        C ((c ^ p * ∏ i, x i ^ a i) • D k K (x j)) =
          if a = Pi.single j (p - 1) then c • D k K (x j) else 0

def polynomial_field_rank_condition : Prop :=
  intermediate_field_condition_31 → polynomial_relation_condition_105 → intermediate_field_polynomial_bound_17 → exists_cartier_operator_on_monomials

def intermediate_field_descent_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k σ : Type) [CommRing k] (F : MvPolynomial σ (WittVector p k)),
    witt_polynomial_to_paired_variables p k F 0 = constant_degree_atlas k (valuation_reduction_in_tower p k F)

def differential_rank_condition_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k σ : Type) [CommRing k] [CharP k p]
    (F : MvPolynomial σ (WittVector p k)) (j : σ),
    pderiv (j, 1) (witt_polynomial_to_paired_variables p k F 1) = constant_degree_atlas k (pderiv j (valuation_reduction_in_tower p k F)) ^ p

def witt_coordinate_partial_derivative_identity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k σ : Type) [CommRing k] [CharP k p]
    (F : MvPolynomial σ (WittVector p k)) (j : σ),
    paired_variable_transform p k j (witt_polynomial_to_paired_variables p k F 1) =
      -(witt_polynomial_to_paired_variables p k F 0) ^ (p - 1) * pderiv (j, 0) (witt_polynomial_to_paired_variables p k F 0)

def witt_lifting_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ κ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)),
    IndependentWittRelations p k ξ G →
    Function.Injective (witt_polynomial_scalar_map p k ξ G) ∧
    LinearMap.range (witt_polynomial_scalar_map p k ξ G) = LinearMap.ker (witt_relation_linear_map p k ξ G) ∧
    Function.Surjective (witt_relation_linear_map p k ξ G) ∧
    Module.finrank K (witt_relation_space p k ξ G) = Module.finrank K Ω[K⁄k] ∧
    ∃ φ : Ω[K⁄k] →+ witt_relation_space p k ξ G, Function.Injective φ ∧
      (∀ (f : K) (ω : Ω[K⁄k]), φ (f • ω) = f ^ p • φ ω) ∧
      Submodule.span K (Set.range φ) = ⊤ ∧
      ∀ F : MvPolynomial σ (WittVector p k),
        witt_relation_linear_map p k ξ G (witt_polynomial_representative p k ξ G F) = φ (D k K (eval_section_at_point p k ξ F))

def polynomial_field_specialization_condition : Prop := differential_rank_condition_1 → witt_lifting_condition

def size_bounds_number_field_polynomial_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ κ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)),
    IndependentWittRelations p k ξ G → ∀ (g : ℕ) (F' : Fin g → MvPolynomial σ (WittVector p k)),
    LinearIndependent K (fun j => D k K (eval_section_at_point p k ξ (F' j))) →
    Submodule.span K (Set.range fun j => D k K (eval_section_at_point p k ξ (F' j))) = ⊤ →
    LinearIndependent K
        (Fin.cons (witt_polynomial_scalar_map p k ξ G 1) (fun j => witt_polynomial_representative p k ξ G (F' j)) : Fin (g + 1) → _) ∧
      Submodule.span K (Set.range
        (Fin.cons (witt_polynomial_scalar_map p k ξ G 1) (fun j => witt_polynomial_representative p k ξ G (F' j)) : Fin (g + 1) → _)) = ⊤ ∧
      ∀ (F : MvPolynomial σ (WittVector p k)) (c : Fin g → K),
        D k K (eval_section_at_point p k ξ F) = ∑ j, c j • D k K (eval_section_at_point p k ξ (F' j)) →
        witt_polynomial_representative p k ξ G F - ∑ j, c j ^ p • witt_polynomial_representative p k ξ G (F' j) ∈ LinearMap.range (witt_polynomial_scalar_map p k ξ G)

def arithmetic_polynomial_condition_3 : Prop := witt_lifting_condition → size_bounds_number_field_polynomial_condition

def differential_compatibility_condition_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)),
    coordinate_differential_pair p k ξ (universal_witt_vector p k ξ F) =
      (-(eval_section_at_point p k ξ F ^ (p - 1) • D k K (eval_section_at_point p k ξ F)), 0)

def polynomial_field_generation_condition : Prop :=
  intermediate_field_descent_1 → differential_rank_condition_1 → witt_coordinate_partial_derivative_identity → differential_compatibility_condition_1

def witt_sum_differential_pair_formula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (C : Ω[K⁄k] →+ Ω[K⁄k]), CartierOperatorLaws k K p C →
    ∀ (ξ : σ → K) (n : ℕ) (u : Fin n → K) (V : Fin n → MvPolynomial σ (WittVector p k)),
      (coordinate_differential_pair p k ξ (∑ i, u i ^ p • universal_witt_vector p k ξ (V i))).2 = 0 ∧
      C (coordinate_differential_pair p k ξ (∑ i, u i ^ p • universal_witt_vector p k ξ (V i))).1 =
        -∑ i, u i • D k K (eval_section_at_point p k ξ (V i))

def polynomial_field_relation_condition : Prop := differential_compatibility_condition_1 → witt_sum_differential_pair_formula

def polynomial_field_bound_1 : Prop :=
  differential_eq_zero_iff_pth_power ∧ exists_cartier_operator_on_monomials ∧ intermediate_field_descent_1 ∧ differential_rank_condition_1 ∧
    witt_coordinate_partial_derivative_identity ∧ witt_lifting_condition ∧ size_bounds_number_field_polynomial_condition ∧ differential_compatibility_condition_1 ∧ witt_sum_differential_pair_formula

end w_arith.AbelianHeights_1
