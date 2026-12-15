module
public import P.WeightedSizeLe_M80595

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {R S : Type} [CommRing R] [CommRing S] {ν : WeightedRingFiltration R} {n : ℕ} {s : WeightedBasisData} {ψ φ : Type}

theorem AdjoinedPolynomialFamily.UniformBasisBound.uniform_basis_bound_map {κ : Type} {N : ℕ} {t : AdjoinedPolynomialFamily κ N R} (h : t.UniformBasisBound ν n) (f : R →+* S) :
    (t.map_abelian_variety_points f).UniformBasisBound (weighted_degree_filtration_3 S) n :=
  ⟨fun c => (bivariate_size_map_le ν f (t.χ c)).trans (h.eqn c),
    fun γ => (polynomial_size_map_le ν f (t.τ γ)).trans (h.trace γ)⟩

theorem BranchCoordinateData.UniformBasisBound.uniform_basis_bound_map {t : BranchCoordinateData s R} (h : t.UniformBasisBound ν n) (f : R →+* S) :
    (t.map_abelian_variety_points f).UniformBasisBound (weighted_degree_filtration_3 S) n :=
  ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    Nat.zero_le _, Nat.zero_le _, fun η => (bivariate_size_map_le ν f (t.polynomial_list_entry η)).trans (h.polynomial_list_entry η),
    fun η => (polynomial_size_map_le ν f (t.denom η)).trans (h.denom η),
    fun η => (polynomial_size_map_le ν f (t.family_size_le η)).trans (h.family_size_le η), h.index_le⟩

theorem WeightedCoefficientTable.UniformBasisBound.uniform_basis_bound_map {t : WeightedCoefficientTable s φ R} (h : t.UniformBasisBound ν n) (f : R →+* S) :
    (t.map_abelian_variety_points f).UniformBasisBound (weighted_degree_filtration_3 S) n :=
  ⟨fun _ _ => Nat.zero_le _, fun c η => (h.table c η).uniform_basis_bound_map f⟩

theorem PrimitiveElementDerivationData.UniformBasisBound.uniform_basis_bound_map {t : PrimitiveElementDerivationData R} (h : t.UniformBasisBound ν n) (f : R →+* S) :
    (t.map_abelian_variety_points f).UniformBasisBound (weighted_degree_filtration_3 S) n :=
  ⟨(bivariate_size_map_le ν f t.num).trans h.num, (bivariate_size_map_le ν f t.den).trans h.den,
    (bivariate_size_map_le ν f t.size_le_4).trans h.size_le_4,
    (bivariate_size_map_le ν f t.size_le_1).trans h.size_le_1,
    (polynomial_size_map_le ν f t.n).trans h.poly, (polynomial_size_map_le ν f t.solution_size_le).trans h.solution_size_le,
    h.index_le, (polynomial_size_map_le ν f t.a).trans h.inverse, (bivariate_size_map_le ν f t.χ).trans h.eqn,
    Nat.zero_le _⟩

theorem WeightedThetaTable.UniformBasisBound.uniform_basis_bound_map {t : WeightedThetaTable s φ R} (h : t.UniformBasisBound ν n) (f : R →+* S) :
    (t.map_abelian_variety_points f).UniformBasisBound (weighted_degree_filtration_3 S) n :=
  ⟨h.base.uniform_basis_bound_map f, h.classes.uniform_basis_bound_map f, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩

theorem WeightedBranchData.UniformBasisBound.uniform_basis_bound_map {t : WeightedBranchData s ψ φ R} (h : t.UniformBasisBound ν n) (f : R →+* S) :
    (t.map_abelian_variety_points f).UniformBasisBound (weighted_degree_filtration_3 S) n :=
  ⟨h.base.uniform_basis_bound_map f, h.classes.uniform_basis_bound_map f, fun c => (h.pair c).uniform_basis_bound_map f,
    fun _ _ _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _⟩

end w_arith.scalar_extension_condition_1
