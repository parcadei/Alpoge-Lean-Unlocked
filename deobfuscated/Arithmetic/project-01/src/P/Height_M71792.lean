import P.Value_M43720

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain Height Module Matrix Filter

variable {K : Ground_1} {g h m : ℕ}

namespace AbelianVariety_1

variable {A : AbelianVariety_1 K}

abbrev is_adapted_family (A : AbelianVariety_1 K) : Type := A.FieldValuedPoint (RingHom.id K)

def AffineRatioCover.adapted_ratio_condition (c : A.AffineRatioCover m) (P : A.is_adapted_family) (y : Fin m → K) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ y j ≠ 0 ∧ ∀ i, y i = y j * value_1 P.left _ (c.ratio j i)

noncomputable def AffineRatioCover.height_1 [NumberField K] (c : A.AffineRatioCover m) (P : A.is_adapted_family) : ℝ :=
  sInf {t | ∃ y, c.adapted_ratio_condition P y ∧ t = logHeight y / finrank ℚ K}

def AffineRatioCover.affine_ratio_height_bound [NumberField K] (c : A.AffineRatioCover m) (P : A.is_adapted_family) (q : ℝ) : Prop :=
  Tendsto (fun j : ℕ => (c.height_1 (P ^ j) + c.height_1 (P ^ j)⁻¹) / (2 * j ^ 2)) atTop (nhds q)

def IsDense (S : Set A.is_adapted_family) : Prop :=
  ∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ Q ∈ S, ⊤ ≤ Q.left ⁻¹ᵁ O

def local_differential_module (P : A.is_adapted_family) : Set A.is_adapted_family := .range fun j : ℤ => P ^ j

def hom_polynomial_submodule (P : A.is_adapted_family) : Set A.is_adapted_family := .range fun f : A.toGrp ⟶ A.toGrp => P ≫ f.hom.hom

end AbelianVariety_1

open AbelianVariety_1

def siegel_lattice_condition (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Siegel_1 h) (k : ℕ) : Prop := ∃ (N : Matrix (Fin h) (Fin g) ℂ)
  (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = k • 1 ∧ (∀ z ∈ Λ, N *ᵥ z ∈ period_subgroup_locus Ω) ∧ ∀ z ∈ period_subgroup_locus Ω, Q *ᵥ z ∈ Λ

def field_family_relation_condition (c : ℕ → ℕ → ℕ)
    (p : ∀ {K : Ground_1} [NumberField K] {A : AbelianVariety_1 K}, A.is_adapted_family → ℝ → ℕ → Prop) : Prop :=
  ∀ (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K) m (X : A.AffineRatioCover m) (P : A.is_adapted_family) (q : ℝ),
    X.affine_ratio_height_bound P q → p P q (c A.relative_dimension_eq_one (finrank ℚ K))

def lang_silverman_height_bound (c : ℕ → ℕ → ℕ) : Prop := field_family_relation_condition c fun P q C => (∃ n, 0 < n ∧ n ≤ C ∧ P ^ n = 1) ∨ 1 ≤ C * q

def binary_growth_condition (c : ℕ → ℕ → ℕ) : Prop := field_family_relation_condition c fun {_ _ A} P q C => A.relative_dimension_eq_one ≠ 0 → IsDense (hom_polynomial_submodule P) →
  ∃ S : Finset _, (∀ w ∉ S, A.iterated_derivative_bound w) ∧ 1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ C * q

def uniform_double_index_bound (c : ℕ → ℕ → ℕ) : Prop := field_family_relation_condition c fun {K _ A} P q C => A.relative_dimension_eq_one ≠ 0 → IsDense (hom_polynomial_submodule P) →
  ∀ σ Λ, A.is_period_lattice σ Λ → let H := C * (q + Real.log |(discr K : ℝ)|)
    (∃ Ω : Siegel_1 (8 * A.relative_dimension_eq_one), period_subgroup_matrix_condition Λ Ω ∧ theta_coordinate_height_bound Ω C H) ∧ ∀ Ω, field_coordinate_relations Λ Ω 1 → theta_coordinate_height_bound Ω C H

def uniform_lang_silverman_bound (c : ℕ → ℕ → ℕ) : Prop := field_family_relation_condition c fun {_ _ A} P q C => A.relative_dimension_eq_one ≠ 0 →
  IsDense (local_differential_module P) → ∀ σ Λ, A.is_period_lattice σ Λ →
    ∃ h ≤ 8 * A.relative_dimension_eq_one, ∃ (Ω : Siegel_1 h) (k : ℕ), 0 < k ∧ k ≤ C ∧ siegel_lattice_condition Λ Ω k ∧ theta_coordinate_height_bound Ω C (C * q)

def height_representation_and_dense_point_condition : Prop := (∀ (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K), (∃ m, Nonempty (A.AffineRatioCover m)) ∧
  ∀ P : A.is_adapted_family, local_differential_module P ⊆ hom_polynomial_submodule P ∧ ∀ m (X : A.AffineRatioCover m), (∃ y, X.adapted_ratio_condition P y) ∧
    (∀ y, X.adapted_ratio_condition P y → X.height_1 P = logHeight y / finrank ℚ K) ∧ ∃ q, X.affine_ratio_height_bound P q) ∧
  ThetaIndexPattern 1 fun A => ∃ P : A.is_adapted_family, IsDense (local_differential_module P)

end AbelianSetting_1
