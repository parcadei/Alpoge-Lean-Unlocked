module
public import P.Value_M67789

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

def ValuationUnitChart.exists_bounded_power_expansion (g : ℕ) (hg : 2 ≤ g) : ValuationUnitChart g := ⟨4 * (8 * g - 8), by simp only [Finset.mem_Icc]; omega⟩

structure PivotPairData (s : WeightedBasisData) (ψ φ : Type) extends WeightedLineSystem s φ where
  pivot : Fin (two_mul_sub_one_mul_pred s.σ.g (4 * (8 * s.σ.g - 8)))
  first : ψ → s.σ.Γ
  second : ψ → s.σ.Γ
  power : ℕ
  power_pos : 0 < power
  index_sets : φ → Set (admissible_support_index (Fin s.β.r))
  root : Fin s.β.r
  inertia_action_of_finite_order : ∀ f, FramePoleData.SublatticeShiftAndTailConditions (index_sets f) Finset.univ root
  ne_of_mem : ∀ f, ∀ q ∈ index_sets f, q.2.2.1 ≠ q.2.2.2
  right_mem_lines : ∀ f v, admissible_polynomial_support (index_sets f) v → .inr v ∈ lines f
  raise : φ → Fin s.β.r → Fin s.β.r → ℕ
  lower : φ → Fin s.β.r → Fin s.β.r → ℕ

abbrev PivotPairData.pivot_index {s : WeightedBasisData} {ψ φ : Type} (c : PivotPairData s ψ φ) : chart_finite_index s.σ.g :=
  ⟨ValuationUnitChart.exists_bounded_power_expansion s.σ.g s.σ.two_le, c.pivot⟩

structure PrimitiveElementDerivationData (R : Type) [CommRing R] where
  num : R[X][Y]
  den : R[X][Y]
  size_le_4 : R[X][Y]
  size_le_1 : R[X][Y]
  n : R[X]
  solution_size_le : R[X]
  index_le : ℕ
  a : R[X]
  χ : R[X][Y]
  lcInv : R

namespace PrimitiveElementDerivationData

variable {R S : Type} [CommRing R] [CommRing S] (P : PrimitiveElementDerivationData R)

def map_abelian_variety_points (f : R →+* S) : PrimitiveElementDerivationData S where
  num := P.num.map (mapRingHom f)
  den := P.den.map (mapRingHom f)
  size_le_4 := P.size_le_4.map (mapRingHom f)
  size_le_1 := P.size_le_1.map (mapRingHom f)
  n := P.n.map f
  solution_size_le := P.solution_size_le.map f
  index_le := P.index_le
  a := P.a.map f
  χ := P.χ.map (mapRingHom f)
  lcInv := f P.lcInv

def auxiliary_poly : R[X] := C P.lcInv * P.χ.coeff 0

variable {s : WeightedBasisData} (b : BranchCoordinateData s R) (A B : s.σ.Γ) (e : ℕ)

structure IsNormalizedClassScaling : Prop where
  fraction : b.exists_local_hypersurface_presentation A ∣ b.auxiliary_variable_polynomial_transform A (s.σ.s B 1) * P.den - b.auxiliary_variable_polynomial_transform A (s.σ.s B 0) * P.num
  nonzero : polynomial_degree_relation P.index_le P.solution_size_le P.n
  polar : b.exists_local_hypersurface_presentation A ∣ derivative (b.exists_local_hypersurface_presentation A) ^ s.σ.eight_times_genus_sub_one * P.size_le_4 - C P.n
  wronskian : b.exists_local_hypersurface_presentation A ∣
    scalar_extension_ternary (b.exists_local_hypersurface_presentation A) P.den P.num * P.size_le_1 - C (P.n * P.auxiliary_poly ^ e)
  genus_polynomial_condition_2 : coeff_eq_one_and_nat_degree_le s.σ.eight_times_genus_sub_one P.χ
  coeff_nat_degree_le : ∀ j, (P.χ.coeff j).natDegree ≤ (s.σ.eight_times_genus_sub_one - j) * s.σ.eight_times_genus_sub_one
  eqn : b.exists_local_hypersurface_presentation A ∣ ∑ j ∈ Finset.range (s.σ.eight_times_genus_sub_one + 1), C (P.χ.coeff j) *
    (b.auxiliary_variable_polynomial_transform A (s.σ.s B 0) * s.σ.bivariate_polynomial_1 b.exists_local_hypersurface_presentation (b.auxiliary_variable_polynomial_transform A) B) ^ j *
      b.auxiliary_variable_polynomial_transform A (s.σ.s A 0) ^ (s.σ.eight_times_genus_sub_one * (s.σ.eight_times_genus_sub_one - j))
  weighted_coeff : coeff_eq_one_and_nat_degree_le (s.σ.eight_times_genus_sub_one * s.σ.eight_times_genus_sub_one) P.auxiliary_poly
  exists_integer_of_power_basis_exists_root : P.auxiliary_poly ^ e ∣ 1 - P.a * P.n

def relation_generator_set : Set R :=
  insert b.U (specialization_set (b.exists_local_hypersurface_presentation A) ∪ specialization_set P.num ∪ specialization_set P.den ∪ specialization_set P.size_le_4 ∪
    specialization_set P.size_le_1 ∪ complex_coeff_set P.n ∪ complex_coeff_set P.a ∪ complex_coeff_set (P.auxiliary_poly ^ e) ∪
      ⋃ i, specialization_set (b.auxiliary_variable_polynomial_transform A (s.basis i) %ₘ b.exists_local_hypersurface_presentation A))

end PrimitiveElementDerivationData

structure WeightedBranchData (s : WeightedBasisData) (ψ φ : Type) (R : Type) [CommRing R] where
  base : BranchCoordinateData s R
  classes : WeightedCoefficientTable s φ R
  pair : ψ → PrimitiveElementDerivationData R
  part : φ → Fin s.β.r → Fin s.β.r → R
  size_le_3 : φ → Fin s.β.r → Fin s.β.r → R

namespace WeightedBranchData

variable {s : WeightedBasisData} {ψ φ R S : Type} [CommRing R] [CommRing S] (t : WeightedBranchData s ψ φ R)

def map_abelian_variety_points (f : R →+* S) : WeightedBranchData s ψ φ S where
  base := t.base.map_abelian_variety_points f
  classes := t.classes.map_abelian_variety_points f
  pair c := (t.pair c).map_abelian_variety_points f
  part c i j := f (t.part c i j)
  size_le_3 c i j := f (t.size_le_3 c i j)

variable (c : PivotPairData s ψ φ)

def small (f : φ) : R := if c.ε f = 0 then t.base.U else t.base.size_le_2

def polynomial_component (f : φ) : R := if c.ε f = 0 then t.base.size_le_2 else t.base.U

structure IsNormalizedClassScaling : Prop where
  base : t.base.IsNormalizedClassScaling
  classes : t.classes.IsNormalizedClassScaling c.toWeightedLineSystem t.base
  pair : ∀ f, (t.pair f).IsNormalizedClassScaling t.base (c.first f) (c.second f) c.power
  matrix_induction_step : ∀ f, t.classes.scale f (.inl c.pivot_index) = t.base.q ^ (8 * (8 * s.σ.g - 8) * c.ε f)
  middle_index_condition : ∀ f (i : chart_finite_index s.σ.g), 4 * (8 * s.σ.g - 8) < i.1.1 →
    t.classes.scale f (.inl i) = t.base.computable_inv ^ (c.A * c.ε f)
  part : ∀ f i j, i ≠ j → (t.base.value_1 j - t.base.value_1 i) * t.small c f ^ c.raise f i j =
    t.small c f ^ c.lower f i j * t.part f i j
  size_le_3 : ∀ f i j, i ≠ j → t.part f i j * t.size_le_3 f i j = t.small c f

def relation_generator_set : ψ ⊕ φ → Set R
  | .inl f => (t.pair f).relation_generator_set t.base (c.first f) c.power
  | .inr f => insert (t.small c f) (t.classes.relation_generator_set c.toWeightedLineSystem t.base f ∪ t.base.tangent_minor_cross_identity '' c.index_sets f ∪
      Set.range (fun weighted_polynomial_degree : Fin s.β.r × Fin s.β.r => t.part f weighted_polynomial_degree.1 weighted_polynomial_degree.2) ∪
      Set.range fun weighted_polynomial_degree : Fin s.β.r × Fin s.β.r => t.size_le_3 f weighted_polynomial_degree.1 weighted_polynomial_degree.2)

def encard_ge_of_short_vector : ψ ⊕ φ → R
  | .inl _ => t.base.size_le_2
  | .inr f => t.polynomial_component c f * t.base.computable_inv ^ c.ε f

end WeightedBranchData

end w_arith.scalar_extension_condition_1
