module
public import P.EnergyGapLePerturbedNormSq_M83181
public import P.EncardGeOfShortVector_M56525
public import P.EncardGeOfShortVector_M66300

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

variable {R : Type} [CommRing R] (ν : WeightedRingFiltration R) {s : WeightedBasisData} {ψ φ : Type}

structure FiberLineRelation.UniformBasisBound {κ : Type} (L : FiberLineRelation κ R) (n : ℕ) : Prop where
  exists_local_hypersurface_presentation : ν.energy_gap_le_perturbed_norm_sq.size L.G ≤ n
  poly : ν.map_pow_and_aeval_of_map_mul_right.size L.π ≤ n
  centre : ν.size L.b ≤ n
  radius : ν.size L.ρ ≤ n
  polynomial_index_coefficient : ν.size L.element_1 ≤ n
  denom : ν.map_pow_and_aeval_of_map_mul_right.size L.D ≤ n
  num : ∀ c, ν.energy_gap_le_perturbed_norm_sq.size (L.num c) ≤ n
  weight : ∀ c, L.wt c ≤ n

structure AdjoinedPolynomialFamily.UniformBasisBound {κ : Type} {N : ℕ} (t : AdjoinedPolynomialFamily κ N R) (n : ℕ) : Prop where
  eqn : ∀ c, ν.energy_gap_le_perturbed_norm_sq.size (t.χ c) ≤ n
  trace : ∀ γ, ν.map_pow_and_aeval_of_map_mul_right.size (t.τ γ) ≤ n

structure BranchCoordinateData.UniformBasisBound (t : BranchCoordinateData s R) (n : ℕ) : Prop where
  core : ∀ l, ν.size (t.core l) ≤ n
  branch : ∀ l, ν.size (t.branch l) ≤ n
  left : ∀ k a c, ν.size (t.left k a c) ≤ n
  U : ν.size t.U ≤ n
  size_le_2 : ν.size t.size_le_2 ≤ n
  q : ν.size t.q ≤ n
  computable_inv : ν.size t.computable_inv ≤ n
  polynomial_list_entry : ∀ η, ν.energy_gap_le_perturbed_norm_sq.size (t.polynomial_list_entry η) ≤ n
  denom : ∀ η, ν.map_pow_and_aeval_of_map_mul_right.size (t.denom η) ≤ n
  family_size_le : ∀ η, ν.map_pow_and_aeval_of_map_mul_right.size (t.family_size_le η) ≤ n
  index_le : ∀ η, t.index_le η ≤ n

structure WeightedCoefficientTable.UniformBasisBound (t : WeightedCoefficientTable s φ R) (n : ℕ) : Prop where
  scale : ∀ f c, ν.size (t.scale f c) ≤ n
  table : ∀ f η, (t.table f η).UniformBasisBound ν n

structure PrimitiveElementDerivationData.UniformBasisBound (P : PrimitiveElementDerivationData R) (n : ℕ) : Prop where
  num : ν.energy_gap_le_perturbed_norm_sq.size P.num ≤ n
  den : ν.energy_gap_le_perturbed_norm_sq.size P.den ≤ n
  size_le_4 : ν.energy_gap_le_perturbed_norm_sq.size P.size_le_4 ≤ n
  size_le_1 : ν.energy_gap_le_perturbed_norm_sq.size P.size_le_1 ≤ n
  poly : ν.map_pow_and_aeval_of_map_mul_right.size P.n ≤ n
  solution_size_le : ν.map_pow_and_aeval_of_map_mul_right.size P.solution_size_le ≤ n
  index_le : P.index_le ≤ n
  inverse : ν.map_pow_and_aeval_of_map_mul_right.size P.a ≤ n
  eqn : ν.energy_gap_le_perturbed_norm_sq.size P.χ ≤ n
  lcInv : ν.size P.lcInv ≤ n

structure WeightedThetaTable.UniformBasisBound (t : WeightedThetaTable s φ R) (n : ℕ) : Prop where
  base : t.base.UniformBasisBound ν n
  classes : t.classes.UniformBasisBound ν n
  quotient : ∀ f a, ν.size (t.θ f a) ≤ n
  matrix : ∀ f a, ν.size (t.M f a) ≤ n

structure WeightedBranchData.UniformBasisBound (t : WeightedBranchData s ψ φ R) (n : ℕ) : Prop where
  base : t.base.UniformBasisBound ν n
  classes : t.classes.UniformBasisBound ν n
  pair : ∀ f, (t.pair f).UniformBasisBound ν n
  part : ∀ f k l, ν.size (t.part f k l) ≤ n
  size_le_3 : ∀ f k l, ν.size (t.size_le_3 f k l) ≤ n

variable {ν} {m n : ℕ}

theorem FiberLineRelation.UniformBasisBound.mono {κ : Type} {L : FiberLineRelation κ R} (h : L.UniformBasisBound ν m) (hm : m ≤ n) : L.UniformBasisBound ν n :=
  ⟨h.exists_local_hypersurface_presentation.trans hm, h.poly.trans hm, h.centre.trans hm, h.radius.trans hm, h.polynomial_index_coefficient.trans hm,
    h.denom.trans hm, fun c => (h.num c).trans hm, fun c => (h.weight c).trans hm⟩

theorem AdjoinedPolynomialFamily.UniformBasisBound.mono {κ : Type} {N : ℕ} {t : AdjoinedPolynomialFamily κ N R} (h : t.UniformBasisBound ν m) (hm : m ≤ n) :
    t.UniformBasisBound ν n :=
  ⟨fun c => (h.eqn c).trans hm, fun γ => (h.trace γ).trans hm⟩

theorem BranchCoordinateData.UniformBasisBound.mono {t : BranchCoordinateData s R} (h : t.UniformBasisBound ν m) (hm : m ≤ n) : t.UniformBasisBound ν n :=
  ⟨fun l => (h.core l).trans hm, fun l => (h.branch l).trans hm, fun k a c => (h.left k a c).trans hm,
    h.U.trans hm, h.size_le_2.trans hm, h.q.trans hm, h.computable_inv.trans hm, fun η => (h.polynomial_list_entry η).trans hm,
    fun η => (h.denom η).trans hm, fun η => (h.family_size_le η).trans hm, fun η => (h.index_le η).trans hm⟩

theorem WeightedCoefficientTable.UniformBasisBound.mono {t : WeightedCoefficientTable s φ R} (h : t.UniformBasisBound ν m) (hm : m ≤ n) : t.UniformBasisBound ν n :=
  ⟨fun f c => (h.scale f c).trans hm, fun f η => (h.table f η).mono hm⟩

theorem PrimitiveElementDerivationData.UniformBasisBound.mono {P : PrimitiveElementDerivationData R} (h : P.UniformBasisBound ν m) (hm : m ≤ n) : P.UniformBasisBound ν n :=
  ⟨h.num.trans hm, h.den.trans hm, h.size_le_4.trans hm, h.size_le_1.trans hm, h.poly.trans hm,
    h.solution_size_le.trans hm, h.index_le.trans hm, h.inverse.trans hm, h.eqn.trans hm, h.lcInv.trans hm⟩

theorem WeightedThetaTable.UniformBasisBound.mono {t : WeightedThetaTable s φ R} (h : t.UniformBasisBound ν m) (hm : m ≤ n) : t.UniformBasisBound ν n :=
  ⟨h.base.mono hm, h.classes.mono hm, fun f a => (h.quotient f a).trans hm, fun f a => (h.matrix f a).trans hm⟩

theorem WeightedBranchData.UniformBasisBound.mono {t : WeightedBranchData s ψ φ R} (h : t.UniformBasisBound ν m) (hm : m ≤ n) : t.UniformBasisBound ν n :=
  ⟨h.base.mono hm, h.classes.mono hm, fun f => (h.pair f).mono hm, fun f k l => (h.part f k l).trans hm,
    fun f k l => (h.size_le_3 f k l).trans hm⟩

end w_arith.scalar_extension_condition_1
