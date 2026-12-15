import P.IsCurveFunctionField_M20694
import P.ExistsUniformLocalOscillationBound_M12020

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace NumberFieldPolynomials_1
open Polynomial NumberField Height Module
open Polynomial.Bivariate (swap)

abbrev Alg_100 : Type := AlgebraicClosure ℚ

section Curves_1
variable {L : Type} [Field L]

def ev (G : L[X][X]) (z : L × L) : L := evalEval z.1 z.2 G

def bivariate_function_space (L : Type) [Field L] (p q : ℕ) : Submodule L (L × L → L) :=
  Submodule.span L (ev '' (box p q : Set L[X][X]))

def exi_111 {WittCoordinateLift : Type} (V : Submodule L (WittCoordinateLift → L)) (Z : Finset WittCoordinateLift) : ℕ :=
  finrank L (V.map (LinearMap.funLeft L L (Subtype.val : Z → WittCoordinateLift)))

def exi_113 (G : L[X][X]) (x : L) : L[X] := G.map (evalRingHom x)

open Classical in
def homogeneous_system_of_integral_extension (G : L[X][X]) (x : L) : Finset L := (exi_113 G x).roots.toFinset

def SiegelGeneratorStep (O₁ O₂ : L[X][X]) (x x' : L) : Prop := ∃ y ∈ homogeneous_system_of_integral_extension O₁ x, x' ∈ homogeneous_system_of_integral_extension (swap O₂) y

def Full_1 (O₁ O₂ : L[X][X]) (x : L) : Prop :=
  (homogeneous_system_of_integral_extension O₁ x).card = bivariate_degree_1 O₁ ∧ ∀ y ∈ homogeneous_system_of_integral_extension O₁ x, (homogeneous_system_of_integral_extension (swap O₂) y).card = degree_of_var_sub_const_le_one O₂

def normalized_coordinate_ratio (O₁ O₂ : L[X][X]) (x : L) : L :=
  ((bivariate_degree_1 O₁ * degree_of_var_sub_const_le_one O₂ : ℕ) : L) * x - ∑ y ∈ homogeneous_system_of_integral_extension O₁ x, ∑ x' ∈ homogeneous_system_of_integral_extension (swap O₂) y, x'

def Wro_100 (G : L[X][X]) (n : ℕ) : L → Prop :=
  Nat.rec (motive := fun _ => L → Prop) (fun _ => True)
    (fun _ ih v => (exi_113 G v).Splits ∧ (exi_113 (swap G) v).Splits ∧ (∀ r ∈ homogeneous_system_of_integral_extension G v, ih r) ∧ ∀ r ∈ homogeneous_system_of_integral_extension (swap G) v, ih r) n

theorem wronskian_product_bounds_zero (G : L[X][X]) (v : L) : Wro_100 G 0 v := trivial

theorem exists_wronskian_product_bounds (G : L[X][X]) (n : ℕ) (v : L) : Wro_100 G (n + 1) v ↔ (exi_113 G v).Splits ∧ (exi_113 (swap G) v).Splits ∧
    (∀ r ∈ homogeneous_system_of_integral_extension G v, Wro_100 G n r) ∧ ∀ r ∈ homogeneous_system_of_integral_extension (swap G) v, Wro_100 G n r := Iff.rfl

def local_derivation_defect {r : ℕ} (v : AbsoluteValue L ℝ) (M : Matrix (Fin r) (Fin r) L) : ℝ :=
  ∑ i, Real.log (⨆ l, v (M i l)) - Real.log (v M.det)

end Curves_1

section MarkedSubalgebraFamily
variable {K L : Type} [Field K] [Field L] [NumberField L]

structure ScaledFiltrationCompatibility (s s' : K →+* L) (p₀ : ℕ) where
  S : Finset (FinitePlace L)
  p : FinitePlace L → ℕ
  prime : ∀ w ∈ S, (p w).Prime
  exi_138 : ∀ w ∈ S, p₀ < p w
  small : ∀ w ∈ S, w ((p w : ℕ) : L) < 1
  law : ∀ w ∈ S, ∀ a : K, w (s a) ≤ 1 → w (s' a - s a) < 1

variable {s s' : K →+* L} {p₀ : ℕ}

def ScaledFiltrationCompatibility.matrix_evaluations_eq_on_domain (Λ : ScaledFiltrationCompatibility s s' p₀) (w : FinitePlace L) : ℝ := -Real.log (w ((Λ.p w : ℕ) : L))

def ScaledFiltrationCompatibility.wt (Λ : ScaledFiltrationCompatibility s s' p₀) : ℝ := ∑ w ∈ Λ.S, Λ.matrix_evaluations_eq_on_domain w

def ScaledFiltrationCompatibility.finite_place_discrepancy (Λ : ScaledFiltrationCompatibility s s' p₀) (D : ℕ) (c c' : FinitePlace L → L) : ℝ :=
  ∑ w ∈ Λ.S, exists_approximation_of_norm_lt D w (Λ.p w) ![c w, 1] ![c' w, 1]

structure FinitePlaceAffineData (K L : Type) [Field K] [Field L] [NumberField L] where
  a : FinitePlace L → K
  c : FinitePlace L → K
  ne : ∀ w, c w ≠ 0

def FinitePlaceAffineData.u (τ : FinitePlaceAffineData K L) (s : K →+* L) (x : L) : FinitePlace L → L := fun w => (x - s (τ.a w)) / s (τ.c w)

def WronskianValuationBounds (σ σ' : K →+* Alg_100) (p₀ : ℕ) (θ : ℝ) : Prop :=
  ∀ Y : Finset Alg_100, ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* Alg_100) (s s' : K →+* L),
    j.comp s = σ ∧ j.comp s' = σ' ∧ (∀ y ∈ Y, y ∈ j.range) ∧ ∃ Λ : ScaledFiltrationCompatibility s s' p₀, θ * finrank ℚ L ≤ Λ.wt

def ObservableFiltrationHypotheses (U : ℝ) (n : ℕ) (A : Set L) : Prop :=
  ∃ g : Fin (n ^ 2) → L[X], Submodule.span L (Set.range g) = degreeLT L (n ^ 2) ∧
    ∀ x ∈ A, logHeight (fun a => (g a).eval x) ≤ 2 * n * U

end MarkedSubalgebraFamily

structure HomogeneousEliminationData where
  (D Q s₀ m j₀ M M' T s₁ j₁ E N p₀ : ℕ)
  hD : 1 ≤ D
  hQ : 1 ≤ Q
  hm : s₀ ^ 2 = m + 1
  thr_100 : 3 ≤ m
  degree_budget : 8 * j₀ * D ≤ m + 1
  scaled_initial_size_lt : 64 * Q * s₀ < j₀
  hM : 6 * (m + 1) + 1 ≤ M
  hM' : 5760 * m ^ 2 * Q * D ≤ M'
  hT : 3456 * M' * m ^ 4 ≤ T
  hj₁ : 4 * T * j₁ * D ≤ s₁ ^ 2
  index_lower_bound : 32 * T * Q * s₁ < j₁
  hs₁ : 2 * (m + 1) ≤ s₁
  hE : 60 * m ^ 3 * (44 * m ^ 4 * M ^ 2) * s₁ ≤ E
  hN : 4096 * m ^ 2 * M' * (3 * m ^ 2 * (16 * m ^ 4 * M * E + 8 * m ^ 2 * s₁ ^ 2 + 8 * m ^ 3)) ≤ N
  hp : 4 * m * s₁ ^ 2 + 2 ≤ p₀

namespace HomogeneousEliminationData
variable (P : HomogeneousEliminationData)
def EquivariantPeriodMap : ℕ := 44 * P.m ^ 4 * P.M ^ 2
def log_growth_bound_1 : ℕ := 16 * P.m ^ 4 * P.M * P.E + 8 * P.m ^ 2 * P.s₁ ^ 2 + 8 * P.m ^ 3
def fail : ℕ := 3 * P.m ^ 2 * P.log_growth_bound_1
def exists_bounded_conjugate_cocharacter : ℝ := P.M / (P.M - 1)
end HomogeneousEliminationData

section Setup
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

structure RelativeDifferentialPointData (L : Type) [Field L] [NumberField L] (P : HomogeneousEliminationData) (U : ℝ) where
  hh : L → ℝ
  nonneg : ∀ x, 0 ≤ hh x
  close : ∀ x, |hh x - logHeight₁ x| ≤ U
  B₀ : L[X]
  B₁ : L[X]
  iterate_growth_rate : B₀.natDegree ≤ P.E
  log_106 : B₁.natDegree ≤ P.E
  phi_apply_ne_zero : B₁ ≠ 0
  sub_const_mul_ne_zero : ∀ c : L, B₀ - C c * B₁ ≠ 0
  mul : ∀ x, B₁.eval x ≠ 0 → hh (B₀.eval x / B₁.eval x) = P.E * hh x
  initial_height_sublevel : ObservableFiltrationHypotheses U P.s₀ {x | P.s₀ * hh x ≤ U}
  height_sublevel_data : ObservableFiltrationHypotheses U P.s₁ {x | P.s₁ * hh x ≤ U}

def RelativeDifferentialPointData.AuxiliarySizeBounds {P : HomogeneousEliminationData} {U : ℝ} (A : RelativeDifferentialPointData L P U) (s : K →+* L) (X : Finset K) (t : K → K) : Prop :=
  ∀ x ∈ X, A.B₁.eval (s x) ≠ 0 ∧ s (t x) = A.B₀.eval (s x) / A.B₁.eval (s x) ∧ P.E * P.s₀ * A.hh (s x) ≤ U

structure ResidueDerivationData (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] where
  P : HomogeneousEliminationData
  U : ℝ
  s : K →+* L
  s' : K →+* L
  Λ : ScaledFiltrationCompatibility s s' P.p₀
  A : RelativeDifferentialPointData L P U
  A' : RelativeDifferentialPointData L P U
  X : Finset K
  t : K → K
  hD : finrank ℚ K ^ 2 ≤ P.D
  hU : (finrank ℚ L : ℝ) ≤ U
  hwt : U ≤ P.Q * Λ.wt
  hX : P.m + 1 ≤ X.card
  val_111 : A.AuxiliarySizeBounds s X t
  fits' : A'.AuxiliarySizeBounds s' X t

namespace ResidueDerivationData
variable (S : ResidueDerivationData K L)

def coefficient_bound_of_algebraic_independence (x : K) : L × L := (S.s x, S.s' x)

def loc_100 (τ : FinitePlaceAffineData K L) (z : L × L) : ℝ := S.Λ.finite_place_discrepancy S.P.D (τ.u S.s z.1) (τ.u S.s' z.2)

def finite_place_distance (τ : FinitePlaceAffineData K L) (x x' : L) : ℝ := S.Λ.finite_place_discrepancy S.P.D (τ.u S.s x) (τ.u S.s x')

open Classical in
def on (G : L[X][X]) : Finset K := S.X.filter fun x => ev G (S.coefficient_bound_of_algebraic_independence x) = 0

open Classical in
def admissible_field_set (τ : FinitePlaceAffineData K L) (A : Finset K) : Prop :=
  A ⊆ S.X ∧ A.card = S.P.m + 1 ∧
    ∀ w ∈ S.Λ.S, ∀ c : L, 2 * (A.filter fun a => exi_103 w ![τ.u S.s (S.s a) w, 1] ![c, 1] < 1).card ≤ A.card

def MinimalCoordinateBounds (τ : FinitePlaceAffineData K L) : Prop :=
  ∀ (c : FinitePlace L → L) (T : Finset L),
    (∀ x ∈ T, S.P.s₀ * S.A.hh x ≤ S.U ∧ 8 * S.Λ.finite_place_discrepancy S.P.D (τ.u S.s x) c ≤ S.Λ.wt) → T.card ≤ S.P.m

def flag_vanishing_condition (EvenAutomorphicFunctionConditions : L[X][X]) : Prop :=
  EvenAutomorphicFunctionConditions ≠ 0 ∧ EvenAutomorphicFunctionConditions ∈ box S.P.m S.P.m ∧ ∀ x ∈ S.X, ev EvenAutomorphicFunctionConditions (S.coefficient_bound_of_algebraic_independence x) = 0 ∧ ev EvenAutomorphicFunctionConditions (S.coefficient_bound_of_algebraic_independence (S.t x)) = 0

def EventualResidueModel (EvenAutomorphicFunctionConditions : L[X][X]) : Prop :=
  S.flag_vanishing_condition EvenAutomorphicFunctionConditions ∧ ∀ x ∈ S.X, Wro_100 EvenAutomorphicFunctionConditions (2 * S.P.m + 2) (S.s x) ∧ Wro_100 EvenAutomorphicFunctionConditions (2 * S.P.m + 2) (S.s' x)

def modular_subgroup_condition (EvenAutomorphicFunctionConditions characteristic_locus : L[X][X]) : Prop := IsCurveFunctionField S.P.m characteristic_locus ∧ characteristic_locus ∣ EvenAutomorphicFunctionConditions ∧ S.P.N < (S.on characteristic_locus).card

def separates_subsets (ρ : ℝ) (z : L × L) : Prop :=
  S.P.E * S.A'.hh z.2 ≤ ρ * S.P.exists_bounded_conjugate_cocharacter * (S.P.E * S.A.hh z.1) + 2 * S.P.EquivariantPeriodMap * S.U ∧
    S.P.E * S.A.hh z.1 ≤ ρ⁻¹ * S.P.exists_bounded_conjugate_cocharacter * (S.P.E * S.A'.hh z.2) + 2 * S.P.EquivariantPeriodMap * S.U

def characteristic_radius_condition (characteristic_locus : L[X][X]) (ρ : ℝ) : Prop :=
  1 ≤ S.P.m * ρ ∧ ρ ≤ S.P.m ∧ ∃ determinant_product_equations : Finset (L × L), determinant_product_equations.card ≤ 8 * S.P.m ^ 4 * S.P.M * S.P.E ∧
    ∀ z, ev characteristic_locus z = 0 → z ∉ determinant_product_equations → S.separates_subsets ρ z

def AdmissiblePolarPair (EvenAutomorphicFunctionConditions O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ) : Prop :=
  S.EventualResidueModel EvenAutomorphicFunctionConditions ∧ S.modular_subgroup_condition EvenAutomorphicFunctionConditions O₁ ∧ S.modular_subgroup_condition EvenAutomorphicFunctionConditions O₂ ∧ S.characteristic_radius_condition O₁ ρ₁ ∧ S.characteristic_radius_condition O₂ ρ₂ ∧ ρ₁ ≤ ρ₂ ∧
    degree_of_var_sub_const_le_one O₁ * bivariate_degree_1 O₂ ≤ bivariate_degree_1 O₁ * degree_of_var_sub_const_le_one O₂ ∧ ¬ (degree_of_var_sub_const_le_one O₂ = 1 ∧ Associated O₁ O₂)

def affine_place_pair_condition (τ₁ τ₂ : FinitePlaceAffineData K L) (ρ : ℝ) (z : L × L) : Prop :=
  S.separates_subsets ρ z ∧ (S.P.s₁ * S.A.hh z.1 ≤ S.U → S.P.s₁ * S.A'.hh z.2 ≤ S.U →
    S.P.T * S.loc_100 τ₁ z ≤ S.Λ.wt ∧ S.P.T * S.loc_100 τ₂ z ≤ S.Λ.wt)

def has_left_tag (O₁ O₂ : L[X][X]) (τ : FinitePlaceAffineData K L) (x : L) (SubspaceDivisorData : Finset L) : Prop :=
  (∀ v, v ∈ SubspaceDivisorData ↔ Relation.ReflTransGen (SiegelGeneratorStep O₁ O₂) x v) ∧ SubspaceDivisorData.card ≤ S.P.m ∧
    ∀ v ∈ SubspaceDivisorData, Full_1 O₁ O₂ v ∧ (∃ v', SiegelGeneratorStep O₁ O₂ v v' ∧ v' ≠ v) ∧ S.P.T * S.finite_place_distance τ x v ≤ 2 * S.P.m * S.Λ.wt

end ResidueDerivationData
end Setup
end NumberFieldPolynomials_1
