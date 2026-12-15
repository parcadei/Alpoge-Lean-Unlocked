import P.EtaleSolutionProductRatio_M67850

noncomputable section
namespace w_arith.BaseValGeom
open Classical w_arith.PolyValuations Polynomial IntermediateField

section
variable {p : ℕ} (K : Type) {F : Type} [Field K] [Field F] [Algebra K F]

def Place_1 (u : Valuation F Γ) : Prop := (∀ g, eta_100 (u g) = 0) ∧ ∀ c : K, sum_109 (u (algebraMap K F c)) = 0

variable {K}
structure RegularDerivation (D : Derivation K F F) : Prop where
  ker : ∀ g, D g = 0 → ∃ c : K, g = algebraMap K F c
  reg : ∀ u, Place_1 K u → ∀ g, u g ≤ 1 → u (D g) ≤ 1
  const : ∀ g : F, (∀ u, Place_1 K u → u g ≤ 1) → ∃ c : K, g = algebraMap K F c

def valuation_operator_compatibility (p : ℕ) (K : Type) [Field K] [Algebra K F] (valuation_monomial_lt_comparison : Set F) (w : Valuation F Γ) (δ : F → F)
    (u : Valuation F Γ) : Prop :=
  (∀ g ∈ valuation_monomial_lt_comparison, (w g ≤ 1 → u g ≤ 1) ∧
    ∀ c : K, c ≠ 0 → u (g - algebraMap K F c) < 1 → w g = w (algebraMap K F c)) ∧
  ∀ g (c : K), c ≠ 0 → u (g - algebraMap K F c) < 1 → ∃ c' : K, u (δ g - algebraMap K F c') < 1 ∧
    w (algebraMap K F c' - δ (algebraMap K F c)) ≤ w p * w (algebraMap K F c)

variable {D : Derivation K F F}
def BasedComparisonFamily (S : DirectionalValuationData p K F D) (d : S.Dir) : Prop := ∃ c : K, c ≠ 0 ∧ ∀ g, g ≠ 0 →
  S.wei_121 (sum_109 (S.w d g) * algebraMap K F c) ≤ S.wei_121 (D g / g) ∧
  ∀ κ : K, S.wei_121 (D g / g - algebraMap K F κ) < S.wei_121 (algebraMap K F κ) →
    S.wei_121 (sum_109 (S.w d g) * algebraMap K F c) = S.wei_121 (algebraMap K F κ)

structure Core {base : Set F} {valuation_monomial_lt_comparison : (F → F) → Set F} (C : Complex p K F D base valuation_monomial_lt_comparison) where
  core : C.V → Prop
  up : ∀ x, (C.S x).Dir
  mul_eq_map_inv_of_inv_eq : ∀ x, Bool → (C.S x).Dir
  height : C.V → ℕ
  side : ∀ e e', C.Edge e e' → (¬ core e'.1 ∧ e'.2 = up e'.1 ∧ height e'.1 < height e.1) ∨
    (¬ core e.1 ∧ e.2 = up e.1) ∨
    (core e.1 ∧ core e'.1 ∧ BasedComparisonFamily (C.S e.1) e.2 ∧ ∃ b, e.2 = mul_eq_map_inv_of_inv_eq e.1 b)
  full : ∀ g ∈ base, ∀ h ∈ base, D (g / h) ≠ 0 → ∃ x d, (C.S x).w d g < (C.S x).w d h
  marks : ∀ u, Place_1 K u → (∃ g ∈ base, sum_109 (u g) ≠ 0) →
    ∃ x d, valuation_operator_compatibility p K (valuation_monomial_lt_comparison ((C.S x).δ d)) ((C.S x).w d) ((C.S x).δ d) u

structure TateNormalFormCoordinates (D : Derivation K F F) (α : K) (x y : F) : Prop where
  eq : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3
  free : Transcendental K x
  gen : K⟮x, y⟯ = ⊤
  field : D x = 2 * y + algebraMap K F α * x + 1
end

section
variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
  (l : PadicAlgCl p → PadicAlgCl p)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

def valuation_extension_condition_12 : Prop := (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : K)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : K)‖ * max ‖a‖ ‖b‖) ∧ ‖l p - 1‖ ≤ ‖(p : K)‖

variable {p}
def GeneratedFunctionAlgebra (c a : K) : Prop := ‖a‖ < 1 ∧ (c = 0 ∨ ‖c‖ < ‖a‖)
def SmallRangeSequence (c a ρ : K) : Prop := (GeneratedFunctionAlgebra c a ∨ a = 0) ∧ ρ ≠ 0 ∧ ‖ρ‖ < 1 ∧ ‖c‖ < max ‖a‖ ‖ρ‖

variable {F}
structure FermionicVacuumRelations (D : Derivation K F F) (z : F) (c : K) where
  v : K → K → Valuation F Γ
  u : K → Valuation F Γ
  thin : ‖c‖ < 1
  real : ∀ a ρ g, sum_109 (v a ρ g) = 0
  norm : ∀ a ρ (t : K), eta_100 (v a ρ (ι t)) = Real.log ‖t‖
  pow_dvd_of_mem_sup_span : ∀ a ρ, SmallRangeSequence c a ρ → ∀ P : K[X],
    v a ρ (aeval ((z - ι a) / ι ρ) P) = P.support.sup fun n => v a ρ (ι (P.coeff n))
  sta_101 : ∀ a ρ b σ, SmallRangeSequence c a ρ → SmallRangeSequence c b σ → ‖ρ‖ = ‖σ‖ → ‖a - b‖ ≤ ‖ρ‖ → v a ρ = v b σ
  place : ∀ a, GeneratedFunctionAlgebra c a → Place_1 K (u a) ∧ sum_109 (u a (z - ι a)) = 1
  split : ∀ g, g ≠ 0 → ∃ P Q : K[X], (∀ a ρ, SmallRangeSequence c a ρ → v a ρ (g * aeval z Q / aeval z P - 1) < 1) ∧
    ∀ a, GeneratedFunctionAlgebra c a → ∃ t : K, ‖t‖ < 1 ∧ u a (g * aeval z Q / aeval z P - 1 - ι t) < 1
  dense : ∀ a ρ, SmallRangeSequence c a ρ → ∀ g (t : K), t ≠ 0 → ∃ P Q : K[X],
    v a ρ (g - aeval z P / aeval z Q) < v a ρ (ι t)
  exists_eval_growth_lipschitz : ∀ a ρ, SmallRangeSequence c a ρ → ∀ g, v a ρ (D g * ι ρ) ≤ v a ρ g * v a ρ (D z)

structure AnalyticLocalSection (D : Derivation K F F) (z : F) (c : K) extends FermionicVacuumRelations D z c where
  δ : K → F → F
  ap : ∀ a ρ, SmallRangeSequence c a ρ → WeightedFiberEstimate p (v a ρ) (δ a)
  algebraic_relation_of_cofinite_specializations : ∀ a (t : K), δ a (ι t) = ι (t * l t)
  compat : ∀ a b ρ, SmallRangeSequence c a ρ → SmallRangeSequence c b ρ → ‖a - b‖ ≤ ‖ρ‖ →
    ∃ φ : F, ∀ g, v a ρ (δ b g - δ a g - φ * D g) ≤ v a ρ p * v a ρ g
  exists_int_of_linear_tests : ∀ a b g, GeneratedFunctionAlgebra c b → u b g ≤ 1 → u b (δ a g) ≤ 1
  centre : ∀ a g, GeneratedFunctionAlgebra c a → u a (δ a g) ≤ u a g ∧ ∀ t : K, t ≠ 0 → u a (g - ι t) < 1 →
    ∃ t' : K, u a (δ a g - ι t') < 1 ∧ ‖t' - t * l t‖ ≤ ‖(p : K)‖ * ‖t‖

variable {l}
def AnalyticLocalSection.Germ {D : Derivation K F F} {z : F} {c : K} (H : AnalyticLocalSection l D z c) (b : Bool)
    (w : Valuation F Γ) : Prop := (b = false → c ≠ 0) ∧ ∀ g, g ≠ 0 → ∃ r : ℝ, r < 1 ∧ ∀ ρ, SmallRangeSequence c 0 ρ →
      r < ‖if b then ρ else c / ρ‖ →
      eta_100 (H.v 0 ρ g) = eta_100 (w g) + sum_109 (w g) * Real.log ‖if b then ρ else c / ρ‖

def AnalyticLocalSection.analytic_local_section_condition_1 {D : Derivation K F F} {z : F} {c : K} (H : AnalyticLocalSection l D z c) : Prop :=
  ∃ κ : K, κ ≠ 0 ∧ ∀ a ρ, SmallRangeSequence c a ρ → H.v a ρ (D z / (ι κ * if c = 0 then 1 else z) - 1) < 1

variable (l)
structure PolynomialReconstructionConditions (D : Derivation K F F) where
  V : Type
  finite : Finite V
  root : V
  S : V → DirectionalValuationData p K F D
  I : Type
  z : I → F
  c : I → K
  H : ∀ i, AnalyticLocalSection l D (z i) (c i)
  is_term_eval_section : (Σ x, (S x).Dir) → I × Bool
  inj : Function.Injective is_term_eval_section
  exists_theta_mem_mul_with_smul_identity : ∀ i b, (b = false → c i ≠ 0) → ∃ e, is_term_eval_section e = (i, b)
  germ : ∀ e, (H (is_term_eval_section e).1).Germ (is_term_eval_section e).2 ((S e.1).w e.2) ∧ (S e.1).δ e.2 = (H (is_term_eval_section e).1).δ 0
  valuation_condition_at_each_index : ∀ i, (H i).analytic_local_section_condition_1
  two : ∀ x, ∃ t : Bool → (S x).Dir, ∀ d, c (is_term_eval_section ⟨x, d⟩).1 ≠ 0 → ∃ b, d = t b
  conn : ∀ x, Relation.ReflTransGen (fun y y' => ∃ d d', (is_term_eval_section ⟨y, d⟩).1 = (is_term_eval_section ⟨y', d'⟩).1) root x
  integral_coordinate_specialization : ∀ g : F, {i | ∃ a, GeneratedFunctionAlgebra (c i) a ∧ sum_109 ((H i).u a g) ≠ 0}.Finite
  all : ∀ u, Place_1 K u → (∃ g, sum_109 (u g) ≠ 0) → ∃ i a, GeneratedFunctionAlgebra (c i) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1

variable {l}
structure IsIntegralPlanePresentation (z : F) (c : K) (η : F) (Φ : MvPolynomial (Fin 3) K) : Prop where
  thin : ‖c‖ < 1
  free : Transcendental K z
  gen : K⟮z, η⟯ = ⊤
  int : ∀ m, ‖Φ.coeff m‖ ≤ 1
  zero : ‖Φ.coeff 0‖ < 1
  one : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1
  root : η = MvPolynomial.aeval ![z, ι c / z, η] Φ
  least : (X - MvPolynomial.aeval ![C z, C (ι c / z), X] Φ : F[X]).natDegree = Module.finrank K⟮z⟯ F

def exists_column_choice_for_det_product (z : F) (c : K) (η : F) : Set F := {g | ∃ A B : MvPolynomial (Fin 3) K, (∀ m, ‖A.coeff m‖ ≤ 1) ∧
  (∀ m, ‖B.coeff m‖ ≤ 1) ∧ ‖B.coeff 0‖ = 1 ∧
  g = MvPolynomial.aeval ![z, ι c / z, η] A / MvPolynomial.aeval ![z, ι c / z, η] B}

structure FermionicVacuumRelations.AuxiliarySizeBounds {D : Derivation K F F} {z : F} {c : K} (H : FermionicVacuumRelations D z c) (η : F) : Prop where
  small : ∀ a ρ, SmallRangeSequence c a ρ → H.v a ρ η < 1
  value : ∀ a, GeneratedFunctionAlgebra c a → ∃ t : K, ‖t‖ < 1 ∧ H.u a (η - ι t) < 1
  only : ∀ a u (t : K), GeneratedFunctionAlgebra c a → Place_1 K u → u (z - ι a) < 1 → ‖t‖ < 1 → u (η - ι t) < 1 →
    ∀ g, u g ≤ 1 ↔ H.u a g ≤ 1
def respects_degree_bound (z : F) (c : K) (η : F) : Prop := ∀ g : F, g ≠ 0 → ∃ P Q : K[X], IsCoprime P Q ∧ P ≠ 0 ∧ Q ≠ 0 ∧
  g * aeval z Q / aeval z P ∈ exists_column_choice_for_det_product z c η ∧ aeval z P / (g * aeval z Q) ∈ exists_column_choice_for_det_product z c η
def SublatticeShiftAndTailConditions (α : K) : Prop := (‖α‖ ≤ 1 ∧ ‖α ^ 3 - 27‖ = 1) ∨ 1 < ‖α‖
end

end w_arith.BaseValGeom
