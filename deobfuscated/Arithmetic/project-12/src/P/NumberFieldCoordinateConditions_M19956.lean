import P.FieldValuedPoint_M60787
import P.ParameterFamilyControl_M87680

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom Polynomial

variable (K : Type) {F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

def LocalBasisConditions (w : Valuation F Γ) : Prop := ∀ c c' : K, w (ι c) ≤ w (ι c') ↔ ‖c‖ ≤ ‖c'‖
def ValuationIntegralityCriterion (t : F) : Set (Valuation F Γ) :=
  {w | LocalBasisConditions K w ∧ ∀ P : K[X], w (aeval t P) = P.support.sup fun n => w (ι (P.coeff n))}
def IsFiniteOrbitCover (t : F) (k : ℕ) : Set F := {g | ∀ u, Place_1 K u → u g ≤ max 1 (u t) ^ k}
def Le (t g : F) (r : ℝ) : Prop := ∀ w ∈ ValuationIntegralityCriterion K t, ∀ c : K, r ≤ ‖c‖ → w g ≤ w (ι c)
def IntegralLieBracketBasis (t g : F) (r : ℝ) : Prop := ∃ r' < r, Le K t g r'
def arithmetic_function_family_of_intertwining (q : ℝ) : ℝ := (2 : ℝ) ^ (-q)

variable {K}
def AdmissibleScale (D : Derivation K F F) : Prop :=
  ∀ (base : Set F) (valuation_monomial_lt_comparison : (F → F) → Set F), base.Finite → (∀ δ, (valuation_monomial_lt_comparison δ).Finite) →
    ∃ C : Complex 2 K F D base valuation_monomial_lt_comparison, Nonempty (Core C) ∧ (∀ x, LevelSeven_1.direction_set_condition_1 (C.S x) ∅ ∧ LocalBasisConditions K (C.S x).wei_121) ∧
      (∀ g ∈ base, ∀ h ∈ base, ∀ w ∈ ValuationIntegralityCriterion K (g / h), ∃ x, (C.S x).wei_121.IsEquiv w) ∧
      ∀ e e', C.Edge e e' → ∀ g ∈ valuation_monomial_lt_comparison ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
        (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1

structure Frame (D : Derivation K F F) (t : F) where
  V : Type
  finite : Finite V
  root : V
  S : V → DirectionalValuationData 2 K F D
  pow_dvd_of_mem_sup_span : ∀ x, (S x).wei_121 ∈ ValuationIntegralityCriterion K t
  exists_theta_mem_mul_with_smul_identity : ∀ w ∈ ValuationIntegralityCriterion K t, ∃ x, (S x).wei_121.IsEquiv w
  empty_set_condition : ∀ x, LevelSeven_1.direction_set_condition_1 (S x) ∅
  Adj : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Adj ⟨y, d⟩ ⟨z, d'⟩) root x

variable {D : Derivation K F F} {t : F}
def Frame.Num_100 (Φ : Frame D t) (k : ℕ) (y : Φ.V → F) : Prop :=
  (∀ x d, (Φ.S x).w d (y x) ≤ max 1 ((Φ.S x).w d t) ^ k) ∧
  ∀ e e', Φ.Adj e e' → ∀ m ∈ ({1, t} : Set F), (Φ.S e.1).w e.2 m = max 1 ((Φ.S e.1).w e.2 t) →
    (Φ.S e'.1).w e'.2 m = max 1 ((Φ.S e'.1).w e'.2 t) ∧ ∃ c : K,
      (Φ.S e.1).w e.2 (y e.1 / m ^ k - ι c) < 1 ∧ (Φ.S e'.1).w e'.2 (y e'.1 / m ^ k - ι c) < 1
def Frame.AuxiliarySizeBounds (Φ : Frame D t) (G : Set (ℕ × F)) : Prop :=
  ∀ s ∈ G, s.2 ∈ IsFiniteOrbitCover K t s.1 → Le K t s.2 1 → Φ.Num_100 s.1 fun _ => s.2

variable (K t)
structure Spec : Prop where
  val : ∀ k g r u (b c : K), g ∈ IsFiniteOrbitCover K t k → 0 ≤ r → Le K t g r → Place_1 K u → u (t - ι b) < 1 → ‖b‖ ≤ 1 →
    u (g - ι c) < 1 → ‖c‖ ≤ r
  etale_solution_iff : ∀ k g, g ∈ IsFiniteOrbitCover K t k → ¬ IntegralLieBracketBasis K t g 1 → ∃ (u : Valuation F Γ) (b c : K), Place_1 K u ∧ u (t - ι b) < 1 ∧
    ‖b‖ ≤ 1 ∧ u (g - ι c) < 1 ∧ 1 ≤ ‖c‖
  opt : ∀ k n (f : Fin n → F) g, g ∈ IsFiniteOrbitCover K t k → (∀ i, f i ∈ IsFiniteOrbitCover K t k ∧ Le K t (f i) 1) →
    (∀ c : Fin n → K, IntegralLieBracketBasis K t (∑ i, ι (c i) * f i) 1 → ∀ i, ‖c i‖ < 1) →
    ∃ c : Fin n → K, ∀ (π : K) (c' : Fin n → K),
      IntegralLieBracketBasis K t ((g - ∑ i, ι (c i) * f i) / ι π - ∑ i, ι (c' i) * f i) 1 → ∀ i, ‖c' i‖ < 1

variable {K} (D) (a : Fin 4 → F) (la : K)
def is_term_sum : F := a 2 - 1
def valuation_parameter_2 : F := a 0 - a 1
def exists_coordinate_slice_degree_lt_three (i j : Fin 4) : F := exi_101 D a j i / ι la
def eval_product_coeff_relation : F := a 0 ^ 4 + 1 - a 1 ^ 4 - a 2 ^ 4
structure ResidueDerivationData : Prop where
  flow : RegularDerivation D
  has_100 : IsCurveFunctionField K F
  exists_local_modular_solution : ExtValProp.Com_101 D a
  exists_residue_vector_of_nonzero : ExtValProp.quartic_coordinate_condition K a
  one : a 3 = 1
  ne : la ≠ 0
  le : ∀ i j, Le K (a 1) (a i) 1 ∧ Le K (a 1) (exists_coordinate_slice_degree_lt_three D a la i j) 1
  speed : IntegralLieBracketBasis K (a 1) (exists_coordinate_slice_degree_lt_three D a la 0 2 - a 0 * a 2) 1
def SubobjectIntervalQuotient : Prop := ∀ (G : Set (ℕ × F)) (μ : ℝ) (κ π : K) (frame_residual mixed_anticommutator_eq_scaled_delta : F), G.Finite → arithmetic_function_family_of_intertwining (1 / 4) ≤ μ → μ ≤ 1 →
  Le K (a 1) (is_term_sum a) μ → Le K (a 1) (valuation_parameter_2 a) μ → ‖2 * κ‖ * μ ^ 2 < ‖π‖ → frame_residual ∈ IsFiniteOrbitCover K (a 1) 3 → mixed_anticommutator_eq_scaled_delta ∈ IsFiniteOrbitCover K (a 1) 3 →
  Le K (a 1) (ι κ * eval_product_coeff_relation a ^ 2 * exists_coordinate_slice_degree_lt_three D a la 0 2 / 2 - a 1 ^ 7 * frame_residual - mixed_anticommutator_eq_scaled_delta) ‖π‖ →
  ∃ Φ : Frame D (a 1), Φ.AuxiliarySizeBounds G ∧ ∃ y y', Φ.Num_100 3 y ∧ Φ.Num_100 3 y' ∧ ∀ x, (Φ.S x).wei_121
    ((ι κ * eval_product_coeff_relation a ^ 2 * exists_coordinate_slice_degree_lt_three D a la 0 2 / 2 - a 1 ^ 7 * frame_residual - mixed_anticommutator_eq_scaled_delta) / ι π - a 1 ^ 7 * y x - y' x) < 1
def ArithmeticScaleConditions : Prop := ResidueDerivationData D a la ∧ Spec K (a 1) ∧ SubobjectIntervalQuotient D a la

variable (K)
def ThetaRelationEmbedding (v : K) : Prop :=
  IntegralLieBracketBasis K (a 1) (is_term_sum a - ι v * (1 + a 1)) ‖v‖ ∧ IntegralLieBracketBasis K (a 1) (valuation_parameter_2 a - ι v * (1 + a 1)) ‖v‖
def DifferentialCoordinateSystem : Prop := ∃ v : K, ‖v‖ = 1 ∧ ‖v - 1‖ = 1 ∧ ThetaRelationEmbedding K a v
def PolynomialEliminationData : Prop := IntegralLieBracketBasis K (a 1) (is_term_sum a) 1 ∧ IntegralLieBracketBasis K (a 1) (valuation_parameter_2 a) 1
def uniform_number_field_property_2 : Prop := ∃ (u : Valuation F Γ) (c : K), Place_1 K u ∧ u (a 0) < 1 ∧ u (a 1 - ι c) < 1 ∧ arithmetic_function_family_of_intertwining (1 / 4) ≤ ‖c‖ ∧ ‖c‖ ≤ 1
def Wro_100 : Prop := Le K (a 1) (is_term_sum a) (arithmetic_function_family_of_intertwining (1 / 4)) ∧ Le K (a 1) (valuation_parameter_2 a) (arithmetic_function_family_of_intertwining (1 / 4))
def submodule_group_condition_8 : Prop := ∃ (α v₁ v₂ ρ : K) (s : F), α ^ 4 = 2 ∧ ‖α‖ < ‖v₁‖ ∧ ‖v₁‖ < 1 ∧ ‖v₁ - v₂‖ ≤ ‖ρ‖ ∧
  ρ ^ 2 = α * v₁ * (1 + v₂) ∧ is_term_sum a = ι v₁ * a 1 + ι v₂ + ι ρ * s ∧ IntegralLieBracketBasis K (a 1) (s ^ 2 - a 1) 1 ∧
  Le K (a 1) (valuation_parameter_2 a - is_term_sum a) ‖ρ‖
def admissible_support_index (t x y z : F) (r : ℝ) : Prop := ∃ k c : K, ‖k - 1‖ < 1 ∧ ‖c ^ 4 - 2‖ < 1 / 2 ∧
  Le K t (x ^ 2 + ι k * y ^ 2 - ι c * z) r
def SquareCornerBounds (r : ℝ) : Prop := admissible_support_index K (a 1) (a 0) (a 1) (a 2) r ∧ admissible_support_index K (a 1) (a 2) 1 (a 0 * a 1) r
variable {K}
def PadicPointProximity : Prop := (∃ v : K, ‖v ^ 8 - 2‖ < 1 / 2 ∧ ThetaRelationEmbedding K a v) ∧ (∃ s, IntegralLieBracketBasis K (a 1) (s ^ 2 - a 1) 1) ∧
  (∃ k k' : K, Le K (a 1) (a 2 ^ 8 - ι k * a 1 ^ 8 - ι k') (arithmetic_function_family_of_intertwining (7 / 4))) ∧
  ∃ k : K, Le K (a 1) (exists_coordinate_slice_degree_lt_three D a la 0 2 - ι k * a 0 * a 2) (arithmetic_function_family_of_intertwining (3 / 2))

def field_tower_principle_1 {R : Type} [Field R] (u : Fin 4 → R) : Prop := ∃ (σ : Equiv.Perm (Fin 4)) (α A B C E : R), α ^ 4 = 2 ∧
  A ^ 8 = u (σ 0) ∧ B ^ 8 = u (σ 1) ∧ C ^ 8 = -u (σ 2) ∧ E ^ 8 = -u (σ 3) ∧
  A ^ 2 + B ^ 2 = α * C * E ∧ C ^ 2 + E ^ 2 = α * A * B
def valuation_monomial_lt_comparison {R : Type} [Field R] (a : Fin 4 → R) : Fin 4 → R := ![a 0 ^ 8, -a 1 ^ 8, -a 2 ^ 8, a 3 ^ 8]

end w_arith.ValueGroupArithmetic
