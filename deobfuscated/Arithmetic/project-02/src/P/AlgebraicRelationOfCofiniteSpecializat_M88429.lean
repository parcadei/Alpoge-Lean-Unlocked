import P.PolynomialAtlasHypotheses_M21913
import P.ValuationNormMeanHypotheses_M70465
import P.ResidueCongrMul_M50120

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2

open Module Polynomial
open scoped NNReal Classical

structure AlgebraicallyClosedValuedExtension (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0) : Prop where
  char : CharZero L
  is_alg_closed_1 : IsAlgClosed L
  closed : IsAlgClosed Ω
  const : ∀ a : L, a ≠ 0 → b (algebraMap L Ω a) = 1
  residue : ∀ a, b a ≤ 1 → ∃ c : L, b (a - algebraMap L Ω c) < 1
  small : ∃ c, c ≠ 0 ∧ b c < 1

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def adjoin_image_eq_top_of_base_change (b : Valuation Ω ℝ≥0) (p : Polynomial Ω) : ℝ≥0 := p.support.sup fun k => b (p.coeff k)

def LocalPolynomialReduction (b : Valuation Ω ℝ≥0) (p : Polynomial Ω) (p' : Polynomial L) : Prop :=
  ∀ k, b (p.coeff k - algebraMap L Ω (p'.coeff k)) < 1

variable (L) in
structure GaussNormLaws (b : Valuation Ω ℝ≥0) : Prop where
  coeff : ∀ p k, b (p.coeff k) ≤ adjoin_image_eq_top_of_base_change b p
  exists_strip_exp_power : ∀ p, ∃ k, adjoin_image_eq_top_of_base_change b p = b (p.coeff k)
  zero : ∀ p, adjoin_image_eq_top_of_base_change b p = 0 ↔ p = 0
  add : ∀ p q, adjoin_image_eq_top_of_base_change b (p + q) ≤ max (adjoin_image_eq_top_of_base_change b p) (adjoin_image_eq_top_of_base_change b q)
  mul : ∀ p q, adjoin_image_eq_top_of_base_change b (p * q) = adjoin_image_eq_top_of_base_change b p * adjoin_image_eq_top_of_base_change b q
  const : ∀ c, adjoin_image_eq_top_of_base_change b (C c) = b c
  lin : ∀ c, adjoin_image_eq_top_of_base_change b (X - C c) = max 1 (b c)
  eval : ∀ p c, b c ≤ 1 → b (p.eval c) ≤ adjoin_image_eq_top_of_base_change b p
  red : ∀ p, adjoin_image_eq_top_of_base_change b p ≤ 1 → ∃ p' : Polynomial L, LocalPolynomialReduction b p p'
  uniq : ∀ p (p' p'' : Polynomial L), LocalPolynomialReduction b p p' → LocalPolynomialReduction b p p'' → p' = p''
  size : ∀ p (p' : Polynomial L), LocalPolynomialReduction b p p' → adjoin_image_eq_top_of_base_change b p ≤ 1 ∧ (p' = 0 ↔ adjoin_image_eq_top_of_base_change b p < 1)
  lift : ∀ p' : Polynomial L, LocalPolynomialReduction b (p'.map (algebraMap L Ω)) p'
  residue_reduction_add : ∀ p q (p' q' : Polynomial L), LocalPolynomialReduction b p p' → LocalPolynomialReduction b q q' → LocalPolynomialReduction b (p + q) (p' + q')
  reduce_prime_pow_mul : ∀ p q (p' q' : Polynomial L), LocalPolynomialReduction b p p' → LocalPolynomialReduction b q q' → LocalPolynomialReduction b (p * q) (p' * q')
  det_approx_eq : ∀ (d : ℕ) (m : Matrix (Fin d) (Fin d) (Polynomial Ω)) (m' : Matrix (Fin d) (Fin d) (Polynomial L)),
    (∀ i j, LocalPolynomialReduction b (m i j) (m' i j)) → LocalPolynomialReduction b m.det m'.det
  between : ∀ c c' : Ω, b c < b c' → ∃ e, b c < b e ∧ b e < b c'
  exists_small_power_specialization : ∀ s : ℝ≥0, 0 < s → ∃ c, c ≠ 0 ∧ b c < s

def is_valid_search_procedure (b : Valuation Ω ℝ≥0) {ι : Type} (v : ι → Valuation F ℝ≥0) (z : F) : Prop :=
  ∀ w, IntegralValuationPresentation b w z ↔ ∃ i, v i = w

def valuation_aggregate {ι : Type} [Fintype ι] (v : ι → Valuation F ℝ≥0) (a : F) : ℝ≥0 := Finset.univ.sup fun i => v i a

def edge_embedding_compatible (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) : Prop :=
  (∀ c, w (algebraMap Ω F c) = b c) ∧ ∀ f, ∃ c, w f = b c

variable (Ω) in
abbrev algebraic_relation_of_cofinite_specializations (c : L) : F := algebraMap Ω F (algebraMap L Ω c)

def scaled_ball_mean_le_integral (x : F) (a a' : Ω) : F := (x - algebraMap Ω F a) / algebraMap Ω F (a' - a)

structure SeparatedValuationCenters (b : Valuation Ω ℝ≥0) (B : Finset Ω) (p : Ω × Ω → Ω) : Prop where
  valuation_eq_one_and_power_bound : ∀ π ∈ B.offDiag, b (p π - π.1) = b (π.2 - π.1)
  off : ∀ π ∈ B.offDiag, ∀ a ∈ B, b (π.2 - π.1) ≤ b (p π - a)
  nonproportional_of_distinct_unit_residues : ∀ π ∈ B.offDiag, ∀ π' ∈ B.offDiag, π ≠ π' → b (π.2 - π.1) ≤ b (p π - p π')

def pair_transform (x : F) (p : Ω × Ω → Ω) (π : Ω × Ω) : F := algebraMap Ω F (π.2 - π.1) / (x - algebraMap Ω F (p π))

def FiniteFieldFamily.analytic_growth_bound_of_local_estimates (S : FiniteFieldFamily L) (β : S.monodromy_comparison_condition) : ℤ := (S.X β.1).K β.2

namespace ResidueValuationFamily
variable {S : FiniteFieldFamily L} (V : ResidueValuationFamily F S) (b : Valuation Ω ℝ≥0)

variable (Ω) in
def A (f : F) : Set F := {a | (∀ x : Place_1 Ω F, x.finrank_le_sum_local_contributions 0 f → x.finrank_le_sum_local_contributions 0 a) ∧ ∀ i, V.v i a ≤ 1}

def ev (β : S.monodromy_comparison_condition) (a : F) : L := β.2.val (V.red β.1 a)

def EquivariantDomainMap (f : F) (β : S.monodromy_comparison_condition) : Prop := β.2.finrank_le_sum_local_contributions 0 (V.red β.1 f)

def padic_matrix_polynomial_condition (β : S.monodromy_comparison_condition) (a : F) : Prop := V.v β.1 a ≤ 1 ∧ β.2.finrank_le_sum_local_contributions 1 (V.red β.1 a)

variable (Ω) in
def ReciprocalAffineCharts (f : F) (β β' : S.monodromy_comparison_condition) : Prop := V.EquivariantDomainMap f β ∧ V.EquivariantDomainMap f β' ∧ ∀ a ∈ V.A Ω f, V.ev β a = V.ev β' a

def SubspaceDivisorData (f : F) (β : S.monodromy_comparison_condition) (x : Place_1 Ω F) : Prop :=
  V.EquivariantDomainMap f β ∧ x.finrank_le_sum_local_contributions 0 f ∧ ∀ a ∈ V.A Ω f, b (x.val a - algebraMap L Ω (V.ev β a)) < 1

variable (Ω) in
def height_estimate_of_quartic_duplication (β : S.monodromy_comparison_condition) (a : F) : ℤ := β.2.valuation_pow_degree_le_of_total_degree_le (V.red β.1 ((Classical.epsilon fun c : Ω => V.v β.1 (c • a) = 1) • a))

def Loc (β : S.monodromy_comparison_condition) (C : Place_1 Ω F → Prop) : Set F :=
  {a | (∀ x, C x → x.finrank_le_sum_local_contributions 0 a) ∧ V.v β.1 a ≤ 1 ∧ V.v (S.adj_100 β).1 a ≤ 1}

structure NormalLevelSubgroup : Prop where
  valuation_condition_9 : ∀ i, edge_embedding_compatible b (V.v i)
  smul : ∀ i (c : Ω) a, V.v i (c • a) = b c * V.v i a
  scale : ∀ i a, a ≠ 0 → ∃ c : Ω, V.v i (c • a) = 1
  zero : ∀ i, V.red i 0 = 0
  one : ∀ i, V.red i 1 = 1
  neg : ∀ i a, V.v i a ≤ 1 → V.red i (-a) = -V.red i a
  sub : ∀ i a a', V.v i a ≤ 1 → V.v i a' ≤ 1 → V.red i (a - a') = V.red i a - V.red i a'
  pow : ∀ i a (n : ℕ), V.v i a ≤ 1 → V.red i (a ^ n) = V.red i a ^ n
  inv : ∀ i a, V.v i a = 1 → V.red i a⁻¹ = (V.red i a)⁻¹
  sum : ∀ i (J : Type) (s : Finset J) (a : J → F), (∀ j ∈ s, V.v i (a j) ≤ 1) →
    V.red i (∑ j ∈ s, a j) = ∑ j ∈ s, V.red i (a j)
  prod : ∀ i (J : Type) (s : Finset J) (a : J → F), (∀ j ∈ s, V.v i (a j) ≤ 1) →
    V.red i (∏ j ∈ s, a j) = ∏ j ∈ s, V.red i (a j)
  const : ∀ i (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 → V.red i (algebraMap Ω F c) = algebraMap L (S.K i) l
  residue_algebra_map_mul : ∀ i (c : Ω) (l : L) a, b (c - algebraMap L Ω l) < 1 → V.v i a ≤ 1 → V.red i (c • a) = l • V.red i a
  poly : ∀ i f (p : Polynomial Ω) (p' : Polynomial L), V.v i f ≤ 1 → LocalPolynomialReduction b p p' →
    V.red i (aeval f p) = aeval (V.red i f) p'
  pow_dvd_of_mem_sup_span : ∀ i f, IntegralValuationPresentation b (V.v i) f ↔ V.v i f ≤ 1 ∧ ∀ l : L, V.red i f ≠ algebraMap L (S.K i) l
  integral_valuation_presentation : ∀ i, IntegralValuationPresentation b (V.v i) (V.z i)
  eq_dehomogenization_of_homogeneous_iff : ∀ (β : S.monodromy_comparison_condition) a (c : Ω), V.v β.1 (c • a) = 1 → V.height_estimate_of_quartic_duplication Ω β a = β.2.valuation_pow_degree_le_of_total_degree_le (V.red β.1 (c • a))
  translate_arithmetic_action : ∀ β a a', a ≠ 0 → a' ≠ 0 → V.height_estimate_of_quartic_duplication Ω β (a * a') = V.height_estimate_of_quartic_duplication Ω β a + V.height_estimate_of_quartic_duplication Ω β a'
  even_height_inequalities_zero : ∀ β (c : Ω), c ≠ 0 → V.height_estimate_of_quartic_duplication Ω β (algebraMap Ω F c) = 0

structure IntegralValuationGenerator (f : F) : Prop where
  pow_dvd_of_mem_sup_span : ∀ i, IntegralValuationPresentation b (V.v i) f
  valuation_section_criterion : ∀ c : Ω, f ≠ algebraMap Ω F c
  ring : ∃ R : Subring F, (R : Set F) = V.A Ω f
  self : f ∈ V.A Ω f
  const : ∀ c : Ω, b c ≤ 1 → algebraMap Ω F c ∈ V.A Ω f
  reg : ∀ a ∈ V.A Ω f, ∀ β, V.EquivariantDomainMap f β → V.EquivariantDomainMap a β
  point : ∀ a ∈ V.A Ω f, ∀ x : Place_1 Ω F, x.finrank_le_sum_local_contributions 0 f → b (x.val f) ≤ 1 → b (x.val a) ≤ 1
  val : ∀ a ∈ V.A Ω f, ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → w f ≤ 1 →
    w a ≤ 1 ∧ ∀ l : L, w (f - algebraic_relation_of_cofinite_specializations Ω l) < 1 → ∃ l' : L, w (a - algebraic_relation_of_cofinite_specializations Ω l') < 1
  ev_add : ∀ β, V.EquivariantDomainMap f β → ∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, V.ev β (a + a') = V.ev β a + V.ev β a'
  ev_mul_congr : ∀ β, V.EquivariantDomainMap f β → ∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, V.ev β (a * a') = V.ev β a * V.ev β a'
  eventually_eq_of_finite : ∀ β (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 → V.ev β (algebraMap Ω F c) = l
  fibre : ∀ l : L, {β : S.monodromy_comparison_condition | V.EquivariantDomainMap f β ∧ V.ev β f = l}.Finite ∧
    ∀ i, ∃ P : Place_1 L (S.K i), V.EquivariantDomainMap f ⟨i, P⟩ ∧ V.ev ⟨i, P⟩ f = l
  fin : ∀ β, {β' | V.ReciprocalAffineCharts Ω f β β'}.Finite
  saturation_of_divisor_data : ∀ β β' x, V.SubspaceDivisorData b f β x → (V.SubspaceDivisorData b f β' x ↔ V.ReciprocalAffineCharts Ω f β β')
  clear : ∀ a : F, ∃ p : Polynomial Ω, adjoin_image_eq_top_of_base_change b p = 1 ∧ (∀ x : Place_1 Ω F, x.finrank_le_sum_local_contributions 0 f → x.finrank_le_sum_local_contributions 0 (aeval f p * a)) ∧
    ∀ c, p.IsRoot c → ∃ x : Place_1 Ω F, x.finrank_le_sum_local_contributions 0 f ∧ x.val f = c ∧ ¬x.finrank_le_sum_local_contributions 0 a

structure TranscendentalPlaceData (f : F) : Prop where
  full : is_valid_search_procedure b V.v f
  glue : ∀ β ∈ S.filtration_data_of_injective_cast, V.ReciprocalAffineCharts Ω f β (S.adj_100 β)
  count : 2 * (prime_matrix_condition_of_siegel_geometry Ω F + S.n) ≤ 2 * ∑ i, prime_matrix_condition_of_siegel_geometry L (S.K i) + S.filtration_data_of_injective_cast.card + 2

structure Germ (β : S.monodromy_comparison_condition) (C : Place_1 Ω F → Prop) : Prop where
  exists_strip_exp_power : ∃ x, C x
  value : ∀ a ∈ V.Loc β C, V.EquivariantDomainMap a β ∧ ∀ x, C x → b (x.val a - algebraMap L Ω (V.ev β a)) < 1
  lift : ∀ y, β.2.finrank_le_sum_local_contributions 0 y → ∃ a ∈ V.Loc β C, V.red β.1 a = y ∧
    (β ∈ S.filtration_data_of_injective_cast → V.red (S.adj_100 β).1 a = algebraMap L _ (β.2.val y))
  slope : ∀ a, a ≠ 0 → ∑ᶠ (x) (_ : C x), x.valuation_pow_degree_le_of_total_degree_le a = V.height_estimate_of_quartic_duplication Ω β a + if β ∈ S.filtration_data_of_injective_cast then V.height_estimate_of_quartic_duplication Ω (S.adj_100 β) a else 0

def WronskianValuationBounds (β β' : S.monodromy_comparison_condition) (C : Place_1 Ω F → Prop) (t : F) : Prop := (∀ x, C x → x.valuation_pow_degree_le_of_total_degree_le t = 0) ∧ V.v β.1 t ≠ V.v β'.1 t

structure FramePoleData (X : Frame Ω F) (B : Finset Ω) (f : F) : Prop where
  full : is_valid_search_procedure b V.v f
  exists_integral_tuple_nonvanishing : ∀ y : Place_1 Ω F, y.finrank_le_sum_local_contributions 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B
  vert : ∀ i, ∃ π ∈ B.offDiag, V.z i = scaled_ball_mean_le_integral X.x π.1 π.2
  pole : ∃ p, SeparatedValuationCenters b B p ∧ ∀ π ∈ B.offDiag, pair_transform X.x p π ∈ V.A Ω f
  mab_100 : ∀ y : Place_1 Ω F, (y.finrank_le_sum_local_contributions 0 X.x → y.val X.x ∈ B) → y.finrank_le_sum_local_contributions 0 f ∧ b (y.val f) ≤ 1
  inf : ∀ β : S.monodromy_comparison_condition, ¬β.2.finrank_le_sum_local_contributions 0 (S.X β.1).x → V.EquivariantDomainMap f β

variable (Ω) in
def o097893 (f : F) (β : S.monodromy_comparison_condition) : ℕ := {β' | V.ReciprocalAffineCharts Ω f β β'}.ncard

def up (X : Frame Ω F) (f : F) (β : S.monodromy_comparison_condition) : ℤ := ∑ᶠ (x) (_ : V.SubspaceDivisorData b f β x), X.K x

variable (Ω) in
def exists_prime_le_of_derivative_det_not_mem (f : F) (β : S.monodromy_comparison_condition) : ℤ := ∑ᶠ (β') (_ : V.ReciprocalAffineCharts Ω f β β'), S.analytic_growth_bound_of_local_estimates β'

def SublatticeShiftAndTailConditions (X : Frame Ω F) (f : F) (β : S.monodromy_comparison_condition) : Prop := (∀ β', V.ReciprocalAffineCharts Ω f β β' → β' = β) ∨
  ∃ β', β' ≠ β ∧ (∀ γ, V.ReciprocalAffineCharts Ω f β γ ↔ γ = β ∨ γ = β') ∧ (S.analytic_growth_bound_of_local_estimates β ≠ 0 ∨ S.analytic_growth_bound_of_local_estimates β' ≠ 0) ∧
    ∃ a : Ω, V.WronskianValuationBounds β β' (V.SubspaceDivisorData b f β) (X.x - algebraMap Ω F a)

variable (Ω) in
def quadruple_pair_condition (f : F) (R : Finset S.monodromy_comparison_condition) : Prop :=
  (∀ β ∈ R, V.EquivariantDomainMap f β) ∧ ∀ β ∈ R, ∀ β' ∈ R, V.ReciprocalAffineCharts Ω f β β' → β = β'

end ResidueValuationFamily

def universal_valuation_condition (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F],
    Valuation Ω ℝ≥0 → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (b : Valuation Ω ℝ≥0),
    AlgebraicallyClosedValuedExtension L b → p L Ω F b

def valuation_family_principle (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
    (_ : Valuation Ω ℝ≥0) (S : FiniteFieldFamily L), ResidueValuationFamily F S → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (b : Valuation Ω ℝ≥0)
    (S : FiniteFieldFamily L) (V : ResidueValuationFamily F S), AlgebraicallyClosedValuedExtension L b → CompatibleValuationReductions b V → p L Ω F b S V

def field_tower_predicate (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F], Ω → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (t : Ω),
    TrivialPolynomialReduction L t → p L Ω F t

end w_arith.IntermediateFieldIndependence_2
