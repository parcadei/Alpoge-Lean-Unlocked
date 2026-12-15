import P.CharacteristicPhaseAction_M55994
import P.SharpInequalityOfRelativeAbc_M01979
import P.ExistsSIntegerToValuationSubring_M63483

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial NumberField Module Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 translated_modular_norm
open w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error w_arith.RelativeForm_1
open w_arith.One (lead local_section_absolute_value_condition absolute_value_condition_11 degree_cutoff)
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open AbcStatement_1 (ht)
open Fintype (card)

structure ValuativeRankOneBounds (ι : Type) where
  kind : Fin 3
  real : Bool
  e : ι → ℤ
  i₀ : ι

def ValuativeRankOneBounds.valuation_weight_bound {ι : Type} (κ : ValuativeRankOneBounds ι) (W : ℕ) : Prop :=
  (∀ l, (κ.e l).natAbs ≤ W) ∧ (κ.kind = 0 → κ.e = 0) ∧ (κ.kind = 1 → κ.e κ.i₀ ≠ 0)
def ValuativeRankOneBounds.coordinate_pow_mem_of_homogeneous_system {ι : Type} [Fintype ι] (κ : ValuativeRankOneBounds ι) (D W : ℕ) : ℕ :=
  ![0, D + 2 * ∑ l, (κ.e l).natAbs + 1, W + ∑ l, (κ.e l).natAbs] κ.kind

structure SplitIndexSystem (s r : ℕ) (φ : Type) where
  j₁ : ℕ
  π : ℕ → Fin (s + r) → Fin s ⊕ Fin r
  σ : ℕ → Fin (s + r) → ℕ
  y : ℕ → ℕ
  G : ℕ → ℕ
  shape : φ → ValuativeRankOneBounds (Fin s ⊕ Fin r)
  l₁ : Fin s ⊕ Fin r

structure WeightedLevelRepresentation (s r : ℕ) (φ R : Type) where
  x : Fin s ⊕ Fin r → R
  ν : Matrix (Fin s ⊕ Fin r) (Fin s) R
  u : Bool → R
  v : Bool → R
  u' : φ → Fin s ⊕ Fin r → R
  t : φ → Fin s ⊕ Fin r → R
  y : Fin (s + 1) → φ → Option (Fin s ⊕ Fin r) × Fin (s + r) → R
  b : Fin (s + 1) → φ → Fin (s + r) × Fin (s + r) → R
  β : Option (Fin (s + 1)) → φ → R

abbrev PolynomialVariable (s r : ℕ) : Type := ((Option (Fin s ⊕ Fin r) ⊕ (Fin s ⊕ Fin r)) ⊕ Option (Fin s ⊕ Fin r) × Fin (s + r)) ⊕
  Option (Fin (s + r) × Fin (s + r))

namespace SplitIndexSystem
variable {s r : ℕ} {φ R : Type} [CommRing R] (P : SplitIndexSystem s r φ) (z : WeightedLevelRepresentation s r φ R)
def valuation_comparison_of_linear_forms (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l k =>
  if h : (k : ℕ) < j ∧ (k : ℕ) < s then z.ν l ⟨k, h.2⟩ else if l = P.π j k then 1 else 0
def eval2_pderiv_sum_smul_map (j : Option (Fin (s + 1))) (f : φ) : PolynomialVariable s r → R :=
  Sum.elim (Sum.elim (Sum.elim (fun o => o.elim (z.u (P.shape f).real) (z.u' f)) (z.t f)) (z.y (j.getD 0) f))
    fun o => o.elim (z.v (P.shape f).real) (z.b (j.getD 0) f)
def AuxiliarySizeBounds (D W T e t : ℕ) : Prop := z.v false = 1 ∧ ∀ f, let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
  (∀ l, z.x l * u ^ (-κ.e l).toNat = u ^ (κ.e l).toNat * z.u' f l ∧
    z.t f l * z.u' f l = u ^ if κ.kind = 2 then 1 else 0) ∧
  z.β none f = z.x P.l₁ ^ (if 0 ≤ κ.e P.l₁ then e + t else e) ∧ ∀ j : Fin (s + 1),
    (κ.kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) ∧ (∀ q, q.2 < q.1 → z.b j f q = 0) ∧
    (∀ l k, u * v ^ P.σ j k * P.valuation_comparison_of_linear_forms z j l k =
      ∑ i, (u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)) * z.b j f (i, k)) ∧
    z.β (some j) f * u ^ κ.coordinate_pow_mem_of_homogeneous_system D W * v ^ P.G j =
      (∏ l, z.x l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val, z.b j f (i, i)) ^ (T - 2 * P.y j - 1)
def ScaleSeparationBounds (q : R → Prop) : Prop := (∀ l, q (z.x l)) ∧ (∀ a, q (z.u a) ∧ q (z.v a)) ∧ ∀ j : Fin (s + 1),
  q ((P.valuation_comparison_of_linear_forms z j).submatrix finSumFinEquiv.symm id).det ∧ ∀ f i, q (z.b j f (i, i))
def absolute_value_predicate_condition (q : R → Prop) : Prop := (∀ l, q (z.x l) ∧ ∀ k, q (z.ν l k)) ∧ (∀ a, q (z.u a) ∧ q (z.v a)) ∧
  ∀ j f i, q (P.eval2_pderiv_sum_smul_map z j f i)
def RankLevelSizeBounds (W T θ g : ℕ) : Prop := 1 ≤ P.j₁ ∧ P.j₁ ≤ s ∧ r * T + 3 ≤ θ + P.y s ∧ (∀ f, (P.shape f).valuation_weight_bound W) ∧
  (∀ j, P.G j ≤ g ∧ ∀ k, P.σ j k ≤ g) ∧
  (∀ k : Fin (s + r), P.j₁ ≤ k → (k : ℕ) < s → T * ∑ i, P.σ (k + 1) i + Finset.univ.sup (P.σ (k + 1)) +
    P.y (k + 1) * P.σ (k + 1) k ≤ P.G (k + 1) + P.y k * P.σ (k + 1) k) ∧
  ∃ a, (∀ k : Fin (s + r), (k : ℕ) < P.j₁ → a ≤ P.σ P.j₁ k) ∧
    T * ∑ i, P.σ P.j₁ i + Finset.univ.sup (P.σ P.j₁) + (P.y P.j₁ + 3) * a ≤ P.G P.j₁ + T * a
end SplitIndexSystem

def witt_constraint_polynomials {s r : ℕ} {φ R : Type} [CommRing R] (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) R) (z : WeightedLevelRepresentation s r φ R)
    (i : Fin r × Option (Fin s)) : R :=
  i.2.elim (eval z.x (ρ i.1)) fun a => ∑ l, eval z.x (pderiv l (ρ i.1)) * (z.x l * z.ν l a)

def absolute_value_growth_bound_1 (G : ℕ → ℕ → ℕ) : Prop := ∀ m D : ℕ, ∃ e ≤ G m (D + 1), ∀ (s r W T θ B t g : ℕ) (φ : Type) (P : SplitIndexSystem s r φ),
  P.RankLevelSizeBounds W T θ g → D + 1 ≤ T → 2 * (s + r) ^ 2 * (D + 1) < B → m + s + r + W + T + B + t + G m (D + 1) ≤ g →
  ∃ len ≤ 10 * (m + 1) * ((s + r + 1) * (D + 2)) ^ 3, ∃ pro_100 : ℕ → Option (Fin (s + 1)),
    (∀ a j, pro_100 a = some j → P.j₁ ≤ j.val) ∧ ∀ (p : ℕ) [Fact p.Prime], g < p →
    ∀ (K S η : Type) [Field K] [CharP K p] [Infinite K] [Field S] [Algebra K S]
      (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (Fin s ⊕ Fin r))
      (z : WeightedLevelRepresentation s r φ (WittVector p S)) (w : η → WittVector p S), (∀ i, (ρ i).totalDegree ≤ g) →
      witt_model_degree_condition p m K ρ D W θ Q → witt_polynomial_coordinate_condition_1 p m ρ θ g Q → analytic_coordinate_bound p m B (T - 1) Q → P.AuxiliarySizeBounds z D W T e t →
      P.ScaleSeparationBounds z (witt_expression_bound p m K w g) → witt_expression_bound p m K w g (witt_vector_mv_polynomial_eval p K z.x (complement_jacobian ρ)) →
      P.absolute_value_predicate_condition z (bounded_adjoin_representation p K (m + 1) w g) → ∀ k ≥ (g + 2) ^ 100, filtered_submodule_condition (witt_evaluation_submodule p K (m + 1) w k)
        (witt_coordinate_span_1 p K (m + 1) k (witt_constraint_polynomials (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z))
        (fun a f => Submodule.span K {(z.β (pro_100 a) f).coeff 0 ^ p ^ m} * witt_evaluation_submodule p K (m + 1) (P.eval2_pderiv_sum_smul_map z (pro_100 a) f) k) len

def split_index_coordinate_realization : Prop := ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r),
  P.RankLevelSizeBounds W T θ g → 𝓛.Pol_100 g → s + r + D + W + T + e + t + card φ ≤ g →
  ∃ (ι : Type) (_ : Fintype ι) (𝒜 : Int_103 𝓛.γ ι (PolynomialVariable s r) φ (Option (Fin (s + 1))) (Fin r × Option (Fin s))),
    card ι ≤ (card φ + 1) * (s + r + 2) ^ 3 ∧ 𝒜.Pol_100 ((g + 2) ^ 20) ∧
    (∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : ι → R) (E : R), eval_nested_mv_polynomial c x 𝒜.D * E = 1 →
      let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ ι) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * eval_nested_mv_polynomial c x A
      let q' := fun a : R => q a ∧ ∃ a', a * a' = 1 ∧ q a'
      ∃ z : WeightedLevelRepresentation s r φ R, P.AuxiliarySizeBounds z D W T e t ∧ P.ScaleSeparationBounds z q' ∧ q' (eval z.x (complement_jacobian fun i => subst c (𝓛.ρ i))) ∧
        P.absolute_value_predicate_condition z q ∧ (∀ j f, z.β j f = E * eval_nested_mv_polynomial c x (𝒜.β j f) ∧ ∀ i, P.eval2_pderiv_sum_smul_map z j f i = E * eval_nested_mv_polynomial c x (𝒜.z j f i)) ∧
        ∀ i, witt_constraint_polynomials (fun i => subst c (𝓛.ρ i)) z i = eval_nested_mv_polynomial c x (𝒜.ρ i)) ∧
    ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : WeightedLevelRepresentation s r φ F) (q : F → Prop), P.AuxiliarySizeBounds z D W T e t → P.ScaleSeparationBounds z (· ≠ 0) →
      eval z.x (complement_jacobian fun i => subst c (𝓛.ρ i)) ≠ 0 → P.absolute_value_predicate_condition z q → ∃ x : ι → F, (∀ l, q (x l)) ∧
        eval_nested_mv_polynomial c x 𝒜.D ≠ 0 ∧ (∀ j f, eval_nested_mv_polynomial c x (𝒜.β j f) / eval_nested_mv_polynomial c x 𝒜.D = z.β j f ∧
          ∀ i, eval_nested_mv_polynomial c x (𝒜.z j f i) / eval_nested_mv_polynomial c x 𝒜.D = P.eval2_pderiv_sum_smul_map z j f i) ∧
        ∀ i, eval_nested_mv_polynomial c x (𝒜.ρ i) = witt_constraint_polynomials (fun i => subst c (𝓛.ρ i)) z i

def place_sum_log_bound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [Nonempty ι] (K D W : ℕ) (x : ι → F) (J : ℝ),
  card ι ≤ K → D ≤ W → 0 < W → (∀ l, x l ≠ 0) → (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * logarithmic_field_height F ≤ J →
  ∑ l, ht (x l) ≤ K * J → ∃ (u : Bool → F) (infinite_place_bounds_1 : InfinitePlace F → ValuativeRankOneBounds ι) (κ₁ : FinitePlace F → ValuativeRankOneBounds ι)
    (S : Finset (FinitePlace F)), (∀ a, u a ≠ 0 ∧ ht (u a) ≤ (6 * K + 1) * J) ∧
    (∀ w, (infinite_place_bounds_1 w).valuation_weight_bound W ∧ (infinite_place_bounds_1 w).real = true ∧ (infinite_place_bounds_1 w).kind = 2 ∧ w (u true) ≤ 1 ∧
      ∀ l, w (x l * u true ^ (-(infinite_place_bounds_1 w).e l)) ≤ 1 ∧ w (u true ^ ((infinite_place_bounds_1 w).e l + 1) / x l) ≤ 1) ∧
    (∀ w, (κ₁ w).valuation_weight_bound W ∧ (κ₁ w).real = false ∧ (w ∉ S → (κ₁ w).kind = 0) ∧ w (u false) ≤ 1 ∧
      (∀ l, w (x l * u false ^ (-(κ₁ w).e l)) ≤ 1 ∧
        w (u false ^ ((κ₁ w).e l + if (κ₁ w).kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      ((κ₁ w).kind = 1 → order w (u false) = 1 ∧ w ((κ₁ w).e (κ₁ w).i₀) = 1)) ∧
    -(∑ w : InfinitePlace F, w.mult * (infinite_place_bounds_1 w).coordinate_pow_mem_of_homogeneous_system D W * Real.log (w (u true)) +
      ∑ w ∈ S, (κ₁ w).coordinate_pow_mem_of_homogeneous_system D W * Real.log (w (u false))) ≤
      (D + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) + finrank ℚ F * (10 * (K + 1) ^ 2 * J)

def partial_sum_le_place_and_height_bound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F)
  (Φ : FinitePlace F → Matrix ι ι F) (S : Finset (FinitePlace F)), Function.Injective V.mulVec →
  (∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1)) →
  ∃ (C : Matrix (Fin s) (Fin s) F) (L : Fin s → ℝ), C.det ≠ 0 ∧ Monotone L ∧
    (∀ l k, (∀ w : FinitePlace F, w ((Φ w * (V * C)) l k) ≤ 1) ∧ ∀ w : InfinitePlace F, w ((V * C) l k) ≤ Real.exp (L k)) ∧
    (∀ k, L k ≤ ∑ l, ∑ a, ht (V l a) + 2 * logarithmic_field_height F) ∧
    ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ),
      (∀ w ∈ T, ∀ τ, w (lead (Φ w * (V * C)) τ j) ≤ Real.exp (o w)) →
      (∀ (w : InfinitePlace F) τ, w (lead (V * C) τ j) ≤ Real.exp (o' w)) →
      finrank ℚ F * ∑ k : Fin s with k.val < j.val, L k ≤ ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * logarithmic_field_height F)

def absolute_value_comparison_1 : Prop := ∀ (L ι : Type) [Field L] (n : ℕ) (M : Matrix ι (Fin n) L) (τ : Fin n ≃ ι),
  (∀ i, lead M τ i ≠ 0) → ∃ (Y : Matrix ι (Fin n) L) (B : Matrix (Fin n) (Fin n) L), M = Y * B ∧
    (∀ i k, k < i → B i k = 0) ∧ (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
    (∀ l i, Quo_100 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (Y l i)) ∧
    (∀ i k, Quo_100 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (B i k)) ∧
    ∀ w : AbsoluteValue L ℝ, (∀ i l, w (One.row_100 M τ i l) ≤ w (lead M τ i.succ)) → ∀ c : ℝ,
      ((2 : ℝ) ^ n ^ 2 ≤ c ∨ 1 ≤ c ∧ IsNonarchimedean w) → (∀ l i, w (Y l i) ≤ 1) ∧
      (∀ k (X : ℝ), (∀ l, w (M l k) ≤ X) → ∀ i, w (B i k) ≤ c * X) ∧ ∀ τ' j, w (lead M τ' j) ≤ c * w (lead M τ j)

def exists_nonzero_vec_mul_place_bounds {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] (x : ι → F) (V : Matrix σ ι F) (X : ℝ) : Prop :=
  ∃ a : σ → F, a ≠ 0 ∧ (∀ w, finite_place_vector_condition w x (Matrix.vecMul a V)) ∧
    ∀ (w : InfinitePlace F) l, w (Matrix.vecMul a V l / x l) ≤ Real.exp X

def place_growth_condition (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k s r D W T θ y g : ℕ) (𝓛 : PointedFieldExtension (Fin s) r)
  (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → 0 < s → s + r ≤ K → D + 1 ≤ T → T ≤ W → (K + 1) ^ K ≤ W →
  r * T + 3 ≤ θ + y → 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g → 𝓛.Pol_100 g →
  EtaleSolution 𝓛 c x V A → G g * (height_1 c + logarithmic_field_height F) ≤ J → ∑ l, ht (x l) ≤ K * J → ¬ exists_nonzero_vec_mul_place_bounds x V (J / k) →
  ∃ (φ : Type) (_ : Fintype φ) (P : SplitIndexSystem s r φ), card φ ≤ (W + 2) ^ (4 * K) ∧ P.RankLevelSizeBounds W T θ (G g) ∧ ∀ e : ℕ,
    ∃ (z : WeightedLevelRepresentation s r φ F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), z.x = x ∧ P.AuxiliarySizeBounds z D W T e (G g) ∧
      P.ScaleSeparationBounds z (· ≠ 0) ∧ P.absolute_value_predicate_condition z (ht · ≤ G g * J) ∧ (∀ i, witt_constraint_polynomials (fun i => subst c (𝓛.ρ i)) z i = 0) ∧
      (∀ j (w : InfinitePlace F) i, w (P.eval2_pderiv_sum_smul_map z j (a w) i) ≤ 1) ∧ (∀ j (w : FinitePlace F) i, w (P.eval2_pderiv_sum_smul_map z j (b w) i) ≤ 1) ∧
      ∀ j, (∀ j' : Fin (s + 1), j = some j' → P.j₁ ≤ j'.val) → finrank ℚ F * J ≤ place_selection_height (z.β j) a b

def hei_104 (K k L s : ℕ) : ℕ := 10 ^ 25 * k * (K + 1) ^ 7 * (2 ^ s * (s + 2).factorial) * (L + 1)

def rank_one_number_field_absolute_value_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k L s r : ℕ) (𝓛 : PointedFieldExtension (Fin s) r) (c : 𝓛.γ → F)
  (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → k ≤ 2 ^ L → 0 < s → 0 < r → s + r ≤ K → 𝓛.Pol_100 (2 ^ 2 ^ L) → EtaleSolution 𝓛 c x V A →
  (2 ^ 2 ^ hei_104 K k L s : ℕ) * (height_1 c + number_field_bound (2 ^ hei_104 K k L s) F) ≤ J → ∑ l, ht (x l) ≤ K * J →
  exists_nonzero_vec_mul_place_bounds x V (J / k)

def number_field_absolute_value_bound_2 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d n L : ℕ) (x₀ : F)
  (𝓛 : PointedFieldExtension (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → 𝓛.Pol_100 (2 ^ 2 ^ L) →
  coordinate_polynomial_relations 𝓛 c (projective_coefficient_polynomial k d x₀) → 0 < 𝓛.s → d + n + 2 ≤ L → ht x₀ / (n + 2) ≤ exists_large_parameter_threshold x₀ →
  let M := hei_104 (degree_cutoff d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) d
  let g := hom_congruence_of_trace_nondegenerate d 3 (2 ^ 2 ^ (L + 8 * (d + 3)))
  (2 ^ 2 ^ M : ℕ) * (height_1 c + number_field_bound (2 ^ M) k) ≤ ht x₀ → bounded_field_coordinates g (g * height_1 c) (projective_coefficient_polynomial k d x₀ ∘ 𝓛.e)

def absolute_value_growth_of_degree_bound : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → witt_coordinate_polynomial_condition → polynomial_system_property → witt_coeff_mem_submodule_product → polynomial_homogeneity_condition → phase_action_polynomial_atlas_condition →
  ∀ G, is_polynomial_degree_bound G → absolute_value_growth_bound_1 G
def absolute_value_condition_of_height_conjecture : Prop := bombieri_lang_height_conjecture_1 → split_index_coordinate_realization
def rank_one_absolute_value_product_condition : Prop := placewise_absolute_value_bound → intermediate_field_bound_8 → place_sum_log_bound
def uniform_absolute_value_bound_3 : Prop := logarithmic_height_finite_place_condition → partial_sum_le_place_and_height_bound
def fixed_degree_place_criterion : Prop := siegel_generator_iteration_bounds → bombieri_lang_height_conjecture_1 → logarithmic_height_finite_place_condition → quot_of_size_height_bound (hom_congruence_of_trace_nondegenerate 0 1) → local_section_absolute_value_condition → place_sum_log_bound →
  partial_sum_le_place_and_height_bound → absolute_value_comparison_1 → place_growth_condition (hom_congruence_of_trace_nondegenerate 0 2)
def absolute_value_condition_of_polynomial_bounds : Prop := number_field_extension_condition_5 → siegel_generator_iteration_bounds → SeparatingFormFamily.polynomial_elimination_condition_70 → witt_lift_polynomial_condition → (absolute_value_growth_bound_1 fun m d => hom_congruence_of_trace_nondegenerate (m + 2) 2 d) →
  split_index_coordinate_realization → place_growth_condition (hom_congruence_of_trace_nondegenerate 0 2) → (not_forall_place_selection_height_ge fun y => (y + 2) ^ 10 ^ 20) → rank_one_number_field_absolute_value_condition
def relative_abc_fixed_degree_reduction : Prop := number_field_extension_condition_5 → siegel_generator_iteration_bounds → uniform_polynomial_condition → (∀ d, field_bound_condition d (hom_congruence_of_trace_nondegenerate d 3)) → bounded_polynomial_coordinates_and_derivatives →
  generator_and_evaluation_height_bounds → bounded_directional_polynomial_tests → rank_one_number_field_absolute_value_condition → number_field_absolute_value_bound_2
def number_field_height_bound_condition : Prop := number_field_extension_condition_5 → siegel_generator_iteration_bounds → effective_faltings_coset_bound_candidate → (∀ d, uniform_estimate d (hom_congruence_of_trace_nondegenerate d 3)) → generator_and_evaluation_height_bounds →
  number_field_absolute_value_bound_2 → AbcRelativeFixedDegree_1

end w_arith.FixedDegree_1
