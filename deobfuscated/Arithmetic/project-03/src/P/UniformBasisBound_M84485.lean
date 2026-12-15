module
public import P.ValuationLeIffInvMulMemComap_M19231
public import P.Value_M01369

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1
open NumberField Polynomial has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

def algebraic_approximation_bound (F : Type) [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] (J : ℝ) (x y : K)
    (n : ℕ) (w : K) : Prop :=
  ∃ P Q : F[X][Y], (field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.size P ≤ n ∧ (field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.size Q ≤ n ∧
    aevalAeval x y Q ≠ 0 ∧ w * aevalAeval x y Q = aevalAeval x y P

structure ApproximateRootTranslations.SmallSectionCondition {g d c : ℕ} (X : ApproximateRootTranslations g d) (J : ℝ) (e : Fin (dimension_degree_bound g d) → X.K)
    (la : Fin 3 → Fin (dimension_degree_bound g d) → Fin (c + 1)) (k n : ℕ) (t : X.K) : Prop where
  mem : t ∈ X.exists_etale_factorization_1 k
  small : algebraic_approximation_bound X.F J (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) n
    (t / rat_func_derivation X.F X.x (triple_invariant (monomial_triple e la)) ^ k)

variable {s : WeightedBasisData} {d : ℕ} {Ω Ω' : Type}

structure WeightedTranslationFamily.UniformBasisBound (V : WeightedTranslationFamily s d Ω) (n : ℕ) : Prop where
  poly : ∀ o, (field_weight_filtration (V.X o).F (V.J o)).map_pow_and_aeval_of_map_mul_right.size (V.C o).π ≤ n
  value : ∀ o a, (field_weight_filtration (V.X o).F (V.J o)).size ((V.C o).a a) ≤ n

structure LocalHeightFamily.UniformBasisBound {hT : FramePoleHypotheses} (V : LocalHeightFamily hT s d Ω) (n : ℕ) : Prop where
  uniform_basis_bound : V.toWeightedTranslationFamily.UniformBasisBound n
  basis : ∀ o a, (V.X o).SmallSectionCondition (V.J o) (V.e o) (V.eq_zero_of_grid_vanishing s.σ.subfield_degree_condition_holds_1) a.1.1 n (V.f o a)
  local_log_height : V.local_log_height ≤ n
  eventually_transfer_to_alg_closed_fields : V.eventually_transfer_to_alg_closed_fields ≤ n

variable {m n : ℕ}

theorem algebraic_approximation_bound.mono {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ}
    {x y w : K} (h : algebraic_approximation_bound F J x y m w) (hm : m ≤ n) : algebraic_approximation_bound F J x y n w :=
  let ⟨P, Q, hP, hQ, h⟩ := h
  ⟨P, Q, hP.trans hm, hQ.trans hm, h⟩

theorem ApproximateRootTranslations.SmallSectionCondition.mono {g c k : ℕ} {X : ApproximateRootTranslations g d} {J : ℝ} {e : Fin (dimension_degree_bound g d) → X.K}
    {la : Fin 3 → Fin (dimension_degree_bound g d) → Fin (c + 1)} {t : X.K} (h : X.SmallSectionCondition J e la k m t) (hm : m ≤ n) :
    X.SmallSectionCondition J e la k n t :=
  ⟨h.mem, h.small.mono hm⟩

theorem WeightedTranslationFamily.UniformBasisBound.mono {V : WeightedTranslationFamily s d Ω} (h : V.UniformBasisBound m) (hm : m ≤ n) : V.UniformBasisBound n :=
  ⟨fun o => (h.poly o).trans hm, fun o a => (h.value o a).trans hm⟩

theorem LocalHeightFamily.UniformBasisBound.mono {hT : FramePoleHypotheses} {V : LocalHeightFamily hT s d Ω} (h : V.UniformBasisBound m) (hm : m ≤ n) :
    V.UniformBasisBound n :=
  ⟨h.uniform_basis_bound.mono hm, fun o a => (h.basis o a).mono hm, h.local_log_height.trans hm, h.eventually_transfer_to_alg_closed_fields.trans (Nat.cast_le.2 hm)⟩

def polynomial_growth_condition_7 (Γ : ℕ → ℕ) : Prop :=
  ∀ g d m b : ℕ, 2 ≤ g → 0 < m → g ≤ b → d ≤ b → m ≤ b → ∀ X : ApproximateRootTranslations g d, X.dedekind_uniform_bound (genus_dimension g) →
    ∀ (J : ℝ) (e : Fin (dimension_degree_bound g d) → X.K), X.PrescribedLocalNorms J e → Γ b * X.size ≤ J → X.period_subring_compatibility (J / m)

end w_arith.scalar_extension_condition_1
