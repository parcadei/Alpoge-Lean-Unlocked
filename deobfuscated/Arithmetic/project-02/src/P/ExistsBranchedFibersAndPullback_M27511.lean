import P.ExistsJointModularModel_M63176

noncomputable section

open w_arith.V.SchemeSetting_1 w_arith.ValuedFieldExtensions_1

namespace w_arith.uniform_bombieri_lang

variable {L K : Type} [Field L] [Field K] [Algebra L K] {t p m : ℕ}

variable (L) in
def gram_form_eq_quadratic_of_sum (c : Fin t → K) (y : Fin t → Fin p → K) : ⋀[K]^p Ω[K⁄L] := ∑ a, c a • wedgeD_1 L p (y a)

def is_regular_differential (O : ValuationSubring K) (ω : ⋀[K]^p Ω[K⁄L]) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K), (∀ a, c a ∈ O) ∧ ω = gram_form_eq_quadratic_of_sum L (fun a => c a / ∏ i, y a i) y

def regular_pluriform_at (O : ValuationSubring K) (η : PluriForm_1 L K p m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (y : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧
    η = ∑ a, (c a / ∏ e, ∏ i, y a e i) • (PiTensorProduct.tprod K fun e => wedgeD_1 L p (y a e) : PluriForm_1 L K p m)

def exists_branched_fibers_and_pullback (m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : K) : PluriForm_1 L K p m :=
  f • (PiTensorProduct.tprod K fun _ => ω : PluriForm_1 L K p m)

def graded_differential_condition {X : ProjectiveImageCriterion L K} (Δ : GradedEquationFamily X) (n m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : Fin (p + 1) → K) : Prop := 0 < p ∧
  IndependentRatios_1 L p m (fun i => exists_branched_fibers_and_pullback m ω (f i)) ∧ ∀ i b (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (ι : _), ChartParameterSystem Δ b q z ι ∧ pluriform_coordinate_condition Δ (X.localRing_1 b q) z ι (exists_branched_fibers_and_pullback m ω (f i))

def ideal_valuation_condition_5 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (t p : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K), Nonempty (ProjectiveImageCriterion L K) →
  (∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → is_regular_differential O (gram_form_eq_quadratic_of_sum L c y)) →
    ∑ a, wedgeD_1 L (p + 1) (Fin.cons (c a) (y a)) = 0

def valuation_ideal_condition : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L])
  (f : Fin (p + 2) → K), Nonempty (ProjectiveImageCriterion L K) → exists_branched_fibers_and_pullback m ω (f 0) ≠ 0 →
  (∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) → regular_pluriform_at O (exists_branched_fibers_and_pullback m ω (f i))) →
    ¬ AlgebraicIndependent L fun i : Fin (p + 1) => f i.succ / f 0

def PointSubgroupData : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L])
  (f : Fin (p + 1) → K), Nonempty (ProjectiveImageCriterion L K) → IndependentRatios_1 L p m (fun i => exists_branched_fibers_and_pullback m ω (f i)) →
  (∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) → regular_pluriform_at O (exists_branched_fibers_and_pullback m ω (f i))) →
    ∃ a : K, ω = a • wedgeD_1 L p fun i => f i.succ / f 0

def ideal_valuation_condition : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K)
  (Δ : GradedEquationFamily X) (n : ℕ), indexed_number_field_valuation_condition Δ n →
    (not_delta_valuation_condition_of_place Δ ↔ ¬ ∃ (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : _), graded_differential_condition Δ n m ω f)

def ideal_valuation_bound : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K),
  projective_image_condition X → (not_ramification_condition_of_place L K ↔ ¬ ∃ (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : Fin (p + 1) → K), 0 < p ∧
    IndependentRatios_1 L p m (fun i => exists_branched_fibers_and_pullback m ω (f i)) ∧ ∀ i b q, IsRegularOn_1 L p m (X.localRing_1 b q) (exists_branched_fibers_and_pullback m ω (f i)))

end w_arith.uniform_bombieri_lang
