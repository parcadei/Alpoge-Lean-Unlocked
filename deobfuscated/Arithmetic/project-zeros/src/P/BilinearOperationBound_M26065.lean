module
public import P.SiegelScaleEstimate_M48164
public import P.InvariantPairEstimate_M07945
public import P.AlgebraicIndependentOfAdjoinEqTop_M41141
public import P.SumEqZeroOfMomentsEqZero_M24467

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

open Classical in
def ball_scale_bound_1 (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) : ℝ → ℕ := fun μ =>
  ∑ i ∈ Finset.range g.K, if μ ∈ g.tendsto_centered_value_log i then f i else 0

def marked_fiber_weight_1 (k : ℕ) : marked_geometric_fiber → ℝ≥0
  | none => k
  | some _ => 0

def modular_invariant_family {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {a : ℕ → ℝ → ℝ≥0} {q : ℕ} [NeZero q] (m k : ℕ)
    (J : w.InvariantPairApproximation sc q a) (q' : ℕ) [NeZero q'] (ϖ : ℝ≥0) (R : ℕ) : Inv_100 w (Unit × Fin (m + 1) → ZMod q') :=
  siegel_family_average ϖ R fun v => complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (m + 1) => q') v (marked_fiber_weight_1 k v)
    (complex_period_condition.invariant_family_of_approximations (Q := fun _ : Unit × Fin (m + 1) => q) (marked_fiber_weight_1 k v) fun _ => J)

def ultrafilter_prime_weight {w : com_125.FlatUltrafilterModel} (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) (P : Nat.Primes)
    (E : characteristic_locus → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then IsSaturated_1.exists_congruent_factor (w.sys P h) n ϖ m k (ball_scale_bound_1 g f) fun o i => E o ((), i) else 0

def bilinear_operation_bound (r m k n : ℕ) (g : FiniteSetWithZeroAndFinset) (i₀ kl linear_approximation_filter : ℕ) : SignOrderData m := fun i j μ =>
  (if j < n then ((5 * r - k : ℕ) : ℝ≥0) else 0) + (5 * m : ℝ≥0) * SignedPairingIdentities.finite_ball_weight_3 g (κ := 1) i₀ kl linear_approximation_filter ((0 : Fin 1), i) j μ

def prime_power_coordinate_1 {w : com_125.FlatUltrafilterModel} (r m k n : ℕ) (g : FiniteSetWithZeroAndFinset) (i₀ kl linear_approximation_filter : ℕ) (P : Nat.Primes)
    (E : characteristic_locus → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h) n (bilinear_operation_bound r m k n g i₀ kl linear_approximation_filter) fun o i => E o ((), i) else 0

def finite_ball_profile_2 (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) (r k : ℕ) (α : Unit × Fin (r + 1)) : ℕ → ℝ → ℝ≥0 :=
  if (α.2 : ℕ) < k then 0 else ball_weight_sequence g f

def indexed_ball_profile (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) (r m : ℕ) (α : Unit × Fin (r + 1)) : ℕ → ℝ → ℝ≥0 :=
  if m < (α.2 : ℕ) then 0 else ball_weight_sequence g f

def invariant_approximation_family {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {f : ℕ → ℕ} {Q : ℕ} [NeZero Q] (r k m : ℕ)
    (J₁ : ∀ α, w.InvariantPairApproximation sc Q (finite_ball_profile_2 g f r k α)) (CommutingMultiplicative : ∀ α, w.InvariantPairApproximation sc Q (indexed_ball_profile g f r m α)) (q' : ℕ) [NeZero q']
    (ϖ : ℝ≥0) (R : ℕ) : Inv_100 w (Unit × Fin (r + 1) → ZMod q') :=
  siegel_family_average ϖ R fun v => match v with
    | none => complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (r + 1) => q') none 0 (complex_period_condition.invariant_family_of_approximations (Q := fun _ => Q) 0 CommutingMultiplicative)
    | some u => complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (r + 1) => q') (some u) 0 (complex_period_condition.invariant_family_of_approximations (Q := fun _ => Q) 0 J₁)

def residue_field_value {w : com_125.FlatUltrafilterModel} {r : ℕ} (n : ℕ) (a : SignOrderData r) (P : Nat.Primes)
    (E : characteristic_locus → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h) n a fun o i => E o ((), i) else 0

def residue_vector_transform {P : Nat.Primes} {n r : ℕ} (k m : ℕ) (E : characteristic_locus → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :
    characteristic_locus → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) :=
  fun o α => IsSaturated_1.fg_adjoin_and_is_transcendence_basis r k m (fun l => E o ((), l)) α.2

end ExtendedRiemannHypothesis_1.Full_1
