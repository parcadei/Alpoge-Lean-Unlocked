module

public import P.SmallRangeSequence_M22798
public import P.GeneratedAlgebraFamilyComparison_M71056
public import P.PolarFamilyComparison_M02951
public import P.UniformizedPolarFamilyBound_M00967
public import P.GaloisWeightPairComparison_M77683
public import P.UniformResiduePair_M44242
public import P.MonotoneCoordinateErrorBound_M79979
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.PrimePowerSumEqSumComponents_M87564
public import P.GeneratedAlgebraOfIdealBounds_M44901
public import P.FiniteUnionLeSum_M19182
import P.UniformizationRowSum_M01645
import P.PeriodUniformization_M53389
import P.PrimeFiltrationConstantBound_M68164
import P.SiegelUniformizationUnitShear_M44414

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.FieldVolumeForm
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {c : ℕ} {B : ℝ}
  (R : EquivariantArithmeticFamily w sc c B)

def galois_exponent_shift {ν : Type} {m : ℕ} (σ : ν → ZMod m) (e : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) :
    (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m :=
  fun j => Sum.elim (fun i => e (Sum.inl i, j.2) + σ i * e (Sum.inr i, j.2)) (fun i => e (Sum.inr i, j.2)) j.1

def galois_sum_observables {ν : Type} {m : ℕ} (σ : ν → ZMod m) (E : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod m) :
    (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod m :=
  fun j o => galois_exponent_shift σ (fun j' => E j' o) j

theorem residue_shift_neg_cancel {ν : Type} {m : ℕ} (σ : ν → ZMod m) (e : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) :
    galois_exponent_shift (-σ) (galois_exponent_shift σ e) = e := by
  funext j
  obtain ⟨j, τ⟩ := j
  rcases j with i | i
  · simp only [galois_exponent_shift, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]
    ring
  · simp only [galois_exponent_shift, Sum.elim_inr]

def residue_shift_equiv {ν : Type} {m : ℕ} (σ : ν → ZMod m) :
    ((ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) ≃ ((ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) where
  toFun := galois_exponent_shift σ
  invFun := galois_exponent_shift (-σ)
  left_inv := residue_shift_neg_cancel σ
  right_inv e := by simpa using residue_shift_neg_cancel (-σ) e

def exists_uniform_differential_point_bound {ν : Type} (q q' : ν → ℕ) : ν ⊕ ν → ℕ := Sum.elim q q'

instance ne_zero_sum_modulus_1 {ν : Type} (q q' : ν → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] :
    ∀ j, NeZero (exists_uniform_differential_point_bound q q' j)
  | Sum.inl i => (inferInstance : NeZero (q i))
  | Sum.inr i => (inferInstance : NeZero (q' i))

def lift_change_index {D : Type} {ν : Type} {q q' : ν → ℕ} (X : ∀ i, characteristic_locus → mem_of_coordinate_extension D (q i)) (Y : ∀ i, characteristic_locus → mem_of_coordinate_extension D (q' i)) :
    ∀ j, characteristic_locus → mem_of_coordinate_extension D (exists_uniform_differential_point_bound q q' j)
  | Sum.inl i => X i
  | Sum.inr i => Y i

open Classical in
theorem nonnegative_family_comparison (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    {ν : Type} [Fintype ν] {A : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hA : ∀ j, nonnegative_function_family_bound n (A j))
    (hle : ∀ i τ k μ, A (Sum.inl i, τ) k μ ≤ A (Sum.inr i, τ) k μ)
    {E : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 fun o j => E j o)
    (σ : ν → ZMod ((P : ℕ) ^ n)) :
    (prime_power_fiber_scaling_finset_sum Finset.univ fun j => w.exists_derivation_over_algebraic_extension.con_100 P n (A j) (galois_sum_observables σ E j)) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun j => w.exists_derivation_over_algebraic_extension.con_100 P n (A j) (E j) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · simp only [FlatUltrafilterModel.con_100, dif_neg h7]
  change w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n A (galois_sum_observables σ E) = w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n A E
  rw [FlatUltrafilterModel.prime_filtration_constant_bound _ P h7, FlatUltrafilterModel.prime_filtration_constant_bound _ P h7]
  congr 1
  have eva_108 : ∀ p : ν × (L ≃ₐ[ℚ] L),
      ((Sum.inl p.1, p.2) : (ν ⊕ ν) × (L ≃ₐ[ℚ] L)) ≠ (Sum.inr p.1, p.2) := fun p h => by simp at h
  let H : Finset (ν × (L ≃ₐ[ℚ] L)) → (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n) :=
    fun T j o => Sum.elim (fun i => if (i, j.2) ∈ T then E (Sum.inl i, j.2) o + σ i * E (Sum.inr i, j.2) o
      else E (Sum.inl i, j.2) o) (fun i => E (Sum.inr i, j.2) o) j.1
  have step : ∀ (T : Finset (ν × (L ≃ₐ[ℚ] L))) (p : ν × (L ≃ₐ[ℚ] L)), p ∉ T →
      H (insert p T) = row_transvection (H T) (Sum.inl p.1, p.2) (Sum.inr p.1, p.2) (σ p.1) := by
    intro T p hp
    funext j o
    obtain ⟨j, τ⟩ := j
    rcases j with i | i
    · by_cases h : (i, τ) = p
      · subst h
        simp [H, row_transvection, hp]
      · have h' : ((Sum.inl i, τ) : (ν ⊕ ν) × (L ≃ₐ[ℚ] L)) ≠ (Sum.inl p.1, p.2) := by
          intro he
          apply h
          simp only [Prod.mk.injEq, Sum.inl.injEq] at he
          exact Prod.ext he.1 he.2
        simp [H, row_transvection, Function.update_apply, h', h]
    · simp [H, row_transvection, Function.update_apply]
  have key : ∀ T : Finset (ν × (L ≃ₐ[ℚ] L)), (siegel_uniformization_1 fun o j => H T j o) ∧
      Cone.homogeneous_mem_span_of_degree_gt (w.exists_derivation_over_algebraic_extension.sys P h7) n A (fun o j => H T j o) = Cone.homogeneous_mem_span_of_degree_gt (w.exists_derivation_over_algebraic_extension.sys P h7) n A fun o j => E j o := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h0 : H ∅ = E := by
        funext j o
        obtain ⟨j, τ⟩ := j
        rcases j with i | i <;> simp [H]
      rw [h0]
      exact ⟨hE, rfl⟩
    | @insert p T hpT ih =>
      rw [step T p hpT]
      refine ⟨com_125.ResidueIntegration_2.siegel_uniformization_unit_shear ih.1 (eva_108 p) (σ p.1), ?_⟩
      rw [← ih.2]
      have h_exists_120 : ∀ m, ∀ μ ∈ Ari_102.Pri_101.ima_100 (P : ℕ),
          A (Sum.inl p.1, p.2) (m + ((0 : Fin 2) : ℕ)) μ ≤ A (Sum.inr p.1, p.2) m μ :=
        fun m μ _ => by simpa using hle p.1 p.2 m μ
      have h_loc_20222 := Cone.witness_update_of_weight_le (w.exists_derivation_over_algebraic_extension.sys P h7) hA (eva_108 p) (0 : Fin 2) h_exists_120 1 (σ p.1) ih.1
      rw [← h_loc_20222]
      congr 1
      funext o j
      by_cases hj : j = (Sum.inl p.1, p.2)
      · subst hj; simp [row_transvection]
      · simp [row_transvection, Function.update_apply, hj]
  have szp_100 : galois_sum_observables σ E = H Finset.univ := by
    funext j o
    obtain ⟨j, τ⟩ := j
    rcases j with i | i <;> simp [H, galois_sum_observables, galois_exponent_shift]
  rw [szp_100]
  exact (key Finset.univ).2

theorem paired_residue_extension (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) {n : ℕ} {ε δ : ℝ}
    {ν : Type} [Fintype ν] [DecidableEq ν] {E : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)}
    {V W V' : ν → characteristic_locus → 𝓞 L} (hE : w.prime_power_approximation_1 P n ε E (Sum.elim V W)) (s : ν → 𝓞 L)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (h : ∀ i, thi_100 (fun o => V' i o ≠ V i o + s i * W i o) ≤ δ) :
    w.prime_power_approximation_1 P n (δ + 2 * ε) (galois_sum_observables (fun i => w.pow_100 P n (s i)) E) (Sum.elim V' W) := by
  classical
  unfold com_125.Field.Quantitative_1.FlatUltrafilterModel.prime_power_approximation_1 at hE ⊢
  obtain ⟨hU, hpr⟩ := hE
  refine ⟨?_, fun α τ' => ?_⟩
  · have hU' : siegel_uniformization_1 (fun o j => E j o) := by convert hU
    convert Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv      hU' (residue_shift_equiv fun i => w.pow_100 P n (s i)) <;> rfl
  · rcases α with i | i
    · have h_mem_2368 : τ' • s i = s i := by
        rcases hs i with h1 | h1 <;> rw [h1]
        · exact smul_one τ'
        · rw [smul_neg, smul_one]
      have h0 := hpr (Sum.inl i) τ'
      have h1 := hpr (Sum.inr i) τ'
      simp only [Sum.elim_inl, Sum.elim_inr] at h0 h1 ⊢
      have hsub : {o | galois_sum_observables (fun i => w.pow_100 P n (s i)) E (Sum.inl i, τ') o ≠ w.pow_100 P n (τ' • V' i o)} ⊆
          ({o | E (Sum.inl i, τ') o ≠ w.pow_100 P n (τ' • V i o)} ∪ {o | E (Sum.inr i, τ') o ≠ w.pow_100 P n (τ' • W i o)}) ∪
            {o | V' i o ≠ V i o + s i * W i o} := by
        intro o ho
        by_contra hn
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn
        apply ho
        obtain ⟨⟨e0, e1⟩, polynomial_eval_at_point⟩ := hn
        simp only [galois_sum_observables, galois_exponent_shift, Sum.elim_inl]
        rw [e0, e1, polynomial_eval_at_point, smul_add, smul_mul', h_mem_2368, map_add, w.reduce_matrix_mul_1 hP]
      calc thi_100 (fun o => galois_sum_observables (fun i => w.pow_100 P n (s i)) E (Sum.inl i, τ') o ≠ w.pow_100 P n (τ' • V' i o))
          ≤ IntegralFieldRealization.real (({o | E (Sum.inl i, τ') o ≠ w.pow_100 P n (τ' • V i o)} ∪
              {o | E (Sum.inr i, τ') o ≠ w.pow_100 P n (τ' • W i o)}) ∪ {o | V' i o ≠ V i o + s i * W i o}) :=
            measureReal_mono hsub
        _ ≤ (ε + ε) + δ := by
            refine (measureReal_union_le _ _).trans (add_le_add ?_ (h i))
            exact (measureReal_union_le _ _).trans (add_le_add h0 h1)
        _ = δ + 2 * ε := by ring
    · have h1 := hpr (Sum.inr i) τ'
      have hε : 0 ≤ ε := le_trans measureReal_nonneg h1
      have hδ : 0 ≤ δ := le_trans measureReal_nonneg (h i)
      simp only [Sum.elim_inr] at h1 ⊢
      have h_loc_20222 : ∀ o, galois_sum_observables (fun i => w.pow_100 P n (s i)) E (Sum.inr i, τ') o = E (Sum.inr i, τ') o := fun o => by
        simp only [galois_sum_observables, galois_exponent_shift, Sum.elim_inr]
      simp only [h_loc_20222]
      linarith

theorem siegel_uniformization_ratio_family {D : Type} [Fintype D] [DecidableEq D] {ν : Type} [Fintype ν] [DecidableEq ν] {q q' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, characteristic_locus → mem_of_coordinate_extension D (q i)} {Y : ∀ i, characteristic_locus → mem_of_coordinate_extension D (q' i)}
    (h : siegel_uniformization_1 (exi_114 (fun o i => X i o) (fun o i => Y i o))) : siegel_uniformization_1 fun o j => lift_change_index X Y j o := by
  have h' := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv h
    (Equiv.sumPiEquivProdPi fun j => mem_of_coordinate_extension D (exists_uniform_differential_point_bound q q' j)).symm
  convert h' using 1
  funext o j
  rcases j with i | i <;> rfl

theorem coordinate_extension_comparison {D : Type} [Fintype D] [DecidableEq D] {ν : Type} [Fintype ν] [DecidableEq ν] {q q' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, characteristic_locus → mem_of_coordinate_extension D (q i)} {Y : ∀ i, characteristic_locus → mem_of_coordinate_extension D (q' i)}
    (h : siegel_uniformization_1 fun o j => lift_change_index X Y j o) (j : ν ⊕ ν) : siegel_uniformization_1 (lift_change_index X Y j) :=
  Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := lift_change_index X Y j) (E' := fun o (k : {k // k ≠ j}) => lift_change_index X Y k o)
    (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv h (Equiv.piSplitAt j _))

theorem bounded_absolute_sum_family {m : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] {q q' : ν → ℕ} [∀ i, NeZero (q i)]
    [∀ i, NeZero (q' i)] {a a' : ν → galois_weight_type L} (hν : 2 * (Fintype.card ν : ℝ) ≤ sc.T)
    (ha : ∀ i, SublatticeShiftAndTailConditions w sc c B m (a i)) (ha' : ∀ i, SublatticeShiftAndTailConditions w sc c B m (a' i)) (hq : ∀ i, SmallRangeSequence w sc m (q i))
    (hq' : ∀ i, SmallRangeSequence w sc m (q' i)) {X : ∀ i, characteristic_locus → mem_of_coordinate_extension w.D (q i)} {Y : ∀ i, characteristic_locus → mem_of_coordinate_extension w.D (q' i)}
    (hXY : siegel_uniformization_1 (exi_114 (fun o i => X i o) (fun o i => Y i o))) :
    w.galois_approximation_condition (RationalUltrascale.depth sc m) (fun p : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) => Sum.elim a a' p.1 p.2)
      (Sum.elim (fun i => w.conjugate_integer_family 1 (X i)) fun i => w.conjugate_integer_family 1 (Y i))
      ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => R.pow_100 (a i) (q i) (X i)) ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun i => R.pow_100 (a' i) (q' i) (Y i)) := by
  classical
  have hU := siegel_uniformization_ratio_family hXY
  have h_loc_3583 : ∀ j, siegel_uniformization_1 (lift_change_index X Y j) := coordinate_extension_comparison hU
  have haS : ∀ j, SublatticeShiftAndTailConditions w sc c B m (Sum.elim a a' j) := fun j => by
    rcases j with i | i
    exacts [ha i, ha' i]
  have h_mem_1460 : ∀ j, SmallRangeSequence w sc m (exists_uniform_differential_point_bound q q' j) := fun j => by
    rcases j with i | i
    exacts [hq i, hq' i]
  have hT : (Fintype.card (ν ⊕ ν) : ℝ) ≤ sc.T := by
    rw [Fintype.card_sum]
    push_cast
    linarith
  have h := R.parameter_estimate (ν := ν ⊕ ν) m (Sum.elim a a') (exists_uniform_differential_point_bound q q') (lift_change_index X Y) (fun _ => 1) hT haS h_mem_1460 h_loc_3583
    (fun _ => le_rfl)
  have h_loc_1352 : (fun p : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) => (fun _ : ν ⊕ ν => (1 : ℝ≥0)) p.1 • Sum.elim a a' p.1 p.2) =
      fun p => Sum.elim a a' p.1 p.2 := by
    funext p
    exact one_smul _ _
  have h_loc_8305 : (fun j => w.conjugate_integer_family 1 (lift_change_index X Y j)) = Sum.elim (fun i => w.conjugate_integer_family 1 (X i)) fun i => w.conjugate_integer_family 1 (Y i) := by
    funext j
    rcases j with i | i <;> rfl
  have height_bound_scaled_monomial : (prime_power_fiber_scaling_finset_sum Finset.univ fun j => (fun _ : ν ⊕ ν => (1 : ℝ≥0)) j •
      R.pow_100 (Sum.elim a a' j) (exists_uniform_differential_point_bound q q' j) (lift_change_index X Y j)) =
      (prime_power_fiber_scaling_finset_sum Finset.univ fun i => R.pow_100 (a i) (q i) (X i)) ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun i => R.pow_100 (a' i) (q' i) (Y i) := by
    simp only [one_smul]
    exact ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.polar_family_pairing_bound hU _ (fun j => R.preserved_under_nonneg_shift _ (haS j) (h_mem_1460 j) (h_loc_3583 j))
      (fun j => R.fix _ (haS j) (h_mem_1460 j) (h_loc_3583 j))
  rw [h_loc_1352, h_loc_8305, height_bound_scaled_monomial] at h
  exact h

theorem galois_weight_modulus_comparison {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} {q q' q'' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)] {a a' : ν → galois_weight_type L}
    (hν : 2 * (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, SublatticeShiftAndTailConditions w sc c B m (a i)) (ha' : ∀ i, SublatticeShiftAndTailConditions w sc c B m (a' i))
    (hle : ∀ i τ k μ, a i τ k μ ≤ a' i τ k μ) (hq : ∀ i, SmallRangeSequence w sc m (q i)) (hq' : ∀ i, SmallRangeSequence w sc m (q' i))
    (hq'' : ∀ i, SmallRangeSequence w sc m (q'' i)) {X : ∀ i, characteristic_locus → mem_of_coordinate_extension w.D (q i)} {Y : ∀ i, characteristic_locus → mem_of_coordinate_extension w.D (q' i)}
    {X' : ∀ i, characteristic_locus → mem_of_coordinate_extension w.D (q'' i)} (hXY : siegel_uniformization_1 (exi_114 (fun o i => X i o) (fun o i => Y i o)))
    (h_arg_8330 : siegel_uniformization_1 (exi_114 (fun o i => X' i o) (fun o i => Y i o))) (s : ν → 𝓞 L) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : ∀ i, thi_100 (fun o => w.conjugate_integer_family 1 (X' i) o ≠ w.conjugate_integer_family 1 (X i) o + s i * w.conjugate_integer_family 1 (Y i) o) ≤ sc.τ / 8) :
    dist ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => R.pow_100 (a i) (q'' i) (X' i)) ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun i => R.pow_100 (a' i) (q' i) (Y i))
      ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => R.pow_100 (a i) (q i) (X i)) ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun i => R.pow_100 (a' i) (q' i) (Y i)) ≤
      sc.e * sc.T ^ 2 := by
  classical
  rcases isEmpty_or_nonempty ν with h_loc_5653 | ⟨⟨i₀⟩⟩
  ·
    have h0 : ∀ f : ν → w.W.M.F, prime_power_fiber_scaling_finset_sum Finset.univ f = 0 := fun f => by
      rw [Finset.univ_eq_empty]
      unfold prime_power_fiber_scaling_finset_sum
      simp
    simp only [h0, dist_self]
    exact mul_nonneg (le_of_lt sc.ramification_index_pos) (sq_nonneg _)
  obtain ⟨hm1, hmn, g, h_loc_2028, -, -⟩ := ha i₀
  have h_loc_184 : (RationalUltrascale.depth sc m).n = m := RationalUltrascale.depth_index hm1 hmn
  have hx := bounded_absolute_sum_family R hν ha ha' hq'' hq' h_arg_8330
  have hx' := bounded_absolute_sum_family R hν ha ha' hq hq' hXY
  obtain ⟨⟨⟨-, h_mem_1684⟩, -, -, h_loc_22088, h_le_6179, -⟩, -, h_loc_5707, extension_size_le⟩ := h_loc_2028
  have combine_arithmetic_bounds : w.GeneratedFunctionAlgebra sc.ω := com_125.Field.Quantitative_1.FlatUltrafilterModel.parameter_size_condition.generated_algebra_of_ideal_bounds w h_loc_5707
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have h_le_6417 : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have h_ne_85 : 1 ≤ w.extension_set_of_finset := exists_normalized_moment_derivative.trans h_le_6417
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_lt_1085 : w.extension_set_of_finset ≤ sc.T := (le_self_pow₀ h_ne_85 (by norm_num : (10 : ℕ) ≠ 0)).trans extension_size_le
  have h32 : 32 * w.extension_set_of_finset ≤ sc.T := by
    rcases le_or_gt w.extension_set_of_finset 2 with h2 | h2
    · linarith
    · have h_loc_102 : (2 : ℝ) ^ 9 ≤ w.extension_set_of_finset ^ 9 := pow_le_pow_left₀ (by norm_num) h2.le 9
      have hlo_156 : w.extension_set_of_finset ^ 10 = w.extension_set_of_finset * w.extension_set_of_finset ^ 9 := by ring
      nlinarith
  have pol_110 : 1 ≤ sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have hβ : sc.T ≤ g.β := (le_self_pow₀ pol_110 hc0).trans h_loc_22088
  have h_ne_zero_1056 : 0 < g.β := by linarith
  have h_loc_8098 : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ h_loc_8098 hc0).trans h_le_6179
  have h_le_1780 : 1 ≤ sc.lo := h_loc_8098.trans hlo
  have hτ : 0 < sc.τ := sc.tau_pos
  have h_loc_15369 : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right h_mem_1684 h_ne_zero_1056.le
    rwa [inv_mul_cancel₀ h_ne_zero_1056.ne'] at this
  have h_loc_14929 : (Fintype.card w.D : ℝ) ≤ sc.τ / 32 * sc.lo := by
    have e1 : sc.τ * (g.β * sc.T) ≤ sc.τ * sc.lo := mul_le_mul_of_nonneg_left hlo hτ.le
    have e2 : sc.τ * g.β * (32 * w.extension_set_of_finset) ≤ sc.τ * g.β * sc.T :=
      mul_le_mul_of_nonneg_left h32 (by positivity)
    have spe_100 : w.extension_set_of_finset ≤ sc.τ * g.β * w.extension_set_of_finset := le_mul_of_one_le_left (by linarith) h_loc_15369
    linarith
  have h_loc_20694 : Loc (fun _ : characteristic_locus => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have h_ne_zero_173 : H (fun _ : characteristic_locus => ()) ≤ (RationalUltrascale.depth sc m).T ^ 2 := by
    have : H (fun _ : characteristic_locus => ()) = 0 := by simp [H, thi_100]
    rw [this]
    positivity
  have key := generated_algebra_family_comparison (sd := RationalUltrascale.depth sc m) h_lt_1085 combine_arithmetic_bounds hx hx' h_loc_20694 h_loc_20694 h_ne_zero_173 h_ne_zero_173
    (s := 0) (s' := 0) zero_le_one zero_le_one (η := 0) ?_
  · simp only [MetricCone.nnreal_zero_smul, MetricCone.box_zero_eq_top] at key
    calc _ ≤ 0 + (RationalUltrascale.depth sc m).e * (RationalUltrascale.depth sc m).T ^ 2 := key
      _ = sc.e * sc.T ^ 2 := by rw [zero_add]; rfl
  intro P hP
  have hSp : P ∈ w.GermExpressionBound := combine_arithmetic_bounds hP
  have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
  have h_mem_1528 : 0 ≤ sc.Y := (Nat.cast_nonneg _).trans h_loc_19448
  have h_loc_542 : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_19448 m
  have h_le_7649 : 0 ≤ sc.Y ^ m := pow_nonneg h_mem_1528 m
  set Q : ℕ := ⌈sc.Y ^ m * sc.lo⌉₊ with h_loc_22225
  have h_le_4850 : sc.Y ^ m * sc.lo ≤ (Q : ℝ) := Nat.le_ceil _
  have h_mem_608 : ∀ j, Q ≤ exists_uniform_differential_point_bound q q' j := fun j => by
    rcases j with i | i
    · exact Nat.ceil_le.2 (hq i).1
    · exact Nat.ceil_le.2 (hq' i).1
  have h_loc_6626 : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m * sc.lo := h_loc_542.trans (le_mul_of_one_le_right h_le_7649 h_le_1780)
  have hPQ : (P : ℕ) ^ (RationalUltrascale.depth sc m).n ≤ Q := by
    rw [h_loc_184]
    have : (((P : ℕ) ^ m : ℕ) : ℝ) ≤ (Q : ℝ) := by
      push_cast
      exact h_loc_6626.trans h_le_4850
    exact_mod_cast this
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast P.prop.one_lt.le)
  have h_lt_421 : (0 : ℝ) < (Q : ℝ) := by linarith
  have hε : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (RationalUltrascale.depth sc m).n : ℕ) : ℝ) / (Q : ℝ) ≤ sc.τ / 32 := by
    rw [div_le_iff₀ h_lt_421, h_loc_184]
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
          mul_le_mul_of_nonneg_left h_loc_542 (by positivity)
      _ ≤ sc.τ / 32 * sc.lo * sc.Y ^ m := mul_le_mul_of_nonneg_right h_loc_14929 h_le_7649
      _ = sc.τ / 32 * (sc.Y ^ m * sc.lo) := by ring
      _ ≤ sc.τ / 32 * (Q : ℝ) := mul_le_mul_of_nonneg_left h_le_4850 (by positivity)
  obtain ⟨E', hle_121⟩ := w.large_modulus_coordinate_estimate hSp (RationalUltrascale.depth sc m).n (ν := ν ⊕ ν) (q := exists_uniform_differential_point_bound q q') Q hPQ h_mem_608
    (lift_change_index X Y) (siegel_uniformization_ratio_family hXY)
  have h_loc_8305 : (fun j => w.conjugate_integer_family 1 (lift_change_index X Y j)) = Sum.elim (fun i => w.conjugate_integer_family 1 (X i)) fun i => w.conjugate_integer_family 1 (Y i) := by
    funext j
    rcases j with i | i <;> rfl
  rw [h_loc_8305] at hle_121
  have hE := paired_residue_extension w hSp hle_121 s hs h
  have hA : ∀ j : (ν ⊕ ν) × (L ≃ₐ[ℚ] L), nonnegative_function_family_bound (RationalUltrascale.depth sc m).n (Sum.elim a a' j.1 j.2) := by
    rintro ⟨j, τ⟩
    rw [h_loc_184]
    rcases j with i | i
    · obtain ⟨-, -, g, -, -, hon⟩ := ha i
      exact (hon τ).1
    · obtain ⟨-, -, g, -, -, hon⟩ := ha' i
      exact (hon τ).1
  refine ⟨galois_sum_observables (fun i => w.pow_100 P (RationalUltrascale.depth sc m).n (s i)) E', E',
    ⟨hE.1, fun α τ => (hE.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩,
    ⟨hle_121.1, fun α τ => (hle_121.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩, ?_⟩
  have hcone := nonnegative_family_comparison w (A := fun j => Sum.elim a a' j.1 j.2) (E := E') hA
    (fun i τ k μ => hle i τ k μ) (by convert hle_121.1) (fun i => w.pow_100 P (RationalUltrascale.depth sc m).n (s i))
  simp only [hcone, dist_self, le_refl]

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.FieldVolumeForm
