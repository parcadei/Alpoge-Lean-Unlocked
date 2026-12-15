module

public import P.AlgebraicIndependentOfAdjoinEqTop_M41141
public import P.IntegrableCoeOfBounded_M89815
public import P.DenMulMatrixEqOne_M29024
public import P.OneLtAndLtPrimeOfMem_M51629

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.bounded_reduction_analytic_differentiability
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.IsSaturated_1

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

theorem mem_interval_of_count_pos (hf : SupportedCountingFunction p n ϖ f) {μ : ℝ} (h : 0 < f μ) :
    μ ∈ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) := by
  by_contra hμ
  have := hf.index_compatibility μ hμ
  omega

theorem sign_order_condition_cutoff (hf : SupportedCountingFunction p n ϖ f) (g : Fin (m + 1) → ℝ → ℝ≥0) (hg : ∀ i, Measurable (g i))
    (B : ℝ≥0) (hB : ∀ i μ, 0 < f μ → g i μ ≤ B) :
    sign_order_condition_1 n (fun i j μ => if j < f μ then g i μ else 0) := by
  intro i
  refine ⟨fun j => ?_, ⟨B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact Measurable.ite (hf.measurable MeasurableSet.of_discrete) (hg i) measurable_const
  · dsimp only
    split_ifs with h
    · exact hB i μ (by omega)
    · exact zero_le
  · dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    dsimp only
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

theorem sign_order_of_measurable_depth (hf : SupportedCountingFunction p n ϖ f) : sign_order_condition_1 n (CoordinateComplexityBounds r m k f) := by
  intro i
  refine ⟨fun j => ?_, ⟨((5 * r + m : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ =>
      if (i : ℕ) + j < t then ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  · unfold CoordinateComplexityBounds
    split_ifs
    · exact_mod_cast (by omega)
    · exact zero_le
  · unfold CoordinateComplexityBounds
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    unfold CoordinateComplexityBounds
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

theorem coordinate_complexity_prime_sign : prime_sign_condition p (CoordinateComplexityBounds r m k f) := by
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · unfold CoordinateComplexityBounds
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · unfold CoordinateComplexityBounds
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exfalso; omega
    · exact le_rfl

theorem sign_order_zero_2 : sign_order_condition_1 n (0 : SignOrderData m) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

def iteration_pair_step (m : ℕ) (F : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  if x.1 + x.2 < F then (m - (m - (x.1 + x.2)) - x.1, x.2 + x.1 - (m - (m - (x.1 + x.2)) - x.1)) else x

theorem weighted_antidiagonal_sum_zero (m n F : ℕ) (hF : F ≤ n) (c : ℕ → ℝ) :
    ∑ i : Fin (m + 1), ∑ j ∈ Finset.range n,
      (if (i : ℕ) + j < F then c ((i : ℕ) + j) * (((m - (m - ((i : ℕ) + j)) : ℕ) : ℝ) - 2 * ((i : ℕ) : ℝ)) else 0) = 0 := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n,
      (if i + j < F then c (i + j) * (((m - (m - (i + j)) : ℕ) : ℝ) - 2 * (i : ℝ)) else 0)) (m + 1)]
  rw [← Finset.sum_product' (Finset.range (m + 1)) (Finset.range n) (fun i j =>
      (if i + j < F then c (i + j) * (((m - (m - (i + j)) : ℕ) : ℝ) - 2 * (i : ℝ)) else 0))]
  refine Finset.sum_involution (fun x _ => iteration_pair_step m F x) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    by_cases h : i + j < F
    · have e1 : m - (m - (i + j)) - i + (j + i - (m - (m - (i + j)) - i)) = i + j := by omega
      simp only [iteration_pair_step, if_pos h, e1]
      rw [Nat.cast_sub (by omega : i ≤ m - (m - (i + j)))]
      ring
    · simp only [iteration_pair_step, if_neg h, add_zero]
  · rintro ⟨i, j⟩ hx eva_108
    simp only [Finset.mem_product, Finset.mem_range] at hx
    by_cases h : i + j < F
    · simp only [iteration_pair_step, if_pos h]
      intro heq
      apply eva_108
      have hi : m - (m - (i + j)) - i = i := (Prod.mk.injEq _ _ _ _ ▸ heq).1
      simp only [if_pos h]
      have : ((m - (m - (i + j)) : ℕ) : ℝ) = 2 * (i : ℝ) := by
        have : m - (m - (i + j)) = 2 * i := by omega
        rw [this]; push_cast; ring
      rw [this, sub_self, mul_zero]
    · simp only [if_neg h] at eva_108
      exact absurd rfl eva_108
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
    unfold iteration_pair_step
    split_ifs with h
    · simp only
      constructor <;> omega
    · exact hx
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    unfold iteration_pair_step
    by_cases h : i + j < F
    · have e1 : m - (m - (i + j)) - i + (j + i - (m - (m - (i + j)) - i)) = i + j := by omega
      simp only [if_pos h, e1]
      ext <;> simp only <;> omega
    · simp only [if_neg h]

theorem mea_101 : MeasurableSet (ima_100 p) := com_125.Cone.mea_101

theorem transformed_profile_product_formula {a b : ℝ → ℝ≥0} (ha : Measurable a) (hb : Measurable b)
    (hA : ∃ B : ℝ≥0, ∀ μ, com_125.mat_100 p a μ ≤ B) (hB : ∃ B : ℝ≥0, ∀ μ, com_125.mat_100 p b μ ≤ B) :
    Integrable (fun μ => (com_125.mat_100 p a μ : ℝ) * (com_125.mat_100 p b μ : ℝ)) (rea_101 p) := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨B, hB⟩ := hB
  have hm : Measurable fun μ => com_125.mat_100 p a μ * com_125.mat_100 p b μ :=
    (show Measurable (com_125.mat_100 p a) from ha.indicator mea_101).mul
      (show Measurable (com_125.mat_100 p b) from hb.indicator mea_101)
  have := com_125.Cone.PrimeIntegrals_2.GeneralPosition_1.integrable_coe_of_bounded (p := p) hm ⟨A * B, fun μ => mul_le_mul' (hA μ) (hB μ)⟩
  simpa using this

theorem exists_local_profile_bound {g : ℝ → ℝ≥0} (h : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) : ∃ B : ℝ≥0, ∀ μ, com_125.mat_100 p g μ ≤ B := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun μ => ?_⟩
  unfold com_125.mat_100 Set.indicator
  split_ifs
  · exact hB μ
  · exact zero_le

theorem local_weight_le_bound (hW : com_125.pri_102) : ∃ B : ℝ≥0, ∀ μ, com_125.mat_100 p (fun μ : ℝ => μ.toNNReal) μ ≤ B := by
  refine ⟨p, fun μ => ?_⟩
  unfold com_125.mat_100 Set.indicator
  split_ifs with h
  · have h' := com_125.Cone.one_lt_and_lt_prime_of_mem hW h
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [h'.1])]
    push_cast; exact h'.2.le
  · exact zero_le

theorem exists_uniform_entry_bound {a : SignOrderData m} (ha : sign_order_condition_1 n a) (i : Fin (m + 1)) (j : ℕ) :
    ∃ B : ℝ≥0, ∀ μ, com_125.mat_100 p (a i j) μ ≤ B := by
  obtain ⟨B, hB⟩ := (ha i).2.1
  exact exists_local_profile_bound ⟨B, fun μ => hB j μ⟩

theorem integrable_local_mean_family {a b : SignOrderData m} (ha : sign_order_condition_1 n a) (hb : sign_order_condition_1 n b) :
    Integrable (fun μ => ∑ i, ∑ j ∈ Finset.range n, (com_125.mat_100 p (a i j) μ : ℝ) * (com_125.mat_100 p (b i j) μ : ℝ))
      (rea_101 p) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    transformed_profile_product_formula ((ha i).1 j) ((hb i).1 j) (exists_uniform_entry_bound ha i j) (exists_uniform_entry_bound hb i j)

theorem integral_local_mean_sum {a b : SignOrderData m} (ha : sign_order_condition_1 n a) (hb : sign_order_condition_1 n b) :
    sign_order_distance p n a b =
      ∫ μ, ∑ i, ∑ j ∈ Finset.range n, (com_125.mat_100 p (a i j) μ : ℝ) * (com_125.mat_100 p (b i j) μ : ℝ) ∂rea_101 p := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    transformed_profile_product_formula ((ha i).1 j) ((hb i).1 j) (exists_uniform_entry_bound ha i j) (exists_uniform_entry_bound hb i j)]
  unfold sign_order_distance com_125.Cone.sum_100
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ =>
    transformed_profile_product_formula ((ha i).1 j) ((hb i).1 j) (exists_uniform_entry_bound ha i j) (exists_uniform_entry_bound hb i j)]
  rfl

theorem local_mean_square_matrix_bound (hW : com_125.pri_102) {a : SignOrderData m} (ha : sign_order_condition_1 n a) :
    sign_order_measure p n a = ∫ μ, 2 * ∑ i, ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation m i * ∑ j ∈ Finset.range n,
      (com_125.mat_100 p (a i j) μ : ℝ) * (com_125.mat_100 p (fun μ : ℝ => μ.toNNReal) μ : ℝ) ∂rea_101 p := by
  have hI : ∀ i j, Integrable (fun μ => (com_125.mat_100 p (a i j) μ : ℝ) *
      (com_125.mat_100 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (rea_101 p) := fun i j =>
    transformed_profile_product_formula ((ha i).1 j) measurable_id.real_toNNReal (exists_uniform_entry_bound ha i j) (local_weight_le_bound hW)
  rw [integral_const_mul, integral_finsetSum _ fun i _ =>
    (integrable_finsetSum _ fun j _ => hI i j).const_mul _]
  unfold sign_order_measure
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun j _ => hI i j]
  rfl

theorem sign_order_pairing_eq_rev_distance (a b : SignOrderData m) : sign_order_pairing p n a b = sign_order_distance p n (a ∘ Fin.rev) b := by
  unfold sign_order_pairing sign_order_distance
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp [Function.comp, Fin.rev_rev]

theorem integral_linear_relation {A B C D E : ℝ → ℝ} (hA : Integrable A (rea_101 p)) (hB : Integrable B (rea_101 p))
    (hC : Integrable C (rea_101 p)) (hD : Integrable D (rea_101 p)) (hE : Integrable E (rea_101 p)) (c : ℝ)
    (h : ∀ x, A x + A x + B x + C x - D x - c * E x = 0) :
    (∫ x, A x ∂rea_101 p) + (∫ x, A x ∂rea_101 p) + (∫ x, B x ∂rea_101 p) + (∫ x, C x ∂rea_101 p)
      - (∫ x, D x ∂rea_101 p) = c * ∫ x, E x ∂rea_101 p := by
  have h0 : ∫ x, (A x + A x + B x + C x - D x - c * E x) ∂rea_101 p = 0 := by
    simp only [h, integral_zero]
  have e1 : ∫ x, (A x + A x + B x + C x - D x - c * E x) ∂rea_101 p =
      (∫ x, (A x + A x + B x + C x - D x) ∂rea_101 p) - ∫ x, c * E x ∂rea_101 p :=
    integral_sub (((hA.add hA).add hB).add hC |>.sub hD) (hE.const_mul c)
  have e2 : ∫ x, (A x + A x + B x + C x - D x) ∂rea_101 p =
      (∫ x, (A x + A x + B x + C x) ∂rea_101 p) - ∫ x, D x ∂rea_101 p :=
    integral_sub (((hA.add hA).add hB).add hC) hD
  have spe_100 : ∫ x, (A x + A x + B x + C x) ∂rea_101 p = (∫ x, (A x + A x + B x) ∂rea_101 p) + ∫ x, C x ∂rea_101 p :=
    integral_add ((hA.add hA).add hB) hC
  have finite_prime_condition_of_max_valuation_diff : ∫ x, (A x + A x + B x) ∂rea_101 p = (∫ x, (A x + A x) ∂rea_101 p) + ∫ x, B x ∂rea_101 p :=
    integral_add (hA.add hA) hB
  have integral_polynomial_hypothesis_of_aux_conditions : ∫ x, (A x + A x) ∂rea_101 p = (∫ x, A x ∂rea_101 p) + ∫ x, A x ∂rea_101 p := integral_add hA hA
  have eval_zero_combination_eq_sq : ∫ x, c * E x ∂rea_101 p = c * ∫ x, E x ∂rea_101 p := integral_const_mul c _
  linarith

theorem sign_order_pairing_zero (b : SignOrderData m) : sign_order_pairing p n (0 : SignOrderData m) b = 0 := by
  simp [sign_order_pairing, sign_order_distance, com_125.Cone.sum_100, pri_101, com_125.mat_100]

theorem local_mean_square_weighted_sum (hW : com_125.pri_102) {a : SignOrderData m} (ha : sign_order_condition_1 n a) :
    Integrable (fun μ => 2 * ∑ i, ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation m i * ∑ j ∈ Finset.range n,
      (com_125.mat_100 p (a i j) μ : ℝ) * (com_125.mat_100 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (rea_101 p) :=
  (integrable_finsetSum _ fun i _ => (integrable_finsetSum _ fun j _ =>
    transformed_profile_product_formula ((ha i).1 j) measurable_id.real_toNNReal (exists_uniform_entry_bound ha i j) (local_weight_le_bound hW)).const_mul _).const_mul 2

end ExtendedRiemannHypothesis_1.bounded_reduction_analytic_differentiability
