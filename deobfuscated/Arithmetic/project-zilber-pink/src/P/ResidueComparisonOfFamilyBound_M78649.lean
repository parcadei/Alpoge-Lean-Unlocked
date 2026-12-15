module
public import P.SumFiltrationIncrementsCongr_M91076
public import P.PathSubspaceLeSup_M03426
public import P.TendstoCenteredValueLog_M94543

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeWeight_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 com_125.Cone com_125.Cone.Order

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0}


theorem sum_conditional_sub_telescope {f : ℕ → ℝ} {k N : ℕ} (hk : k ≤ N) :
    ∑ j ∈ Finset.range N, (if k ≤ j then f j - f (j + 1) else 0) = f k - f N := by
  have h : ∀ j, (if k ≤ j then f j - f (j + 1) else 0) = f (max k j) - f (max k (j + 1)) := by
    intro j
    split_ifs with hj
    · rw [max_eq_right hj, max_eq_right (by omega)]
    · rw [max_eq_left (by omega), max_eq_left (by omega)]
      ring
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_range_sub' (fun j => f (max k j)) N]
  simp [max_eq_right hk]

theorem sum_pair_tail_identity {u v : ℕ → ℝ≥0} (hu : Antitone u) (wed_100 : Antitone v) {N : ℕ}
    (h_loc_12846 : u N = 0) (h_le_8635 : v N = 0) {k k' : ℕ} (hk : k ≤ N) (hk' : k' ≤ N) :
    ∑ j ∈ Finset.range N, ∑ j' ∈ Finset.range N,
      (if k ≤ j ∧ k' ≤ j' then Order.FiniteNonnegativeSums.combined_weight (u (j + 1)) (u j) (v (j' + 1)) (v j') else 0) =
      min (u k) (v k') := by
  have inner : ∀ j, ((∑ j' ∈ Finset.range N,
      (if k ≤ j ∧ k' ≤ j' then Order.FiniteNonnegativeSums.combined_weight (u (j + 1)) (u j) (v (j' + 1)) (v j') else 0) : ℝ≥0) : ℝ) =
      if k ≤ j then ((min (u j) (v k') : ℝ≥0) : ℝ) - ((min (u (j + 1)) (v k') : ℝ≥0) : ℝ) else 0 := by
    intro j
    rw [NNReal.coe_sum]
    split_ifs with hj
    · have h_loc_5629 : ∀ j', (((if k ≤ j ∧ k' ≤ j' then Order.FiniteNonnegativeSums.combined_weight (u (j + 1)) (u j) (v (j' + 1)) (v j')
            else 0 : ℝ≥0)) : ℝ) =
          if k' ≤ j' then ((min (u j) (v j') - u (j + 1) : ℝ≥0) : ℝ) -
            ((min (u j) (v (j' + 1)) - u (j + 1) : ℝ≥0) : ℝ) else 0 := by
        intro j'
        by_cases hj' : k' ≤ j'
        · simp only [hj, hj', and_self, ↓reduceIte]
          exact Order.FiniteNonnegativeSums.coe_interval_increment (wed_100 (Nat.le_succ j'))
        · simp [hj']
      rw [Finset.sum_congr rfl fun j' _ => h_loc_5629 j',
        sum_conditional_sub_telescope (f := fun j' => ((min (u j) (v j') - u (j + 1) : ℝ≥0) : ℝ)) hk', h_le_8635]
      have h1 : (u (j + 1) : ℝ) ≤ u j := NNReal.coe_le_coe.2 (hu (Nat.le_succ j))
      have h2 := (v k').2
      have h3 := (u (j + 1)).2
      simp only [NNReal.coe_sub_def, NNReal.coe_min, NNReal.coe_zero]
      simp only [max_def, min_def]
      split_ifs <;> linarith
    · exact Finset.sum_eq_zero fun j' _ => by simp [hj]
  apply NNReal.coe_injective
  rw [NNReal.coe_sum, Finset.sum_congr rfl fun j _ => inner j,
    sum_conditional_sub_telescope (f := fun j => ((min (u j) (v k') : ℝ≥0) : ℝ)) hk, h_loc_12846]
  simp

theorem sum_prime_pair_weights_eq_min (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) {k k' : ℕ} (hk : k ≤ n + 1)
    (hk' : k' ≤ n + 1) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if k ≤ j ∧ k' ≤ j' then prime_pair_weight p a c j j' μ else 0) =
      min (local_pair_weight p a c k μ) (local_pair_weight p c a k' μ) :=
  sum_pair_tail_identity (local_pair_weight_antitone ha μ) (local_pair_weight_antitone hc μ) (local_pair_weight_succ_eq_zero ha μ) (local_pair_weight_succ_eq_zero hc μ) hk hk'

theorem prime_pair_joint_tail (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j ∧ i < j' then prime_pair_weight p a c j j' μ else 0) = min (com_125.mat_100 p (a i) μ) (com_125.mat_100 p (c i) μ) := by
  rcases le_or_gt i n with hi | hi
  · have h := sum_prime_pair_weights_eq_min (p := p) ha hc (k := i + 1) (k' := i + 1) (by omega) (by omega) μ
    simp only [Nat.add_one_le_iff] at h
    rw [h]
    simp [local_pair_weight]
  · rw [ha.2.2.2 i hi.le, hc.2.2.2 i hi.le]
    refine (Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun j' _ => ?_).trans (by simp [local_correction_apply])
    simp only [Finset.mem_range] at hj
    simp only [show ¬ (i < j ∧ i < j') from fun h => by omega, ↓reduceIte]

theorem prime_pair_left_tail (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j then prime_pair_weight p a c j j' μ else 0) = com_125.mat_100 p (a i) μ := by
  rcases le_or_gt i n with hi | hi
  · have h := sum_prime_pair_weights_eq_min (p := p) ha hc (k := i + 1) (k' := 0) (by omega) (by omega) μ
    simp only [Nat.add_one_le_iff, Nat.zero_le, and_true] at h
    rw [h, min_eq_left ((local_pair_weight_antitone ha μ (Nat.zero_le _)).trans (local_pair_weight_zero_comm (a := a) (c := c) μ).le)]
    simp [local_pair_weight]
  · rw [ha.2.2.2 i hi.le]
    refine (Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun j' _ => ?_).trans (by simp [local_correction_apply])
    simp only [Finset.mem_range] at hj
    simp only [show ¬ i < j from fun h => by omega, ↓reduceIte]

theorem prime_pair_right_tail (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j' then prime_pair_weight p a c j j' μ else 0) = com_125.mat_100 p (c i) μ := by
  rcases le_or_gt i n with hi | hi
  · have h := sum_prime_pair_weights_eq_min (p := p) ha hc (k := 0) (k' := i + 1) (by omega) (by omega) μ
    simp only [Nat.add_one_le_iff, Nat.zero_le, true_and] at h
    rw [h, min_eq_right ((local_pair_weight_antitone hc μ (Nat.zero_le _)).trans (local_pair_weight_zero_comm (a := a) (c := c) μ).ge)]
    simp [local_pair_weight]
  · rw [hc.2.2.2 i hi.le]
    refine (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' hj' => ?_).trans (by simp [local_correction_apply])
    simp only [Finset.mem_range] at hj'
    simp only [show ¬ i < j' from fun h => by omega, ↓reduceIte]




theorem prime_profile_pairing_nonneg (γ γ' : ℝ → ℝ≥0) : 0 ≤ pri_101 p γ γ' := by
  unfold pri_101
  exact integral_nonneg fun μ => by positivity

theorem prime_profile_pairing_zero_left (γ : ℝ → ℝ≥0) : pri_101 p 0 γ = 0 := by
  rw [PrimeResidueMeasure_1.prime_profile_pairing_comm, PrimeResidueMeasure_1.prime_profile_pairing_zero]

theorem profile_transform_eq_self_of_support {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ ima_100 p, γ μ = 0) : com_125.mat_100 p γ = γ := by
  funext μ
  rw [local_correction_apply]
  split_ifs with hμ
  · rfl
  · exact (h μ hμ).symm

theorem residue_comparison_transform {f : ℝ → ℝ≥0} (hf : Measurable f) (B : ℝ≥0) (hB : ∀ μ, f μ ≤ B) :
    InseparableResidueComparison p (com_125.mat_100 p f) := by
  refine ⟨⟨measurable_local_mean_transform hf, ⟨B, ?_⟩⟩, fun μ hμ => by simp [local_correction_apply, hμ]⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (path_subspace_le_sup f μ).trans (hB μ)

theorem residue_comparison_of_family_bound (ha : nonnegative_function_family_bound n a) (i : ℕ) : InseparableResidueComparison p (com_125.mat_100 p (a i)) := by
  obtain ⟨B, hB⟩ := ha.2.1
  exact residue_comparison_transform (ha.1 i) B (hB i)

theorem profile_difference_comparison (hb : nonnegative_function_family_bound n b) (he : nonnegative_function_family_bound n e) (i : ℕ) :
    InseparableResidueComparison p (com_125.mat_100 p (b i - e i)) := by
  obtain ⟨B, hB⟩ := hb.2.1
  exact residue_comparison_transform ((hb.1 i).sub (he.1 i)) B fun μ => tsub_le_self.trans (hB i μ)

theorem profile_transform_add (f g : ℝ → ℝ≥0) : com_125.mat_100 p (f + g) = com_125.mat_100 p f + com_125.mat_100 p g := by
  funext μ
  simp only [Pi.add_apply, local_correction_apply]
  split_ifs <;> simp

theorem mean_square_add_sub {f g : ℝ → ℝ≥0} (h : ∀ μ ∈ ima_100 p, g μ ≤ f μ) :
    com_125.mat_100 p f = com_125.mat_100 p g + com_125.mat_100 p (f - g) := by
  funext μ
  simp only [Pi.add_apply, Pi.sub_apply, local_correction_apply]
  split_ifs with hμ
  · exact (add_tsub_cancel_of_le (h μ hμ)).symm
  · simp

theorem prime_profile_pairing_add_right {δ γ γ' : ℝ → ℝ≥0} (hδ : InseparableResidueComparison p δ) (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') :
    pri_101 p δ (γ + γ') = pri_101 p δ γ + pri_101 p δ γ' :=
  prime_profile_pairing_add_right_1 hγ.1 hγ'.1 hδ.1

theorem profile_pairing_conditional_sum {γ : ℝ → ℝ≥0} (hγ : InseparableResidueComparison p γ) (k : ℕ) (f : ℕ → ℝ → ℝ≥0) :
    sum_100 p n (pri_103 k γ) f = ∑ i ∈ Finset.range n, if i < k then pri_101 p γ (com_125.mat_100 p (f i)) else 0 := by
  unfold sum_100
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pri_103]
  split_ifs
  · rw [profile_transform_eq_self_of_support hγ.2]
  · rw [show com_125.mat_100 p (0 : ℝ → ℝ≥0) = 0 from profile_transform_eq_self_of_support fun _ _ => rfl, prime_profile_pairing_zero_left]

theorem profile_pairing_add_left {δ γ γ' : ℝ → ℝ≥0} (hδ : InseparableResidueComparison p δ) (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') :
    pri_101 p (γ + γ') δ = pri_101 p γ δ + pri_101 p γ' δ := by
  rw [PrimeResidueMeasure_1.prime_profile_pairing_comm, prime_profile_pairing_add_right hδ hγ hγ', PrimeResidueMeasure_1.prime_profile_pairing_comm, PrimeResidueMeasure_1.prime_profile_pairing_comm δ]

theorem crossed_profile_pairing_bound {x y : ℕ → ℝ → ℝ≥0} (hx : nonnegative_function_family_bound n x) (hy : nonnegative_function_family_bound n y) (hb : nonnegative_function_family_bound n b)
    (he : nonnegative_function_family_bound n e) (hyx : ∀ i, ∀ μ ∈ ima_100 p, y i μ ≤ x i μ) (h_loc_19195 : ∀ i, ∀ μ ∈ ima_100 p, e i μ ≤ b i μ) :
    sum_100 p n x e + sum_100 p n y b ≤ sum_100 p n x b + sum_100 p n y e := by
  unfold sum_100
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have self_adjoint_lie_projection_reindex := residue_comparison_of_family_bound (p := p) hy i
  have pE := residue_comparison_of_family_bound (p := p) he i
  have map_polynomial_coefficients_2 := profile_difference_comparison (p := p) hb he i
  have elimination_ideal := profile_difference_comparison (p := p) hx hy i
  have h_loc_9211 := residue_comparison_of_family_bound (p := p) hx i
  have hxe : pri_101 p (com_125.mat_100 p (x i)) (com_125.mat_100 p (e i)) =
      pri_101 p (com_125.mat_100 p (y i)) (com_125.mat_100 p (e i)) + pri_101 p (com_125.mat_100 p (x i - y i)) (com_125.mat_100 p (e i)) := by
    rw [mean_square_add_sub (hyx i), profile_pairing_add_left pE self_adjoint_lie_projection_reindex elimination_ideal]
  have hxd : pri_101 p (com_125.mat_100 p (x i)) (com_125.mat_100 p (b i - e i)) =
      pri_101 p (com_125.mat_100 p (y i)) (com_125.mat_100 p (b i - e i)) + pri_101 p (com_125.mat_100 p (x i - y i)) (com_125.mat_100 p (b i - e i)) := by
    rw [mean_square_add_sub (hyx i), profile_pairing_add_left map_polynomial_coefficients_2 self_adjoint_lie_projection_reindex elimination_ideal]
  have hxb : pri_101 p (com_125.mat_100 p (x i)) (com_125.mat_100 p (b i)) =
      pri_101 p (com_125.mat_100 p (x i)) (com_125.mat_100 p (e i)) + pri_101 p (com_125.mat_100 p (x i)) (com_125.mat_100 p (b i - e i)) := by
    rw [mean_square_add_sub (h_loc_19195 i), prime_profile_pairing_add_right h_loc_9211 pE map_polynomial_coefficients_2]
  have hyb : pri_101 p (com_125.mat_100 p (y i)) (com_125.mat_100 p (b i)) =
      pri_101 p (com_125.mat_100 p (y i)) (com_125.mat_100 p (e i)) + pri_101 p (com_125.mat_100 p (y i)) (com_125.mat_100 p (b i - e i)) := by
    rw [mean_square_add_sub (h_loc_19195 i), prime_profile_pairing_add_right self_adjoint_lie_projection_reindex pE map_polynomial_coefficients_2]
  have := prime_profile_pairing_nonneg (p := p) (com_125.mat_100 p (x i - y i)) (com_125.mat_100 p (b i - e i))
  linarith

theorem crossed_pairing_identity (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (hb : nonnegative_function_family_bound n b) (he : nonnegative_function_family_bound n e)
    (hca : ∀ i, ∀ μ ∈ ima_100 p, c i μ ≤ a i μ) (h_loc_19195 : ∀ i, ∀ μ ∈ ima_100 p, e i μ ≤ b i μ) :
    sum_100 p n a e + sum_100 p n c b =
      sum_100 p n (a + c) e + ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (a m ⊓ c m)) (com_125.mat_100 p (b m - e m)) := by
  unfold sum_100
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have is_term_of_coordinate_selection := residue_comparison_of_family_bound (p := p) ha i
  have period_field_value := residue_comparison_of_family_bound (p := p) hc i
  have pE := residue_comparison_of_family_bound (p := p) he i
  have map_polynomial_coefficients_2 := profile_difference_comparison (p := p) hb he i
  have stable_subspace_of_commuting_span : com_125.mat_100 p (a i ⊓ c i) = com_125.mat_100 p (c i) := by
    funext μ
    simp only [local_correction_apply, Pi.inf_apply]
    split_ifs with hμ
    · exact inf_eq_right.2 (hca i μ hμ)
    · rfl
  have hac : pri_101 p (com_125.mat_100 p ((a + c) i)) (com_125.mat_100 p (e i)) =
      pri_101 p (com_125.mat_100 p (a i)) (com_125.mat_100 p (e i)) + pri_101 p (com_125.mat_100 p (c i)) (com_125.mat_100 p (e i)) := by
    rw [Pi.add_apply, profile_transform_add, profile_pairing_add_left pE is_term_of_coordinate_selection period_field_value]
  have hcb : pri_101 p (com_125.mat_100 p (c i)) (com_125.mat_100 p (b i)) =
      pri_101 p (com_125.mat_100 p (c i)) (com_125.mat_100 p (e i)) + pri_101 p (com_125.mat_100 p (c i)) (com_125.mat_100 p (b i - e i)) := by
    rw [mean_square_add_sub (h_loc_19195 i), prime_profile_pairing_add_right period_field_value pE map_polynomial_coefficients_2]
  rw [stable_subspace_of_commuting_span, hac, hcb]
  ring

theorem residue_comparison_ite_zero {γ : ℝ → ℝ≥0} (hγ : InseparableResidueComparison p γ) (P : Prop) [Decidable P] :
    InseparableResidueComparison p (fun μ => if P then γ μ else 0) := by
  by_cases h : P
  · simpa [h] using hγ
  · simp only [h, ite_false]
    exact InseparableResidueComparison.exists_bounded_local_ideal_expansion (p := p)

theorem pairing_ite_zero_right (δ γ : ℝ → ℝ≥0) (P : Prop) [Decidable P] :
    pri_101 p δ (fun μ => if P then γ μ else 0) = if P then pri_101 p δ γ else 0 := by
  by_cases h : P
  · simp [h]
  · simp only [h, ite_false]
    exact PrimeResidueMeasure_1.prime_profile_pairing_zero δ

theorem sum_sum_pairing_eq_pairing_sum_sum {δ : ℝ → ℝ≥0} (hδ : InseparableResidueComparison p δ) (s t : Finset ℕ) (g : ℕ → ℕ → ℝ → ℝ≥0)
    (hg : ∀ j j', InseparableResidueComparison p (g j j')) :
    ∑ j ∈ s, ∑ j' ∈ t, pri_101 p δ (g j j') = pri_101 p δ (fun μ => ∑ j ∈ s, ∑ j' ∈ t, g j j' μ) := by
  rw [← Finset.sum_product' (f := fun j j' => pri_101 p δ (g j j')),
    ← PrimeResidueMeasure_1.prime_profile_pairing_sum_right hδ (fun x _ => hg x.1 x.2)]
  congr 1
  funext μ
  rw [Finset.sum_apply, ← Finset.sum_product' (f := fun j j' => g j j' μ)]

theorem prime_pair_bound_of_marginals (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (hb : nonnegative_function_family_bound n b) (he : nonnegative_function_family_bound n e)
    (h_loc_19195 : ∀ i, ∀ μ ∈ ima_100 p, e i μ ≤ b i μ)
    (hI1 : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j then prime_pair_weight p a c j j' μ else 0) = com_125.mat_100 p (a i) μ)
    (hI2 : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j' then prime_pair_weight p a c j j' μ else 0) = com_125.mat_100 p (c i) μ)
    (imaginary_unit_cube : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j ∧ i < j' then prime_pair_weight p a c j j' μ else 0) = min (com_125.mat_100 p (a i) μ) (com_125.mat_100 p (c i) μ)) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (sum_100 p n (pri_103 (max j j') (prime_pair_weight p a c j j')) e + sum_100 p n (pri_103 (min j j') (prime_pair_weight p a c j j')) b) =
      sum_100 p n (a + c) e + ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (a m ⊓ c m)) (com_125.mat_100 p (b m - e m)) := by
  have hγ : ∀ j j', InseparableResidueComparison p (prime_pair_weight p a c j j') := prime_pair_residue_comparison ha hc
  have key : ∀ j j', sum_100 p n (pri_103 (max j j') (prime_pair_weight p a c j j')) e +
      sum_100 p n (pri_103 (min j j') (prime_pair_weight p a c j j')) b =
      ∑ i ∈ Finset.range n, (pri_101 p (com_125.mat_100 p (e i)) (fun μ => if i < j then prime_pair_weight p a c j j' μ else 0) +
        pri_101 p (com_125.mat_100 p (e i)) (fun μ => if i < j' then prime_pair_weight p a c j j' μ else 0) +
        pri_101 p (com_125.mat_100 p (b i - e i)) (fun μ => if i < j ∧ i < j' then prime_pair_weight p a c j j' μ else 0)) := by
    intro j j'
    rw [profile_pairing_conditional_sum (hγ j j'), profile_pairing_conditional_sum (hγ j j'), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pairing_ite_zero_right, pairing_ite_zero_right, pairing_ite_zero_right]
    have hB : pri_101 p (prime_pair_weight p a c j j') (com_125.mat_100 p (b i)) = pri_101 p (prime_pair_weight p a c j j') (com_125.mat_100 p (e i)) +
        pri_101 p (prime_pair_weight p a c j j') (com_125.mat_100 p (b i - e i)) := by
      rw [mean_square_add_sub (h_loc_19195 i), prime_profile_pairing_add_right (hγ j j') (residue_comparison_of_family_bound he i) (profile_difference_comparison hb he i)]
    rw [hB, PrimeResidueMeasure_1.prime_profile_pairing_comm (com_125.mat_100 p (e i)), PrimeResidueMeasure_1.prime_profile_pairing_comm (com_125.mat_100 p (b i - e i))]
    simp only [lt_max_iff, lt_min_iff]
    by_cases h1 : i < j <;> by_cases h2 : i < j' <;> (simp [h1, h2]; try ring)
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => key j j']
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
  unfold sum_100
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_add_distrib]
  have pE := residue_comparison_of_family_bound (p := p) he i
  have map_polynomial_coefficients_2 := profile_difference_comparison (p := p) hb he i
  have s1 := sum_sum_pairing_eq_pairing_sum_sum pE (Finset.range (n + 1)) (Finset.range (n + 1))
    (fun j j' μ => if i < j then prime_pair_weight p a c j j' μ else 0) (fun j j' => residue_comparison_ite_zero (hγ j j') _)
  have s2 := sum_sum_pairing_eq_pairing_sum_sum pE (Finset.range (n + 1)) (Finset.range (n + 1))
    (fun j j' μ => if i < j' then prime_pair_weight p a c j j' μ else 0) (fun j j' => residue_comparison_ite_zero (hγ j j') _)
  have mul_vec_eq_zero_of_det_ne_zero := sum_sum_pairing_eq_pairing_sum_sum map_polynomial_coefficients_2 (Finset.range (n + 1)) (Finset.range (n + 1))
    (fun j j' μ => if i < j ∧ i < j' then prime_pair_weight p a c j j' μ else 0) (fun j j' => residue_comparison_ite_zero (hγ j j') _)
  beta_reduce at s1 s2 mul_vec_eq_zero_of_det_ne_zero
  rw [s1, s2, mul_vec_eq_zero_of_det_ne_zero, show (fun μ => ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j then prime_pair_weight p a c j j' μ else 0)) = com_125.mat_100 p (a i) from funext (hI1 i),
    show (fun μ => ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j' then prime_pair_weight p a c j j' μ else 0)) = com_125.mat_100 p (c i) from funext (hI2 i),
    show (fun μ => ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j ∧ i < j' then prime_pair_weight p a c j j' μ else 0)) = com_125.mat_100 p (a i ⊓ c i) from ?_]
  · rw [Pi.add_apply, profile_transform_add, profile_pairing_add_left pE (residue_comparison_of_family_bound ha i) (residue_comparison_of_family_bound hc i), PrimeResidueMeasure_1.prime_profile_pairing_comm (com_125.mat_100 p (e i)),
      PrimeResidueMeasure_1.prime_profile_pairing_comm (com_125.mat_100 p (e i)), PrimeResidueMeasure_1.prime_profile_pairing_comm (com_125.mat_100 p (b i - e i))]
  · funext μ
    rw [imaginary_unit_cube i μ]
    simp only [local_correction_apply, Pi.inf_apply]
    split_ifs <;> simp


end com_125.PrimeWeight_1
