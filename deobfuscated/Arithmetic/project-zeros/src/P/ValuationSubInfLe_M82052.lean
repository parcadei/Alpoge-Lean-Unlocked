module

public import P.HermitianPairingEqTwiceNormSq_M81139
public import P.RankSubadditive_M40615
public import P.MonomialMatrixApply_M34345
public import P.StepEqSumThresholdIndicators_M55070

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone MeasureTheory

variable {K : Type} [Field K] {M : Fin_101.{0} K}

namespace IntegralEstimate_1

theorem valuation_sub_inf_le {L : Type*} [CompleteValuedLattice L] {S Y Z : L} (hS : S ≤ Y) :
    val S - val (S ⊓ Z) ≤ Con_101.is_term_conditional_prod Z Y := by
  have m := Con_101.sym_101 S Z
  have h1 : val (S ⊔ Z) ≤ val (Z ⊔ Y) := Con_101.strict.monotone (sup_le (le_sup_right.trans' hS) le_sup_left)
  have h2 : val (Z ⊓ Y) ≤ val Z := Con_101.strict.monotone inf_le_left
  unfold Con_101.is_term_conditional_prod
  linarith

theorem eq_of_mem_unit_intervals {m n : ℕ} {a : ℝ} (hm : a ∈ Set.Ioc ((m : ℝ) - 1) m) (hn : a ∈ Set.Ioc ((n : ℝ) - 1) n) :
    m = n := by
  have h1 : ⌈a⌉ = (m : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hm.1], by push_cast; exact hm.2⟩
  have h2 : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hn.1], by push_cast; exact hn.2⟩
  exact_mod_cast h1.symm.trans h2

end IntegralEstimate_1

open IntegralEstimate_1 ArithmeticHypotheses in
theorem fixed_pair_estimate (hM : M.paired_integrals_eq_diagonal = 1) (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b local_pair_relation : ℕ} (hb : 1 ≤ b) (h_mem_1178 : b ∣ 2 * local_pair_relation) {θ : ℝ} (hθ : 0 ≤ θ) (h_loc_12994 : θ < b)
    (htop : ∀ x ≤ -κ * ((local_pair_relation : ℝ) - b), c.step x = SaturatedSiegelFamilyData.const ⊤)
    (hbot : ∀ x > κ * ((local_pair_relation : ℝ) - b), c.step x = SaturatedSiegelFamilyData.const ⊥) {z : M.F} (hz : is_bounded_integral_filtration z local_pair_relation) {q : ℕ} (hq : 2 * local_pair_relation ≤ q) :
    ((q : ℝ) - (2 * local_pair_relation : ℕ)) * model_sequence_weight_1 g local_pair_relation b (fun i => c.step (κ * ((i : ℝ) - local_pair_relation - θ))) z ≤
      √(q : ℝ) * dist (subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q) (power_series_map_of_derivations c g hg hκ b local_pair_relation θ q) := by
  classical
  have h_loc_9611 : ∀ n : ℕ, 2 * local_pair_relation ≤ n → n ≤ q →
      model_sequence_weight_1 g local_pair_relation b (fun i => c.step (κ * ((i : ℝ) - local_pair_relation - θ))) z ≤
        Con_101.is_term_conditional_prod ((subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q).step (n : ℝ)) ((power_series_map_of_derivations c g hg hκ b local_pair_relation θ q).step (n : ℝ)) := by
    intro n hn hnq
    have h := valuation_sub_inf_le (Z := (subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q).step (n : ℝ))
      (filtration_top_threshold c hg hκ hb h_mem_1178 hθ h_loc_12994 htop hn hnq)
    rw [Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier] at h
    have hc := local_pair_rank_difference (M := M) (k := n - 2 * local_pair_relation) (q := q) (by omega)
      (paired_model_subobject g local_pair_relation b fun i => c.step (κ * ((i : ℝ) - local_pair_relation - θ))) (exists_common_integral_basis z local_pair_relation)
    rw [← local_pair_basis_comparison hz hn hnq] at hc
    unfold model_sequence_weight_1
    linarith
  have hint := Mri_100.integrable_step_distance_bound (subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q) (power_series_map_of_derivations c g hg hκ b local_pair_relation θ q)
  have hconst : ∀ n : ℕ, ∀ a ∈ Set.Ioc ((n : ℝ) - 1) n,
      Con_101.is_term_conditional_prod ((subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q).step a) ((power_series_map_of_derivations c g hg hκ b local_pair_relation θ q).step a) =
        Con_101.is_term_conditional_prod ((subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q).step (n : ℝ)) ((power_series_map_of_derivations c g hg hκ b local_pair_relation θ q).step (n : ℝ)) := by
    intro n a ha
    have hc : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [ha.1], by push_cast; exact ha.2⟩
    rw [shifted_filtration_step_ceil hz q a, series_step_ceil c hg hκ b local_pair_relation θ q a, hc, Int.cast_natCast]
  have h_loc_8839 : ∀ n : ℕ, ∫ a in Set.Ioc ((n : ℝ) - 1) n,
      Con_101.is_term_conditional_prod ((subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q).step a) ((power_series_map_of_derivations c g hg hκ b local_pair_relation θ q).step a) =
        Con_101.is_term_conditional_prod ((subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q).step (n : ℝ)) ((power_series_map_of_derivations c g hg hκ b local_pair_relation θ q).step (n : ℝ)) := by
    intro n
    rw [setIntegral_congr_fun measurableSet_Ioc (hconst n), setIntegral_const]
    simp [Measure.real, Real.volume_Ioc]
  have hnn : ∀ a, 0 ≤ Con_101.is_term_conditional_prod ((subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q).step a) ((power_series_map_of_derivations c g hg hκ b local_pair_relation θ q).step a) :=
    fun a => sub_nonneg.2 (Con_101.strict.monotone inf_le_sup)
  have hdisj : Set.Pairwise (↑(Finset.Ioc (2 * local_pair_relation) q) : Set ℕ)
      (Function.onFun Disjoint fun n : ℕ => Set.Ioc ((n : ℝ) - 1) n) := by
    intro m _ n _ hmn
    rw [Function.onFun, Set.disjoint_left]
    intro a ha hb
    exact hmn (eq_of_mem_unit_intervals ha hb)
  have hsum : ∑ n ∈ Finset.Ioc (2 * local_pair_relation) q,
      Con_101.is_term_conditional_prod ((subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q).step (n : ℝ)) ((power_series_map_of_derivations c g hg hκ b local_pair_relation θ q).step (n : ℝ)) ≤
        ∫ a, Con_101.is_term_conditional_prod ((subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q).step a) ((power_series_map_of_derivations c g hg hκ b local_pair_relation θ q).step a) := by
    rw [← Finset.sum_congr rfl fun n _ => h_loc_8839 n,
      ← integral_biUnion_finset _ (fun n _ => measurableSet_Ioc) hdisj fun n _ => hint.1.integrableOn]
    exact setIntegral_le_integral hint.1 (ae_of_all _ hnn)
  have hcard : (((Finset.Ioc (2 * local_pair_relation) q).card : ℕ) : ℝ) = (q : ℝ) - (2 * local_pair_relation : ℕ) := by
    rw [Nat.card_Ioc, Nat.cast_sub hq]
  have hei_109 : ((q : ℝ) - (2 * local_pair_relation : ℕ)) * model_sequence_weight_1 g local_pair_relation b (fun i => c.step (κ * ((i : ℝ) - local_pair_relation - θ))) z ≤
      ∑ n ∈ Finset.Ioc (2 * local_pair_relation) q,
        Con_101.is_term_conditional_prod ((subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q).step (n : ℝ)) ((power_series_map_of_derivations c g hg hκ b local_pair_relation θ q).step (n : ℝ)) := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    exact h_loc_9611 n (by omega) hn.2
  have h_loc_18941 : Ari_102.paired_integrals_eq_diagonal (M.Sub (Fin q)) = q := by
    rw [Fin_101.paired_diagonal_sub_eq, hM]
    simp
  calc _ ≤ _ := hei_109
    _ ≤ _ := hsum
    _ ≤ √(Ari_102.paired_integrals_eq_diagonal (M.Sub (Fin q))) * dist (subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q) (power_series_map_of_derivations c g hg hκ b local_pair_relation θ q) := hint.2
    _ = _ := by rw [h_loc_18941]

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial
