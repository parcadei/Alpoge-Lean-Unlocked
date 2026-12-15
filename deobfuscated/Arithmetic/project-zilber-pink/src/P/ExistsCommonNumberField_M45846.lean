module
public import P.SumFiltrationIncrementsCongr_M91076
public import P.LocalMeanSquareBound_M94726
public import P.NonnegativeFamilyBoundMono_M11071
public import P.UniformizationDigit_M12075

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : characteristic_locus → ZMod (p ^ n)}

def min_average_profile (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0
  | 0 => a 0
  | m + 1 => fun μ => min (a (m + 1) μ) ((a (m + 1) μ + c m μ) / 2)

def combine_profiles_1 (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun m μ => max (c m μ) ((a (m + 1) μ + c m μ) / 2)

def weight_correlation (p n : ℕ) [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (a (m + 1) - c m)) (com_125.mat_100 p (a (m + 1) - c m))

private theorem min_average_profile_bounded_1 (ha : nonnegative_function_family_bound (n + 1) a) (hc : nonnegative_function_family_bound n c) : nonnegative_function_family_bound (n + 1) (min_average_profile a c) := by
  obtain ⟨map_tensor_action_1, ⟨A, hA⟩, directional_valuation_bounds, norm_sub_real_le_one_add_im⟩ := ha
  obtain ⟨com_124, -, ac, zc⟩ := hc
  refine ⟨fun m => ?_, ⟨A, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · cases m with
    | zero => exact map_tensor_action_1 0
    | succ m => exact (map_tensor_action_1 (m + 1)).min (((map_tensor_action_1 (m + 1)).add (com_124 m)).div_const 2)
  · cases m with
    | zero => exact hA 0 μ
    | succ m => exact (min_le_left _ _).trans (hA (m + 1) μ)
  · cases m with
    | zero => exact (min_le_left _ _).trans (directional_valuation_bounds 0 μ)
    | succ m =>
      exact min_le_min (directional_valuation_bounds (m + 1) μ) (by gcongr; exacts [directional_valuation_bounds (m + 1) μ, ac m μ])
  · cases m with
    | zero => omega
    | succ m =>
      funext μ
      simp [min_average_profile, norm_sub_real_le_one_add_im (m + 1) hm]

private theorem combined_profile_bounded (ha : nonnegative_function_family_bound (n + 1) a) (hc : nonnegative_function_family_bound n c) : nonnegative_function_family_bound (n + 1) (combine_profiles_1 a c) := by
  obtain ⟨map_tensor_action_1, ⟨A, hA⟩, directional_valuation_bounds, norm_sub_real_le_one_add_im⟩ := ha
  obtain ⟨com_124, ⟨C, hC⟩, ac, zc⟩ := hc
  refine ⟨fun m => (com_124 m).max (((map_tensor_action_1 (m + 1)).add (com_124 m)).div_const 2), ⟨A + C, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine max_le ((hC m μ).trans le_add_self) ?_
    calc (a (m + 1) μ + c m μ) / 2 ≤ a (m + 1) μ + c m μ := half_le_self (by positivity)
      _ ≤ A + C := add_le_add (hA _ μ) (hC m μ)
  · exact max_le_max (ac m μ) (by gcongr; exacts [directional_valuation_bounds (m + 1) μ, ac m μ])
  · funext μ
    simp [combine_profiles_1, zc m (by omega), norm_sub_real_le_one_add_im (m + 1) (by omega)]

private theorem min_average_succ_le_combined (a c : ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) : min_average_profile a c (m + 1) μ ≤ combine_profiles_1 a c m μ :=
  (min_le_right _ _).trans (le_max_right _ _)

variable {E₁ E₂ : characteristic_locus → ZMod (p ^ (n + 1))}

private theorem comparison_sum_eq_half (ha : nonnegative_function_family_bound (n + 1) a) (hc : nonnegative_function_family_bound n c) :
    subspace_comparison p (n + 1) a (min_average_profile a c) + subspace_comparison p (n + 1) c (combine_profiles_1 a c) = weight_correlation p n a c / 2 := by
  have key : ∀ m, summable_on_cone_of_polynomial_bound p (com_125.mat_100 p (a (m + 1))) (com_125.mat_100 p (min_average_profile a c (m + 1))) =
      pri_101 p (com_125.mat_100 p (a (m + 1) - c m)) (com_125.mat_100 p (a (m + 1) - c m)) / 4 ∧
      summable_on_cone_of_polynomial_bound p (com_125.mat_100 p (c m)) (com_125.mat_100 p (combine_profiles_1 a c m)) =
      pri_101 p (com_125.mat_100 p (a (m + 1) - c m)) (com_125.mat_100 p (a (m + 1) - c m)) / 4 := by
    intro m
    constructor
    · simp only [summable_on_cone_of_polynomial_bound, pri_101]
      rw [← integral_div]
      congr 1
      funext μ
      by_cases h : μ ∈ ima_100 p
      · simp only [com_125.mat_100, Set.indicator_of_mem h, Pi.sub_apply, min_average_profile]
        rw [PrimeMeasures.sq_sub_min_midpoint]
        ring
      · simp [com_125.mat_100, h]
    · simp only [summable_on_cone_of_polynomial_bound, pri_101]
      rw [← integral_div]
      congr 1
      funext μ
      by_cases h : μ ∈ ima_100 p
      · simp only [com_125.mat_100, Set.indicator_of_mem h, Pi.sub_apply, combine_profiles_1]
        rw [PrimeMeasures.sq_sub_max_midpoint]
        ring
      · simp [com_125.mat_100, h]
  have h0 : summable_on_cone_of_polynomial_bound p (com_125.mat_100 p (a 0)) (com_125.mat_100 p (min_average_profile a c 0)) = 0 := by
    simp [min_average_profile, summable_on_cone_of_polynomial_bound]
  have hn : summable_on_cone_of_polynomial_bound p (com_125.mat_100 p (c n)) (com_125.mat_100 p (combine_profiles_1 a c n)) = 0 := by
    have h1 : c n = 0 := hc.2.2.2 n le_rfl
    have h2 : a (n + 1) = 0 := ha.2.2.2 (n + 1) le_rfl
    have h3 : combine_profiles_1 a c n = 0 := by
      funext μ
      simp [combine_profiles_1, h1, h2]
    simp [summable_on_cone_of_polynomial_bound, h1, h3, com_125.mat_100]
  unfold subspace_comparison weight_correlation
  rw [Finset.sum_range_succ', Finset.sum_range_succ, h0, hn, add_zero, add_zero, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [(key m).1, (key m).2]
  ring

private theorem filtration_increments_residue_add (ha : nonnegative_function_family_bound (n + 1) a) (hc : nonnegative_function_family_bound n c) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    sum_filtration_increments S (n + 1) (min_average_profile a c) (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂
        sum_filtration_increments S (n + 1) (combine_profiles_1 a c) E₂ =
      sum_filtration_increments S (n + 1) (min_average_profile a c) E₁ ⊞₂ sum_filtration_increments S (n + 1) (combine_profiles_1 a c) E₂ := by
  have h := filtration_sum_of_shift_le S (min_average_profile_bounded_1 ha hc) (combined_profile_bounded ha hc) 1
    (fun m μ _ => by simpa using min_average_succ_le_combined a c m μ) β (κ : ZMod (p ^ (n + 1))) hE
  simpa using h

private theorem dist_min_average_le (ha : nonnegative_function_family_bound (n + 1) a) (hc : nonnegative_function_family_bound n c) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    dist (sum_filtration_increments S (n + 1) a E₁ ⊞₂ sum_filtration_increments S (n + 1) c E₂)
        (sum_filtration_increments S (n + 1) (min_average_profile a c) E₁ ⊞₂ sum_filtration_increments S (n + 1) (combine_profiles_1 a c) E₂) ^ 2 = weight_correlation p n a c / 2 ∧
      dist (sum_filtration_increments S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ sum_filtration_increments S (n + 1) c E₂)
        (sum_filtration_increments S (n + 1) (min_average_profile a c) E₁ ⊞₂ sum_filtration_increments S (n + 1) (combine_profiles_1 a c) E₂) ^ 2 = weight_correlation p n a c / 2 := by
  have hc1 := PrimeMeasures.nonnegative_family_bound_mono hc (Nat.le_succ n)
  have hA := min_average_profile_bounded_1 ha hc
  have hC := combined_profile_bounded ha hc
  constructor
  · rw [PrimeMeasures.dist_box_sum_filtration_increments_sq_eq_add S ha hA hc1 hC hE, comparison_sum_eq_half ha hc]
  · rw [← filtration_increments_residue_add S ha hc hE β κ,
      PrimeMeasures.dist_box_sum_filtration_increments_sq_eq_add S ha hA hc1 hC (PrimeResidueMeasures.siegel_uniformization_unit_shear hE β _), comparison_sum_eq_half ha hc]

private theorem twice_profile_gap_le_dist (ha : nonnegative_function_family_bound (n + 1) a) (hc : nonnegative_function_family_bound n c) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    2 * weight_correlation p n a c ≤
      dist (sum_filtration_increments S (n + 1) a E₁ ⊞₂ sum_filtration_increments S (n + 1) c E₂)
        (sum_filtration_increments S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ sum_filtration_increments S (n + 1) c E₂) ^ 2 := by
  unfold weight_correlation
  exact com_125.PrimeMeasure_3.profile_successor_error S ha hc hE β κ

theorem filtration_increments_linear_combination (ha : nonnegative_function_family_bound (n + 1) a) (hc : nonnegative_function_family_bound n c) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    mid (sum_filtration_increments S (n + 1) a E₁ ⊞₂ sum_filtration_increments S (n + 1) c E₂)
        (sum_filtration_increments S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ sum_filtration_increments S (n + 1) c E₂) =
      sum_filtration_increments S (n + 1) (min_average_profile a c) E₁ ⊞₂ sum_filtration_increments S (n + 1) (combine_profiles_1 a c) E₂ := by
  have h := dist_min_average_le S ha hc hE β κ
  exact PrimeMeasures.mid_eq_of_dist_sq h.1 h.2 (twice_profile_gap_le_dist S ha hc hE β κ)

private def lift_prime_power_digit (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) : ZMod (p ^ (n + 1)) :=
  ((f.val + p ^ n * t.val : ℕ) : ZMod (p ^ (n + 1)))

private theorem digit_lift_lt_pow_succ (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) : f.val + p ^ n * t.val < p ^ (n + 1) := by
  have hf : f.val < p ^ n := ZMod.val_lt f
  have ht : t.val < p := ZMod.val_lt t
  calc f.val + p ^ n * t.val < p ^ n + p ^ n * t.val := by omega
    _ = p ^ n * (t.val + 1) := by ring
    _ ≤ p ^ n * p := Nat.mul_le_mul_left _ ht
    _ = p ^ (n + 1) := (pow_succ p n).symm

private theorem val_append_digit (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) :
    (lift_prime_power_digit n f t).val = f.val + p ^ n * t.val :=
  ZMod.val_cast_of_lt (digit_lift_lt_pow_succ n f t)

private theorem residue_digit_join_injective (n : ℕ) {f f' : ZMod (p ^ n)} {t t' : ZMod p} (h : lift_prime_power_digit n f t = lift_prime_power_digit n f' t') :
    f = f' ∧ t = t' := by
  have wed_100 := congrArg ZMod.val h
  rw [val_append_digit, val_append_digit] at wed_100
  have hf : f.val < p ^ n := ZMod.val_lt f
  have hf' : f'.val < p ^ n := ZMod.val_lt f'
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have h1 : f.val = f'.val := by
    have := congrArg (· % p ^ n) wed_100
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hf'] at this
    exact this
  have h2 : t.val = t'.val := by
    have := congrArg (· / p ^ n) wed_100
    simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hf, Nat.div_eq_of_lt hf', zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

private theorem residue_quotient_join (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) : dist_le_of_rare_residue_error p n (lift_prime_power_digit n f t) = f := by
  unfold dist_le_of_rare_residue_error
  rw [val_append_digit, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

private def join_residue_digit_pair (n : ℕ) (x : (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ZMod p)) :
    ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) :=
  (lift_prime_power_digit n x.1.1 x.2.1, lift_prime_power_digit n x.1.2 x.2.2)

private theorem digit_lift_bijective (n : ℕ) : Function.Bijective (join_residue_digit_pair (p := p) n) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, ?_⟩
  · obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ := x
    obtain ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩ := y
    simp only [join_residue_digit_pair, Prod.mk.injEq] at h
    obtain ⟨e₁, e₂⟩ := residue_digit_join_injective n h.1
    obtain ⟨e₃, e₄⟩ := residue_digit_join_injective n h.2
    subst e₁ e₂ e₃ e₄
    rfl
  · simp only [Fintype.card_prod, ZMod.card]
    ring

private theorem exists_common_number_field {F₁ F₂ : characteristic_locus → ZMod (p ^ n)} (hF : siegel_uniformization_1 (exi_114 F₁ F₂)) :
    ∃ E₁ E₂ : characteristic_locus → ZMod (p ^ (n + 1)), siegel_uniformization_1 (exi_114 E₁ E₂) ∧ dist_le_of_rare_residue_error p n ∘ E₁ = F₁ ∧ dist_le_of_rare_residue_error p n ∘ E₂ = F₂ := by
  obtain ⟨T, hT, hi⟩ := exists_independent_subset_rank_bound (ZMod p × ZMod p) hF.1
  have hX : siegel_uniformization_1 (exi_114 (exi_114 F₁ F₂) T) := uniform_pair_iff.2 ⟨hF, hT, hi.symm⟩
  have hU := FiniteMeasureModels.siegel_uniformization_comp_equiv hX (Equiv.ofBijective _ (digit_lift_bijective (p := p) n))
  refine ⟨fun ω => lift_prime_power_digit n (F₁ ω) (T ω).1, fun ω => lift_prime_power_digit n (F₂ ω) (T ω).2, hU, ?_, ?_⟩
  · funext ω
    exact residue_quotient_join n _ _
  · funext ω
    exact residue_quotient_join n _ _

private theorem min_average_profile_bounded (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) : nonnegative_function_family_bound n (min_average_profile a c) := by
  obtain ⟨map_tensor_action_1, ⟨A, hA⟩, directional_valuation_bounds, norm_sub_real_le_one_add_im⟩ := ha
  obtain ⟨com_124, -, ac, zc⟩ := hc
  refine ⟨fun m => ?_, ⟨A, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · cases m with
    | zero => exact map_tensor_action_1 0
    | succ m => exact (map_tensor_action_1 (m + 1)).min (((map_tensor_action_1 (m + 1)).add (com_124 m)).div_const 2)
  · cases m with
    | zero => exact hA 0 μ
    | succ m => exact (min_le_left _ _).trans (hA (m + 1) μ)
  · cases m with
    | zero => exact (min_le_left _ _).trans (directional_valuation_bounds 0 μ)
    | succ m =>
      exact min_le_min (directional_valuation_bounds (m + 1) μ) (by gcongr; exacts [directional_valuation_bounds (m + 1) μ, ac m μ])
  · cases m with
    | zero => exact norm_sub_real_le_one_add_im 0 hm
    | succ m =>
      funext μ
      simp [min_average_profile, norm_sub_real_le_one_add_im (m + 1) hm]

private theorem combine_profiles_bounded (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) : nonnegative_function_family_bound n (combine_profiles_1 a c) := by
  obtain ⟨map_tensor_action_1, ⟨A, hA⟩, directional_valuation_bounds, norm_sub_real_le_one_add_im⟩ := ha
  obtain ⟨com_124, ⟨C, hC⟩, ac, zc⟩ := hc
  refine ⟨fun m => (com_124 m).max (((map_tensor_action_1 (m + 1)).add (com_124 m)).div_const 2), ⟨A + C, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine max_le ((hC m μ).trans le_add_self) ?_
    calc (a (m + 1) μ + c m μ) / 2 ≤ a (m + 1) μ + c m μ := half_le_self (by positivity)
      _ ≤ A + C := add_le_add (hA _ μ) (hC m μ)
  · exact max_le_max (ac m μ) (by gcongr; exacts [directional_valuation_bounds (m + 1) μ, ac m μ])
  · funext μ
    simp [combine_profiles_1, zc m hm, norm_sub_real_le_one_add_im (m + 1) (by omega)]

private theorem sum_increments_succ {x : ℕ → ℝ → ℝ≥0} (hx : nonnegative_function_family_bound n x) {L : characteristic_locus → ZMod (p ^ (n + 1))} (hL : siegel_uniformization_1 L)
    {F : characteristic_locus → ZMod (p ^ n)} (hF : dist_le_of_rare_residue_error p n ∘ L = F) : sum_filtration_increments S (n + 1) x L = sum_filtration_increments S n x F := by
  rw [(filtration_sum_descends S hx (Nat.le_succ n) hL).2, hF]

theorem filtration_increment_linear_combination {F₁ F₂ : characteristic_locus → ZMod (p ^ n)} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (hF : siegel_uniformization_1 (exi_114 F₁ F₂))
    (β κ : (ZMod (p ^ n))ˣ) :
    mid (sum_filtration_increments S n a F₁ ⊞₂ sum_filtration_increments S n c F₂)
        (sum_filtration_increments S n a (fun ω => β * F₁ ω + (p : ZMod (p ^ n)) * κ * F₂ ω) ⊞₂ sum_filtration_increments S n c F₂) =
      sum_filtration_increments S n (min_average_profile a c) F₁ ⊞₂ sum_filtration_increments S n (combine_profiles_1 a c) F₂ := by
  obtain ⟨E₁, E₂, hE, h₁, h₂⟩ := exists_common_number_field hF
  have hd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  obtain ⟨β', hβ⟩ := ZMod.unitsMap_surjective hd β
  obtain ⟨κ', hκ⟩ := ZMod.unitsMap_surjective hd κ
  have hr : ∀ y : ZMod (p ^ (n + 1)), dist_le_of_rare_residue_error p n y = ZMod.castHom hd (ZMod (p ^ n)) y :=
    fun y => prime_power_reduction_eq_cast_hom (Nat.le_succ n) y
  have hβ' : dist_le_of_rare_residue_error p n (β' : ZMod (p ^ (n + 1))) = β := by
    rw [hr, ← hβ, ZMod.unitsMap_val]; rfl
  have hκ' : dist_le_of_rare_residue_error p n (κ' : ZMod (p ^ (n + 1))) = κ := by
    rw [hr, ← hκ, ZMod.unitsMap_val]; rfl
  have hp' : dist_le_of_rare_residue_error p n ((p : ℕ) : ZMod (p ^ (n + 1))) = ((p : ℕ) : ZMod (p ^ n)) := by
    rw [hr, map_natCast]
  have h_loc_20222 : dist_le_of_rare_residue_error p n ∘ (fun ω => (β' : ZMod (p ^ (n + 1))) * E₁ ω + (p : ZMod (p ^ (n + 1))) * (κ' : ZMod (p ^ (n + 1))) * E₂ ω) =
      fun ω => (β : ZMod (p ^ n)) * F₁ ω + (p : ZMod (p ^ n)) * (κ : ZMod (p ^ n)) * F₂ ω := by
    funext ω
    have e₁ : dist_le_of_rare_residue_error p n (E₁ ω) = F₁ ω := congrFun h₁ ω
    have e₂ : dist_le_of_rare_residue_error p n (E₂ ω) = F₂ ω := congrFun h₂ ω
    simp only [Function.comp_apply]
    rw [residue_reduction_add (Nat.le_succ n), reduce_prime_pow_mul (Nat.le_succ n), reduce_prime_pow_mul (Nat.le_succ n), reduce_prime_pow_mul (Nat.le_succ n),
      hβ', hκ', hp', e₁, e₂]
  have hA := min_average_profile_bounded ha hc
  have hC := combine_profiles_bounded ha hc
  have hs := (PrimeResidueMeasures.siegel_uniformization_unit_shear hE β' ((p : ZMod (p ^ (n + 1))) * (κ' : ZMod (p ^ (n + 1))))).exists_level_three_translate
  have h := filtration_increments_linear_combination S (PrimeMeasures.nonnegative_family_bound_mono ha (Nat.le_succ n)) hc hE β' κ'
  rw [sum_increments_succ S ha hE.exists_level_three_translate h₁, sum_increments_succ S hc hE.snd h₂, sum_increments_succ S hA hE.exists_level_three_translate h₁,
    sum_increments_succ S hC hE.snd h₂] at h
  rw [sum_increments_succ S ha (by simpa only [mul_assoc] using hs) h_loc_20222] at h
  exact h

end com_125.Cone
