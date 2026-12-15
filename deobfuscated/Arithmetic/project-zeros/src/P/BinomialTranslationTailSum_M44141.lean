module
public import P.BoundedParameterSetFinsetSumCharacter_M02642
public import P.MeasureLiftAddErrorLe_M30674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_condition_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

variable {κ m N : ℕ} {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]

omit [∀ i, NeZero (Q i)] in
private theorem last_denominator_le {ρ : ℝ} (hρ : 1 ≤ ρ) (hF : denominator_growth_condition ρ Q) (j : Fin (m + 1)) :
    (Q (Fin.last m) : ℝ) ≤ Q j := by
  by_cases hj : j = Fin.last m
  · rw [hj]
  · have hlt : j < Fin.last m := lt_of_le_of_ne (Fin.le_last j) hj
    have h := hF j
    have hmem : Fin.last m ∈ Finset.univ.filter (fun l : Fin (m + 1) => j < l) := by simp [hlt]
    have h_loc_6107 := Finset.single_le_sum (f := fun l : Fin (m + 1) =>
      ((l : ℕ).choose j : ℝ) * 3 ^ ((l : ℕ) - j) * Q l * ρ)
      (fun l _ => by positivity) hmem
    have h1 : (1 : ℝ) ≤ ((Fin.last m : ℕ).choose j : ℝ) := by
      exact_mod_cast Nat.choose_pos (by exact_mod_cast hlt.le)
    have h2 : (1 : ℝ) ≤ 3 ^ ((Fin.last m : ℕ) - j) := one_le_pow₀ (by norm_num)
    have h_ne_zero_368 : (0 : ℝ) ≤ Q (Fin.last m) := by positivity
    have : (Q (Fin.last m) : ℝ) ≤ ((Fin.last m : ℕ).choose j : ℝ) * 3 ^ ((Fin.last m : ℕ) - j) *
        Q (Fin.last m) * ρ := by
      have h12 : (1 : ℝ) ≤ ((Fin.last m : ℕ).choose j : ℝ) * 3 ^ ((Fin.last m : ℕ) - j) := by nlinarith
      have h3 := le_mul_of_one_le_left h_ne_zero_368 h12
      have h4 : ((Fin.last m : ℕ).choose j : ℝ) * 3 ^ ((Fin.last m : ℕ) - j) * Q (Fin.last m) ≤
          ((Fin.last m : ℕ).choose j : ℝ) * 3 ^ ((Fin.last m : ℕ) - j) * Q (Fin.last m) * ρ :=
        le_mul_of_one_le_right (by positivity) hρ
      linarith
    linarith

private theorem binomial_translation_tail_sum (a : ℤ) (Z : Fin (m + 1) → ℤ) (i : Fin (m + 1)) :
    exists_unique_power_series_lift a Z i = Z i + ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
      ((l : ℕ).choose i : ℤ) * a ^ ((l : ℕ) - i) * Z l := by
  classical
  simp only [exists_unique_power_series_lift, scalar_step_matrix, Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul]
  congr 1
  refine (Finset.sum_subset (fun l hl => ?_) (fun l hl hl' => ?_)).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact Finset.mem_erase.2 ⟨ne_of_gt hl, Finset.mem_univ _⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hl'
    have eva_108 := (Finset.mem_erase.1 hl).1
    have hlt : (l : ℕ) < i := lt_of_le_of_ne (by exact_mod_cast hl') (fun h => eva_108 (Fin.ext h))
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

omit [∀ i, NeZero (Q i)] in
private theorem abs_lift_coordinate_le {ρ valuation_range : ℝ} (hρ : 1 ≤ ρ) (hF : denominator_growth_condition ρ Q) (a b : ℤ) (ha : |a| ≤ 2)
    (Z : Fin (m + 1) → ℤ) (int_109 : ∀ l, |(Z l : ℝ)| ≤ valuation_range) (hb : |(b : ℝ)| * valuation_range * ρ ≤ Q (Fin.last m))
    (i : Fin (m + 1)) : |((b * exists_unique_power_series_lift a Z i : ℤ) : ℝ)| ≤ 2 * Q i / ρ := by
  have h_lt_505 : 0 < ρ := lt_of_lt_of_le one_pos hρ
  have hlo_118 : 0 ≤ valuation_range := le_trans (abs_nonneg _) (int_109 0)
  have h_mem_1178 : ∀ l, |(b : ℝ)| * valuation_range ≤ Q l / ρ := fun l => by
    rw [le_div_iff₀ h_lt_505]; exact hb.trans (last_denominator_le hρ hF l)
  have h_le_1854 : 0 ≤ |(b : ℝ)| * valuation_range := mul_nonneg (abs_nonneg _) hlo_118
  set s := Finset.univ.filter (fun l : Fin (m + 1) => i < l) with hs
  have hsum := hF i
  rw [binomial_translation_tail_sum]
  push_cast
  rw [abs_mul]
  have ha' : |(a : ℝ)| ≤ 2 := by exact_mod_cast ha
  have h_loc_5629 : ∀ l ∈ s, |(b : ℝ)| * |((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)| ≤
      ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l / ρ := by
    intro l _
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    have h1 : |(a : ℝ)| ^ ((l : ℕ) - i) ≤ 3 ^ ((l : ℕ) - i) :=
      pow_le_pow_left₀ (abs_nonneg _) (ha'.trans (by norm_num)) _
    have h2 : |(b : ℝ)| * |(Z l : ℝ)| ≤ Q l / ρ :=
      (mul_le_mul_of_nonneg_left (int_109 l) (abs_nonneg _)).trans (h_mem_1178 l)
    have hc0 : (0 : ℝ) ≤ ((l : ℕ).choose i : ℝ) := by positivity
    calc |(b : ℝ)| * (((l : ℕ).choose i : ℝ) * |(a : ℝ)| ^ ((l : ℕ) - i) * |(Z l : ℝ)|)
        = ((l : ℕ).choose i : ℝ) * |(a : ℝ)| ^ ((l : ℕ) - i) * (|(b : ℝ)| * |(Z l : ℝ)|) := by ring
      _ ≤ ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * (Q l / ρ) := by
        gcongr
      _ = ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l / ρ := by ring
  have hS : |(b : ℝ)| * |∑ l ∈ s, ((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)| ≤
      Q i / ρ := by
    calc |(b : ℝ)| * |∑ l ∈ s, ((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)|
        ≤ |(b : ℝ)| * ∑ l ∈ s, |((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ = ∑ l ∈ s, |(b : ℝ)| * |((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)| := by
          rw [Finset.mul_sum]
      _ ≤ ∑ l ∈ s, ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l / ρ := Finset.sum_le_sum h_loc_5629
      _ = (∑ l ∈ s, ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l * ρ) / ρ ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun l _ => ?_
          field_simp
      _ ≤ Q i / ρ ^ 2 := by gcongr
      _ ≤ Q i / ρ := by
          gcongr
          · exact le_self_pow₀ hρ (by norm_num)
  have hI : |(b : ℝ)| * |(Z i : ℝ)| ≤ Q i / ρ := (mul_le_mul_of_nonneg_left (int_109 i) (abs_nonneg _)).trans (h_mem_1178 i)
  calc |(b : ℝ)| * |(Z i : ℝ) + ∑ l ∈ s, ((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)|
      ≤ |(b : ℝ)| * (|(Z i : ℝ)| + |∑ l ∈ s, ((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
    _ ≤ Q i / ρ + Q i / ρ := by rw [mul_add]; exact add_le_add hI hS
    _ = 2 * Q i / ρ := by ring

theorem bounded_lift_family [NeZero N] {ρ valuation_range : ℝ} (hρ : 1 ≤ ρ) (hF : denominator_growth_condition ρ Q) (b : ℤ)
    (hT : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) (hb : |(b : ℝ)| * valuation_range * ρ ≤ Q (Fin.last m))
    (A : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q) (X : characteristic_locus → EquivariantDomainMap 𝓔 N) (h_le_5470 : siegel_uniformization_1 (exi_114 A X)) (α : NormalizedWeightCoordinates κ m) :
    thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun o => bounded_residue_data (A o) α +
             ((b * domain_weight_vector 𝓔 N (X o) (α.1, Fin.rev α.2) : ℤ) : ZMod (Q (Fin.rev α.2)))) o ≠
      b * domain_weight_vector 𝓔 N (X o) (α.1, Fin.rev α.2) + exists_uniform_adjoint_residual_bound (fun o => bounded_residue_data (A o) α) o) ≤ 1 / ρ := by
  obtain ⟨hA, -, h_arg_4933⟩ := uniform_pair_iff.1 h_le_5470
  have h_lt_505 : 0 < ρ := lt_of_lt_of_le one_pos hρ
  have hY : siegel_uniformization_1 (fun o => A o (α.1, Fin.rev α.2)) :=
    ((joint_iff_marginals_and_independence (E := fun β o => A o β)).1 hA).1 (α.1, Fin.rev α.2)
  have hI : Indep (fun o => A o (α.1, Fin.rev α.2)) (fun o => b * domain_weight_vector 𝓔 N (X o) (α.1, Fin.rev α.2)) :=
    h_arg_4933.mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  have hV : ∀ o, |((b * domain_weight_vector 𝓔 N (X o) (α.1, Fin.rev α.2) : ℤ) : ℝ)| ≤ |(b : ℝ)| * valuation_range := by
    intro o; push_cast; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hT _ _) (abs_nonneg _)
  have hw := measure_lift_add_error_le hY hI hV
  have h_lt_421 : (0 : ℝ) < Q (Fin.rev α.2) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hQ := last_denominator_le hρ hF (Fin.rev α.2)
  refine le_trans (le_of_eq ?_) (hw.trans ?_)
  · congr 1
    funext o
    simp only [exists_uniform_adjoint_residual_bound, valuation_of_directional_difference, bounded_residue_data, add_comm]
  · rw [div_le_div_iff₀ h_lt_421 h_lt_505, one_mul]
    linarith

theorem bounded_affine_family_estimate [NeZero N] {ρ valuation_range : ℝ} (hρ : 1 ≤ ρ) (hF : denominator_growth_condition ρ Q) (a b : ℤ) (ha : |a| ≤ 2)
    (hT : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) (hb : |(b : ℝ)| * valuation_range * ρ ≤ Q (Fin.last m))
    (A : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q) (X : characteristic_locus → EquivariantDomainMap 𝓔 N) (h_le_5470 : siegel_uniformization_1 (exi_114 A X)) (α : NormalizedWeightCoordinates κ m) :
    thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun o => exists_unique_controlled_labelling a (A o) α +
             ((b * exists_unique_power_series_lift a (fun l => domain_weight_vector 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (Q α.2))) o ≠
      b * exists_unique_power_series_lift a (fun l => domain_weight_vector 𝓔 N (X o) (α.1, l)) α.2 + exists_uniform_adjoint_residual_bound (fun o => exists_unique_controlled_labelling a (A o) α) o) ≤ 2 / ρ := by
  obtain ⟨hA, -, h_arg_4933⟩ := uniform_pair_iff.1 h_le_5470
  have h_lt_505 : 0 < ρ := lt_of_lt_of_le one_pos hρ
  have hC : siegel_uniformization_1 (fun o => exists_unique_controlled_labelling a (A o)) :=
    FiniteIndexData.uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv (Equiv.ofBijective _ (controlled_labelling_bijective (κ := κ) (Q := Q) a))) A hA
  have hY : siegel_uniformization_1 (fun o => exists_unique_controlled_labelling a (A o) α) :=
    ((joint_iff_marginals_and_independence (E := fun β o => exists_unique_controlled_labelling a (A o) β)).1 hC).1 α
  have hI : Indep (fun o => exists_unique_controlled_labelling a (A o) α) (fun o => b * exists_unique_power_series_lift a (fun l => domain_weight_vector 𝓔 N (X o) (α.1, l)) α.2) :=
    h_arg_4933.mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  have hV : ∀ o, |((b * exists_unique_power_series_lift a (fun l => domain_weight_vector 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ℝ)| ≤ 2 * Q α.2 / ρ :=
    fun o => abs_lift_coordinate_le hρ hF a b ha _ (fun l => hT _ _) hb α.2
  have hw := measure_lift_add_error_le hY hI hV
  have h_lt_421 : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  refine le_trans (le_of_eq ?_) (hw.trans ?_)
  · congr 1
    funext o
    simp only [exists_uniform_adjoint_residual_bound, valuation_of_directional_difference, add_comm]
  · rw [div_div, mul_comm ρ, ← div_div, mul_div_assoc, div_self h_lt_421.ne', mul_one]

theorem bounded_affine_family_comparison [NeZero N] {ρ valuation_range : ℝ} (hρ : 1 ≤ ρ) (hF : denominator_growth_condition ρ Q) (a b : ℤ) (ha : |a| ≤ 2)
    (hT : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) (hb : |(b : ℝ)| * valuation_range * ρ ≤ Q (Fin.last m))
    (A : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q) (X : characteristic_locus → EquivariantDomainMap 𝓔 N) (h_le_5470 : siegel_uniformization_1 (exi_114 A X)) (α : NormalizedWeightCoordinates κ m) :
    thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun o => exists_unique_controlled_labelling a (scale_valuation_representation b (A o) (X o)) α) o ≠
      exists_uniform_adjoint_residual_bound (fun o => exists_unique_controlled_labelling a (A o) α +
        ((b * exists_unique_power_series_lift a (fun l => domain_weight_vector 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (Q α.2))) o) ≤ m / ρ := by
  classical
  obtain ⟨hA, -, h_arg_4933⟩ := uniform_pair_iff.1 h_le_5470
  have h_lt_505 : 0 < ρ := lt_of_lt_of_le one_pos hρ
  set s := Finset.univ.filter (fun l : Fin (m + 1) => α.2 < l) with hs
  let W : Fin (m + 1) → characteristic_locus → Prop := fun l o =>
    (((A o (α.1, l) + ((b * domain_weight_vector 𝓔 N (X o) (α.1, l) : ℤ) : ZMod (Q l))).val : ℕ) : ℤ) ≠
      (((A o (α.1, l)).val : ℕ) : ℤ) + b * domain_weight_vector 𝓔 N (X o) (α.1, l)
  have h_le_549 : ∀ o, (∀ l ∈ s, ¬ W l o) → exists_unique_controlled_labelling a (scale_valuation_representation b (A o) (X o)) α =
      exists_unique_controlled_labelling a (A o) α + ((b * exists_unique_power_series_lift a (fun l => domain_weight_vector 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (Q α.2)) := by
    intro o h
    have hsum : (∑ l ∈ s, ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) *
        (((A o (α.1, l) + ((b * domain_weight_vector 𝓔 N (X o) (α.1, l) : ℤ) : ZMod (Q l))).val : ℕ) : ℤ)) =
        (∑ l ∈ s, ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * (((A o (α.1, l)).val : ℕ) : ℤ)) +
        b * ∑ l ∈ s, ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * domain_weight_vector 𝓔 N (X o) (α.1, l) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := not_not.1 (h l hl)
      rw [hl']
      ring
    simp only [exists_unique_controlled_labelling, scale_valuation_representation]
    rw [hsum, binomial_translation_tail_sum]
    push_cast
    ring
  have hW : ∀ l ∈ s, thi_100 (W l) ≤ 1 / ρ := by
    intro l _
    have hY : siegel_uniformization_1 (fun o => A o (α.1, l)) := ((joint_iff_marginals_and_independence (E := fun β o => A o β)).1 hA).1 (α.1, l)
    have hI : Indep (fun o => A o (α.1, l)) (fun o => b * domain_weight_vector 𝓔 N (X o) (α.1, l)) :=
      h_arg_4933.mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
    have hV : ∀ o, |((b * domain_weight_vector 𝓔 N (X o) (α.1, l) : ℤ) : ℝ)| ≤ |(b : ℝ)| * valuation_range := by
      intro o; push_cast; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hT _ _) (abs_nonneg _)
    have hw := ResidueSums.measure_lift_add_error_le hY hI hV
    have h_lt_421 : (0 : ℝ) < Q l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hQ := last_denominator_le hρ hF l
    refine hw.trans ?_
    rw [div_le_div_iff₀ h_lt_421 h_lt_505, one_mul]
    linarith
  have hcard : (s.card : ℝ) ≤ m := by
    have h1 : s ⊆ Finset.univ.erase α.2 := fun l hl => by
      simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      exact Finset.mem_erase.2 ⟨ne_of_gt hl, Finset.mem_univ _⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
    exact_mod_cast (by omega : s.card ≤ m)
  calc thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun o => exists_unique_controlled_labelling a (scale_valuation_representation b (A o) (X o)) α) o ≠
        exists_uniform_adjoint_residual_bound (fun o => exists_unique_controlled_labelling a (A o) α +
          ((b * exists_unique_power_series_lift a (fun l => domain_weight_vector 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (Q α.2))) o)
      ≤ IntegralFieldRealization.real (⋃ l ∈ s, {o | W l o}) := by
        unfold thi_100
        refine measureReal_mono (fun o ho => ?_) (measure_ne_top _ _)
        simp only [Set.mem_ofPred_eq] at ho
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
        by_contra hno
        push Not at hno
        exact ho (by simp only [exists_uniform_adjoint_residual_bound]; rw [h_le_549 o hno])
    _ ≤ ∑ l ∈ s, IntegralFieldRealization.real {o | W l o} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ l ∈ s, (1 / ρ) := Finset.sum_le_sum fun l hl => hW l hl
    _ = s.card / ρ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ m / ρ := by gcongr


omit [∀ i, NeZero (Q i)] in
private theorem affine_translate_cancel (a : ℤ) {B B' : has_bounded_valuation_representation (κ := κ) Q} (α : NormalizedWeightCoordinates κ m)
    (hhi : ∀ l : Fin (m + 1), α.2 < l → B (α.1, l) = B' (α.1, l)) (h : exists_unique_controlled_labelling a B α = exists_unique_controlled_labelling a B' α) :
    B α = B' α := by
  unfold exists_unique_controlled_labelling at h
  have hs := Finset.sum_congr (s₁ := Finset.univ.filter (fun l : Fin (m + 1) => α.2 < l)) rfl
    (f := fun l => ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * ((B (α.1, l)).val : ℤ))
    (g := fun l => ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * ((B' (α.1, l)).val : ℤ))
    (fun l hl => by simp only [hhi l (Finset.mem_filter.1 hl).2])
  rw [hs] at h
  exact add_right_cancel h

theorem affine_coordinate_injective (a b : ℤ) (S : Finset (NormalizedWeightCoordinates κ m)) (x : EquivariantDomainMap 𝓔 N) :
    Function.Injective fun A : has_bounded_valuation_representation (κ := κ) Q => translated_residue_vector (exists_unique_controlled_labelling a) (scale_valuation_representation (𝓔 := 𝓔) (N := N) b) S A x := by
  intro A A' h
  have hc : ∀ α, translated_residue_vector (exists_unique_controlled_labelling a) (scale_valuation_representation (𝓔 := 𝓔) (N := N) b) S A x α =
      translated_residue_vector (exists_unique_controlled_labelling a) (scale_valuation_representation (𝓔 := 𝓔) (N := N) b) S A' x α := fun α => congrFun h α
  have key : ∀ d : ℕ, ∀ (φ : Fin κ) (l : Fin (m + 1)), m + 1 - d ≤ (l : ℕ) → A (φ, l) = A' (φ, l) := by
    intro d
    induction d with
    | zero => intro φ l hl; exfalso; have := l.2; omega
    | succ d ih =>
      intro φ l hl
      by_cases hl' : m + 1 - d ≤ (l : ℕ)
      · exact ih φ l hl'
      · have hhi : ∀ l' : Fin (m + 1), l < l' → A (φ, l') = A' (φ, l') := fun l' hll' =>
          ih φ l' (by have : (l : ℕ) < l' := hll'; omega)
        have hα := hc (φ, l)
        unfold translated_residue_vector at hα
        split_ifs at hα with hS
        · have h1 := affine_translate_cancel (B := scale_valuation_representation (𝓔 := 𝓔) (N := N) b A x)
            (B' := scale_valuation_representation (𝓔 := 𝓔) (N := N) b A' x) a (φ, l)
            (fun l' hll' => by simp only [scale_valuation_representation, hhi l' hll']) hα
          simp only [scale_valuation_representation] at h1
          exact add_right_cancel h1
        · exact affine_translate_cancel a (φ, l) hhi hα
  funext α
  exact key (m + 1) α.1 α.2 (by omega)

theorem injective_domain_transform (b : ℤ) (S : Finset (NormalizedWeightCoordinates κ m)) (x : EquivariantDomainMap 𝓔 N) :
    Function.Injective fun A : has_bounded_valuation_representation (κ := κ) Q => translated_residue_vector bounded_residue_data (scale_valuation_representation (𝓔 := 𝓔) (N := N) b) S A x := by
  intro A A' h
  funext β
  obtain ⟨φ, i⟩ := β
  obtain ⟨j, rfl⟩ : ∃ j, i = Fin.rev j := ⟨Fin.rev i, (Fin.rev_rev i).symm⟩
  have hα := congrFun h (φ, j)
  simp only [translated_residue_vector, bounded_residue_data, scale_valuation_representation] at hα
  split_ifs at hα
  · exact add_right_cancel hα
  · exact hα

end ExtendedRiemannHypothesis_1.prime_power_residue_condition_1
