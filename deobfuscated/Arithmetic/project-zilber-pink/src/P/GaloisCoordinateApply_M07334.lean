module
public import P.ExistsIntegralLiftOfInteger_M45933
public import P.FieldDegreeScaleBound_M80765
public import P.PrimePowerSumEqSumComponents_M87564
public import P.DifferentialCoverTransform_M59972
public import P.AbsShiftedSumSubLe_M28145

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

def galois_indexed_integer (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') : 𝓞 L := ∑ c, (((j c : ℕ) + 1 : ℕ) : ℤ) • w.is_transcendence_basis_sum_elim β c

def encode_integral_pair (β : L ≃ₐ[ℚ] L) {H' : ℕ} (θ : Bool × (w.D → Fin H')) : Bool × 𝓞 L := (θ.1, w.galois_indexed_integer β θ.2)

def galois_integral_label (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') : Bool × 𝓞 L := (false, w.galois_indexed_integer β j)

end FlatUltrafilterModel

namespace FlatUltrafilterModel.PrimeIndexedIdealData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {Y : ℕ} {ζ : ℝ}
  (T : w.PrimeIndexedIdealData ω Y ζ)

def prime_conjugate_data (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) {H' : ℕ} (j : w.D → Fin H') : Bool × 𝓞 L := (true, w.galois_indexed_integer β j + T.u P)

def galois_residue_set (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' : ℕ) : Finset (ZMod P) :=
  Finset.univ.image fun θ : Bool × (w.D → Fin H') => ((T.height_estimate_of_quartic_duplication P n (w.encode_integral_pair β θ) : ℤ) : ZMod P)

theorem exists_disjoint_residue_finset (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' k : ℕ)
    (h : (T.galois_residue_set β P n H').card + k ≤ (P : ℕ)) :
    ∃ N' : Finset (ZMod P), N'.card = k ∧ Disjoint N' (T.galois_residue_set β P n H') := by
  haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have hc : k ≤ (Finset.univ \ T.galois_residue_set β P n H').card := by
    rw [Finset.card_univ_diff, ZMod.card]
    omega
  obtain ⟨N', h_arg_13202, h_loc_19282⟩ := Finset.exists_subset_card_eq hc
  exact ⟨N', h_loc_19282, Finset.disjoint_left.2 fun x hx hm => (Finset.mem_sdiff.1 (h_arg_13202 hx)).2 hm⟩

open Classical in
def indexed_galois_residue_set (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' k : ℕ) : Finset (ZMod P) :=
  if h : (T.galois_residue_set β P n H').card + k ≤ (P : ℕ) then (T.exists_disjoint_residue_finset β P n H' k h).choose else ∅

theorem residue_box_card_le (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' : ℕ) :
    (T.galois_residue_set β P n H').card ≤ 2 * H' ^ Fintype.card w.D := by
  unfold galois_residue_set
  refine Finset.card_image_le.trans ?_
  simp

theorem duplicated_residue_not_mem (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' k : ℕ)
    (h : 2 * H' ^ Fintype.card w.D + k ≤ (P : ℕ)) :
    (T.indexed_galois_residue_set β P n H' k).card = k ∧
      ∀ θ : Bool × (w.D → Fin H'), ((T.height_estimate_of_quartic_duplication P n (w.encode_integral_pair β θ) : ℤ) : ZMod P) ∉ T.indexed_galois_residue_set β P n H' k := by
  have h' : (T.galois_residue_set β P n H').card + k ≤ (P : ℕ) := by
    have := T.residue_box_card_le β P n H'
    omega
  have hoff : T.indexed_galois_residue_set β P n H' k = (T.exists_disjoint_residue_finset β P n H' k h').choose := by
    unfold indexed_galois_residue_set
    rw [dif_pos h']
  obtain ⟨h1, h2⟩ := (T.exists_disjoint_residue_finset β P n H' k h').choose_spec
  refine ⟨by rw [hoff]; exact h1, fun θ hθ => ?_⟩
  rw [hoff] at hθ
  have hm : ((T.height_estimate_of_quartic_duplication P n (w.encode_integral_pair β θ) : ℤ) : ZMod P) ∈ T.galois_residue_set β P n H' := by
    unfold galois_residue_set
    exact Finset.mem_image.2 ⟨θ, Finset.mem_univ _, rfl⟩
  exact Finset.disjoint_left.1 h2 hθ hm

theorem bounded_signed_sum_le (β : L ≃ₐ[ℚ] L) {S : ℝ} {P : Nat.Primes} (hIn : w.GeneratedFunctionAlgebra ω) (hP : P ∈ ω.S) (hS : 100 ≤ S)
    (hc : w.extension_set_of_finset ^ 10 ≤ S) (hζ : ζ ≤ S⁻¹ ^ 300) (h_le_7456 : 1 ≤ w.galois_degree_bound Y S) (f : Bool × 𝓞 L → ℝ) (C : ℝ)
    (hf : ∀ l, |f l| ≤ C) :
    𝔼 θ : Bool × (w.D → Fin (w.galois_degree_bound Y S)), f (w.encode_integral_pair β θ) ≤
      𝔼 j : w.D → Fin (w.galois_degree_bound Y S), (f (w.galois_integral_label β j) + f (T.prime_conjugate_data β P j)) / 2 + C * w.galois_growth_bound Y S := by
  have hd : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.2 (w.is_transcendence_basis_sum_elim β).index_nonempty
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf (true, 0))
  have hc0 : 0 ≤ w.extension_set_of_finset := by linarith [w.radial_contraction.hundred]
  have hr0 : 0 ≤ w.card_root_scale Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold FlatUltrafilterModel.galois_growth_bound
  set H' := w.galois_degree_bound Y S with h_arg_2277
  have h_loc_3231 : (1 : ℝ) ≤ H' := by exact_mod_cast h_le_7456
  have measure_consistency : (0 : ℝ) < H' := by linarith
  set t : w.D → ℤ := fun c => (w.is_transcendence_basis_sum_elim β).repr (T.u P) c with ht
  set g : (w.D → ℤ) → ℝ := fun x => f (true, ∑ c, (x c + 1) • w.is_transcendence_basis_sum_elim β c) with hg
  have e1 : ∀ j : w.D → Fin H', f (true, w.galois_indexed_integer β j) = g (fun c => (j c : ℤ)) := by
    intro j
    simp only [hg, FlatUltrafilterModel.galois_indexed_integer]
    congr 2
  have e2 : ∀ j : w.D → Fin H', f (T.prime_conjugate_data β P j) = g (fun c => (j c : ℤ) + t c) := by
    intro j
    simp only [hg, FlatUltrafilterModel.PrimeIndexedIdealData.prime_conjugate_data, FlatUltrafilterModel.galois_indexed_integer]
    congr 2
    conv_lhs => rw [← (w.is_transcendence_basis_sum_elim β).sum_repr (T.u P)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← add_smul]
    congr 1
    simp only [ht]
    push_cast
    ring
  have height_bound_scaled_monomial := ShiftedSums.abs_box_sum_shift_sub_le H' g (fun x => hf _) t
  have hT : ∑ c, |(t c : ℝ)| ≤ Fintype.card w.D * (w.extension_set_of_finset * (S⁻¹ ^ 300 * w.card_root_scale Y)) := by
    have hu := T.house_le_scaled_bound P hP
    have hzr : ζ * w.card_root_scale Y ≤ S⁻¹ ^ 300 * w.card_root_scale Y := mul_le_mul_of_nonneg_right hζ hr0
    calc ∑ c, |(t c : ℝ)| ≤ ∑ _c : w.D, w.extension_set_of_finset * (S⁻¹ ^ 300 * w.card_root_scale Y) := by
          apply Finset.sum_le_sum
          intro c _
          exact ((w.radial_contraction.house β (T.u P)).1 c).trans (mul_le_mul_of_nonneg_left (hu.trans hzr) hc0)
      _ = _ := by simp
  have hL : 𝔼 θ : Bool × (w.D → Fin H'), f (w.encode_integral_pair β θ) =
      (∑ j : w.D → Fin H', g (fun c => (j c : ℤ)) + ∑ j : w.D → Fin H', f (w.galois_integral_label β j)) /
        (2 * (H' : ℝ) ^ Fintype.card w.D) := by
    rw [Finset.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [FlatUltrafilterModel.encode_integral_pair, FlatUltrafilterModel.galois_integral_label, e1, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  have hR : 𝔼 j : w.D → Fin H', (f (w.galois_integral_label β j) + f (T.prime_conjugate_data β P j)) / 2 =
      (∑ j : w.D → Fin H', f (w.galois_integral_label β j) + ∑ j : w.D → Fin H', g (fun c => (j c : ℤ) + t c)) /
        (2 * (H' : ℝ) ^ Fintype.card w.D) := by
    rw [Finset.expect_eq_sum_div_card, ← Finset.sum_div, Finset.sum_add_distrib]
    simp only [e2, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  rw [hL, hR]
  set A := ∑ j : w.D → Fin H', f (w.galois_integral_label β j)
  set B := ∑ j : w.D → Fin H', g (fun c => (j c : ℤ))
  set B' := ∑ j : w.D → Fin H', g (fun c => (j c : ℤ) + t c)
  set M := (H' : ℝ) ^ (Fintype.card w.D - 1)
  set reindexed_coordinate_locus := ∑ c, |(t c : ℝ)|
  have hN : (H' : ℝ) ^ Fintype.card w.D = H' * M := by
    rw [← pow_succ']
    congr 1
    omega
  have hM : 0 < M := by positivity
  have habs : B - B' ≤ 2 * C * reindexed_coordinate_locus * M := (le_abs_self _).trans height_bound_scaled_monomial
  rw [hN]
  have key : (B + A) / (2 * (H' * M)) - (A + B') / (2 * (H' * M)) = (B - B') / (2 * (H' * M)) := by ring
  have mul_106 : (B - B') / (2 * (H' * M)) ≤ C * reindexed_coordinate_locus / H' := by
    rw [div_le_div_iff₀ (by positivity) measure_consistency]
    have := mul_le_mul_of_nonneg_right habs measure_consistency.le
    nlinarith
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : C * reindexed_coordinate_locus / H' ≤ C * ((Fintype.card w.D : ℝ) * w.extension_set_of_finset * S⁻¹ ^ 300 * w.card_root_scale Y / H') := by
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    apply div_le_div_of_nonneg_right _ measure_consistency.le
    linarith [hT]
  linarith

private theorem galois_coordinate_apply (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (c : w.D) :
    (w.is_transcendence_basis_sum_elim β).repr (w.galois_indexed_integer β j) c = (((j c : ℕ) + 1 : ℕ) : ℤ) := by
  unfold FlatUltrafilterModel.galois_indexed_integer
  exact congrFun ((w.is_transcendence_basis_sum_elim β).repr_sum_self _) c

open Classical in
theorem residue_fiber_card_le (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} {n H' : ℕ} (hIn : w.GeneratedFunctionAlgebra ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    (h_le_7456 : 1 ≤ H') (hc : 1 ≤ w.extension_set_of_finset) (h_le_6846 : (2 * w.extension_set_of_finset ^ 3 * H') ^ Fintype.card w.D < P) (c : ZMod P) :
    ((Finset.univ.filter fun θ : Bool × (w.D → Fin H') => ((T.height_estimate_of_quartic_duplication P n (w.encode_integral_pair β θ) : ℤ) : ZMod P) = c).card : ℝ) /
      Fintype.card (Bool × (w.D → Fin H')) ≤ 1 / H' := by
  have h_loc_14536 : P ∈ w.GermExpressionBound := hIn hP
  have hd : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.2 (w.is_transcendence_basis_sum_elim β).index_nonempty
  have h_loc_3231 : (1 : ℝ) ≤ H' := by exact_mod_cast h_le_7456
  have hc3 : 1 ≤ w.extension_set_of_finset ^ 3 := one_le_pow₀ hc
  have hcc : w.extension_set_of_finset ≤ w.extension_set_of_finset ^ 3 := le_self_pow₀ hc (by norm_num)
  have hbase : (1 : ℝ) ≤ 2 * w.extension_set_of_finset ^ 3 * H' := by nlinarith
  have h_le_3951 : 2 * w.extension_set_of_finset ^ 3 * H' ≤ (2 * w.extension_set_of_finset ^ 3 * H') ^ Fintype.card w.D := le_self_pow₀ hbase (by omega)
  have h_loc_21633 : (T.m₀ : ℝ) < (P : ℕ) := by
    have : w.extension_set_of_finset ≤ 2 * w.extension_set_of_finset ^ 3 * H' := by nlinarith
    linarith [T.initial_size_le_extension_bound]
  have key : ∀ (b : Bool) (j j' : w.D → Fin H'),
      ((T.height_estimate_of_quartic_duplication P n (w.encode_integral_pair β (b, j)) : ℤ) : ZMod P) = ((T.height_estimate_of_quartic_duplication P n (w.encode_integral_pair β (b, j')) : ℤ) : ZMod P) → j = j' := by
    intro b j j' nonvanishing_on_closed_ball_of_frequently
    have hι : w.ι P h_loc_14536 (T.prime_ideal_extension_step (w.encode_integral_pair β (b, j))) = w.ι P h_loc_14536 (T.prime_ideal_extension_step (w.encode_integral_pair β (b, j'))) := by
      rw [T.quartic_height_cast_product hIn hP hn, T.quartic_height_cast_product hIn hP hn]
      congr 1
      have := congrArg (algebraMap (ZMod (P : ℕ)) (prime_field_alg_closure P)) nonvanishing_on_closed_ball_of_frequently
      simpa only [map_intCast] using this
    have ind_103 : T.prime_ideal_extension_step (w.encode_integral_pair β (b, j)) - T.prime_ideal_extension_step (w.encode_integral_pair β (b, j')) =
        (T.m₀ : 𝓞 L) * (w.galois_indexed_integer β j - w.galois_indexed_integer β j') := by
      cases b <;> simp only [FlatUltrafilterModel.PrimeIndexedIdealData.prime_ideal_extension_step, FlatUltrafilterModel.encode_integral_pair, if_true, if_false, Bool.false_eq_true] <;> ring
    have hm : w.ι P h_loc_14536 ((T.m₀ : 𝓞 L) * (w.galois_indexed_integer β j - w.galois_indexed_integer β j')) = 0 := by
      rw [← ind_103, map_sub, hι, sub_self]
    have hx : w.pow_100 P 1 (w.galois_indexed_integer β j - w.galois_indexed_integer β j') = 0 := by
      rw [map_mul] at hm
      rcases mul_eq_zero.1 hm with h | h
      · exfalso
        rw [w.iota_eq_zero_iff_power_basis_different_bound h_loc_14536, w.residue_map_nat_cast h_loc_14536] at h
        have h_loc_17015 := (CharP.cast_eq_zero_iff (ZMod ((P : ℕ) ^ 1)) ((P : ℕ) ^ 1) T.m₀).1 h
        rw [pow_one] at h_loc_17015
        have := Nat.le_of_dvd T.initial_size_pos h_loc_17015
        have : ((P : ℕ) : ℝ) ≤ T.m₀ := by exact_mod_cast this
        linarith
      · exact (w.iota_eq_zero_iff_power_basis_different_bound h_loc_14536 _).1 h
    by_contra eva_108
    have hx0 : w.galois_indexed_integer β j - w.galois_indexed_integer β j' ≠ 0 := by
      intro h0
      apply eva_108
      funext c
      apply Fin.ext
      have := congrArg (fun v => (w.is_transcendence_basis_sum_elim β).repr v c) h0
      simp only [map_sub, Finsupp.sub_apply, galois_coordinate_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
      omega
    have hdvd := w.prime_dvd_norm_of_reduction_zero h_loc_14536 hx
    have h_loc_12976 : Algebra.norm ℤ (w.galois_indexed_integer β j - w.galois_indexed_integer β j') ≠ 0 := Algebra.norm_ne_zero_iff.2 hx0
    have hle_118 : ((P : ℕ) : ℝ) ≤ Ideal.absNorm (Ideal.span {w.galois_indexed_integer β j - w.galois_indexed_integer β j'}) := by
      rw [Ideal.absNorm_span_singleton]
      have := Int.natAbs_le_of_dvd_ne_zero hdvd h_loc_12976
      rw [Int.natAbs_natCast] at this
      exact_mod_cast this
    have h_loc_16179 : ∀ c, |(((w.is_transcendence_basis_sum_elim β).repr (w.galois_indexed_integer β j - w.galois_indexed_integer β j') c : ℤ) : ℝ)| ≤ H' := by
      intro c
      rw [map_sub, Finsupp.sub_apply, galois_coordinate_apply, galois_coordinate_apply]
      have h1 : ((j c : ℕ) : ℝ) < H' := by exact_mod_cast (j c).isLt
      have h2 : ((j' c : ℕ) : ℝ) < H' := by exact_mod_cast (j' c).isLt
      have h3 : (0 : ℝ) ≤ ((j c : ℕ) : ℝ) := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ ((j' c : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [abs_le]
      push_cast
      constructor <;> linarith
    have hsum : ∑ c, |(((w.is_transcendence_basis_sum_elim β).repr (w.galois_indexed_integer β j - w.galois_indexed_integer β j') c : ℤ) : ℝ)| ≤ w.extension_set_of_finset * H' := by
      calc ∑ c, |(((w.is_transcendence_basis_sum_elim β).repr (w.galois_indexed_integer β j - w.galois_indexed_integer β j') c : ℤ) : ℝ)| ≤ ∑ _c : w.D, (H' : ℝ) :=
            Finset.sum_le_sum fun c _ => h_loc_16179 c
        _ = (Fintype.card w.D : ℝ) * H' := by simp
        _ ≤ w.extension_set_of_finset * H' := mul_le_mul_of_nonneg_right w.radial_contraction.finite_conjugates_of_integral_tuple (by linarith)
    have h_loc_2879 : NumberField.house ((w.galois_indexed_integer β j - w.galois_indexed_integer β j' : 𝓞 L) : L) ≤ 2 * w.extension_set_of_finset ^ 3 * H' := by
      have h1 := (w.radial_contraction.house β (w.galois_indexed_integer β j - w.galois_indexed_integer β j')).2
      have h2 : w.extension_set_of_finset * ∑ c, |(((w.is_transcendence_basis_sum_elim β).repr (w.galois_indexed_integer β j - w.galois_indexed_integer β j') c : ℤ) : ℝ)| ≤ w.extension_set_of_finset * (w.extension_set_of_finset * H') :=
        mul_le_mul_of_nonneg_left hsum (by linarith)
      have h3 : w.extension_set_of_finset * (w.extension_set_of_finset * H') ≤ 2 * w.extension_set_of_finset ^ 3 * H' := by nlinarith
      linarith
    have ten_101 := pow_le_pow_left₀ (NumberField.house_nonneg _) h_loc_2879 (Fintype.card w.D)
    have hN := abs_norm_span_le_house_pow (w.is_transcendence_basis_sum_elim β) (w.galois_indexed_integer β j - w.galois_indexed_integer β j')
    linarith
  have hcard : (Finset.univ.filter fun θ : Bool × (w.D → Fin H') =>
      ((T.height_estimate_of_quartic_duplication P n (w.encode_integral_pair β θ) : ℤ) : ZMod P) = c).card ≤ 2 := by
    have shifted_commutator_sandwich_eq_zero : ∀ b : Bool, ∑ j : w.D → Fin H',
        (if ((T.height_estimate_of_quartic_duplication P n (w.encode_integral_pair β (b, j)) : ℤ) : ZMod P) = c then 1 else 0) ≤ 1 := by
      intro b
      rw [← Finset.card_filter, Finset.card_le_one]
      intro j hj j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
      exact key b j j' (hj.trans hj'.symm)
    rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    have := shifted_commutator_sandwich_eq_zero true
    have := shifted_commutator_sandwich_eq_zero false
    omega
  have ten_101 : (H' : ℝ) ≤ (H' : ℝ) ^ Fintype.card w.D := le_self_pow₀ h_loc_3231 (by omega)
  have h2 : ((Finset.univ.filter fun θ : Bool × (w.D → Fin H') =>
      ((T.height_estimate_of_quartic_duplication P n (w.encode_integral_pair β θ) : ℤ) : ZMod P) = c).card : ℝ) ≤ 2 := by exact_mod_cast hcard
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
    div_le_div_iff₀ (by positivity) (by linarith)]
  push_cast
  nlinarith

end FlatUltrafilterModel.PrimeIndexedIdealData

end com_125.Field.Quantitative_1
