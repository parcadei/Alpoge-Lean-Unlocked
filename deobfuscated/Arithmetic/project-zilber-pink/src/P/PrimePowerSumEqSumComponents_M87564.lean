module
public import P.BaseChangeCompatibility_M95510
public import P.EventuallyAndOfFieldExtensions_M51302

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace PrimeDivisorBounds

theorem sum_log_primes_le_log_abs (T : Finset Nat.Primes) {m : ℕ} (hm : m ≠ 0)
    (hT : ∀ P ∈ T, (P : ℕ) ∣ m) : ∑ P ∈ T, Real.log (P : ℕ) ≤ Real.log m := by
  classical
  have height_bound_prod : ∏ P ∈ T, (P : ℕ) ∣ m := by
    have h := Finset.prod_primes_dvd (s := T.map ⟨Subtype.val, Subtype.val_injective⟩) m
      (fun a ha => by
        obtain ⟨P, -, rfl⟩ := Finset.mem_map.1 ha
        exact P.2.prime)
      (fun a ha => by
        obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 ha
        exact hT P hP)
    calc ∏ P ∈ T, (P : ℕ) = ∏ p ∈ T.map ⟨Subtype.val, Subtype.val_injective⟩, p :=
          (Finset.prod_map T ⟨Subtype.val, Subtype.val_injective⟩ fun x => x).symm
      _ ∣ m := h
  have hle : ∏ P ∈ T, (P : ℕ) ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) height_bound_prod
  have hpos : ∀ P ∈ T, ((P : ℕ) : ℝ) ≠ 0 := fun P _ => by exact_mod_cast P.2.ne_zero
  rw [← Real.log_prod hpos]
  apply Real.log_le_log
  · exact Finset.prod_pos fun P _ => by exact_mod_cast P.2.pos
  · exact_mod_cast hle

theorem prime_dvd_val_of_not_unit (P : Nat.Primes) (k : ℕ) (x : ZMod ((P : ℕ) ^ k)) (hx : ¬ IsUnit x) :
    (P : ℕ) ∣ x.val := by
  have : NeZero ((P : ℕ) ^ k) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime] at hx
  by_contra hd
  exact hx (Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd P.2).2 hd)))

theorem abs_norm_le_house_pow_rank {L : Type} [Field L] [NumberField L] {a : 𝓞 L} {Hn : ℝ} (hH : NumberField.house (a : L) ≤ Hn) :
    ((Algebra.norm ℤ a).natAbs : ℝ) ≤ Hn ^ Module.finrank ℚ L := by
  have hd : 0 < Module.finrank ℚ L := Module.finrank_pos
  have eva_108 : Nonempty (L →+* ℂ) := by
    rw [← Fintype.card_pos_iff, NumberField.Embeddings.card]
    exact hd
  obtain ⟨σ⟩ := eva_108
  have h1 := NumberField.norm_norm_le_norm_mul_house_pow (a : L) σ
  have h2 : ‖σ (a : L)‖ ≤ NumberField.house (a : L) := NumberField.norm_embedding_le_house _ σ
  have h0 : 0 ≤ NumberField.house (a : L) := NumberField.house_nonneg _
  have h3 : ((Algebra.norm ℤ a).natAbs : ℝ) = ‖Algebra.norm ℚ (a : L)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast, Nat.cast_natAbs,
      Int.cast_abs]
  rw [h3]
  calc ‖Algebra.norm ℚ (a : L)‖ ≤ ‖σ (a : L)‖ * NumberField.house (a : L) ^ (Module.finrank ℚ L - 1) := h1
    _ ≤ NumberField.house (a : L) * NumberField.house (a : L) ^ (Module.finrank ℚ L - 1) := by gcongr
    _ = NumberField.house (a : L) ^ Module.finrank ℚ L := by
      rw [← pow_succ']
      congr 1
      omega
    _ ≤ Hn ^ Module.finrank ℚ L := by gcongr

end PrimeDivisorBounds

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

section h_arg_5668
variable {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound)
include hP

theorem prime_power_sum_eq_sum_components (n : ℕ) (a : 𝓞 L) : w.pow_100 P n a = w.prime_power_reduction P hP n a := by
  simp [pow_100, hP]

theorem reduce_matrix_mul_1 (n : ℕ) (a b : 𝓞 L) : w.pow_100 P n (a * b) = w.pow_100 P n a * w.pow_100 P n b := by
  rw [w.prime_power_sum_eq_sum_components hP, w.prime_power_sum_eq_sum_components hP, w.prime_power_sum_eq_sum_components hP, map_mul]

theorem exists_derivative_multiple_lt_degree (n : ℕ) : w.pow_100 P n 1 = 1 := by
  rw [w.prime_power_sum_eq_sum_components hP, map_one]

theorem residue_map_int_cast (n : ℕ) (k : ℤ) : w.pow_100 P n (k : 𝓞 L) = (k : ZMod ((P : ℕ) ^ n)) := by
  rw [w.prime_power_sum_eq_sum_components hP, map_intCast]

theorem residue_map_nat_cast (n k : ℕ) : w.pow_100 P n (k : 𝓞 L) = (k : ZMod ((P : ℕ) ^ n)) := by
  rw [w.prime_power_sum_eq_sum_components hP, map_natCast]

theorem power_basis_bound_compatibility {j n : ℕ} (hj : j ≤ n) (a : 𝓞 L) :
    ZMod.castHom (pow_dvd_pow (P : ℕ) hj) (ZMod ((P : ℕ) ^ j)) (w.pow_100 P n a) = w.pow_100 P j a := by
  rw [w.prime_power_sum_eq_sum_components hP, w.prime_power_sum_eq_sum_components hP]
  induction n, hj using Nat.le_induction with
  | base => rw [ZMod.castHom_apply, ZMod.cast_id]
  | succ m hjm ih =>
    have : NeZero ((P : ℕ) ^ (m + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have h1 : (P : ℕ) ^ j ∣ (P : ℕ) ^ m := pow_dvd_pow _ hjm
    have h2 : (P : ℕ) ^ m ∣ (P : ℕ) ^ (m + 1) := pow_dvd_pow _ (Nat.le_succ m)
    rw [← ZMod.castHom_comp h1 h2, RingHom.comp_apply, ZMod.castHom_apply (h := h2), ← ZMod.natCast_val,
      w.prime_power_residue_data P hP m a]
    exact ih

theorem exists_unit_basis_image (β : L ≃ₐ[ℚ] L) (n : ℕ) : ∃ j, IsUnit (w.pow_100 P n (w.is_transcendence_basis_sum_elim β j)) := by
  classical
  by_contra eva_108
  push Not at eva_108
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨j⟩ : Nonempty w.D := (w.is_transcendence_basis_sum_elim β).index_nonempty
    apply eva_108 j
    have : NeZero ((P : ℕ) ^ 0) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    rw [← ZMod.natCast_zmod_val (w.pow_100 P 0 (w.is_transcendence_basis_sum_elim β j)), ZMod.isUnit_iff_coprime]
    exact (Nat.coprime_one_right _ : Nat.Coprime _ 1)
  · have key : ∀ j, w.pow_100 P 1 (w.is_transcendence_basis_sum_elim β j) = 0 := by
      intro j
      have : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      rw [← w.power_basis_bound_compatibility hP (j := 1) hn, ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.natCast_eq_zero_iff,
        pow_one]
      exact PrimeDivisorBounds.prime_dvd_val_of_not_unit P n _ (eva_108 j)
    have h1 : w.pow_100 P 1 (1 : 𝓞 L) = 0 := by
      rw [← (w.is_transcendence_basis_sum_elim β).sum_repr 1, map_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [map_zsmul, key j, zsmul_zero]
    have : Fact (1 < (P : ℕ) ^ 1) := ⟨by rw [pow_one]; exact P.2.one_lt⟩
    exact one_ne_zero ((w.exists_derivative_multiple_lt_degree hP 1).symm.trans h1)

theorem iota_eq_zero_iff_power_basis_different_bound (a : 𝓞 L) : w.ι P hP a = 0 ↔ w.pow_100 P 1 a = 0 := by
  have : NeZero ((P : ℕ) ^ 1) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  rw [w.residue_embedding_eq_cast_1 P hP a, w.prime_power_sum_eq_sum_components hP, CharP.cast_eq_zero_iff (prime_field_alg_closure P) (P : ℕ)]
  constructor
  · intro h
    have hlt : (w.prime_power_reduction P hP 1 a).val < (P : ℕ) := by simpa using ZMod.val_lt (w.prime_power_reduction P hP 1 a)
    exact (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt h hlt)
  · intro h
    simp [h]

theorem abs_norm_ker_prime_reduction : Ideal.absNorm (RingHom.ker (w.prime_power_reduction P hP 1)) = (P : ℕ) := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective (w.prime_power_reduction P hP 1))).toEquiv,
    Nat.card_zmod, pow_one]

theorem prime_dvd_norm_of_reduction_zero {a : 𝓞 L} (h : w.pow_100 P 1 a = 0) : ((P : ℕ) : ℤ) ∣ Algebra.norm ℤ a := by
  have hmem : a ∈ RingHom.ker (w.prime_power_reduction P hP 1) := by
    rw [RingHom.mem_ker, ← w.prime_power_sum_eq_sum_components hP]
    exact h
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hmem)
  rw [w.abs_norm_ker_prime_reduction hP, Ideal.absNorm_span_singleton] at hd
  exact Int.natCast_dvd.2 hd

end h_arg_5668

theorem eventually_residue_ne_zero {ω : indexed_polynomial_family_parameter_condition} (hω : w.GeneratedFunctionAlgebra ω) {a : 𝓞 L} (ha : a ≠ 0) {Hn : ℝ}
    (hH : NumberField.house (a : L) ≤ Hn) (h1 : 1 ≤ Hn) :
    ω.hol_101 ((Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ) fun P => ∀ hP : P ∈ w.GermExpressionBound, w.ι P hP a ≠ 0 := by
  classical
  unfold indexed_polynomial_family_parameter_condition.hol_101
  suffices key : ∀ T : Finset Nat.Primes, (∀ P ∈ T, P ∈ ω.S ∧ ¬ ∀ hP : P ∈ w.GermExpressionBound, w.ι P hP a ≠ 0) →
      ∑ P ∈ T, ω.w P ≤ (Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ by
    convert key (ω.S.filter fun P => ¬ ∀ hP : P ∈ w.GermExpressionBound, w.ι P hP a ≠ 0) fun P hP => Finset.mem_filter.1 hP
  intro T hle_123
  have lie_103 : (Algebra.norm ℤ a).natAbs ≠ 0 := by
    rw [Ne, Int.natAbs_eq_zero, Algebra.norm_eq_zero_iff]
    exact ha
  have hdvd : ∀ P ∈ T, (P : ℕ) ∣ (Algebra.norm ℤ a).natAbs := by
    intro P h_le_7061
    obtain ⟨-, h_loc_9509⟩ := hle_123 P h_le_7061
    push Not at h_loc_9509
    obtain ⟨hP, h0⟩ := h_loc_9509
    exact Int.natCast_dvd.1 (w.prime_dvd_norm_of_reduction_zero hP ((w.iota_eq_zero_iff_power_basis_different_bound hP a).1 h0))
  have exh_100 := PrimeDivisorBounds.sum_log_primes_le_log_abs T lie_103 hdvd
  have hcard : Fintype.card w.D = Module.finrank ℚ L := by
    rw [← Module.finrank_eq_card_basis w.ω, NumberField.RingOfIntegers.rank]
  have hpos : (0 : ℝ) < ((Algebra.norm ℤ a).natAbs : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero lie_103
  have h_le_5243 : Real.log ((Algebra.norm ℤ a).natAbs : ℝ) ≤ (Fintype.card w.D : ℝ) * Real.log Hn := by
    rw [hcard, ← Real.log_pow]
    exact Real.log_le_log hpos (PrimeDivisorBounds.abs_norm_le_house_pow_rank hH)
  calc ∑ P ∈ T, ω.w P ≤ ∑ P ∈ T, Real.log (P : ℕ) / ω.Λ :=
        Finset.sum_le_sum fun P hP => ω.weighted_value_le_log_bound P (hle_123 P hP).1
    _ = (∑ P ∈ T, Real.log (P : ℕ)) / ω.Λ := by rw [Finset.sum_div]
    _ ≤ (Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ := by
      apply div_le_div_of_nonneg_right _ ω.lambda_pos.le
      exact exh_100.trans h_le_5243

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
