module
public import P.FiniteSystemHypotheses_M63480
public import P.IsTranscendenceBasisSumElim_M90161
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.AbsNormEqPowAndDegreeBounds_M16074

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {add_le_pow_add_succ : κ → ℕ} [∀ α, NeZero (add_le_pow_add_succ α)] {representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair]

private theorem house_le_of_embeddings_2 {x : L} {r : ℝ} (h : ∀ φ : L →+* ℂ, ‖φ x‖ ≤ r) :
    NumberField.house x ≤ r :=
  (NumberField.canonicalEmbedding.norm_le_iff x r).2 h

private theorem rpow_inv_le_of_le_pow {N a : ℝ} {d : ℕ} (hd : 0 < d) (hN : 0 ≤ N) (ha : 0 ≤ a)
    (h : N ≤ a ^ d) : N ^ ((1 : ℝ) / d) ≤ a := by
  calc N ^ ((1 : ℝ) / d) ≤ (a ^ d) ^ ((1 : ℝ) / d) := Real.rpow_le_rpow hN h (by positivity)
    _ = a := by rw [one_div, Real.pow_rpow_inv_natCast ha hd.ne']

private theorem valuation_prime_ne_bot (p : PadicComplexValuation L) : p.1.pol_102 ≠ ⊥ := by
  intro h
  have hm : ((p.1.P : ℕ) : 𝓞 L) ∈ p.1.pol_102 := prime_mem_ker p.1.ι
  rw [h, Ideal.mem_bot] at hm
  exact (Nat.cast_ne_zero.2 p.1.P.2.ne_zero) hm

namespace RankOneComparisonData
variable (D : RankOneComparisonData w c c₁ k κ add_le_pow_add_succ representation_mem_of_pair)

theorem prime_sets_disjoint : Disjoint D.Ps D.P₂ := by
  rw [Finset.disjoint_left]
  intro p hp hp2
  exact (D.frobenius_at_places p hp).2.2.2.2 ((mem_prime_valuation_set D.Qs p).1 hp2)

theorem sum_log_place_weight : ∑ p ∈ D.P₂, w.log_place_weight p = Real.log D.N₀ := by
  classical
  have h := sum_over_prime_window (L := L) D.Qs (fun _ => (1 : ℝ))
  rw [Finset.filter_true_of_mem fun Q hQ => (D.prime_power_window_spec Q hQ).1] at h
  simp only [mul_one] at h
  have hw : ∀ p : PadicComplexValuation L, w.log_place_weight p = Real.log (p.1.P : ℕ) / Module.finrank ℚ L := by
    intro p
    simp only [Ext.log_place_weight]
    rw [w.card_eq_finrank_1]
  simp only [hw]
  rw [show D.P₂ = places_above_primes D.Qs from rfl, h, RankOneComparisonData.N₀, Nat.cast_prod,
    Real.log_prod (fun Q _ => by exact_mod_cast Q.2.ne_zero)]

open Classical in
theorem approximate_translation_weight_bound (hc : 20 * c₁ + 1 ≤ c) :
    ∃ π : PadicComplexValuation L → 𝓞 L, ∀ p ∈ D.Ps ∪ D.P₂, p.1.ι (π p) = 0 ∧ π p ≠ 0 ∧
      NumberField.house ((π p : 𝓞 L) : L) ≤ D.sc'.T ∧ NumberField.house ((π p : L)⁻¹) ≤ D.sc'.T ∧
      D.padic_prime_ideal p ≠ ⊥ ∧ D.padic_prime_ideal p ≤ Ideal.span {π p} ∧
      ∀ α, D.sc'.T ^ c₁ * ((Ideal.absNorm (D.padic_prime_ideal p) : ℝ)) ^ ((1 : ℝ) / Fintype.card w.D) ≤ D.Ω α := by
  have pol_110 : (1 : ℝ) ≤ D.sc.T := by linarith [D.sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) ≤ D.sc.T := by linarith
  have hT' : D.sc'.T = D.sc.T ^ 20 := D.inner'.2.2.2.2.1
  have h_loc_19907 : D.sc.T ≤ D.sc.T ^ 20 := le_self_pow₀ pol_110 (by norm_num)
  have h_le_6305 : D.sc'.T ^ c₁ = D.sc.T ^ (20 * c₁) := by rw [hT', ← pow_mul]
  have hd : 0 < Fintype.card w.D := w.basis_card_pos
  have hdr : Fintype.card w.D = Module.finrank ℤ (𝓞 L) := by
    rw [w.card_eq_finrank_1, NumberField.RingOfIntegers.rank]
  have hm0 : 0 < w.m0 := w.radial_contraction.initial_index_pos_1
  have extension_size_le : (100 : ℝ) ≤ w.extension_set_of_finset := w.radial_contraction.hundred
  have h_lt_913 : 0 < D.N₀ := Finset.prod_pos fun Q _ => Q.2.pos
  have hN₀ : (1 : ℝ) ≤ D.N₀ := by exact_mod_cast h_lt_913
  have hu : ∀ α, D.sc.T ^ c ≤ (D.u α : ℝ) := by
    intro α
    have hq : (1 : ℝ) ≤ (D.q₀ : ℝ) ^ ((((D.exists_common_period_mod_ideal α).n : ℝ) + 1) / (Fintype.card w.D : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast D.q₀.2.one_lt.le) (by positivity)
    exact le_trans (le_mul_of_one_le_right (pow_nonneg adj_101 _) hq) (D.prime_power_scale_le α)
  have ten_101 : D.sc.T ^ (20 * c₁) * D.sc.T ≤ D.sc.T ^ c := by
    rw [← pow_succ]; exact pow_le_pow_right₀ pol_110 hc
  have h_exists_94 : D.sc.T ^ (20 * c₁) ≤ D.sc.T ^ c := pow_le_pow_right₀ pol_110 (by omega)
  have h_mem_2487 : ∀ α, (D.Ω α : ℝ) = w.m0 * (D.N₀ * D.u α) := by
    intro α; simp only [RankOneComparisonData.Ω, RankOneComparisonData.M]; push_cast; ring
  have h_loc_22273 : Ideal.span {((w.m0 : ℕ) : 𝓞 L)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.2 hm0.ne'
  have h_loc_24452 := fun p : PadicComplexValuation L => w.radial_contraction.short p.1.pol_102 (valuation_prime_ne_bot p)
  choose πs h_mem_300 𝔪 h_arg_3756 h_arg_6711 hφ using h_loc_24452
  refine ⟨fun p => if p ∈ D.Ps then πs p else ((p.1.P : ℕ) : 𝓞 L), ?_⟩
  intro p hp
  by_cases hPs : p ∈ D.Ps
  · have hn : D.padic_prime_ideal p = p.1.pol_102 * Ideal.span {((w.m0 : ℕ) : 𝓞 L)} := by
      rw [RankOneComparisonData.padic_prime_ideal, if_pos hPs]; rfl
    obtain ⟨-, h_loc_21733, h_le_7061, -, -⟩ := D.frobenius_at_places p hPs
    obtain ⟨h_loc_86, -, hf⟩ := subspace_bound_condition.abs_norm_eq_pow_and_degree_bounds p
    simp only [if_pos hPs]
    have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
    have hle_118 : ((p.1.P : ℕ) : ℝ) ≤ D.sc.T := le_trans (le_self_pow₀ hP1 hd.ne') h_le_7061
    have h_loc_6340 : w.extension_set_of_finset ≤ D.sc.T ^ 20 := le_trans (by linarith) h_loc_19907
    have h_loc_24857 : (Ideal.absNorm p.1.pol_102 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D := by
      rw [h_loc_86]; push_cast
      exact pow_le_pow_right₀ hP1 (by rw [w.card_eq_finrank_1]; exact hf)
    have h_loc_16499 : (1 : ℝ) ≤ (Ideal.absNorm p.1.pol_102 : ℝ) := by
      rw [h_loc_86]; push_cast; exact one_le_pow₀ hP1
    have scaled_root_bound : (Ideal.absNorm p.1.pol_102 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ ((p.1.P : ℕ) : ℝ) :=
      rpow_inv_le_of_le_pow hd (by positivity) (by linarith) h_loc_24857
    have h_loc_23749 : (1 : ℝ) ≤ (Ideal.absNorm p.1.pol_102 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) :=
      Real.one_le_rpow h_loc_16499 (by positivity)
    have h_loc_2760 : w.extension_set_of_finset * ((p.1.P : ℕ) : ℝ) ≤ D.sc.T ^ 20 := by
      calc w.extension_set_of_finset * ((p.1.P : ℕ) : ℝ) ≤ D.sc.T * D.sc.T := mul_le_mul (by linarith) hle_118 (by linarith) adj_101
        _ = D.sc.T ^ 2 := by ring
        _ ≤ D.sc.T ^ 20 := pow_le_pow_right₀ pol_110 (by norm_num)
    refine ⟨RingHom.mem_ker.1 (h_mem_300 p), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h0
      have h2 : p.1.pol_102 * 𝔪 p = ⊥ := by
        rw [← h_arg_3756 p, h0]; exact Ideal.span_singleton_eq_bot.2 rfl
      rcases Ideal.mul_eq_bot.1 h2 with h | h
      · exact valuation_prime_ne_bot p h
      · have h3 := h_arg_6711 p
        rw [h] at h3
        exact h_loc_22273 (le_bot_iff.1 h3)
    · rw [hT']
      refine house_le_of_embeddings_2 fun φ => ?_
      calc ‖φ (πs p : L)‖
          ≤ w.extension_set_of_finset * (Ideal.absNorm p.1.pol_102 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) := (hφ p φ).1
        _ ≤ w.extension_set_of_finset * ((p.1.P : ℕ) : ℝ) := mul_le_mul_of_nonneg_left scaled_root_bound (by linarith)
        _ ≤ D.sc.T ^ 20 := h_loc_2760
    · rw [hT']
      refine house_le_of_embeddings_2 fun φ => ?_
      have h1 : 1 ≤ w.extension_set_of_finset * ‖φ (πs p : L)‖ := le_trans h_loc_23749 (hφ p φ).2
      have hpos : 0 < ‖φ (πs p : L)‖ := by
        rcases (norm_nonneg (φ (πs p : L))).lt_or_eq with h | h
        · exact h
        · rw [← h, mul_zero] at h1; linarith
      rw [map_inv₀, norm_inv, ← one_div, div_le_iff₀ hpos]
      calc (1 : ℝ) ≤ w.extension_set_of_finset * ‖φ (πs p : L)‖ := h1
        _ ≤ D.sc.T ^ 20 * ‖φ (πs p : L)‖ := mul_le_mul_of_nonneg_right h_loc_6340 (norm_nonneg _)
    · rw [hn, Ne, Ideal.mul_eq_bot, not_or]; exact ⟨valuation_prime_ne_bot p, h_loc_22273⟩
    · rw [hn, h_arg_3756 p]; exact Ideal.mul_mono_right (h_arg_6711 p)
    · intro α
      have hN : (Ideal.absNorm (D.padic_prime_ideal p) : ℝ) ≤ (((p.1.P : ℕ) : ℝ) * w.m0) ^ Fintype.card w.D := by
        rw [hn, map_mul, Ideal.absNorm_span_natCast, ← hdr]; push_cast
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right h_loc_24857 (by positivity)
      have hr := rpow_inv_le_of_le_pow hd (by positivity) (by positivity) hN
      rw [h_le_6305, h_mem_2487 α]
      calc D.sc.T ^ (20 * c₁) * (Ideal.absNorm (D.padic_prime_ideal p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)
          ≤ D.sc.T ^ (20 * c₁) * (((p.1.P : ℕ) : ℝ) * w.m0) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = (D.sc.T ^ (20 * c₁) * ((p.1.P : ℕ) : ℝ)) * w.m0 := by ring
        _ ≤ (D.sc.T ^ (20 * c₁) * D.sc.T) * w.m0 := by gcongr
        _ ≤ D.u α * w.m0 := by gcongr; exact le_trans ten_101 (hu α)
        _ ≤ (D.N₀ * D.u α) * w.m0 := by gcongr; exact le_mul_of_one_le_left (by positivity) hN₀
        _ = w.m0 * (D.N₀ * D.u α) := by ring
  · have hP2 : p ∈ D.P₂ := (Finset.mem_union.1 hp).resolve_left hPs
    have hQ : p.1.P ∈ D.Qs := (mem_prime_valuation_set D.Qs p).1 hP2
    obtain ⟨-, -, h_loc_21966, -⟩ := D.prime_power_window_spec _ hQ
    have hn : D.padic_prime_ideal p = Ideal.span {((w.m0 * D.N₀ : ℕ) : 𝓞 L)} := by
      rw [RankOneComparisonData.padic_prime_ideal, if_neg hPs]
    simp only [if_neg hPs]
    have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
    have hcast : ((((p.1.P : ℕ) : 𝓞 L)) : L) = ((p.1.P : ℕ) : L) := by simp
    have hmN : w.m0 * D.N₀ ≠ 0 := Nat.mul_ne_zero hm0.ne' h_lt_913.ne'
    refine ⟨RingHom.mem_ker.1 (prime_mem_ker p.1.ι), Nat.cast_ne_zero.2 p.1.P.2.ne_zero, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hT']
      refine house_le_of_embeddings_2 fun φ => ?_
      rw [hcast, map_natCast, Complex.norm_natCast]
      exact le_trans h_loc_21966 h_loc_19907
    · rw [hT']
      refine house_le_of_embeddings_2 fun φ => ?_
      rw [hcast, map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
      exact le_trans (inv_le_one_of_one_le₀ hP1) (le_trans pol_110 h_loc_19907)
    · rw [hn, Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.2 hmN
    · rw [hn, Ideal.span_singleton_le_span_singleton]
      exact Nat.cast_dvd_cast (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun Q : Nat.Primes => (Q : ℕ)) hQ) _)
    · intro α
      have hN : (Ideal.absNorm (D.padic_prime_ideal p) : ℝ) ≤ ((w.m0 * D.N₀ : ℕ) : ℝ) ^ Fintype.card w.D := by
        rw [hn, Ideal.absNorm_span_natCast, ← hdr, Nat.cast_pow]
      have hr := rpow_inv_le_of_le_pow hd (by positivity) (by positivity) hN
      rw [h_le_6305, h_mem_2487 α]
      calc D.sc.T ^ (20 * c₁) * (Ideal.absNorm (D.padic_prime_ideal p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)
          ≤ D.sc.T ^ (20 * c₁) * ((w.m0 * D.N₀ : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = D.sc.T ^ (20 * c₁) * ((w.m0 : ℝ) * D.N₀) := by push_cast; ring
        _ ≤ D.u α * ((w.m0 : ℝ) * D.N₀) := by gcongr; exact le_trans h_exists_94 (hu α)
        _ = w.m0 * (D.N₀ * D.u α) := by ring

end RankOneComparisonData
end com_125.Field.Quantitative_1
