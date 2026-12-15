import P.LaurentSeriesSmulEqMul_M45309
import P.AevalPderivPolynomialAeval_M24923

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace comparison_hypothesis_holds_1

def intermediate_field_of_polynomial_hypotheses (Q : ℂ[X]) (n : ℤ) : ℂ := if 0 ≤ n then Q.coeff n.toNat else 0

def sig (p Z : ℂ⸨X⸩) (n : ℤ) : ℂ := -(Z * p ^ (-n - 1)).coeff (-1)

def conv (P : ℂ[X]) (R : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * R (n - i)

lemma rat_matrix_map_injective {P Q : ℂ[X]} (h : intermediate_field_of_polynomial_hypotheses P = intermediate_field_of_polynomial_hypotheses Q) : P = Q := by
  ext n
  have := congrFun h n
  simpa [intermediate_field_of_polynomial_hypotheses] using this

lemma polynomial_coeff_neg_eq_zero (Q : ℂ[X]) {n : ℤ} (h : n < 0) : intermediate_field_of_polynomial_hypotheses Q n = 0 := by
  simp [intermediate_field_of_polynomial_hypotheses, not_le.mpr h]

lemma polynomial_sequence_eq_zero_above_degree (Q : ℂ[X]) {n : ℤ} (h : (Q.natDegree : ℤ) < n) : intermediate_field_of_polynomial_hypotheses Q n = 0 := by
  unfold intermediate_field_of_polynomial_hypotheses
  split_ifs with h0
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt; omega
  · rfl

lemma polynomial_sequence_sum {ι : Type} (s : Finset ι) (P : ι → ℂ[X]) :
    intermediate_field_of_polynomial_hypotheses (∑ i ∈ s, P i) = ∑ i ∈ s, intermediate_field_of_polynomial_hypotheses (P i) := by
  funext n
  simp only [intermediate_field_of_polynomial_hypotheses, Finset.sum_apply]
  split_ifs <;> simp [Polynomial.finsetSum_coeff]

lemma polynomial_action_mul (P Q : ℂ[X]) : conv P (intermediate_field_of_polynomial_hypotheses Q) = intermediate_field_of_polynomial_hypotheses (P * Q) := by
  funext n
  unfold conv
  rcases lt_or_ge n 0 with hn | hn
  · rw [polynomial_coeff_neg_eq_zero _ hn]
    apply Finset.sum_eq_zero
    intro i _
    rw [polynomial_coeff_neg_eq_zero _ (by omega), mul_zero]
  · lift n to ℕ using hn
    have hP : P * Q = (∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff i) * X ^ i) * Q := by
      rw [← Polynomial.as_sum_range_C_mul_X_pow P]
    simp only [intermediate_field_of_polynomial_hypotheses, Nat.cast_nonneg, if_true, Int.toNat_natCast]
    rw [hP, Finset.sum_mul, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with h1 h2 h2
    · congr 2; omega
    · omega
    · omega
    · simp

lemma conv_sub (P : ℂ[X]) (R S : ℤ → ℂ) : conv P (R - S) = conv P R - conv P S := by
  funext n
  simp [conv, mul_sub, Finset.sum_sub_distrib]

lemma conv_zero (P : ℂ[X]) : conv P 0 = 0 := by
  funext n
  simp [conv]

lemma eq_zero_of_conv_eq_zero_of_bounded_support {D : ℂ[X]} (hD : D ≠ 0) {S : ℤ → ℂ} (N : ℤ) (hS : ∀ n, N ≤ n → S n = 0)
    (h : conv D S = 0) : S = 0 := by
  classical
  by_contra eva_108
  have hex : ∃ m, S m ≠ 0 := by
    by_contra h'
    push_neg at h'
    exact eva_108 (funext h')
  obtain ⟨M, hM, h_loc_1444⟩ := Int.exists_greatest_of_bdd (P := fun m => S m ≠ 0)
    ⟨N, fun m hm => by
      by_contra hlt
      push_neg at hlt
      exact hm (hS m hlt.le)⟩ hex
  have hc := congrFun h (M + D.natDegree)
  unfold conv at hc
  rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, add_sub_cancel_right] at hc
  · exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hD) hM hc
  · intro i hi
    rw [Finset.mem_range] at hi
    have : S (M + D.natDegree - i) = 0 := by
      by_contra hc'
      have := h_loc_1444 _ hc'
      omega
    rw [this, mul_zero]

lemma exists_polynomial_of_finite_support (R : ℤ → ℂ) (N : ℕ) (h1 : ∀ n < 0, R n = 0) (h2 : ∀ n : ℤ, N ≤ n → R n = 0) :
    ∃ Q : ℂ[X], intermediate_field_of_polynomial_hypotheses Q = R := by
  classical
  refine ⟨∑ i ∈ Finset.range N, C (R i) * X ^ i, funext fun n => ?_⟩
  unfold intermediate_field_of_polynomial_hypotheses
  split_ifs with hn
  · rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · congr; omega
    · rw [Finset.mem_range] at h
      exact (h2 n (by omega)).symm
  · exact (h1 n (by omega)).symm

lemma laurent_condition_order {j : ℕ} {y : ℂ⸨X⸩} (h : laurent_series_condition j y) : y ≠ 0 ∧ y.order = -(j : ℤ) := by
  have eva_108 : y ≠ 0 := by
    intro h0
    have := h.1
    rw [h0] at this
    simp at this
  refine ⟨eva_108, le_antisymm
    (HahnSeries.order_le_of_coeff_ne_zero (by rw [h.1]; exact one_ne_zero)) ?_⟩
  by_contra hlt
  push_neg at hlt
  have hl := HahnSeries.leadingCoeff_ne_zero.mpr eva_108
  rw [HahnSeries.leadingCoeff_eq] at hl
  exact hl (h.2 _ hlt)

lemma order_zpow_2 {x : ℂ⸨X⸩} (hx : x ≠ 0) (m : ℤ) : (x ^ m).order = m * x.order := by
  have key : ∀ n : ℕ, (x ^ n).order = n * x.order := fun n => by
    simp [HahnSeries.order_pow, nsmul_eq_mul]
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simpa using key n
  · rw [zpow_neg, zpow_natCast]
    have hp : x ^ n ≠ 0 := pow_ne_zero _ hx
    have h1 := HahnSeries.order_mul hp (inv_ne_zero hp)
    rw [mul_inv_cancel₀ hp, HahnSeries.order_one, key n] at h1
    push_cast
    linarith

section
variable {p : ℂ⸨X⸩}

lemma sig_sub (Z W : ℂ⸨X⸩) : sig p (Z - W) = sig p Z - sig p W := by
  funext n
  simp [sig, sub_mul, HahnSeries.coeff_sub]
  ring

lemma weighted_divisor_sum_bound {ι : Type} (s : Finset ι) (Z : ι → ℂ⸨X⸩) :
    sig p (∑ i ∈ s, Z i) = ∑ i ∈ s, sig p (Z i) := by
  funext n
  simp [sig, Finset.sum_mul, HahnSeries.coeff_sum, Finset.sum_apply]

lemma coeff_algebra_map_mul_1 (c : ℂ) (Z : ℂ⸨X⸩) (n : ℤ) :
    (algebraMap ℂ ℂ⸨X⸩ c * Z).coeff n = c * Z.coeff n := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

lemma sig_algebra_map_mul (c : ℂ) (W : ℂ⸨X⸩) (n : ℤ) :
    sig p (algebraMap ℂ ℂ⸨X⸩ c * W) n = c * sig p W n := by
  unfold sig
  rw [mul_assoc, coeff_algebra_map_mul_1]
  ring

lemma sig_pow_mul (hp : p ≠ 0) (i : ℕ) (Z : ℂ⸨X⸩) (n : ℤ) :
    sig p (p ^ i * Z) n = sig p Z (n - i) := by
  unfold sig
  rw [mul_comm (p ^ i) Z, mul_assoc, ← zpow_natCast, ← zpow_add₀ hp]
  congr 4
  ring

lemma signature_mul_eq_convolution (hp : p ≠ 0) (P : ℂ[X]) (Z : ℂ⸨X⸩) : sig p (aeval p P * Z) = conv P (sig p Z) := by
  funext n
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, weighted_divisor_sum_bound, Finset.sum_apply]
  unfold conv
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, mul_assoc, sig_algebra_map_mul, sig_pow_mul hp]

lemma signature_eventually_zero {k : ℕ} (hp : p ≠ 0) (hk : 0 < k) (h_loc_11950 : p.order = -(k : ℤ)) (Z : ℂ⸨X⸩) :
    ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → sig p Z n = 0 := by
  by_cases int_109 : Z = 0
  · exact ⟨0, fun n _ => by simp [sig, int_109]⟩
  refine ⟨(-Z.order).toNat, fun n hn => ?_⟩
  unfold sig
  rw [neg_eq_zero]
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul int_109 (zpow_ne_zero _ hp), order_zpow_2 hp, h_loc_11950]
  have val_151 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have h0 : -Z.order ≤ n := by omega
  have h1 : 0 ≤ n := by omega
  have : (n + 1) * 1 ≤ (n + 1) * (k : ℤ) := mul_le_mul_of_nonneg_left val_151 (by omega)
  nlinarith

lemma negative_signature_vanishes {A : Subalgebra ℂ ℂ⸨X⸩} {ω : ℂ⸨X⸩} (h_mem_2162 : p ∈ A)
    (hω : ∀ y ∈ A, (y * ω).coeff (-1) = 0) {y : ℂ⸨X⸩} (hy : y ∈ A) {n : ℤ} (hn : n < 0) :
    sig p (y * ω) n = 0 := by
  unfold sig
  obtain ⟨t, ht⟩ : ∃ t : ℕ, -n - 1 = t := ⟨(-n - 1).toNat, by omega⟩
  rw [ht, zpow_natCast, neg_eq_zero, mul_right_comm]
  exact hω _ (A.mul_mem hy (A.pow_mem h_mem_2162 t))

end

lemma power_series_difference_eq_partial_sum {P Q : ℂ[X]} (h : ∀ᶠ T in cofinite, P.eval T = Q.eval T) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have := (Filter.eventually_cofinite.mp h).infinite_compl
  simpa [Set.compl_setOf] using this

lemma eventually_fiber_card_eq (fl : differential_field_condition) {A : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ} {φ f : A} (hA : laurent_subalgebra_condition A γ)
    (hk : 0 < k) (hφ : laurent_series_condition k φ.1) (hf : laurent_series_condition (k + 1) f.1) :
    ∀ᶠ T in cofinite, (homogeneous_system_of_integral_extension φ T).ncard = k := by
  obtain ⟨-, ⟨c, hc, -⟩, -, hu⟩ := fl A γ k φ f hA hk hφ hf
  obtain ⟨hsep, szp_100⟩ := hu 0 (c, Fin.elim0) hc
  refine hsep.mono fun T hT => ?_
  obtain ⟨-, exists_weighted_homogeneous_monic_relation, hbij⟩ := szp_100 T
  rw [(hbij hT).ncard_eq, Set.ncard_eq_toFinset_card', Set.toFinset_card,
    Polynomial.card_rootSet_eq_natDegree hT (IsAlgClosed.splits _), exists_weighted_homogeneous_monic_relation]

lemma trace (tr : exists_fiber_sum_polynomial_with_residues) {A : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ} {φ f : A} (hA : laurent_subalgebra_condition A γ)
    (hk : 0 < k) (hφ : laurent_series_condition k φ.1) (hf : laurent_series_condition (k + 1) f.1) (y : A) :
    ∃ Q : ℂ[X], (∀ T, (homogeneous_system_of_integral_extension φ T).ncard = k → ∑ᶠ x ∈ homogeneous_system_of_integral_extension φ T, x y = Q.eval T) ∧
      sig φ.1 (y.1 * aev_100 φ.1) = intermediate_field_of_polynomial_hypotheses Q := by
  obtain ⟨Q, h1, h2⟩ := tr A γ k φ f y hA hk hφ hf
  refine ⟨Q, h1, funext fun n => ?_⟩
  simp only [sig, intermediate_field_of_polynomial_hypotheses, h2 n]
  split_ifs <;> simp

lemma eq_zero_of_residue_pairings {A : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ} (admissible_polynomial_family_estimate : differential_field_hypothesis) (hA : laurent_subalgebra_condition A γ) (hk : 0 < k)
    {p : ℂ⸨X⸩} (hp : laurent_series_condition k p) (w : ℂ⸨X⸩)
    (h : ∀ y ∈ A, ∀ m : ℤ, (w * y * p ^ m).coeff (-1) = 0) : w = 0 := by
  by_contra hw
  obtain ⟨hp0, hpo⟩ := laurent_condition_order hp
  set o := w.order with ho
  set M : ℕ := o.natAbs + 2 * γ with hM
  have val_151 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have habs : (o.natAbs : ℤ) = |o| := Int.natCast_natAbs o
  have h_le_4113 : -|o| ≤ o := neg_abs_le o
  have h_loc_10337 : (M : ℤ) = |o| + 2 * γ := by rw [hM]; push_cast; ring
  have first_period_eq : (0 : ℤ) ≤ M := by positivity
  have hMk : (M : ℤ) ≤ k * M := by nlinarith
  have hj : 0 ≤ 1 + o + k * M := by nlinarith [abs_nonneg o]
  have hj2 : ((2 * γ : ℕ) : ℤ) ≤ 1 + o + k * M := by push_cast; nlinarith [abs_nonneg o]
  obtain ⟨y, hyA, hy⟩ := (admissible_polynomial_family_estimate.2 A γ hA).1 (1 + o + k * M).toNat (by omega)
  obtain ⟨hy0, hyo⟩ := laurent_condition_order hy
  have tan_101 : p ^ (-(M : ℤ)) ≠ 0 := zpow_ne_zero _ hp0
  have hu0 : y * p ^ (-(M : ℤ)) ≠ 0 := mul_ne_zero hy0 tan_101
  have h_loc_11950 : w.order + (y * p ^ (-(M : ℤ))).order = -1 := by
    rw [HahnSeries.order_mul hy0 tan_101, order_zpow_2 hp0, hyo, hpo, Int.toNat_of_nonneg hj]
    ring
  have hc := HahnSeries.coeff_mul_order_add_order w (y * p ^ (-(M : ℤ)))
  rw [h_loc_11950, ← mul_assoc, h y hyA _] at hc
  exact mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hw)
    (HahnSeries.leadingCoeff_ne_zero.mpr hu0) hc.symm

lemma prime_specialization_of_uniformizer : admissibility_comparison_hypothesis := by
  intro e tr A γ k φ f ω hA hk hφ hf
  classical
  obtain ⟨h_le_170, h_arg_11675⟩ := laurent_condition_order hφ
  have exi_115 := eventually_fiber_card_eq e.finite_coordinate_condition_8 hA hk hφ hf
  have hφA : φ.1 ∈ A := φ.2
  refine ⟨fun hω => ⟨?_, ?_⟩, ?_⟩
  · intro D hD
    obtain ⟨b, c, hb, hc, h_loc_3952⟩ := hD
    have hD0 : D ≠ 0 := by
      obtain ⟨⟨D₀, ⟨h_loc_24217, h_loc_8654⟩, -⟩, -, h3, -⟩ := e.differential_condition_2 A γ k φ f hA hk hφ hf
      obtain ⟨c', hc', h'⟩ := h3 D₀ b h_loc_8654 hb
      intro hDz
      have h0 : C c' * D₀ = 0 := power_series_difference_eq_partial_sum ((h_loc_3952.and exi_115).mono fun T hT => by
        rw [eval_mul, eval_C, ← h' T hT.2, hT.1, hDz]
        simp)
      rcases mul_eq_zero.mp h0 with h | h
      · exact hc' (Polynomial.C_eq_zero.mp h)
      · exact h_loc_24217.ne_zero h
    choose PeriodUniformization h_le_4973 h_arg_5959 using fun y : A => trace tr hA hk hφ hf y
    let G : Matrix (Fin k) (Fin k) ℂ[X] := Matrix.of fun i i' => PeriodUniformization (b i * b i')
    have dif_105 : G.det = C c * D := power_series_difference_eq_partial_sum ((h_loc_3952.and exi_115).mono fun T hT => by
      rw [eval_mul, eval_C, ← hT.1, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      unfold sum_100
      congr 1
      ext i i'
      simp only [G, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        Polynomial.coe_evalRingHom]
      rw [← h_le_4973 _ T hT.2]
      simp_rw [map_mul])
    have wed_100 : ∀ i, ∃ V : ℂ[X], intermediate_field_of_polynomial_hypotheses V = sig φ.1 ((b i).1 * ω) := fun i => by
      obtain ⟨N, hN⟩ := signature_eventually_zero h_le_170 hk h_arg_11675 ((b i).1 * ω)
      exact exists_polynomial_of_finite_support _ N (fun n hn => negative_signature_vanishes hφA hω (b i).2 hn) hN
    choose v wed_100 using wed_100
    let p : Fin k → ℂ[X] := C c⁻¹ • Matrix.vecMul v G.adjugate
    have h_loc_3522 : ∀ i, ∑ i', p i' * G i' i = D * v i := by
      intro i
      have h1 : Matrix.vecMul p G = D • v := by
        simp only [p, Matrix.smul_vecMul, Matrix.vecMul_vecMul, Matrix.adjugate_mul, dif_105,
          Matrix.vecMul_smul, Matrix.vecMul_one, smul_smul]
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
      have := congrFun h1 i
      simpa [Matrix.vecMul, dotProduct] using this
    refine ⟨∑ i, aeval φ (p i) * b i, hD0, ?_⟩
    have ha : ((∑ i, aeval φ (p i) * b i : A) : ℂ⸨X⸩) = ∑ i, aeval φ.1 (p i) * (b i).1 := by
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Subalgebra.coe_mul, Polynomial.aeval_subalgebra_coe]
    rw [ha, Polynomial.aeval_subalgebra_coe, ← sub_eq_zero]
    set w := (∑ i, aeval φ.1 (p i) * (b i).1) * aev_100 φ.1 - aeval φ.1 D * ω with hw
    have hwb : ∀ i, sig φ.1 (w * (b i).1) = 0 := by
      intro i
      have e1 : w * (b i).1 = ∑ i', aeval φ.1 (p i') * ((b i' * b i).1 * aev_100 φ.1)
          - aeval φ.1 D * ((b i).1 * ω) := by
        rw [hw, sub_mul, Finset.sum_mul, Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun i' _ => ?_
          rw [Subalgebra.coe_mul]
          ring
        · ring
      have e2 : ∀ i', sig φ.1 (aeval φ.1 (p i') * ((b i' * b i).1 * aev_100 φ.1)) =
          intermediate_field_of_polynomial_hypotheses (p i' * G i' i) := by
        intro i'
        rw [signature_mul_eq_convolution h_le_170, h_arg_5959, polynomial_action_mul]
        try rfl
      rw [e1, sig_sub, weighted_divisor_sum_bound, Finset.sum_congr rfl fun i' _ => e2 i', ← polynomial_sequence_sum, h_loc_3522,
        signature_mul_eq_convolution h_le_170, ← wed_100 i, polynomial_action_mul, sub_self]
    apply eq_zero_of_residue_pairings e.field_differential_condition hA hk hφ
    intro y hy m
    obtain ⟨q, hq, -⟩ := hb ⟨y, hy⟩
    have hy' : y = ∑ j, aeval φ.1 (q j) * (b j).1 := by
      have := congrArg Subtype.val hq
      rw [AddSubmonoidClass.coe_finsetSum] at this
      refine Eq.trans this ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Subalgebra.coe_mul, Polynomial.aeval_subalgebra_coe]
    have hs : sig φ.1 (w * y) = 0 := by
      rw [hy', Finset.mul_sum, weighted_divisor_sum_bound]
      apply Finset.sum_eq_zero
      intro j _
      rw [show w * (aeval φ.1 (q j) * (b j).1) = aeval φ.1 (q j) * (w * (b j).1) by ring,
        signature_mul_eq_convolution h_le_170, hwb j, conv_zero]
    have h2 := congrFun hs (-m - 1)
    simp only [sig, Pi.zero_apply, neg_eq_zero] at h2
    rwa [show -(-m - 1) - 1 = m by ring] at h2
  · rintro a D y ⟨hD0, hrep⟩
    rw [Polynomial.aeval_subalgebra_coe] at hrep
    obtain ⟨P, hP1, hP2⟩ := trace tr hA hk hφ hf (y * a)
    obtain ⟨N, hN⟩ := signature_eventually_zero h_le_170 hk h_arg_11675 (y.1 * ω)
    obtain ⟨Q, hQ⟩ := exists_polynomial_of_finite_support (sig φ.1 (y.1 * ω)) N (fun n hn => negative_signature_vanishes hφA hω y.2 hn) hN
    have e1 : (y * a).1 * aev_100 φ.1 = aeval φ.1 D * (y.1 * ω) := by
      rw [Subalgebra.coe_mul, mul_assoc, hrep]
      ring
    have h_loc_10389 : P = D * Q := rat_matrix_map_injective (by rw [← hP2, e1, signature_mul_eq_convolution h_le_170, ← hQ, polynomial_action_mul])
    refine ⟨Q, ?_, ?_⟩
    · have h0 := congrFun hQ 0
      simp only [intermediate_field_of_polynomial_hypotheses, le_refl, if_true, sig] at h0
      rw [div_eq_mul_inv, ← zpow_neg_one]
      simpa using h0
    · refine exi_115.mono fun T hT => ?_
      rw [← eval_mul, ← h_loc_10389, ← hP1 T hT]
      simp_rw [map_mul]
  · rintro a D ⟨hD0, hrep⟩ h_loc_8590 y hy
    rw [Polynomial.aeval_subalgebra_coe] at hrep
    obtain ⟨Q, hQ⟩ := h_loc_8590 ⟨y, hy⟩
    obtain ⟨P, hP1, hP2⟩ := trace tr hA hk hφ hf (⟨y, hy⟩ * a)
    have h_loc_10389 : P = D * Q := power_series_difference_eq_partial_sum ((exi_115.and hQ).mono fun T hT => by
      rw [eval_mul, ← hT.2, ← hP1 T hT.1]
      simp_rw [map_mul])
    have e1 : ((⟨y, hy⟩ * a : A) : ℂ⸨X⸩) * aev_100 φ.1 = aeval φ.1 D * (y * ω) := by
      show y * a.1 * aev_100 φ.1 = _
      rw [mul_assoc, hrep]
      ring
    obtain ⟨N, hN⟩ := signature_eventually_zero h_le_170 hk h_arg_11675 (y * ω)
    have hz : sig φ.1 (y * ω) - intermediate_field_of_polynomial_hypotheses Q = 0 := by
      apply eq_zero_of_conv_eq_zero_of_bounded_support hD0 (max (N : ℤ) ((Q.natDegree : ℤ) + 1))
      · intro n hn
        simp only [Pi.sub_apply]
        rw [hN n (by omega), polynomial_sequence_eq_zero_above_degree Q (by omega), sub_zero]
      · rw [conv_sub, ← signature_mul_eq_convolution h_le_170, ← e1, hP2, polynomial_action_mul, h_loc_10389, sub_self]
    have h1 := congrFun hz (-1)
    simp only [Pi.sub_apply, Pi.zero_apply, polynomial_coeff_neg_eq_zero Q (show (-1 : ℤ) < 0 by norm_num), sub_zero,
      sig] at h1
    simpa using h1

end comparison_hypothesis_holds_1


theorem comparison_hypothesis_holds_1 : admissibility_comparison_hypothesis := by
  exact w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem.comparison_hypothesis_holds_1.prime_specialization_of_uniformizer

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
