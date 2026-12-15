module
public import P.ExistsAlgClosedValuationExtension_M10891
public import P.LieRepresentationOfAdjointGeneration_M35296

@[expose] public section

noncomputable section
open scoped ENNReal
namespace com_125.Field.PrimeIdealModel
open Ari_102
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeIdealModel 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem shift_origin_int_injective (T : Closed_1) {m n : ℕ}
    (h : T.exists_uniform_valuation_bound_of_is_algebraic (m : ℝ) (T.o.pow Unit) = T.exists_uniform_valuation_bound_of_is_algebraic (n : ℝ) (T.o.pow Unit)) : m = n := by
  have hm := valuation_descent.relative_measure_pow (T := T) (ι := Unit) (Nat.cast_nonneg m)
  rw [h, valuation_descent.relative_measure_pow (Nat.cast_nonneg n)] at hm
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hm
  rw [ENNReal.ofReal_eq_ofReal_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hm
  exact_mod_cast hm.symm

theorem int_cast_ne_zero_of_algebra (K : Type) [Field K] [CharZero K] [Algebra O K] {q : ℤ} (hq : q ≠ 0) : (q : O) ≠ 0 := by
  intro h
  have h' := congrArg (algebraMap O K) h
  rw [map_intCast, map_zero, Int.cast_eq_zero] at h'
  exact hq h'

theorem nat_cast_ne_zero_of_char_zero_extension (K : Type) [Field K] [CharZero K] [Algebra O K] {n : ℕ} (hn : n ≠ 0) : (n : O) ≠ 0 := by
  have h := int_cast_ne_zero_of_algebra (O := O) K (q := (n : ℤ)) (by exact_mod_cast hn)
  rwa [Int.cast_natCast] at h

theorem residue_congr_mul {a b : O} (ha : a ≠ 0) (hb : b ≠ 0) : B.val (a * b) = B.val a + B.val b := by
  have h_loc_4813 : B.T.o.pow Unit ∈ B.T.C Unit := Closed_1.origin_mem_unit_cone_1
  have h1 := B.scalar (κ := Unit) (a * b) (mul_ne_zero ha hb) _ h_loc_4813
  have h2 := B.scalar (κ := Unit) b hb _ h_loc_4813
  have h3 := B.scalar (κ := Unit) a ha _ (B.T.iterate_mem_ratio_closure (B.val b : ℝ) _ h_loc_4813)
  have eval2_smul_of_is_homogeneous : (a * b) • (1 : Matrix Unit Unit O) = (a • (1 : Matrix Unit Unit O)) * (b • 1) := by
    rw [smul_mul_smul_comm, one_mul]
  have h2' : ((B.iso Unit).symm (B.T.o.pow Unit)).map (b • (1 : Matrix Unit Unit O)) =
      (B.iso Unit).symm (B.T.exists_uniform_valuation_bound_of_is_algebraic (B.val b : ℝ) (B.T.o.pow Unit)) := by
    rw [← h2, OrderIso.symm_apply_apply]
  rw [eval2_smul_of_is_homogeneous, ← int_102.Sub.ring_map_comp_compatible, h2', h3, valuation_descent.scale_scale_pow] at h1
  have h4 := shift_origin_int_injective B.T (m := B.val a + B.val b) (n := B.val (a * b)) (by push_cast; exact h1)
  omega

theorem val_100 : B.val 1 = 0 := by
  have h_loc_4813 : B.T.o.pow Unit ∈ B.T.C Unit := Closed_1.origin_mem_unit_cone_1
  have h := B.scalar (κ := Unit) (1 : O) one_ne_zero _ h_loc_4813
  rw [one_smul, int_102.Sub.map_one_1, OrderIso.apply_symm_apply] at h
  apply shift_origin_int_injective B.T
  rw [← h, Nat.cast_zero, Closed_1.zero_stage_eq_self h_loc_4813]

theorem val_flip_signs {a : O} (ha : a ≠ 0) : B.val (-a) = B.val a := by
  have hn1 : (-1 : O) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h1 : B.val (-1 : O) = 0 := by
    have h := B.residue_congr_mul hn1 hn1
    rw [neg_one_mul, neg_neg, B.val_100] at h
    omega
  rw [neg_eq_neg_one_mul, B.residue_congr_mul hn1 ha, h1, zero_add]

theorem valuation_prime_pow (e : ℕ) : B.val (((P : ℕ) : O) ^ e) = e := by
  have hP : ((P : ℕ) : O) ≠ 0 := nat_cast_ne_zero_of_char_zero_extension 𝔽 P.prop.ne_zero
  induction e with
  | zero => rw [pow_zero]; exact B.val_100
  | succ e ih => rw [pow_succ, B.residue_congr_mul (pow_ne_zero _ hP) hP, ih, B.val_prime_eq_one]

theorem valuation_nat_cast_of_not_dvd {n : ℕ} (hn : n ≠ 0) (hd : ¬ (P : ℕ) ∣ n) : B.val (n : O) = 0 := by
  have hn' : (n : O) ≠ 0 := nat_cast_ne_zero_of_char_zero_extension 𝔽 hn
  have hP : ((P : ℕ) : O) ≠ 0 := nat_cast_ne_zero_of_char_zero_extension 𝔽 P.prop.ne_zero
  have h_loc_5735 : ((P : ℕ) : O) ∈ 𝔓 := by
    have h := (B.sub_residue_mem_next _ hP 1).2 (by rw [B.val_prime_eq_one])
    rwa [pow_one] at h
  have hcop : IsCoprime (n : ℤ) ((P : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd P.prop).mpr hd)
  obtain ⟨u, v, huv⟩ := hcop
  by_contra h0
  have hmem : (n : O) ∈ 𝔓 := by
    have h := (B.sub_residue_mem_next _ hn' 1).2 (by omega)
    rwa [pow_one] at h
  have h1 : (1 : O) ∈ 𝔓 := by
    have h := congrArg (Int.cast : ℤ → O) huv
    push_cast at h
    rw [← h]
    exact 𝔓.add_mem (𝔓.mul_mem_left _ hmem) (𝔓.mul_mem_left _ h_loc_5735)
  have h2 := (B.sub_residue_mem_next 1 one_ne_zero 1).1 (by rwa [pow_one])
  rw [B.val_100] at h2
  omega

theorem val_nat_cast {n : ℕ} (hn : n ≠ 0) : B.val (n : O) = padicValNat P n := by
  have : Fact (Nat.Prime (P : ℕ)) := ⟨P.prop⟩
  obtain ⟨e, m, hd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn P P.prop.ne_one
  have hm : m ≠ 0 := by rintro rfl; simp at hn
  have hP : ((P : ℕ) : O) ≠ 0 := nat_cast_ne_zero_of_char_zero_extension 𝔽 P.prop.ne_zero
  rw [Nat.cast_mul, Nat.cast_pow, B.residue_congr_mul (pow_ne_zero _ hP) (nat_cast_ne_zero_of_char_zero_extension 𝔽 hm),
    B.valuation_prime_pow, B.valuation_nat_cast_of_not_dvd hm hd, padicValNat.mul (pow_ne_zero _ P.prop.ne_zero) hm,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hd]

theorem val_int_cast {q : ℤ} (hq : q ≠ 0) : B.val (q : O) = padicValInt P q := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg q
  · have hn : n ≠ 0 := by rintro rfl; simp at hq
    rw [Int.cast_natCast, B.val_nat_cast hn]
    simp [padicValInt]
  · have hn : n ≠ 0 := by rintro rfl; simp at hq
    rw [Int.cast_neg, Int.cast_natCast, B.val_flip_signs (nat_cast_ne_zero_of_char_zero_extension 𝔽 hn), B.val_nat_cast hn]
    simp [padicValInt]

theorem prime_condition_of_integral_family : B.T.matrix_measure_condition P := by
  intro ι _ _ S hS q hq
  have h := B.scalar ((q : ℤ) : O) (int_cast_ne_zero_of_algebra 𝔽 hq) S hS
  have ht : ((q : ℤ) : O) • (1 : Matrix ι ι O) = toPol_101 (q • (1 : Matrix ι ι ℤ)) := by
    ext i j
    simp only [toPol_101, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [ht, B.iso_map, OrderIso.apply_symm_apply, B.val_int_cast hq] at h
  exact h

end com_125.Field.PrimeIdealModel

namespace com_125.Field.GradedCoefficientSystem
open Ari_102
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}

end com_125.Field.GradedCoefficientSystem
