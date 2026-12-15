module
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.NumberTheory.MahlerMeasure
public import P.Bounded_M51105

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.has_absolute_value
open MvPolynomial w_arith.V.EffectiveForm_1

theorem finite_power_sum_bound {B : ℕ} : ∀ {s : ℕ} (f : Fin s → ℕ), (∀ j, f j < B) → ∑ j, f j * B ^ (j : ℕ) < B ^ s
  | 0, f, _ => by simp
  | s + 1, f, hf => by
    rw [Fin.sum_univ_succ]
    have ih := finite_power_sum_bound (fun j : Fin s => f j.succ) fun j => hf j.succ
    have htail : ∑ j : Fin s, f j.succ * B ^ ((j.succ : Fin (s + 1)) : ℕ) =
        B * ∑ j : Fin s, f j.succ * B ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Fin.val_succ, pow_succ]; ring
    rw [htail, Fin.val_zero, pow_zero, mul_one]
    calc f 0 + B * ∑ j : Fin s, f j.succ * B ^ (j : ℕ) < B + B * ∑ j : Fin s, f j.succ * B ^ (j : ℕ) :=
          Nat.add_lt_add_right (hf 0) _
      _ = B * (∑ j : Fin s, f j.succ * B ^ (j : ℕ) + 1) := by ring
      _ ≤ B * B ^ s := Nat.mul_le_mul_left _ ih
      _ = B ^ (s + 1) := by ring

theorem digits_unique_of_sum_eq {B : ℕ} (hB : 0 < B) : ∀ {s : ℕ} (f f' : Fin s → ℕ), (∀ j, f j < B) → (∀ j, f' j < B) →
    ∑ j, f j * B ^ (j : ℕ) = ∑ j, f' j * B ^ (j : ℕ) → f = f'
  | 0, f, f', _, _, _ => funext fun j => j.elim0
  | s + 1, f, f', hf, hf', h => by
    have htail : ∀ f : Fin (s + 1) → ℕ, ∑ j, f j * B ^ (j : ℕ) = f 0 + B * ∑ j : Fin s, f j.succ * B ^ (j : ℕ) :=
      fun f => by
        rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [Fin.val_succ, pow_succ]; ring
    rw [htail f, htail f'] at h
    have h0 : f 0 = f' 0 := by
      have := congrArg (· % B) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hf' 0)] using this
    rw [h0] at h
    have h_mem_588 := digits_unique_of_sum_eq hB (fun j : Fin s => f j.succ) (fun j : Fin s => f' j.succ) (fun j => hf j.succ)
      (fun j => hf' j.succ) (Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h))
    funext j
    exact Fin.cases h0 (fun j => congrFun h_mem_588 j) j

variable {σ : Type} [Fintype σ]

def monomial_weight_of_base (B : ℕ) (m : σ →₀ ℕ) : ℕ := ∑ i, m i * B ^ (Fintype.equivFin σ i : ℕ)

def kronecker_substitution (A : Type) [CommRing A] (B : ℕ) : MvPolynomial σ A →ₐ[A] Polynomial A :=
  aeval fun i => Polynomial.X ^ B ^ (Fintype.equivFin σ i : ℕ)

theorem specialize_monomial {A : Type} [CommRing A] (B : ℕ) (m : σ →₀ ℕ) (a : A) :
    kronecker_substitution A B (monomial m a) = Polynomial.C a * Polynomial.X ^ monomial_weight_of_base B m := by
  rw [kronecker_substitution, aeval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _, monomial_weight_of_base]
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, Polynomial.algebraMap_eq]
  congr 2
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem monomial_weight_eq_sum (B : ℕ) (m : σ →₀ ℕ) :
    monomial_weight_of_base B m = ∑ j, m ((Fintype.equivFin σ).symm j) * B ^ (j : ℕ) :=
  Fintype.sum_equiv (Fintype.equivFin σ) _ _ fun i => by simp

theorem monomial_weight_injective_of_lt {B : ℕ} (hB : 0 < B) {m m' : σ →₀ ℕ} (hm : ∀ i, m i < B) (hm' : ∀ i, m' i < B)
    (h : monomial_weight_of_base B m = monomial_weight_of_base B m') : m = m' := by
  rw [monomial_weight_eq_sum, monomial_weight_eq_sum] at h
  have := digits_unique_of_sum_eq hB _ _ (fun j => hm _) (fun j => hm' _) h
  ext i
  simpa using congrFun this (Fintype.equivFin σ i)

theorem monomial_weight_lt_power {B : ℕ} {m : σ →₀ ℕ} (hm : ∀ i, m i < B) : monomial_weight_of_base B m < B ^ Fintype.card σ := by
  rw [monomial_weight_eq_sum]
  exact finite_power_sum_bound _ fun j => hm _

theorem coeff_encoded_polynomial {A : Type} [CommRing A] {B : ℕ} (hB : 0 < B) (p : MvPolynomial σ A)
    (hp : ∀ m ∈ p.support, ∀ i, m i < B) {m0 : σ →₀ ℕ} (hm0 : ∀ i, m0 i < B) :
    (kronecker_substitution A B p).coeff (monomial_weight_of_base B m0) = p.coeff m0 := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [specialize_monomial, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single m0]
  · simp
  · intro m hm eva_108
    exact if_neg fun h => eva_108 (monomial_weight_injective_of_lt hB hm0 (hp m hm) h).symm
  · intro h
    simp [notMem_support_iff.mp h]

theorem coeff_zero_of_weight_absent {A : Type} [CommRing A] (B : ℕ) (p : MvPolynomial σ A) {n : ℕ}
    (hn : ∀ m ∈ p.support, monomial_weight_of_base B m ≠ n) : (kronecker_substitution A B p).coeff n = 0 := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [specialize_monomial, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  exact Finset.sum_eq_zero fun m hm => if_neg fun h => hn m hm h.symm

theorem polynomial_encoding_map_int {A : Type} [CommRing A] (B : ℕ) (R : MvPolynomial σ ℤ) :
    kronecker_substitution A B (R.map (Int.castRingHom A)) = (kronecker_substitution ℤ B R).map (Int.castRingHom A) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [kronecker_substitution]
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.map_add]
  | mul_X p i hp =>
    simp only [map_mul, hp, MvPolynomial.map_X, Polynomial.map_mul]
    simp [kronecker_substitution]

theorem exists_bounded_integral_multiple {b : ℕ} {R : MvPolynomial σ ℤ} (hR : Bounded_1 b R)
    (hlo_118 : R ≠ 0) {P : MvPolynomial σ ℚ} (hP : P ∣ R.map (Int.castRingHom ℚ)) :
    ∃ (P' : MvPolynomial σ ℤ) (c : ℚ), c ≠ 0 ∧ P'.map (Int.castRingHom ℚ) = C c * P ∧
      Bounded_1 ((b + 2) ^ (Fintype.card σ + 2)) P' := by
  classical
  set s := Fintype.card σ with hs
  set B := b + 1 with h_arg_4920
  have hB : 0 < B := Nat.succ_pos b
  have h_ne_zero_650 : R.map (Int.castRingHom ℚ) ≠ 0 := fun h =>
    hlo_118 (map_injective _ (RingHom.injective_int (Int.castRingHom ℚ)) (by simpa using h))
  obtain ⟨Q, hQ⟩ := hP
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hQ
    exact h_ne_zero_650 hQ
  have h_ne_zero_368 : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact h_ne_zero_650 hQ
  have hPdeg : P.totalDegree ≤ b := by
    have h1 := totalDegree_mul_of_isDomain hP0 h_ne_zero_368
    rw [← hQ] at h1
    have h2 : (R.map (Int.castRingHom ℚ)).totalDegree ≤ b := (Finset.sup_mono (support_map_subset _ _)).trans hR.1
    omega
  have h_lt_996 : ∀ m ∈ P.support, ∀ i, m i < B := fun m hm i =>
    Nat.lt_succ_of_le ((monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree P i).trans hPdeg))
  have h_lt_1278 : ∀ m ∈ R.support, ∀ i, m i < B := fun m hm i =>
    Nat.lt_succ_of_le ((monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree R i).trans hR.1))
  set h_loc_1532 := kronecker_substitution ℚ B P with h_loc_21640
  set h_loc_8190 := kronecker_substitution ℤ B R with h_loc_11654
  have h_loc_9376 : h_loc_1532 ∣ h_loc_8190.map (Int.castRingHom ℚ) := by
    rw [h_loc_11654, ← polynomial_encoding_map_int, hQ, map_mul]
    exact dvd_mul_right _ _
  have eva_108 : ∀ {A : Type} [CommRing A] (p : MvPolynomial σ A), p ≠ 0 → (∀ m ∈ p.support, ∀ i, m i < B) →
      kronecker_substitution A B p ≠ 0 := fun p hp h_arg_6508 h => by
    obtain ⟨m, hm⟩ : p.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hp)
    have hc := coeff_encoded_polynomial hB p h_arg_6508 (h_arg_6508 m hm)
    rw [h, Polynomial.coeff_zero] at hc
    exact mem_support_iff.mp hm hc.symm
  have h_ne_zero_1069 : h_loc_1532 ≠ 0 := eva_108 P hP0 h_lt_996
  have h_ne_zero_679 : h_loc_8190 ≠ 0 := eva_108 R hlo_118 h_lt_1278
  obtain ⟨β, h_loc_9533, hβ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) h_loc_1532
  set q0 := IsLocalization.integerNormalization (nonZeroDivisors ℤ) h_loc_1532 with h_arg_11127
  have h_ne_zero_1056 : (β : ℤ) ≠ 0 := nonZeroDivisors.ne_zero h_loc_9533
  have h_ne_zero_1133 : q0 ≠ 0 := fun h => by
    rw [h, Polynomial.map_zero] at hβ
    exact h_ne_zero_1069 ((smul_eq_zero.mp hβ.symm).resolve_left h_ne_zero_1056)
  set q := q0.primPart with h_arg_1052
  have h_loc_12979 : q.IsPrimitive := Polynomial.isPrimitive_primPart q0
  have hcont : q0.content ≠ 0 := mt Polynomial.content_eq_zero_iff.mp h_ne_zero_1133
  have h_loc_16595 : q0 = Polynomial.C q0.content * q := Polynomial.eq_C_content_mul_primPart q0
  set lam : ℚ := (β : ℚ) / (q0.content : ℚ) with h_arg_12279
  have h_cont_14 : (q0.content : ℚ) ≠ 0 := by exact_mod_cast hcont
  have homogeneous_pred : lam ≠ 0 := div_ne_zero (by exact_mod_cast h_ne_zero_1056) h_cont_14
  have h_loc_17360 : ∀ k, (q.coeff k : ℚ) = lam * h_loc_1532.coeff k := fun k => by
    have h2 := congrArg (fun p => Polynomial.coeff p k) hβ
    simp only [Polynomial.coeff_map, Polynomial.coeff_smul] at h2
    rw [h_loc_16595, Polynomial.coeff_C_mul, algebraMap_int_eq, eq_intCast, Int.cast_mul, zsmul_eq_mul] at h2
    rw [h_arg_12279, div_mul_eq_mul_div, eq_div_iff h_cont_14]
    linear_combination h2
  have h_loc_3965 : q.map (Int.castRingHom ℚ) = Polynomial.C lam * h_loc_1532 := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, eq_intCast, h_loc_17360]
  have h_loc_810 : q.map (Int.castRingHom ℚ) ∣ h_loc_8190.map (Int.castRingHom ℚ) := by
    rw [h_loc_3965]
    exact (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr homogeneous_pred)).mul_left_dvd.mpr h_loc_9376
  obtain ⟨S, hS⟩ := (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast q h_loc_8190 h_loc_12979).mpr h_loc_810
  have hS0 : S ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hS
    exact h_ne_zero_679 hS
  set D := q.natDegree with hD
  have h_loc_21799 : D < B ^ s := by
    have h1 : D ≤ h_loc_8190.natDegree := Polynomial.natDegree_le_of_dvd ⟨S, hS⟩ h_ne_zero_679
    have h2 : h_loc_8190.natDegree < B ^ s := by
      by_contra! has_independent_restrictions
      apply Polynomial.leadingCoeff_ne_zero.mpr h_ne_zero_679
      refine coeff_zero_of_weight_absent B R fun m hm heq => ?_
      have := monomial_weight_lt_power (h_lt_1278 m hm)
      rw [← hs] at this
      omega
    omega
  set FilteredCoefficientConditions : Polynomial ℂ := h_loc_8190.map (Int.castRingHom ℂ) with mem_of_coeff_mem
  have h_subset_132 : FilteredCoefficientConditions.support ⊆ R.support.image (monomial_weight_of_base B) := fun n hn => by
    by_contra hni
    apply Polynomial.mem_support_iff.mp hn
    rw [mem_of_coeff_mem, Polynomial.coeff_map, coeff_zero_of_weight_absent B R fun m hm heq => hni (Finset.mem_image.mpr ⟨m, hm, heq⟩),
      map_zero]
  have h_mem_1901 : (∑ m ∈ R.support, |(R.coeff m : ℝ)|) ≤ 2 ^ b := by
    have := hR.2
    have hcast : ((∑ m ∈ R.support, (R.coeff m).natAbs : ℕ) : ℝ) ≤ 2 ^ b := by exact_mod_cast this
    simpa [Nat.cast_sum, Nat.cast_natAbs] using hcast
  have hM : FilteredCoefficientConditions.mahlerMeasure ≤ 2 ^ b := by
    refine (Polynomial.mahlerMeasure_le_sum_norm_coeff FilteredCoefficientConditions).trans ?_
    rw [Polynomial.sum_def]
    refine (Finset.sum_le_sum_of_subset_of_nonneg h_subset_132 fun _ _ _ => norm_nonneg _).trans ?_
    rw [Finset.sum_image fun m hm m' hm' h => monomial_weight_injective_of_lt hB (h_lt_1278 m hm) (h_lt_1278 m' hm') h]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun m hm => ?_)) h_mem_1901
    rw [mem_of_coeff_mem, Polynomial.coeff_map, h_loc_11654, coeff_encoded_polynomial hB R h_lt_1278 (h_lt_1278 m hm), eq_intCast, Complex.norm_intCast]
  have h_loc_19970 : (∑ k ∈ Finset.range (D + 1), |(q.coeff k : ℝ)|) ≤ 2 ^ D * 2 ^ b := by
    calc (∑ k ∈ Finset.range (D + 1), |(q.coeff k : ℝ)|) ≤ ∑ k ∈ Finset.range (D + 1), (D.choose k : ℝ) * 2 ^ b :=
          Finset.sum_le_sum fun k _ => by
            have h := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure k
              (q.map (Int.castRingHom ℂ)) (S.map (Int.castRingHom ℂ)) (Polynomial.one_le_mahlerMeasure_of_ne_zero hS0)
            rw [← Polynomial.map_mul, ← hS, ← mem_of_coeff_mem,
              Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _), Polynomial.coeff_map, eq_intCast,
              Complex.norm_intCast] at h
            exact h.trans (mul_le_mul_of_nonneg_left hM (by positivity))
      _ = 2 ^ D * 2 ^ b := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose D
  obtain ⟨P', h_arg_1076⟩ : ∃ P' : MvPolynomial σ ℤ, P' = ∑ m ∈ P.support, monomial m (q.coeff (monomial_weight_of_base B m)) :=
    ⟨_, rfl⟩
  have h_loc_17777 : ∀ m, P'.coeff m = if m ∈ P.support then q.coeff (monomial_weight_of_base B m) else 0 := fun m => by
    simp only [h_arg_1076, coeff_sum, coeff_monomial]
    exact Finset.sum_ite_eq' _ _ _
  have h_subset_136 : P'.support ⊆ P.support := fun m hm => by
    by_contra h
    exact mem_support_iff.mp hm (by rw [h_loc_17777, if_neg h])
  refine ⟨P', lam, homogeneous_pred, ?_, ⟨?_, ?_⟩⟩
  · ext m
    rw [coeff_map, h_loc_17777, coeff_C_mul]
    split_ifs with hm
    · rw [eq_intCast, h_loc_17360, h_loc_21640, coeff_encoded_polynomial hB P h_lt_996 (h_lt_996 m hm)]
    · rw [map_zero, notMem_support_iff.mp hm, mul_zero]
  · refine (Finset.sup_mono h_subset_136).trans (hPdeg.trans ?_)
    exact (Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)
  ·
    have hinj : Set.InjOn (monomial_weight_of_base B) P'.support := fun m hm m' hm' h =>
      monomial_weight_injective_of_lt hB (h_lt_996 m (h_subset_136 hm)) (h_lt_996 m' (h_subset_136 hm')) h
    have h_loc_2541 : P'.support.image (monomial_weight_of_base B) ⊆ Finset.range (D + 1) := fun k hk => by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      have hc : q.coeff (monomial_weight_of_base B m) ≠ 0 := by
        have := mem_support_iff.mp hm
        rwa [h_loc_17777, if_pos (h_subset_136 hm)] at this
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hc))
    have log_height_nat_cast_le_finrank_mul : ∑ m ∈ P'.support, (P'.coeff m).natAbs ≤ ∑ k ∈ Finset.range (D + 1), (q.coeff k).natAbs := by
      calc ∑ m ∈ P'.support, (P'.coeff m).natAbs = ∑ m ∈ P'.support, (q.coeff (monomial_weight_of_base B m)).natAbs :=
            Finset.sum_congr rfl fun m hm => by rw [h_loc_17777, if_pos (h_subset_136 hm)]
        _ = ∑ k ∈ P'.support.image (monomial_weight_of_base B), (q.coeff k).natAbs := (Finset.sum_image (f := fun k => (q.coeff k).natAbs) (s := P'.support) (g := monomial_weight_of_base B) hinj).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg h_loc_2541 fun _ _ _ => Nat.zero_le _
    have h_le_1831 : ∑ k ∈ Finset.range (D + 1), (q.coeff k).natAbs ≤ 2 ^ D * 2 ^ b := by
      have h1 : ((∑ k ∈ Finset.range (D + 1), (q.coeff k).natAbs : ℕ) : ℝ) ≤ ((2 ^ D * 2 ^ b : ℕ) : ℝ) := by
        push_cast
        simpa [Nat.cast_natAbs] using h_loc_19970
      exact Nat.cast_le.mp h1
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : D + b ≤ (b + 2) ^ (s + 2) := by
      have h3 : B ^ s ≤ (b + 2) ^ s := Nat.pow_le_pow_left (by omega) s
      have h4 : 1 ≤ (b + 2) ^ s := Nat.one_le_pow _ _ (by omega)
      have h5 : (b + 2) ^ (s + 2) = (b + 2) ^ s * (b + 2) ^ 2 := by ring
      rw [h5]
      have abv_100 : D + b ≤ (b + 2) ^ s + b := by omega
      refine abv_100.trans ?_
      have h7 : b ≤ (b + 2) ^ s * b := Nat.le_mul_of_pos_left b h4
      nlinarith [h7, h4]
    calc ∑ m ∈ P'.support, (P'.coeff m).natAbs ≤ 2 ^ D * 2 ^ b := log_height_nat_cast_le_finrank_mul.trans h_le_1831
      _ = 2 ^ (D + b) := (pow_add 2 D b).symm
      _ ≤ 2 ^ ((b + 2) ^ (s + 2)) := Nat.pow_le_pow_right (by norm_num) parabolic_lie_automorphism_exp_of_nilpotent_ad

end Corollaries_1.LogCotangent_1.has_absolute_value
