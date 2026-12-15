module
public import P.SumEqSingleOfEqNeutral_M32709

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateField
open scoped WithZero

namespace IntermediateFieldArithmetic

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

omit [IsAlgClosed k] [Mie_100 k F] [Fact p.Prime] in
private theorem derivation_char_pow_eq_zero (D : Derivation k F F) (c : F) : D (c ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

omit [IsAlgClosed k] [Mie_100 k F] [Algebra k F] in
private theorem nat_cast_pow_char (n : ℕ) : (n : F) ^ p = n := by
  have h := map_natCast (frobenius F p) n
  rwa [frobenius_def] at h

omit [Fact p.Prime] in
private theorem derivation_frobenius_mul_pow (hx : valuation_tuple_condition k x) (c : F) (n : ℕ) :
    rat_func_derivation k x (c ^ p * x ^ n) = c ^ p * ((n : F) * x ^ (n - 1)) := by
  rw [Derivation.leibniz, derivation_char_pow_eq_zero p (rat_func_derivation k x) c, Derivation.leibniz_pow,
    rat_func_derivation_self_1 hx]
  simp [smul_eq_mul, nsmul_eq_mul]

private theorem field_shift_eq_last_coeff (hx : valuation_tuple_condition k x) {h : F} (c : Fin p → F)
    (hc : h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ)) :
    field_shift p x h = c ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩ := by
  have hu := exists_unique_frobenius_expansion p hx h
  unfold field_shift prime_progression
  simp only [hu, ↓reduceDIte]
  rw [hu.unique hu.exists.choose_spec hc]

private theorem field_shift_zero (hx : valuation_tuple_condition k x) : field_shift p x 0 = 0 := by
  have h := field_shift_add p hx 0 0
  rw [add_zero] at h
  exact (left_eq_add.mp h)

private theorem field_shift_sum (hx : valuation_tuple_condition k x) {ι : Type} (s : Finset ι) (f : ι → F) :
    field_shift p x (∑ i ∈ s, f i) = ∑ i ∈ s, field_shift p x (f i) :=
  map_sum (AddMonoidHom.mk' (field_shift p x) (field_shift_add p hx)) f s

private theorem field_shift_nat_cast_mul (hx : valuation_tuple_condition k x) (n : ℕ) (h : F) :
    field_shift p x (n * h) = n * field_shift p x h := by
  conv_lhs => rw [← nat_cast_pow_char p n]
  exact field_shift_frobenius_mul p hx _ h

private theorem field_shift_pow_eq_zero (hx : valuation_tuple_condition k x) {m : ℕ} (hm : m < p - 1) :
    field_shift p x (x ^ m) = 0 := by
  have hmp : m < p := by omega
  rw [field_shift_eq_last_coeff p hx (fun i => if (i : ℕ) = m then 1 else 0)]
  · simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    omega
  · rw [Finset.sum_eq_single ⟨m, hmp⟩]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ m := fun h => hb (Fin.ext h)
      simp [this, (Fact.out : p.Prime).ne_zero]
    · simp

theorem field_shift_derivation (hx : valuation_tuple_condition k x) (u : F) : field_shift p x (rat_func_derivation k x u) = 0 := by
  obtain ⟨c, hc, -⟩ := exists_unique_frobenius_expansion p hx u
  rw [hc, map_sum, field_shift_sum p hx]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [derivation_frobenius_mul_pow p hx, field_shift_frobenius_mul p hx, field_shift_nat_cast_mul p hx]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
  · simp [h0]
  · rw [field_shift_pow_eq_zero p hx (by omega), mul_zero, mul_zero]

private theorem field_shift_pow_mul_derivation (hx : valuation_tuple_condition k x) (u : F) {i : ℕ} (hi : i < p - 1) :
    field_shift p x (u ^ i * rat_func_derivation k x u) = 0 := by
  have eva_108 : ((i + 1 : ℕ) : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by omega)
  have key : ((i + 1 : ℕ) : F) * (u ^ i * rat_func_derivation k x u) = rat_func_derivation k x (u ^ (i + 1)) := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
  have := congrArg (field_shift p x) key
  rw [field_shift_nat_cast_mul p hx, field_shift_derivation p hx] at this
  exact (mul_eq_zero.mp this).resolve_left eva_108

variable (k) in
private def field_pair_transform_1 (x f : F) : F := field_shift p x (f ^ (p - 1) * rat_func_derivation k x f)

private theorem field_pair_transform_mul (hx : valuation_tuple_condition k x) (f g : F) :
    field_pair_transform_1 k p x (f * g) = f * field_pair_transform_1 k p x g + g * field_pair_transform_1 k p x f := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 :=
    ⟨p - 1, (Nat.sub_add_cancel (Fact.out : p.Prime).pos).symm⟩
  have e : (f * g) ^ (p - 1) * rat_func_derivation k x (f * g) =
      f ^ p * (g ^ (p - 1) * rat_func_derivation k x g) + g ^ p * (f ^ (p - 1) * rat_func_derivation k x f) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hq, Nat.add_sub_cancel]
    ring
  simp only [field_pair_transform_1]
  rw [e, field_shift_add p hx, field_shift_frobenius_mul p hx, field_shift_frobenius_mul p hx]

private theorem field_pair_transform_one_add (hx : valuation_tuple_condition k x) (u : F) :
    field_pair_transform_1 k p x (1 + u) = field_pair_transform_1 k p x u := by
  simp only [field_pair_transform_1]
  rw [map_add, Derivation.map_one_eq_zero, zero_add, add_comm, add_pow, Finset.sum_mul,
    field_shift_sum p hx, Finset.sum_eq_single (p - 1)]
  · simp
  · intro b hb eva_108
    have hb' : b < p - 1 := by
      rw [Finset.mem_range] at hb
      omega
    have e : u ^ b * 1 ^ (p - 1 - b) * ((p - 1).choose b : F) * rat_func_derivation k x u =
        ((p - 1).choose b : F) * (u ^ b * rat_func_derivation k x u) := by ring
    rw [e, field_shift_nat_cast_mul p hx, field_shift_pow_mul_derivation p hx u hb', mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

private theorem field_pair_transform_add (hx : valuation_tuple_condition k x) (f g : F) :
    field_pair_transform_1 k p x (f + g) = field_pair_transform_1 k p x f + field_pair_transform_1 k p x g := by
  by_cases hf : f = 0
  · subst hf
    simp [field_pair_transform_1, field_shift_zero p hx]
  · have e : f + g = f * (1 + g / f) := by field_simp
    have e2 : g = f * (g / f) := by field_simp
    rw [e, field_pair_transform_mul p hx, field_pair_transform_one_add            p hx]
    conv_rhs => rw [e2, field_pair_transform_mul p hx]
    ring

private def field_pair_derivation (hx : valuation_tuple_condition k x) : Derivation k F F :=
  Derivation.mk'
    { toFun := field_pair_transform_1 k p x
      map_add' := field_pair_transform_add p hx
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [field_pair_transform_mul p hx]
        simp [field_pair_transform_1, Derivation.map_algebraMap, field_shift_zero p hx] }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      exact field_pair_transform_mul p hx f g

private theorem field_shift_log_derivative (hx : valuation_tuple_condition k x) (t : F) :
    field_shift p x (t ^ (p - 1) * rat_func_derivation k x t) = rat_func_derivation k x t := by
  have h := congrArg (fun d : Derivation k F F => d t)
    (derivation_eq_smul_rat_func hx (field_pair_derivation p hx))
  have h1 : field_pair_derivation p hx x = 1 := by
    change field_shift p x (x ^ (p - 1) * rat_func_derivation k x x) = 1
    rw [rat_func_derivation_self_1 hx, mul_one, field_shift_pow_pred p hx]
  simp only [h1, one_smul] at h
  exact h

theorem field_shift_change_variable {t : F} (hx : valuation_tuple_condition k x) (ht : valuation_tuple_condition k t) (h : F) :
    field_shift p x (h * rat_func_derivation k x t) = field_shift p t h * rat_func_derivation k x t := by
  obtain ⟨c, hc, -⟩ := exists_unique_frobenius_expansion p ht h
  rw [field_shift_eq_last_coeff p ht c hc, hc, Finset.sum_mul, field_shift_sum p hx,
    Finset.sum_eq_single ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩]
  · rw [mul_assoc, field_shift_frobenius_mul p hx, field_shift_log_derivative p hx]
  · intro i _ hi
    have hi' : (i : ℕ) < p - 1 := by
      have h1 := i.2
      have h2 : (i : ℕ) ≠ p - 1 := fun e => hi (Fin.ext e)
      omega
    rw [mul_assoc, field_shift_frobenius_mul p hx, field_shift_pow_mul_derivation p hx t hi', mul_zero]
  · simp

theorem field_shift_zero_iff_derivative (hx : valuation_tuple_condition k x) (h : F) :
    field_shift p x h = 0 ↔ ∃ u : F, h = rat_func_derivation k x u := by
  refine ⟨fun h0 => ?_, fun ⟨u, hu⟩ => hu ▸ field_shift_derivation p hx u⟩
  have hlt : p - 1 < p := Nat.sub_lt (Fact.out : p.Prime).pos one_pos
  obtain ⟨c, hc, -⟩ := exists_unique_frobenius_expansion p hx h
  have hc0 : c ⟨p - 1, hlt⟩ = 0 := by rw [← field_shift_eq_last_coeff p hx c hc]; exact h0
  refine ⟨∑ i : Fin p, (c i * (((i : ℕ) + 1 : ℕ) : F)⁻¹) ^ p * x ^ ((i : ℕ) + 1), ?_⟩
  rw [hc, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivation_frobenius_mul_pow p hx, Nat.add_sub_cancel, mul_pow, inv_pow, nat_cast_pow_char p]
  by_cases hi : (i : ℕ) = p - 1
  · have : i = ⟨p - 1, hlt⟩ := Fin.ext hi
    rw [this, hc0]
    simp [(Fact.out : p.Prime).ne_zero]
  · have eva_108 : (((i : ℕ) + 1 : ℕ) : F) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff F p]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by have := i.2; omega)
    field_simp

end IntermediateFieldArithmetic
