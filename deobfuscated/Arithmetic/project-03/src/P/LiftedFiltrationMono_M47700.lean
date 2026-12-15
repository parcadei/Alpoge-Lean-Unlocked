module
public import P.EncardGeOfShortVector_M38007

@[expose] public section

namespace w_arith.V.number_field_polynomial_2

private theorem add_three_le_two_pow_log (a : ℕ) : a + 3 ≤ 2 ^ (Nat.log 2 a + 3) := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a
  have h1 : 1 ≤ 2 ^ Nat.log 2 a := Nat.one_le_two_pow
  rw [pow_succ] at h
  rw [pow_add]
  omega

private theorem log_up_add_three_le (r a : ℕ) :
    Nat.log 2 (up r a) + 3 ≤ (Nat.log 2 a + 3) * (40 * (r + 1) ^ 2 + 1) := by
  have hu : up r a ≤ 2 ^ ((Nat.log 2 a + 3) * (40 * (r + 1) ^ 2)) := by
    unfold up
    calc (a + 3) ^ (40 * (r + 1) ^ 2) ≤ (2 ^ (Nat.log 2 a + 3)) ^ (40 * (r + 1) ^ 2) :=
          Nat.pow_le_pow_left (add_three_le_two_pow_log a) _
      _ = 2 ^ ((Nat.log 2 a + 3) * (40 * (r + 1) ^ 2)) := (pow_mul 2 _ _).symm
  have hl : Nat.log 2 (up r a) ≤ (Nat.log 2 a + 3) * (40 * (r + 1) ^ 2) := by
    calc Nat.log 2 (up r a) ≤ Nat.log 2 (2 ^ ((Nat.log 2 a + 3) * (40 * (r + 1) ^ 2))) :=
          Nat.log_mono_right hu
      _ = _ := Nat.log_pow (by norm_num) _
  rw [Nat.mul_succ]
  omega

private theorem log_iterate_up_bound (r a : ℕ) :
    Nat.log 2 (up r (up r a)) + 3 ≤ (Nat.log 2 a + 3) * (40 * (r + 1) ^ 2 + 1) ^ 2 := by
  calc Nat.log 2 (up r (up r a)) + 3 ≤ (Nat.log 2 (up r a) + 3) * (40 * (r + 1) ^ 2 + 1) :=
        log_up_add_three_le r _
    _ ≤ (Nat.log 2 a + 3) * (40 * (r + 1) ^ 2 + 1) * (40 * (r + 1) ^ 2 + 1) :=
        Nat.mul_le_mul_right _ (log_up_add_three_le r a)
    _ = _ := by ring

private theorem span_exponent_bound (r b M : ℕ) (hM : 1 ≤ M) (hb : Nat.log 2 b + 3 ≤ M) :
    submodule_dimension_bound_of_span (valuation_exponent_bound r b ^ 4) 13 ≤ 2 ^ (32 ^ (r + 8) * M) := by
  have hS : valuation_exponent_bound r b ≤ 2 ^ (32 ^ (r + 3) * M) := by
    unfold valuation_exponent_bound
    apply Nat.pow_le_pow_right (by norm_num)
    calc 32 ^ (r + 2) * (Nat.log 2 b + 6) ≤ 32 ^ (r + 2) * (32 * M) := Nat.mul_le_mul_left _ (by omega)
      _ = 32 ^ (r + 3) * M := by ring
  set E := 32 ^ (r + 3) * M * 4 with hE
  have integral_polynomial_data_1 : valuation_exponent_bound r b ^ 4 ≤ 2 ^ E := by
    calc valuation_exponent_bound r b ^ 4 ≤ (2 ^ (32 ^ (r + 3) * M)) ^ 4 := Nat.pow_le_pow_left hS 4
      _ = 2 ^ E := by rw [← pow_mul]
  have number_field_polynomial_4 : 1 ≤ E := Nat.mul_pos (by positivity) (by positivity)
  have h_le_4150 : 1 ≤ 2 ^ E := Nat.one_le_two_pow
  have hc : 1000 * (valuation_exponent_bound r b ^ 4 + 1) ≤ 2 ^ (E + 11) := by
    rw [pow_add]
    omega
  have he : (E + 11) * 13 ≤ 32 ^ (r + 8) * M := by
    have : 32 ^ (r + 8) * M = 8388608 * E := by rw [hE]; ring
    omega
  calc submodule_dimension_bound_of_span (valuation_exponent_bound r b ^ 4) 13 ≤ (2 ^ (E + 11)) ^ 13 := Nat.pow_le_pow_left hc 13
    _ = 2 ^ ((E + 11) * 13) := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) he

private theorem witt_level_representation_bound (r : ℕ) :
    (32 ^ (r + 8) + (100 * (r + 1)) ^ (10 * (r + 1))) * (40 * (r + 1) ^ 2 + 1) ^ 2 * (2 * r + 6) ≤
      (100 * (r + 1 + 1)) ^ (10 * (r + 1 + 1)) := by
  set T := (100 * (r + 1)) ^ (10 * (r + 1)) with hT
  have h1 : 32 ^ (r + 8) ≤ T :=
    calc 32 ^ (r + 8) ≤ 32 ^ (10 * (r + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ T := Nat.pow_le_pow_left (by omega) _
  have h3 : T ≤ (100 * (r + 2)) ^ (10 * (r + 1)) := Nat.pow_le_pow_left (by omega) _
  have h4 : 2 * (40 * (r + 1) ^ 2 + 1) ^ 2 * (2 * r + 6) ≤ (100 * (r + 2)) ^ 10 := by
    have hk : 40 * (r + 1) ^ 2 + 1 ≤ 41 * (r + 2) ^ 2 := by
      have h12 : (r + 1) ^ 2 ≤ (r + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : 1 ≤ (r + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    have hs : 1 ≤ r + 2 := by omega
    calc 2 * (40 * (r + 1) ^ 2 + 1) ^ 2 * (2 * r + 6) ≤ 2 * (41 * (r + 2) ^ 2) ^ 2 * (3 * (r + 2)) := by
          gcongr
          omega
      _ = (41 ^ 2 * 6) * (r + 2) ^ 5 := by ring
      _ ≤ 100 ^ 10 * (r + 2) ^ 10 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hs (by norm_num))
      _ = (100 * (r + 2)) ^ 10 := by ring
  calc (32 ^ (r + 8) + T) * (40 * (r + 1) ^ 2 + 1) ^ 2 * (2 * r + 6)
      ≤ (T + T) * (40 * (r + 1) ^ 2 + 1) ^ 2 * (2 * r + 6) := by gcongr
    _ = T * (2 * (40 * (r + 1) ^ 2 + 1) ^ 2 * (2 * r + 6)) := by ring
    _ ≤ (100 * (r + 2)) ^ (10 * (r + 1)) * (100 * (r + 2)) ^ 10 := Nat.mul_le_mul h3 h4
    _ = (100 * (r + 1 + 1)) ^ (10 * (r + 1 + 1)) := by rw [← pow_add]; ring_nf

private theorem short_vector_exponential_bound (r a : ℕ) :
    encard_ge_of_short_vector r a ≤ 2 ^ ((100 * (r + 1)) ^ (10 * (r + 1)) * (Nat.log 2 a + 3)) := by
  induction r generalizing a with
  | zero => simpa [encard_ge_of_short_vector] using Nat.one_le_two_pow
  | succ r ih =>
    set b := up r (up r a)
    set ℓ := Nat.log 2 a + 3 with hℓ
    set M := ℓ * (40 * (r + 1) ^ 2 + 1) ^ 2 with hM
    have hb : Nat.log 2 b + 3 ≤ M := log_iterate_up_bound r a
    have hM1 : 1 ≤ M := Nat.mul_pos (by omega) (by positivity)
    have hC := span_exponent_bound r b M hM1 hb
    have hm : encard_ge_of_short_vector r b ≤ 2 ^ ((100 * (r + 1)) ^ (10 * (r + 1)) * M) :=
      (ih b).trans (Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul_left _ hb))
    have hx : (32 ^ (r + 8) * M + (100 * (r + 1)) ^ (10 * (r + 1)) * M) * (2 * r + 6) ≤
        (100 * (r + 1 + 1)) ^ (10 * (r + 1 + 1)) * ℓ := by
      calc (32 ^ (r + 8) * M + (100 * (r + 1)) ^ (10 * (r + 1)) * M) * (2 * r + 6)
          = ((32 ^ (r + 8) + (100 * (r + 1)) ^ (10 * (r + 1))) * (40 * (r + 1) ^ 2 + 1) ^ 2 *
              (2 * r + 6)) * ℓ := by rw [hM]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ (witt_level_representation_bound r)
    show (submodule_dimension_bound_of_span (valuation_exponent_bound r b ^ 4) 13 * encard_ge_of_short_vector r b) ^ (2 * r + 6) ≤ _
    calc (submodule_dimension_bound_of_span (valuation_exponent_bound r b ^ 4) 13 * encard_ge_of_short_vector r b) ^ (2 * r + 6)
        ≤ (2 ^ (32 ^ (r + 8) * M) * 2 ^ ((100 * (r + 1)) ^ (10 * (r + 1)) * M)) ^ (2 * r + 6) :=
          Nat.pow_le_pow_left (Nat.mul_le_mul hC hm) _
      _ = 2 ^ ((32 ^ (r + 8) * M + (100 * (r + 1)) ^ (10 * (r + 1)) * M) * (2 * r + 6)) := by
          rw [← pow_add, ← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hx

private theorem up_mono {r r' a a' : ℕ} (hr : r ≤ r') (ha : a ≤ a') : up r a ≤ up r' a' := by
  unfold up
  calc (a + 3) ^ (40 * (r + 1) ^ 2) ≤ (a' + 3) ^ (40 * (r + 1) ^ 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a' + 3) ^ (40 * (r' + 1) ^ 2) := Nat.pow_le_pow_right (by omega) (by gcongr)

private theorem valuation_exponent_bound_mono {r r' a a' : ℕ} (hr : r ≤ r') (ha : a ≤ a') :
    valuation_exponent_bound r a ≤ valuation_exponent_bound r' a' := by
  unfold valuation_exponent_bound
  have hl : Nat.log 2 a ≤ Nat.log 2 a' := Nat.log_mono_right ha
  apply Nat.pow_le_pow_right (by norm_num)
  gcongr

private theorem le_valuation_exponent_bound (r a : ℕ) : a ≤ valuation_exponent_bound r a := by
  unfold valuation_exponent_bound
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a
  refine h.le.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  calc Nat.log 2 a + 1 ≤ Nat.log 2 a + 6 := by omega
    _ ≤ 32 ^ (r + 2) * (Nat.log 2 a + 6) := Nat.le_mul_of_pos_left _ (by positivity)

private theorem short_vector_bound_pos (r a : ℕ) : 0 < encard_ge_of_short_vector r a := by
  induction r generalizing a with
  | zero => simp [encard_ge_of_short_vector]
  | succ r ih =>
    show 0 < (submodule_dimension_bound_of_span (valuation_exponent_bound r (up r (up r a)) ^ 4) 13 * encard_ge_of_short_vector r (up r (up r a))) ^ (2 * r + 6)
    have hc : 0 < submodule_dimension_bound_of_span (valuation_exponent_bound r (up r (up r a)) ^ 4) 13 := by unfold submodule_dimension_bound_of_span; positivity
    exact pow_pos (Nat.mul_pos hc (ih _)) _

private theorem short_vector_bound_mono_1 (r : ℕ) {a a' : ℕ} (ha : a ≤ a') : encard_ge_of_short_vector r a ≤ encard_ge_of_short_vector r a' := by
  induction r generalizing a a' with
  | zero => simp [encard_ge_of_short_vector]
  | succ r ih =>
    have hb : up r (up r a) ≤ up r (up r a') := up_mono le_rfl (up_mono le_rfl ha)
    show (submodule_dimension_bound_of_span (valuation_exponent_bound r (up r (up r a)) ^ 4) 13 * encard_ge_of_short_vector r (up r (up r a))) ^ (2 * r + 6) ≤
      (submodule_dimension_bound_of_span (valuation_exponent_bound r (up r (up r a')) ^ 4) 13 * encard_ge_of_short_vector r (up r (up r a'))) ^ (2 * r + 6)
    have hc : submodule_dimension_bound_of_span (valuation_exponent_bound r (up r (up r a)) ^ 4) 13 ≤ submodule_dimension_bound_of_span (valuation_exponent_bound r (up r (up r a')) ^ 4) 13 := by
      unfold submodule_dimension_bound_of_span
      have := valuation_exponent_bound_mono (le_refl r) hb
      gcongr
    exact Nat.pow_le_pow_left (Nat.mul_le_mul hc (ih hb)) _

private theorem lifted_filtration_mono (r a : ℕ) : a ≤ up r a := by
  unfold up
  calc a ≤ a + 3 := by omega
    _ ≤ (a + 3) ^ (40 * (r + 1) ^ 2) := Nat.le_self_pow (by positivity) _

private theorem short_vector_bound_mono (r a : ℕ) : encard_ge_of_short_vector r a ≤ encard_ge_of_short_vector (r + 1) a := by
  show encard_ge_of_short_vector r a ≤ (submodule_dimension_bound_of_span (valuation_exponent_bound r (up r (up r a)) ^ 4) 13 * encard_ge_of_short_vector r (up r (up r a))) ^ (2 * r + 6)
  have hc : 0 < submodule_dimension_bound_of_span (valuation_exponent_bound r (up r (up r a)) ^ 4) 13 := by unfold submodule_dimension_bound_of_span; positivity
  calc encard_ge_of_short_vector r a ≤ encard_ge_of_short_vector r (up r (up r a)) :=
        short_vector_bound_mono_1 r ((lifted_filtration_mono r a).trans (lifted_filtration_mono r _))
    _ ≤ submodule_dimension_bound_of_span (valuation_exponent_bound r (up r (up r a)) ^ 4) 13 * encard_ge_of_short_vector r (up r (up r a)) := Nat.le_mul_of_pos_left _ hc
    _ ≤ _ := Nat.le_self_pow (by omega) _

theorem natural_parameter_property : matrix_independence_hypothesis := by
  unfold matrix_independence_hypothesis
  refine ⟨fun r r' a a' hr ha => ⟨lifted_filtration_mono r a, up_mono hr ha, le_valuation_exponent_bound r a, valuation_exponent_bound_mono hr ha,
    short_vector_bound_pos r a, (short_vector_bound_mono_1 r ha).trans ?_⟩, short_vector_exponential_bound⟩
  exact Nat.le_induction le_rfl (fun n _ h => h.trans (short_vector_bound_mono n a')) r' hr

end w_arith.V.number_field_polynomial_2
