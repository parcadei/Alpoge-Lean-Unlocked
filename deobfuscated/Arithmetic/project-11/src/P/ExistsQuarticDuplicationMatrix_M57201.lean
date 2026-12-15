import P.Value_M39105

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module WithZero w_arith.D

variable {Ω : Type} [Field Ω] [Algebra Alg_100 Ω]

private lemma valuation_algebraic_number_le_one (v : Place_1 Ω) (a : Alg_100) : v.1 (algebraMap Alg_100 Ω a) ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (v.2.2 a ha).le

private lemma place_apply_int_cast_le_one (v : Place_1 Ω) (z : ℤ) : v.1 (z : Ω) ≤ 1 := by
  simpa using valuation_algebraic_number_le_one v (z : Alg_100)

private lemma val_int_cast (v : Place_1 Ω) {z : ℤ} (hz : z ≠ 0) : v.1 (z : Ω) = 1 := by
  simpa using v.2.2 (z : Alg_100) (by exact_mod_cast hz)

private lemma valuation_aeval_le_pow_total_degree_1 (v : Place_1 Ω) {x : Ω} (hx : v.1 x ≤ 1) (P : Alg_100[X]) :
    v.1 (aeval x P) ≤ 1 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact v.1.map_add_le hp hq
  | monomial n a =>
    rw [aeval_monomial, map_mul, map_pow]
    calc v.1 (algebraMap Alg_100 Ω a) * v.1 x ^ n ≤ 1 * 1 ^ n := by gcongr; exact valuation_algebraic_number_le_one v a
      _ = 1 := by simp

private lemma place_apply_eq_exp_neg_neg_log (v : Place_1 Ω) {u : Ω} (hu : u ≠ 0) : v.1 u = exp (-(-log (v.1 u))) := by
  rw [neg_neg, exp_log (by simpa using hu)]

private lemma mul_lt_of_le_exp_neg {a x : ℤᵐ⁰} {e : ℕ} (he : 0 < e) (ha : a ≤ exp (-e : ℤ))
    (hx : x ≠ 0) : a * x < x := by
  calc a * x ≤ exp (-e : ℤ) * x := by gcongr
    _ = exp (-e + log x) := by rw [exp_add, exp_log hx]
    _ < exp (log x) := by rw [exp_lt_exp]; omega
    _ = x := exp_log hx

private lemma le_exp_pred_of_lt {x : ℤᵐ⁰} {n : ℤ} (h : x < exp n) : x ≤ exp (n - 1) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [← exp_log hx] at h ⊢
    rw [exp_lt_exp] at h
    rw [exp_le_exp]; omega

private lemma valuation_nat_mul_eq (v : Place_1 Ω) {e : ℕ} (he : 0 < e) (x : Ω) : v.1 ((e : Ω) * x) =
    v.1 x := by
  have h : v.1 (e : Ω) = 1 := by simpa using val_int_cast v (z := e) (by exact_mod_cast he.ne')
  rw [map_mul, h, one_mul]

private lemma exists_quartic_duplication_matrix (hL : number_field_extension_condition_21) (C : FixedPairDecomposition Ω) (v : Place_1 Ω) {b : Alg_100} {e : ℕ}
    (wed_100 : C.Over v b e)
    {ρ r : Ω} (hρ : ρ = (C.t - algebraMap Alg_100 Ω b) * r) (hr : v.1 r = 1) (hdr : v.1 (C.d r) ≤ 1)
    (E I : ℕ) (j : ℤ) {u : Ω} (hu : v.1 u = exp (-j)) :
    ∃ err : Ω, v.1 err < v.1 u ∧
      (e : Ω) * (E * ρ * C.d u + I * C.d ρ * u) = ((E * j + e * I : ℤ) : Ω) * r * u + err := by
  have hu0 : v.1 u ≠ 0 := by rw [hu]; exact exp_ne_zero
  have exh_100 := hL Ω C v b e j u wed_100 hu
  set τ := C.t - algebraMap Alg_100 Ω b with hτ
  have h_loc_5726 : C.d τ = 1 := by simp [hτ, C.degree_eq_one]
  have h_le_6006 : C.d ρ = τ * C.d r + r := by
    rw [hρ, Derivation.leibniz, h_loc_5726, smul_eq_mul, smul_eq_mul, mul_one]
  refine ⟨r * ((E : ℤ) * ((e : Ω) * τ * C.d u - j * u)) + ((e * I : ℤ) : Ω) * τ * C.d r * u, ?_, ?_⟩
  · apply v.1.map_add_lt
    · rw [map_mul, map_mul, hr, one_mul]
      calc v.1 ((E : ℤ) : Ω) * v.1 ((e : Ω) * τ * C.d u - j * u) ≤
            1 * v.1 ((e : Ω) * τ * C.d u - j * u) := by
            gcongr; exact place_apply_int_cast_le_one v _
        _ < v.1 u := by rw [one_mul]; exact exh_100
    · rw [map_mul, map_mul, map_mul]
      apply mul_lt_of_le_exp_neg wed_100.1 _ hu0
      calc v.1 ((e * I : ℤ) : Ω) * v.1 τ * v.1 (C.d r) ≤ 1 * exp (-e : ℤ) * 1 := by
            gcongr
            · exact place_apply_int_cast_le_one v _
            · exact wed_100.2.le
        _ = exp (-e : ℤ) := by simp
  · rw [h_le_6006, hρ]
    push_cast
    ring

private lemma witt_level_representation_bound (hL : number_field_extension_condition_21) (C : FixedPairDecomposition Ω) (v : Place_1 Ω) {b : Alg_100} {e : ℕ}
    (wed_100 : C.Over v b e)
    {ρ r : Ω} (hρ : ρ = (C.t - algebraMap Alg_100 Ω b) * r) (hr : v.1 r = 1) (hdr : v.1 (C.d r) ≤ 1)
    (E I : ℕ) (u : Ω) : v.1 (E * ρ * C.d u + I * C.d ρ * u) ≤ v.1 u := by
  by_cases hu : u = 0
  · simp [hu]
  obtain ⟨err, hlo_101, heq⟩ := exists_quartic_duplication_matrix hL C v wed_100 hρ hr hdr E I _ (place_apply_eq_exp_neg_neg_log v hu)
  rw [← valuation_nat_mul_eq v wed_100.1, heq]
  apply v.1.map_add_le _ hlo_101.le
  rw [map_mul, map_mul, hr, mul_one]
  calc v.1 _ * v.1 u ≤ 1 * v.1 u := by
        gcongr; simpa using place_apply_int_cast_le_one v (E * -log (v.1 u) + e * I)
    _ = v.1 u := one_mul _

private lemma valuation_deriv_local_bound (hL : number_field_extension_condition_21) (C : FixedPairDecomposition Ω) (v : Place_1 Ω) {b : Alg_100} {e : ℕ}
    (wed_100 : C.Over v b e)
    {ρ r : Ω} (hρ : ρ = (C.t - algebraMap Alg_100 Ω b) * r) (hr : v.1 r = 1) (hdr : v.1 (C.d r) ≤ 1)
    (I : ℕ) (u : Ω) (hu : v.1 u = exp (I : ℤ)) : v.1 (e * ρ * C.d u + I * C.d ρ * u) < v.1 u := by
  obtain ⟨err, hlo_101, heq⟩ := exists_quartic_duplication_matrix hL C v wed_100 hρ hr hdr e I (-I) (by rw [neg_neg]; exact hu)
  have h0 : ((e : ℤ) * -(I : ℤ) + e * I : ℤ) = 0 := by ring
  rw [h0, Int.cast_zero, zero_mul, zero_mul, zero_add] at heq
  rw [← valuation_nat_mul_eq v wed_100.1, heq]
  exact hlo_101

private lemma local_derivative_bound_of_unit (hL : number_field_extension_condition_21) (C : FixedPairDecomposition Ω) (v : Place_1 Ω) {b : Alg_100} {e : ℕ}
    (wed_100 : C.Over v b e)
    {ρ r : Ω} (hρ : ρ = (C.t - algebraMap Alg_100 Ω b) * r) (hr : v.1 r = 1) (hdr : v.1 (C.d r) ≤ 1)
    (E I : ℕ) (hI : 0 < I) (u : Ω) (hu1 : v.1 u ≤ 1) : v.1 (E * ρ * C.d u + I * C.d ρ * u) =
        v.1 u := by
  by_cases hu : u = 0
  · simp [hu]
  obtain ⟨err, hlo_101, heq⟩ := exists_quartic_duplication_matrix hL C v wed_100 hρ hr hdr E I _ (place_apply_eq_exp_neg_neg_log v hu)
  have hj : 0 ≤ -log (v.1 u) := by
    have h : exp (log (v.1 u)) ≤ exp 0 := by
      rw [exp_log (show v.1 u ≠ 0 by simpa using hu), exp_zero]; exact hu1
    rw [exp_le_exp] at h; omega
  have hc : (E * -log (v.1 u) + e * I : ℤ) ≠ 0 := by
    have : (0 : ℤ) < e * I := by have := wed_100.1; positivity
    have : (0 : ℤ) ≤ E * -log (v.1 u) := by positivity
    omega
  have h_loc_3471 : v.1 (((E * -log (v.1 u) + e * I : ℤ) : Ω) * r * u) = v.1 u := by
    rw [map_mul, map_mul, hr, val_int_cast v hc, one_mul, one_mul]
  rw [← valuation_nat_mul_eq v wed_100.1, heq, v.1.map_add_eq_of_lt_left (by rw [h_loc_3471]; exact hlo_101), h_loc_3471]

private lemma valuation_foldl_le {α : Type} (v : Place_1 Ω) (f : Ω → α → Ω) (L : List α)
    (hf : ∀ p ∈ L, ∀ u, v.1 (f u p) ≤ v.1 u) (w : Ω) : v.1 (L.foldl f w) ≤ v.1 w := by
  induction L generalizing w with
  | nil => simp
  | cons p L ih =>
    rw [List.foldl_cons]
    exact (ih (fun q hq => hf q (List.mem_cons_of_mem _ hq)) _).trans (hf p (by simp) _)

private lemma valuation_foldl_eq {α : Type} (v : Place_1 Ω) (f : Ω → α → Ω) (L : List α)
    (hf : ∀ p ∈ L, ∀ u, v.1 u ≤ 1 → v.1 (f u p) = v.1 u) (w : Ω) (hw : v.1 w ≤ 1) :
    v.1 (L.foldl f w) = v.1 w := by
  induction L generalizing w with
  | nil => simp
  | cons p L ih =>
    have h := hf p (by simp) w hw
    rw [List.foldl_cons, ih (fun q hq => hf q (List.mem_cons_of_mem _ hq)) _ (h ▸ hw), h]

private lemma valuation_foldl_range_le (v : Place_1 Ω) (f : Ω → ℕ × ℕ → Ω) (E : ℕ)
    (hf : ∀ (I : ℕ) u, 0 < I → v.1 u ≤ exp (I : ℤ) → v.1 (f u (E, I)) ≤ exp ((I : ℤ) - 1))
    (M : ℕ) (u : Ω) (h : v.1 u ≤ exp (M : ℤ)) :
    v.1 (((List.range M).map fun i => (E, M - i)).foldl f u) ≤ 1 := by
  induction M generalizing u with
  | zero => simpa using h
  | succ M ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.foldl_cons]
    have hc : ((fun i => (E, M + 1 - i)) ∘ Nat.succ) = fun i => (E, M - i) := by
      funext i; simp [Function.comp, Nat.add_sub_add_right]
    rw [hc]
    apply ih
    simpa using hf (M + 1) u (by omega) (by exact_mod_cast h)

theorem intermediate_field_height_of_extension : valuation_control_of_derivative_estimate := by
  intro hL Ω _ _ C v b e N M R w wed_100 heN hR hR'
  obtain ⟨R₁, rfl⟩ : ∃ R₁, R = (X - Polynomial.C b) * R₁ :=
    ⟨_, (mul_divByMonic_eq_iff_isRoot.2 hR).symm⟩
  have hR₁ : R₁.eval b ≠ 0 := by simpa [derivative_mul] using hR'
  set τ := C.t - algebraMap Alg_100 Ω b with hτ
  have h_loc_12933 : v.1 τ < 1 := by
    rw [wed_100.2, ← exp_zero, exp_lt_exp]; have := wed_100.1; omega
  have ht : v.1 C.t ≤ 1 := by
    have : C.t = τ + algebraMap Alg_100 Ω b := by simp [hτ]
    rw [this]; exact v.1.map_add_le h_loc_12933.le (valuation_algebraic_number_le_one v b)
  have hρ : aeval C.t ((X - Polynomial.C b) * R₁) = τ * aeval C.t R₁ := by simp [hτ]
  have hr : v.1 (aeval C.t R₁) = 1 := by
    obtain ⟨Q, hQ⟩ : ∃ Q, R₁ - Polynomial.C (R₁.eval b) = (X - Polynomial.C b) * Q :=
      ⟨_, (mul_divByMonic_eq_iff_isRoot.2 (by simp)).symm⟩
    have h1 : aeval C.t R₁ = algebraMap Alg_100 Ω (R₁.eval b) + τ * aeval C.t Q := by
      have := congrArg (aeval C.t) hQ
      simp only [map_sub, map_mul, aeval_C, aeval_X] at this
      rw [← hτ] at this
      rw [← this]; ring
    rw [h1, v.1.map_add_eq_of_lt_left, v.2.2 _ hR₁]
    rw [v.2.2 _ hR₁, map_mul]
    calc v.1 τ * v.1 (aeval C.t Q) ≤ v.1 τ * 1 := by gcongr; exact valuation_aeval_le_pow_total_degree_1 v ht Q
      _ < 1 := by rw [mul_one]; exact h_loc_12933
  have hdr : v.1 (C.d (aeval C.t R₁)) ≤ 1 := by
    rw [Derivation.map_aeval, C.degree_eq_one, smul_eq_mul, mul_one]
    exact valuation_aeval_le_pow_total_degree_1 v ht _
  unfold FixedPairDecomposition.map_coefficients_of_algebra_compatibility
  rw [hρ]
  constructor
  · intro hw
    obtain ⟨A, B, hAB⟩ := List.mem_iff_append.1
        (List.mem_range.2 (show e - 1 < N by have := wed_100.1; omega))
    rw [hAB, List.flatMap_append, List.flatMap_cons, List.foldl_append, List.foldl_append]
    refine (valuation_foldl_le v _ _ (fun (p : ℕ × ℕ) _ u => witt_level_representation_bound hL C v wed_100 rfl hr hdr p.1 p.2 u)
        _).trans ?_
    apply valuation_foldl_range_le v _ _ _ M _ ((valuation_foldl_le v _ _
        (fun (p : ℕ × ℕ) _ u => witt_level_representation_bound hL C v wed_100 rfl hr hdr p.1 p.2 u) _).trans hw)
    intro I u hI hu
    rw [show e - 1 + 1 = e by have := wed_100.1; omega]
    rcases hu.lt_or_eq with hlt | heq
    · exact (witt_level_representation_bound hL C v wed_100 rfl hr hdr e I u).trans (le_exp_pred_of_lt hlt)
    · exact le_exp_pred_of_lt ((valuation_deriv_local_bound hL C v wed_100 rfl hr hdr I u heq).trans_eq heq)
  · intro hw
    apply valuation_foldl_eq v _ _ _ w hw
    intro p hp u hu
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨a, -, i, hi, rfl⟩ := hp
    exact local_derivative_bound_of_unit hL C v wed_100 rfl hr hdr _ _ (by simp; omega) u hu

end ExplicitBounds_1.NumberFieldPlaces_1
