import P.Bounded_M51105

namespace w_arith.V.EffectiveForm_1.Num_100

variable {G G' : ℕ → ℕ}

theorem add_two_le_majorant_1 (h : w_arith.V.EffectiveForm_1.Num_100 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (h.2 b)

theorem weight_lt_of_boundary_bound (h : w_arith.V.EffectiveForm_1.Num_100 G) (b : ℕ) : b < G b := by
  have := h.add_two_le_majorant_1 b
  omega

theorem lem_100 (h : w_arith.V.EffectiveForm_1.Num_100 G) (b : ℕ) : b ≤ G b := (h.weight_lt_of_boundary_bound b).le

theorem add_le_iterate_succ_of_le_iterate_2 (h : w_arith.V.EffectiveForm_1.Num_100 G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := h.weight_lt_of_boundary_bound (G^[i] b)
    omega

theorem le_iterate_of_growth (h : w_arith.V.EffectiveForm_1.Num_100 G) (i b : ℕ) : b ≤ G^[i] b :=
  (Nat.le_add_right b i).trans (h.add_le_iterate_succ_of_le_iterate_2 i b)

theorem iterate_le_size_add_mul (h : w_arith.V.EffectiveForm_1.Num_100 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (hb.trans (h.le_iterate_of_growth k b'))

theorem up (h : w_arith.V.EffectiveForm_1.Num_100 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (h.iterate_le_size_add_mul hij le_rfl)

theorem pow_le_iterate_succ_of_prime_power_window (h : w_arith.V.EffectiveForm_1.Num_100 G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2)
    (hy : y ≤ G^[i] b + 2) : x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  calc x ^ y ≤ (G^[i] b + 2) ^ (G^[i] b + 2) :=
        (Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)
    _ ≤ G (G^[i] b) := h.2 _

theorem pow_le_span_bounded_monomials (h : w_arith.V.EffectiveForm_1.Num_100 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b :=
  h.pow_le_iterate_succ_of_prime_power_window (by omega) (by omega)

theorem two_pow_succ_le_of_scale_separation (h : w_arith.V.EffectiveForm_1.Num_100 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    2 ^ x ≤ G^[i + 1] b :=
  h.pow_le_iterate_succ_of_prime_power_window (by omega) (by omega)

theorem mat_101 (h : w_arith.V.EffectiveForm_1.Num_100 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b :=
  calc x * y ≤ (G^[i] b + 2) ^ 2 := by nlinarith [Nat.mul_le_mul hx hy]
    _ ≤ G^[i + 1] b := h.pow_le_iterate_succ_of_prime_power_window        le_rfl (by omega)

theorem lev_100 (h : w_arith.V.EffectiveForm_1.Num_100 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b :=
  calc x + y ≤ (G^[i] b + 2) ^ 2 := by nlinarith
    _ ≤ G^[i + 1] b := h.pow_le_iterate_succ_of_prime_power_window        le_rfl (by omega)

theorem factorial_mul_exp_pow_le (h : w_arith.V.EffectiveForm_1.Num_100 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (h.pow_le_span_bounded_monomials hx hx)

theorem apply_le_iterate_succ (h : w_arith.V.EffectiveForm_1.Num_100 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.1 hx

theorem iterate_le_iterate_add_1 (h : w_arith.V.EffectiveForm_1.Num_100 G) (k : ℕ) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G^[k] x ≤ G^[k + i] b := by
  rw [Function.iterate_add_apply]
  exact h.iterate_le_size_add_mul le_rfl hx

theorem thousand_le_majorant (h : w_arith.V.EffectiveForm_1.Num_100 G) (b : ℕ) : 1000 ≤ G^[2] b := by
  have h₁ : 4 ≤ G^[1] b := h.pow_le_iterate_succ_of_prime_power_window (i := 0) (x := 2) (y := 2) (by omega) (by omega)
  exact le_trans (by norm_num) (h.pow_le_iterate_succ_of_prime_power_window (x := 6) (y := 6) (by omega) (by omega))

theorem third_iterate_lower_bound (h : w_arith.V.EffectiveForm_1.Num_100 G) (b : ℕ) : 10 ^ 9 ≤ G^[3] b :=
  h.pow_le_span_bounded_monomials ((show 10 ≤ 1000 by norm_num).trans (h.thousand_le_majorant b))
    ((show 9 ≤ 1000 by norm_num).trans (h.thousand_le_majorant b))

theorem iterate (h : w_arith.V.EffectiveForm_1.Num_100 G) {i : ℕ} (hi : 0 < i) : w_arith.V.EffectiveForm_1.Num_100 G^[i] :=
  ⟨h.1.iterate i, fun b ↦ (h.2 b).trans (h.iterate_le_size_add_mul (i := 1) hi le_rfl)⟩

theorem iterate_le_jump_2 (h : w_arith.V.EffectiveForm_1.Num_100 G) {n b : ℕ} (hn : n ≤ G^[99] b) :
    G^[n] b ≤ w_arith.V.EffectiveForm_1.jump_1 G b :=
  h.iterate_le_size_add_mul hn le_rfl

theorem iterate_pow_le_jump (h : w_arith.V.EffectiveForm_1.Num_100 G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) :
    G^[99 ^ i] b ≤ w_arith.V.EffectiveForm_1.jump_1 G b :=
  h.iterate_le_jump_2 <| h.up (h.pow_le_span_bounded_monomials ((show 99 ≤ 1000 by norm_num).trans (h.thousand_le_majorant b))
    ((hi.trans (by norm_num)).trans (h.thousand_le_majorant b))) (by norm_num)

theorem le_jump_of_two_iterate_bounds (h : w_arith.V.EffectiveForm_1.Num_100 G) (b : ℕ) : G b ≤ w_arith.V.EffectiveForm_1.jump_1 G b :=
  h.iterate_pow_le_jump (i := 0) (by norm_num) b

protected theorem jump_1 (h : w_arith.V.EffectiveForm_1.Num_100 G) : w_arith.V.EffectiveForm_1.Num_100 (w_arith.V.EffectiveForm_1.jump_1 G) :=
  ⟨fun _ _ hb ↦ h.iterate_le_size_add_mul (h.iterate_le_size_add_mul le_rfl hb) hb, fun b ↦ (h.2 b).trans (h.le_jump_of_two_iterate_bounds b)⟩

theorem prime_power_window_iterate_jump_1 (h : w_arith.V.EffectiveForm_1.Num_100 G) (i : ℕ) : w_arith.V.EffectiveForm_1.Num_100 (w_arith.V.EffectiveForm_1.jump_1^[i] G) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.jump_1

theorem iterate_jump_le_add (h : w_arith.V.EffectiveForm_1.Num_100 G) (i j b : ℕ) :
    w_arith.V.EffectiveForm_1.jump_1^[i] G b ≤ w_arith.V.EffectiveForm_1.jump_1^[i + j] G b := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans ((h.prime_power_window_iterate_jump_1 _).le_jump_of_two_iterate_bounds b)

theorem le_iterate_of_step_le_iterate (h : w_arith.V.EffectiveForm_1.Num_100 G) (k : ℕ) {i b n : ℕ} {x : ℕ → ℕ} (h₀ : x 0 ≤ G^[i] b)
    (hx : ∀ j < n, x (j + 1) ≤ G^[k] (x j)) : x n ≤ G^[k * n + i] b := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    refine h.up ((hx n n.lt_add_one).trans
      (h.iterate_le_iterate_add_1 k (ih fun j hj ↦ hx j (by omega)))) ?_
    rw [Nat.mul_succ]
    omega

theorem iterate_le_jump_1 (h : w_arith.V.EffectiveForm_1.Num_100 G) {b n : ℕ} {x : ℕ → ℕ} (hn : n ≤ G^[97] b)
    (h₀ : x 0 ≤ G^[99] b) (hx : ∀ j < n, x (j + 1) ≤ G^[99] (x j)) :
    G^[99] (x n) ≤ w_arith.V.EffectiveForm_1.jump_1 G b := by
  refine (h.iterate_le_iterate_add_1 99 (h.le_iterate_of_step_le_iterate 99 h₀ hx)).trans (h.iterate_le_jump_2 ?_)
  have h_loc_8387 (j : ℕ) (hj : 2 ≤ j) : 99 ≤ G^[j] b :=
    h.up ((show 99 ≤ 1000 by norm_num).trans (h.thousand_le_majorant b)) hj
  have h₁ : n + 2 ≤ G^[98] b := h.lev_100 hn ((by norm_num : 2 ≤ 99).trans (h_loc_8387 97 (by norm_num)))
  have h₂ : 99 * (n + 2) ≤ G^[99] b := h.mat_101 (h_loc_8387 98 (by norm_num)) h₁
  omega

theorem lift_iterate_of_prime_power_window (h : w_arith.V.EffectiveForm_1.Num_100 G) (i : ℕ) (hG : ∀ b, G^[99 ^ (i + 1)] b ≤ G' b) :
    w_arith.V.EffectiveForm_1.Lift G^[99 ^ i] G' :=
  ⟨h.iterate (by positivity), fun b ↦ by rw [← Function.iterate_mul, ← pow_succ]; exact hG b⟩

theorem polynomial_cost_le_iterate (h : w_arith.V.EffectiveForm_1.Num_100 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[99 ^ i] b ≤ G^[99 ^ j] b :=
  h.iterate_le_size_add_mul (Nat.pow_le_pow_right (by norm_num) hij) le_rfl

theorem stable_lift_family_succ {P : (ℕ → ℕ) → Prop} (h : w_arith.V.EffectiveForm_1.Num_100 G) (i : ℕ)
    (hP : ∀ G', w_arith.V.EffectiveForm_1.Lift G^[99 ^ i] G' → P G') : w_arith.V.EffectiveForm_1.StableLiftFamily G^[99 ^ (i + 1)] P :=
  fun _ h' ↦ hP _ (h.lift_iterate_of_prime_power_window i h')

theorem stable_lift_of_theta_locus {P : (ℕ → ℕ) → Prop} (h : w_arith.V.EffectiveForm_1.Num_100 G)
    (hP : ∀ G', w_arith.V.EffectiveForm_1.theta_locus_at 1 G^[99 ^ 0] G' → P G') :
    w_arith.V.EffectiveForm_1.StableLiftFamily (w_arith.V.EffectiveForm_1.jump_1 G)^[99 ^ 0] P :=
  fun _ h' ↦ hP _ ⟨h, h'⟩

end w_arith.V.EffectiveForm_1.Num_100

namespace w_arith.V.EffectiveForm_1.StableLiftFamily

variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem «at» {i : ℕ} (h : w_arith.V.EffectiveForm_1.StableLiftFamily G^[99 ^ i] P) (hG : w_arith.V.EffectiveForm_1.Num_100 G) (j : ℕ)
    (hij : i ≤ j := by norm_num) : P G^[99 ^ j] :=
  h _ (hG.polynomial_cost_le_iterate hij)

theorem next {i : ℕ} (h : w_arith.V.EffectiveForm_1.StableLiftFamily G^[99 ^ i] P) (hG : w_arith.V.EffectiveForm_1.Num_100 G)
    (hi : i ≤ 99 := by norm_num) : w_arith.V.EffectiveForm_1.StableLiftFamily (w_arith.V.EffectiveForm_1.jump_1 G)^[99 ^ 0] P :=
  fun _ h' ↦ h _ fun b ↦ (hG.iterate_pow_le_jump hi b).trans (by simpa using h' b)

end w_arith.V.EffectiveForm_1.StableLiftFamily

namespace w_arith.V.EffectiveForm_1.Lift

variable {G G' : ℕ → ℕ}

theorem le (h : w_arith.V.EffectiveForm_1.Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b :=
  (h.1.up hx hi).trans (h.2 b)

theorem apply_le_iterate_succ (h : w_arith.V.EffectiveForm_1.Lift G G') (b : ℕ) : G b ≤ G' b :=
  h.le (i := 1) le_rfl (by norm_num)

end w_arith.V.EffectiveForm_1.Lift

namespace w_arith.V.EffectiveForm_1.theta_locus_at

variable {G G' : ℕ → ℕ}

theorem lift_of_theta_locus {i : ℕ} (h : w_arith.V.EffectiveForm_1.theta_locus_at (i + 1) G G') : w_arith.V.EffectiveForm_1.Lift G G' :=
  ⟨h.1, fun b ↦ (h.1.iterate_pow_le_jump (i := 1) (by norm_num) b).trans
    ((h.1.iterate_jump_le_add 1 i b).trans (by rw [Nat.add_comm]; exact h.2 b))⟩

end w_arith.V.EffectiveForm_1.theta_locus_at

namespace ExplicitBounds_1.ArithmeticPolynomials

theorem bombieri_lang_height_bound_7 : w_arith.V.EffectiveForm_1.iterate_and_jump_growth_laws := fun _ h ↦
  ⟨h.weight_lt_of_boundary_bound, fun i ↦ h.iterate i.succ_pos, h.jump_1, fun _ _ _ _ ↦ h.iterate_le_size_add_mul,
    fun _ _ _ _ hx hy ↦ ⟨h.lev_100 hx hy, h.mat_101 hx hy, h.pow_le_span_bounded_monomials hx hy, h.two_pow_succ_le_of_scale_separation hx,
      h.factorial_mul_exp_pow_le hx, h.apply_le_iterate_succ hx⟩,
    h.third_iterate_lower_bound, fun _ _ _ ↦ h.iterate_le_jump_1, fun i _ hij ↦ h.lift_iterate_of_prime_power_window i (h.polynomial_cost_le_iterate hij),
    fun _ hi ↦ h.iterate_pow_le_jump hi, fun i j ↦ ⟨h, h.iterate_jump_le_add i j⟩,
    fun _ _ hj ↦ ⟨hj.lift_of_theta_locus, h.jump_1, hj.2⟩⟩

private theorem computable_parametric_iterate {G f g : ℕ → ℕ} (hG : Computable G) (hf : Computable f)
    (hg : Computable g) : Computable fun b ↦ G^[f b] (g b) :=
  (Computable.nat_rec hf hg (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun b ↦ by
    induction f b <;> simp [*, -Function.iterate_succ, Function.iterate_succ']

theorem effective_form_bombieri_lang_height : w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture := fun _ hG ↦
  computable_parametric_iterate hG (computable_parametric_iterate hG (Computable.const 99) Computable.id) Computable.id

end ExplicitBounds_1.ArithmeticPolynomials
