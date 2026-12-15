import P.ExistsSymplecticActionWithShift_M15912

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.ArithmeticMatrixTheory

lemma periodic_integer_function_attains_max {α : Type} [LinearOrder α] (f : ℤ → α) {n : ℕ} (hn : 0 < n) (hf : ∀ a k, f (a + n * k) = f a) :
    ∃ a, ∀ b, f b ≤ f a := by
  obtain ⟨a, -, ha⟩ := (Finset.Icc (0 : ℤ) n).exists_max_image f ⟨0, by simp⟩
  refine ⟨a, fun b => ?_⟩
  rw [← Int.emod_add_mul_ediv b n, hf]
  exact ha _ (Finset.mem_Icc.2 ⟨Int.emod_nonneg _ (by omega), (Int.emod_lt_of_pos _ (by omega)).le⟩)

section
variable {A G : Type} [AddCommGroup A] [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
lemma mat_110 {a b : G} (h : a + a ≤ b + b) : a ≤ b := by
  by_contra! c
  exact (add_lt_add c c).not_ge h
structure ApproximateQuadraticForm (f : A → G) (ε : G) : Prop where
  pos : 0 ≤ ε
  even : ∀ a, f (-a) = f a
  up : ∀ P Q, f (P + Q) + f (P - Q) ≤ ε + (f P + f P + f Q + f Q)
  lo : ∀ P Q, f P + f P + f Q + f Q ≤ ε + (f (P + Q) + f (P - Q))
variable {f : A → G} {ε : G}
lemma ApproximateQuadraticForm.exi_106 (h : ApproximateQuadraticForm f ε) : ApproximateQuadraticForm (fun a => -f a) ε :=
  ⟨h.pos, fun a => by rw [h.even], fun P Q => by linear_combination (norm := (apply le_of_eq; module)) h.lo P Q, fun P Q => by linear_combination (norm := (apply le_of_eq; module)) h.up P Q⟩
lemma ApproximateQuadraticForm.exists_bounded_local_ideal_expansion (h : ApproximateQuadraticForm f ε) : f 0 ≤ ε := by
  have := h.lo 0 0
  rw [add_zero, sub_zero] at this
  exact mat_110 (by linear_combination (norm := (apply le_of_eq; module)) this + h.pos)
lemma ApproximateQuadraticForm.adjoint_eigenvector_criterion (h : ApproximateQuadraticForm f ε) {x : A} {n : ℕ} (hn : 0 < n) (p : ∀ a (k : ℤ), f (a + (n * k) • x) = f a) (k : ℤ) :
    f (k • x) ≤ ε := by
  obtain ⟨a, ha⟩ := periodic_integer_function_attains_max (fun k => f (k • x)) hn fun a k => by rw [add_smul, p]
  have h1 := h.lo (a • x) (a • x)
  rw [← add_smul, ← sub_smul] at h1
  exact (ha k).trans (mat_110 (by linear_combination (norm := (apply le_of_eq; module)) h1 + ha (a + a) + ha (a - a) + h.pos))
lemma ApproximateQuadraticForm.tor (h : ApproximateQuadraticForm f ε) {x : A} {n : ℕ} (hn : 0 < n) (p : ∀ a (k : ℤ), f (a + (n * k) • x) = f a) (P : A) :
    f (P + x) ≤ ε + ε + ε + f P := by
  obtain ⟨a, ha⟩ := periodic_integer_function_attains_max (fun k => f (P + k • x)) hn fun a k => by rw [add_smul, ← add_assoc, p]
  have h1 := h.lo (P + a • x) (a • x)
  rw [add_assoc P, ← add_smul, add_sub_cancel_right] at h1
  have h2 := h.exi_106.adjoint_eigenvector_criterion hn (fun a k => by rw [p]) a
  have h3 := ha 1
  rw [one_smul] at h3
  linear_combination (norm := (apply le_of_eq; module)) h1 + h2 + h2 + h3 + ha (a + a)
lemma ApproximateQuadraticForm.mul (h : ApproximateQuadraticForm f ε) (P : A) (n : ℕ) : f (n • P) ≤ (n ^ 2 + 1) • ε + n ^ 2 • f P := by
  have d : ∀ n : ℕ, f ((n + 1) • P) ≤ f (n • P) + (n + 1) • ε + (2 * n + 1) • f P := fun n => by
    induction n with
    | zero => rw [zero_add, one_smul, zero_smul]; linear_combination (norm := (apply le_of_eq; module)) h.exi_106.exists_bounded_local_ideal_expansion
    | succ n ih =>
      have := h.up ((n + 1) • P) P
      rw [← succ_nsmul, show (n + 1) • P - P = n • P by module] at this
      linear_combination (norm := (apply le_of_eq; module)) this + ih
  induction n with
  | zero => rw [zero_smul]; linear_combination (norm := (apply le_of_eq; module)) h.exists_bounded_local_ideal_expansion
  | succ n ih => linear_combination (norm := (apply le_of_eq; module)) d n + ih + nsmul_nonneg h.pos n
lemma ApproximateQuadraticForm.smooth_bilinear_compact_bound (h : ApproximateQuadraticForm f ε) (a b y : A) :
    f (a + b + y) - f (a + b - y) ≤ f (a + y) - f (a - y) + (f (b + y) - f (b - y)) + (ε + ε + ε) := by
  have h1 := h.lo (a + b + y) (a - b)
  have h2 := h.up (a + b - y) (a - b)
  have h3 := h.up (a + y) a
  have h4 := h.lo (a - y) a
  have h5 := h.up (b + y) b
  have abv_100 := h.lo (b - y) b
  rw [show a + b + y + (a - b) = a + y + a by module, show a + b + y - (a - b) = b + y + b by module] at h1
  rw [show a + b - y + (a - b) = a - y + a by module, show a + b - y - (a - b) = b - y + b by module] at h2
  rw [add_sub_cancel_left] at h3 h5
  rw [sub_sub_cancel_left, h.even] at h4 abv_100
  exact mat_110 (by linear_combination (norm := (apply le_of_eq; module)) h1 + h2 + h3 + h4 + h5 + abv_100)
lemma ApproximateQuadraticForm.pol_100 (h : ApproximateQuadraticForm f ε) {r : ℕ} (p : Fin r → A) {β : G} (h_ne_zero_720 : 0 ≤ β) (h1 : ∀ i, f (p i) ≤ β ∧ -f (p i) ≤ β)
    (h2 : ∀ i i', i ≠ i' → f (p i + p i') ≤ β ∧ -f (p i + p i') ≤ β) (n : ℕ) (m : Fin r → ℤ) (hm : ∑ i, |m i| ≤ n) :
    f (∑ i, m i • p i) ≤ (2 * (n ^ 2 + 1)) • (β + ε) := by
  have w := add_nonneg h_ne_zero_720 h.pos
  have e := h.pos
  have exi_122 : ∀ i i', f (p i + p i') - f (p i - p i') ≤ 6 • β + 3 • ε ∧ f (p i - p i') - f (p i + p i') ≤ 6 • β + 3 • ε := by
    intro i i'
    obtain ⟨a1, a2⟩ := h1 i
    obtain ⟨a3, le_one_sub_inv_mul⟩ := h1 i'
    have u := h.up (p i) (p i')
    have l := h.lo (p i) (p i')
    by_cases c : i = i'
    · subst c
      rw [sub_self] at u l ⊢
      exact ⟨by linear_combination (norm := (apply le_of_eq; module)) u + a1 + a1 + a1 + a1 + h.exi_106.exists_bounded_local_ideal_expansion + h.exi_106.exists_bounded_local_ideal_expansion + h_ne_zero_720 + h_ne_zero_720,
        by linear_combination (norm := (apply le_of_eq; module)) l + a2 + a2 + a2 + a2 + h.exists_bounded_local_ideal_expansion + h.exists_bounded_local_ideal_expansion + h_ne_zero_720 + h_ne_zero_720⟩
    · obtain ⟨iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := h2 i i' c
      exact ⟨by linear_combination (norm := (apply le_of_eq; module)) l + iterate_two_pow_le_ack + iterate_two_pow_le_ack + a2 + a2 + le_one_sub_inv_mul + le_one_sub_inv_mul + e + e, by linear_combination (norm := (apply le_of_eq; module)) u + iterate_ack_le_higher_ack + iterate_ack_le_higher_ack + a1 + a1 + a3 + a3 + e + e⟩
  have evr_100 : ∀ s t, (∃ i, s = p i ∨ s = -p i) → (∃ i, t = p i ∨ t = -p i) → f (s + t) - f (s - t) ≤ 6 • β + 3 • ε := by
    rintro _ _ ⟨i, rfl | rfl⟩ ⟨i', rfl | rfl⟩
    · exact (exi_122 i i').1
    · rw [← sub_eq_add_neg, sub_neg_eq_add]; exact (exi_122 i i').2
    · rw [show -p i + p i' = -(p i - p i') by module, show -p i - p i' = -(p i + p i') by module, h.even, h.even]
      exact (exi_122 i i').2
    · rw [show -p i + -p i' = -(p i + p i') by module, show -p i - -p i' = -(p i - p i') by module, h.even, h.even]
      exact (exi_122 i i').1
  suffices k : (∀ t, (∃ i, t = p i ∨ t = -p i) →
      f (∑ i, m i • p i + t) - f (∑ i, m i • p i - t) ≤ (6 * n) • (β + ε)) ∧
      f (∑ i, m i • p i) ≤ (2 * (n ^ 2 + 1)) • (β + ε) from k.2
  have z : ∀ n : ℕ, (∀ t, (∃ i, t = p i ∨ t = -p i) → f (0 + t) - f (0 - t) ≤ (6 * n) • (β + ε)) ∧
      f 0 ≤ (2 * (n ^ 2 + 1)) • (β + ε) := fun n =>
    ⟨fun t _ => by rw [zero_add, zero_sub, h.even, sub_self]; exact nsmul_nonneg w _,
      by linear_combination (norm := (apply le_of_eq; module)) h.exists_bounded_local_ideal_expansion + h_ne_zero_720 + nsmul_nonneg w (2 * n ^ 2 + 1)⟩
  induction n generalizing m with
  | zero =>
    have : ∀ i, m i = 0 := fun i => abs_nonpos_iff.1
      ((Finset.single_le_sum (f := fun i => |m i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans hm)
    simpa only [this, zero_smul, Finset.sum_const_zero] using z 0
  | succ n ih =>
    by_cases c : ∀ i, m i = 0
    · simpa only [c, zero_smul, Finset.sum_const_zero] using z (n + 1)
    obtain ⟨i, hi⟩ := not_forall.1 c
    obtain ⟨s, hs, s1⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ |m i - s| + 1 = |m i| := by
      rcases lt_or_gt_of_ne hi with c | c
      · exact ⟨-1, .inr rfl, by rw [abs_of_nonpos (by omega), abs_of_neg c]; ring⟩
      · exact ⟨1, .inl rfl, by rw [abs_of_nonneg (by omega), abs_of_pos c]; ring⟩
    obtain ⟨ist_101, ite_101⟩ := ih (Function.update m i (m i - s)) (by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hm ⊢
      rw [Function.update_self, Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
      push_cast at hm; omega)
    have ex : ∑ j, m j • p j = ∑ j, Function.update m i (m i - s) j • p j + s • p i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        Function.update_self, Finset.sum_congr (f := fun j => Function.update m i (m i - s) j • p j) rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
      module
    rw [ex]
    generalize ∑ j, Function.update m i (m i - s) j • p j = x at ist_101 ite_101
    have complex_transform : ∃ j, s • p i = p j ∨ s • p i = -p j := ⟨i, hs.imp (fun e => by simp [e]) fun e => by simp [e]⟩
    have sβ : f (s • p i) ≤ β := by
      obtain ⟨j, e | e⟩ := complex_transform <;> rw [e]
      exacts [(h1 j).1, (h.even _).trans_le (h1 j).1]
    generalize s • p i = y at complex_transform sβ
    exact ⟨fun t ht => by linear_combination (norm := (apply le_of_eq; module)) h.smooth_bilinear_compact_bound x y t + ist_101 t ht + evr_100 y t complex_transform ht,
      mat_110 (by linear_combination (norm := (apply le_of_eq; module)) h.up x y + ist_101 y complex_transform + ite_101 + ite_101 + sβ + sβ + e + nsmul_nonneg w (2 * n + 2))⟩
end

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
open Classical in
def eta_100 (a : Γ) : Additive Γˣ := if h : a = 0 then 0 else Additive.ofMul (Units.mk0 a h)
lemma multiplier_le_cubic {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 a ≤ eta_100 b ↔ a ≤ b := by
  rw [eta_100, eta_100, dif_neg ha, dif_neg hb]; rfl
lemma val_131 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 (a * b) = eta_100 a + eta_100 b := by
  rw [eta_100, eta_100, eta_100, dif_neg ha, dif_neg hb, dif_neg (mul_ne_zero ha hb), ← ofMul_mul]; congr 1; ext; simp
lemma multiplier_one : eta_100 (1 : Γ) = 0 := by rw [eta_100, dif_neg one_ne_zero]; simp
lemma matrix_bounds_of_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : eta_100 (a ^ n) = n • eta_100 a := by
  induction n with
  | zero => simp [multiplier_one]
  | succ n ih => rw [pow_succ, val_131 (pow_ne_zero _ ha) ha, ih, succ_nsmul]
end

theorem trdeg_of_independent_coordinate_polynomials : galois_equivariant_correspondence_growth.monomial_parameter_count_condition := by
  refine ⟨6, fun 𝔸 Λ Γ _ _ _ j H K lam φ ψ S h0 => ?_⟩
  have diagonal_exponent_le_add_one : ∀ a b m, b = a + j m → φ b ≤ ψ a := fun a b m e => e ▸ S.le a m
  have term_le_of_neg_translate : ∀ a b m, b = -(a + j m) → φ b ≤ ψ a := fun a b m e => by rw [e, S.even]; exact S.le a m
  have eve_101 : ∀ a m, ψ (a + j m) = ψ a := fun a m => le_antisymm
    (by obtain ⟨k, hk⟩ := S.ex (a + j m); rw [← hk]; exact diagonal_exponent_le_add_one _ _ (m + k) (by rw [map_add, add_assoc]))
    (by obtain ⟨k, hk⟩ := S.ex a; rw [← hk]; exact diagonal_exponent_le_add_one _ _ (k - m) (by rw [map_sub]; abel))
  have ev : ∀ a, ψ (-a) ≤ ψ a := fun a => by
    obtain ⟨k, hk⟩ := S.ex (-a); rw [← hk]; exact term_le_of_neg_translate _ _ (-k) (by rw [map_neg]; abel)
  have K0 : K ≠ 0 := (zero_lt_one.trans_le S.one.1).ne'
  have analytic_at_of_local_condition : lam ≠ 0 := (zero_lt_one.trans_le S.one.2).ne'
  have c0 := mul_ne_zero K0 analytic_at_of_local_condition
  have kl : K * (lam * lam) ≤ K * lam * (K * lam) := by
    rw [mul_assoc]; exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (le_mul_of_one_le_left' S.one.1))
  have up : ∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ K * lam * (K * lam) * (ψ P * ψ P * ψ Q * ψ Q) := fun P Q => by
    obtain ⟨a, ha⟩ := S.ex (P + Q)
    obtain ⟨b, hb⟩ := S.ex (P - Q)
    obtain ⟨c, hc⟩ := S.cls (a + b)
    obtain ⟨d, hd⟩ := S.cls 0
    obtain ⟨m, hm⟩ := S.riemann_theta_addition (P + Q + j a) (P - Q + j b) (j (a + b + (2 : ℤ) • c)) (j (0 + (2 : ℤ) • d))
      (-P - j (a + b + c + d)) (by simp only [map_add, map_zsmul, map_zero]; module)
    rw [ha, hb] at hm
    have e := mul_le_mul' (mul_le_mul' (mul_le_mul'
      (diagonal_exponent_le_add_one Q (P + Q + j a + (-P - j (a + b + c + d)) + H • j m) (H • m - b - c - d) (by
        simp only [map_add, map_sub, map_zsmul]; module))
      (term_le_of_neg_translate Q (P - Q + j b + (-P - j (a + b + c + d)) + H • j m) (a + c + d - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module)))
      (term_le_of_neg_translate P (j (a + b + (2 : ℤ) • c) + (-P - j (a + b + c + d)) + H • j m) (d - c - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module)))
      (term_le_of_neg_translate P (j (0 + (2 : ℤ) • d) + (-P - j (a + b + c + d)) + H • j m) (a + b + c - d - H • m) (by
        simp only [map_add, map_sub, map_zsmul, map_zero]; module))
    calc _ ≤ ψ (P + Q) * ψ (P - Q) * ((lam * _) * (lam * _)) := le_mul_of_one_le_right' (one_le_mul hc hd)
      _ = lam * lam * (ψ (P + Q) * ψ (P - Q) * φ (j (a + b + (2 : ℤ) • c)) * φ (j (0 + (2 : ℤ) • d))) := by ac_rfl
      _ ≤ lam * lam * (K * (ψ Q * ψ Q * ψ P * ψ P)) := mul_le_mul' le_rfl (hm.trans (mul_le_mul' le_rfl e))
      _ = K * (lam * lam) * (ψ P * ψ P * ψ Q * ψ Q) := by ac_rfl
      _ ≤ _ := mul_le_mul' kl le_rfl
  have lo : ∀ P Q, ψ P * ψ P * ψ Q * ψ Q ≤ K * lam * (K * lam) * (ψ (P + Q) * ψ (P - Q)) := fun P Q => by
    obtain ⟨a, ha⟩ := S.ex P
    obtain ⟨b, hb⟩ := S.ex Q
    obtain ⟨m, hm⟩ := S.riemann_theta_addition (P + j a) (P + j a) (Q + j b) (-(Q + j b)) (-(P + j a)) (by module)
    rw [S.even, ha, hb] at hm
    have z := (diagonal_exponent_le_add_one 0 (P + j a + -(P + j a) + H • j m) (H • m) (by rw [map_zsmul]; module)).trans S.up
    have e := mul_le_mul' (mul_le_mul' (mul_le_mul' z z)
      (term_le_of_neg_translate (P - Q) (Q + j b + -(P + j a) + H • j m) (a - b - H • m) (by simp only [map_sub, map_zsmul]; module)))
      (term_le_of_neg_translate (P + Q) (-(Q + j b) + -(P + j a) + H • j m) (a + b - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module))
    calc _ ≤ K * (lam * lam * ψ (P - Q) * ψ (P + Q)) := hm.trans (mul_le_mul' le_rfl e)
      _ = K * (lam * lam) * (ψ (P + Q) * ψ (P - Q)) := by ac_rfl
      _ ≤ _ := mul_le_mul' kl le_rfl
  have c1 : 1 ≤ K * lam := one_le_mul S.one.1 S.one.2
  simp only [mul_assoc _ K lam]
  generalize K * lam = c at c0 c1 up lo
  have cp : 0 ≤ eta_100 c := multiplier_one (Γ := Γ) ▸ (multiplier_le_cubic one_ne_zero c0).2 c1
  have Q : ApproximateQuadraticForm (fun a => eta_100 (ψ a)) (eta_100 c + eta_100 c) := ⟨add_nonneg cp cp,
    fun a => congrArg eta_100 (le_antisymm (ev a) (by simpa using ev (-a))),
    fun P Q => by simpa [val_131, h0, c0] using (multiplier_le_cubic (by simp [h0]) (by simp [h0, c0])).2 (up P Q),
    fun P Q => by simpa [val_131, h0, c0] using (multiplier_le_cubic (by simp [h0]) (by simp [h0, c0])).2 (lo P Q)⟩
  have valuation_extension_of_approximation : c * c ≤ c ^ 6 := by rw [← sq]; exact pow_le_pow_right₀ c1 (by norm_num)
  have sq' : ∀ a b : Γ, (a * b) ^ 2 = a * a * b * b := fun a b => by rw [sq]; ac_rfl
  refine ⟨fun P Q => ⟨sq' _ _ ▸ (up P Q).trans (mul_le_mul' valuation_extension_of_approximation le_rfl), sq' _ _ ▸ (lo P Q).trans (mul_le_mul' valuation_extension_of_approximation le_rfl)⟩,
    fun P x n hn ⟨m, hm⟩ => ?_, fun P n => ⟨?_, ?_⟩, fun r p B m n vector_submodule_of_matrix h1 h2 hm => ?_⟩
  · rw [← multiplier_le_cubic (h0 _) (by simp [h0, c0]), val_131 (by simp [c0]) (h0 _), matrix_bounds_of_pow c0]
    have := Q.tor hn (x := x) (fun a k => by
      rw [mul_comm, mul_smul, natCast_zsmul, ← hm, ← map_zsmul, eve_101]) P
    linear_combination (norm := (apply le_of_eq; module)) this
  · rw [← multiplier_le_cubic (by simp [h0]) (by simp [h0, c0]), val_131 (by simp [c0]) (h0 _), matrix_bounds_of_pow c0, matrix_bounds_of_pow (h0 _)]
    linear_combination (norm := (apply le_of_eq; module)) Q.exi_106.mul P n + nsmul_nonneg cp (4 * (n ^ 2 + 1))
  · rw [← multiplier_le_cubic (h0 _) (by simp [h0, c0]), val_131 (by simp [c0]) (by simp [h0]), matrix_bounds_of_pow c0, matrix_bounds_of_pow (h0 _)]
    linear_combination (norm := (apply le_of_eq; module)) Q.mul P n + nsmul_nonneg cp (4 * (n ^ 2 + 1))
  · have constantZero_1 : B ≠ 0 := (zero_lt_one.trans_le vector_submodule_of_matrix).ne'
    have bp : 0 ≤ eta_100 B := multiplier_one (Γ := Γ) ▸ (multiplier_le_cubic one_ne_zero constantZero_1).2 vector_submodule_of_matrix
    have t : ∀ a, ψ a ≤ B ∧ 1 ≤ B * ψ a → eta_100 (ψ a) ≤ eta_100 B ∧ -eta_100 (ψ a) ≤ eta_100 B := fun a h => by
      have := (multiplier_le_cubic one_ne_zero (mul_ne_zero constantZero_1 (h0 a))).2 h.2
      rw [multiplier_one, val_131 constantZero_1 (h0 a)] at this
      exact ⟨(multiplier_le_cubic (h0 a) constantZero_1).2 h.1, by linear_combination (norm := (apply le_of_eq; module)) this⟩
    have eval_eq_zero_of_aeval_eq_zero_of_indep := mul_ne_zero constantZero_1 c0
    constructor
    · rw [← multiplier_le_cubic (h0 _) (pow_ne_zero _ eval_eq_zero_of_aeval_eq_zero_of_indep), matrix_bounds_of_pow eval_eq_zero_of_aeval_eq_zero_of_indep, val_131 constantZero_1 c0]
      linear_combination (norm := (apply le_of_eq; module)) Q.pol_100 p bp (fun i => t _ (h1 i)) (fun i i' c => t _ (h2 i i' c)) n m hm +
        nsmul_nonneg cp (2 * (n ^ 2 + 1)) + nsmul_nonneg bp (4 * (n ^ 2 + 1))
    · rw [← multiplier_le_cubic one_ne_zero (mul_ne_zero (pow_ne_zero _ eval_eq_zero_of_aeval_eq_zero_of_indep) (h0 _)), multiplier_one, val_131 (pow_ne_zero _ eval_eq_zero_of_aeval_eq_zero_of_indep) (h0 _),
        matrix_bounds_of_pow eval_eq_zero_of_aeval_eq_zero_of_indep, val_131 constantZero_1 c0]
      have := Q.exi_106.pol_100 p bp (fun i => by simpa using (t _ (h1 i)).symm)
        (fun i i' c => by simpa using (t _ (h2 i i' c)).symm) n m hm
      linear_combination (norm := (apply le_of_eq; module)) this + nsmul_nonneg cp (2 * (n ^ 2 + 1)) + nsmul_nonneg bp (4 * (n ^ 2 + 1))

end is_admissible_matrix.ArithmeticMatrixTheory
