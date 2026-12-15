module
public import P.WeierstrassCurveOfJParameter_M49856

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve
open scoped Classical

variable {K : Type} [Field K] {W : WeierstrassCurve K}

private lemma eq_or_eq_neg_of_x_eq {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  apply Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
  cases P with
  | zero => exact (hP rfl).elim
  | some x y hxy =>
    cases Q with
    | zero => exact (hQ rfl).elim
    | some x' y' h' =>
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h
      simp [h]

private lemma x_rep_neg (P : W.toAffine.Point) : (-P).xRep 0 = P.xRep 0 := by
  rw [Affine.Point.xRep_neg]

private lemma eq_zero_of_small_torsion {G : Type} [AddCommGroup G] {p k : ℕ} (hp : p.Prime)
    (h5 : 5 ≤ p) (hk : k = 2 ∨ k = 3) {R : G} (hR : p • R = 0) (h_loc_23798 : k • R = 0) : R = 0 := by
  by_contra h
  have := Fact.mk hp
  have ho : addOrderOf R = p := addOrderOf_eq_prime hR h
  have hd := addOrderOf_dvd_of_nsmul_eq_zero h_loc_23798
  rw [ho] at hd
  have := Nat.le_of_dvd (by omega) hd
  omega

private lemma nsmul_eq_zero_of_dvd {G : Type} [AddCommGroup G] {p n : ℕ} {P : G}
    (hP : p • P = 0) (h : p ∣ n) : n • P = 0 :=
  addOrderOf_dvd_iff_nsmul_eq_zero.mp ((addOrderOf_dvd_of_nsmul_eq_zero hP).trans h)

private lemma prime_not_dvd_norm_coordinates {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (h : a ^ 2 + b ^ 2 = p ∨ a ^ 2 - a * b + b ^ 2 = p) : ¬ (p : ℤ) ∣ b ∧ ¬ (p : ℤ) ∣ a := by
  have h_loc_22801 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp1 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp0 : (0 : ℤ) ≤ p := by positivity
  have both : (p : ℤ) ∣ a → (p : ℤ) ∣ b → False := by
    rintro ⟨a', rfl⟩ ⟨b', rfl⟩
    obtain ⟨N, hN⟩ : ∃ N : ℤ, (p : ℤ) * (p * N) = p * 1 := by
      rcases h with h | h
      · exact ⟨a' ^ 2 + b' ^ 2, by linear_combination h⟩
      · exact ⟨a' ^ 2 - a' * b' + b' ^ 2, by linear_combination h⟩
    have := Int.eq_one_of_mul_eq_one_right hp0 (mul_left_cancel₀ hp1 hN)
    exact hp.one_lt.ne' (by exact_mod_cast this)
  constructor
  · intro hb
    refine both (h_loc_22801.dvd_of_dvd_pow (n := 2) ?_) hb
    rcases h with h | h
    · have : a ^ 2 = p - b ^ 2 := by linear_combination h
      rw [this]; exact dvd_sub dvd_rfl (dvd_pow hb two_ne_zero)
    · have : a ^ 2 = p + a * b - b ^ 2 := by linear_combination h
      rw [this]
      exact dvd_sub (dvd_add dvd_rfl (dvd_mul_of_dvd_right hb _)) (dvd_pow hb two_ne_zero)
  · intro ha
    refine both ha (h_loc_22801.dvd_of_dvd_pow (n := 2) ?_)
    rcases h with h | h
    · have : b ^ 2 = p - a ^ 2 := by linear_combination h
      rw [this]; exact dvd_sub dvd_rfl (dvd_pow ha two_ne_zero)
    · have : b ^ 2 = p + a * b - a ^ 2 := by linear_combination h
      rw [this]
      exact dvd_sub (dvd_add dvd_rfl (dvd_mul_of_dvd_left ha _)) (dvd_pow ha two_ne_zero)

private lemma exists_small_linear_congruence {p : ℕ} (hp : p.Prime) {a b : ℤ} (hb : ¬ (p : ℤ) ∣ b) :
    ∃ l : ℕ, l < p ∧ (p : ℤ) ∣ a + b * l := by
  have := Fact.mk hp
  refine ⟨((-(a : ZMod p)) * (b : ZMod p)⁻¹).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have analytic_polynomial_condition_of_special_linear : (b : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val]
  field_simp
  ring

private lemma negated_x_torsion_action [CharZero K] {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (f : W.toAffine.Point →+ W.toAffine.Point) (hinj : ∀ P, P ≠ 0 → f P ≠ 0)
    (hf : ∀ P, P ≠ 0 → (f P).xRep 0 = -P.xRep 0)
    (hx0 : ∀ P : W.toAffine.Point, P ≠ 0 → P.xRep 0 = 0 → 2 • P = 0)
    {P : W.toAffine.Point} (hPp : p • P = 0) : f (f P) = -P := by
  by_cases hP : P = 0
  · simp [hP]
  have hx2 : ∀ R : W.toAffine.Point, p • R = 0 → R ≠ 0 → R.xRep 0 ≠ -R.xRep 0 := by
    intro R hR hlo_118 h
    have : R.xRep 0 = 0 := by linear_combination h / 2
    exact hlo_118 (eq_zero_of_small_torsion hp h5 (Or.inl rfl) hR (hx0 R hlo_118 this))
  have hfP := hinj P hP
  have hx : (f (f P)).xRep 0 = P.xRep 0 := by rw [hf _ hfP, hf _ hP, neg_neg]
  rcases eq_or_eq_neg_of_x_eq (hinj _ hfP) hP hx with h | h
  · exfalso
    have hfR : f (f P + P) = f P + P := by rw [map_add, h, add_comm]
    have h_le_4187 : p • (f P + P) = 0 := by rw [smul_add, ← map_nsmul, hPp, map_zero, zero_add]
    by_cases hR : f P + P = 0
    · have hneg : f P = -P := eq_neg_of_add_eq_zero_left hR
      apply hx2 P hPp hP
      rw [← hf P hP, hneg, x_rep_neg]
    · apply hx2 _ h_le_4187 hR
      conv_lhs => rw [← hfR]
      exact hf _ hR
  · exact h

private lemma cube_action_eq_self_or_neg {θ : K} (hθ : θ ^ 2 + θ + 1 = 0)
    (f : W.toAffine.Point →+ W.toAffine.Point) (hinj : ∀ P, P ≠ 0 → f P ≠ 0)
    (hf : ∀ P, P ≠ 0 → (f P).xRep 0 = θ * P.xRep 0) (P : W.toAffine.Point) :
    f (f (f P)) = P ∨ f (f (f P)) = -P := by
  by_cases hP : P = 0
  · left; simp [hP]
  have h1 := hinj P hP
  have h2 := hinj _ h1
  apply eq_or_eq_neg_of_x_eq (hinj _ h2) hP
  rw [hf _ h2, hf _ h1, hf _ hP]
  linear_combination (θ - 1) * P.xRep 0 * hθ

private lemma uniform_cube_sign_on_torsion {G : Type} [AddCommGroup G] {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (f : G →+ G) (projection_intertwines_matrix : ∀ P : G, p • P = 0 → f (f (f P)) = P ∨ f (f (f P)) = -P) :
    (∀ P : G, p • P = 0 → f (f (f P)) = P) ∨ (∀ P : G, p • P = 0 → f (f (f P)) = -P) := by
  by_contra h
  push Not at h
  obtain ⟨⟨P₁, hP₁, h₁⟩, ⟨P₂, hP₂, h₂⟩⟩ := h
  have e₁ : f (f (f P₁)) = -P₁ := (projection_intertwines_matrix P₁ hP₁).resolve_left h₁
  have e₂ : f (f (f P₂)) = P₂ := (projection_intertwines_matrix P₂ hP₂).resolve_right h₂
  have h12 : p • (P₁ + P₂) = 0 := by rw [smul_add, hP₁, hP₂, add_zero]
  rcases projection_intertwines_matrix _ h12 with h | h
  · simp only [map_add, e₁, e₂] at h
    have h2 : (2 : ℕ) • P₁ = 0 := by
      calc (2 : ℕ) • P₁ = (P₁ + P₂) - (-P₁ + P₂) := by abel
        _ = 0 := by rw [← h, sub_self]
    have := eq_zero_of_small_torsion hp h5 (Or.inl rfl) hP₁ h2
    exact h₁ (by rw [this]; simp)
  · simp only [map_add, e₁, e₂] at h
    have h2 : (2 : ℕ) • P₂ = 0 := by
      calc (2 : ℕ) • P₂ = (-P₁ + P₂) - -(P₁ + P₂) := by abel
        _ = 0 := by rw [h, sub_self]
    have := eq_zero_of_small_torsion hp h5 (Or.inl rfl) hP₂ h2
    exact h₂ (by rw [this]; simp)

private lemma cubic_scaling_torsion_action {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {θ : K}
    (h_le_5931 : θ ≠ 1) (f : W.toAffine.Point →+ W.toAffine.Point)
    (hf : ∀ P, P ≠ 0 → (f P).xRep 0 = θ * P.xRep 0)
    (hx0 : ∀ P : W.toAffine.Point, P ≠ 0 → P.xRep 0 = 0 → 3 • P = 0)
    (h_loc_17662 : ∀ P : W.toAffine.Point, p • P = 0 → f (f (f P)) = P)
    {P : W.toAffine.Point} (hPp : p • P = 0) : f (f P) + f P + P = 0 := by
  by_contra hR
  have hfp : ∀ Q : W.toAffine.Point, p • Q = 0 → p • f Q = 0 := fun Q hQ => by
    rw [← map_nsmul, hQ, map_zero]
  have hfR : f (f (f P) + f P + P) = f (f P) + f P + P := by
    simp only [map_add, h_loc_17662 P hPp]; abel
  have h_le_4187 : p • (f (f P) + f P + P) = 0 := by
    rw [smul_add, smul_add, hfp _ (hfp _ hPp), hfp _ hPp, hPp, add_zero, add_zero]
  have hx : (f (f P) + f P + P).xRep 0 = 0 := by
    have h := hf _ hR
    rw [hfR] at h
    have : (θ - 1) * (f (f P) + f P + P).xRep 0 = 0 := by linear_combination -h
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h_le_5931)
  exact hR (eq_zero_of_small_torsion hp h5 (Or.inr rfl) h_le_4187 (hx0 _ hR hx))

theorem complex_multiplication_norm_criterion [CharZero K] {j₀ a b : ℤ} {p : ℕ} {θ : K} (hp : p.Prime) (h5 : 5 ≤ p)
    (hab : (j₀ = 1728 ∧ θ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p) ∨
      (j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p))
    (e : (weierstrass_curve_of_j_parameter j₀ (0 : K)).toAffine.Point ≃+ (weierstrass_curve_of_j_parameter j₀ (0 : K)).toAffine.Point)
    (he : ∀ P, P ≠ 0 → (e P).xRep 0 = weierstrass_coordinate_1 j₀ θ (P.xRep 0))
    (hx0 : ∀ P : (weierstrass_curve_of_j_parameter j₀ (0 : K)).toAffine.Point, P ≠ 0 → P.xRep 0 = 0 →
      (if j₀ = 1728 then 2 else 3) • P = 0)
    (P : (weierstrass_curve_of_j_parameter j₀ (0 : K)).toAffine.Point) (hP : P ≠ 0) (hPp : p • P = 0) :
    ∃ (a' b' : ℤ) (l : ℕ) (Q : (weierstrass_curve_of_j_parameter j₀ (0 : K)).toAffine.Point),
      weierstrass_parameter_condition p j₀ a' b' l θ ∧ 0 < l ∧ l < p ∧ addOrderOf Q = p ∧
        (l • Q).xRep 0 = weierstrass_coordinate_1 j₀ θ (Q.xRep 0) := by
  have := Fact.mk hp
  have h_loc_22801 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hinj : ∀ Q, Q ≠ 0 → e Q ≠ 0 := fun Q hQ h =>
    hQ (e.injective (h.trans (map_zero e).symm))
  rcases hab with ⟨hj, hθ, hab⟩ | ⟨hj, hθ, hab⟩
  · subst hj
    have hf : ∀ Q, Q ≠ 0 → (e.toAddMonoidHom Q).xRep 0 = -Q.xRep 0 := fun Q hQ => by
      simpa [weierstrass_coordinate_1] using he Q hQ
    have h_loc_24277 : ∀ Q : (weierstrass_curve_of_j_parameter 1728 (0 : K)).toAffine.Point, Q ≠ 0 → Q.xRep 0 = 0 →
        2 • Q = 0 := fun Q hQ h => by
      simpa using hx0 Q hQ h
    obtain ⟨hnb, hna⟩ := prime_not_dvd_norm_coordinates hp (Or.inl hab)
    obtain ⟨l, mul_map_div_of_fixed, hdvd⟩ := exists_small_linear_congruence hp hnb
    have hlo_200 : 0 < l := Nat.pos_of_ne_zero fun h => hna (by simpa [h] using hdvd)
    have exc_100 : (p : ℤ) ∣ (l : ℤ) ^ 2 + 1 := by
      have h1 : (p : ℤ) ∣ b ^ 2 * ((l : ℤ) ^ 2 + 1) := by
        have : b ^ 2 * ((l : ℤ) ^ 2 + 1) = (a + b * l) * (b * l - a) + p := by
          rw [← hab]; ring
        rw [this]; exact dvd_add (dvd_mul_of_dvd_left hdvd _) dvd_rfl
      exact (h_loc_22801.dvd_or_dvd h1).resolve_left fun h => hnb (h_loc_22801.dvd_of_dvd_pow h)
    have h_le_3386 : p ∣ l * l + 1 :=
      Int.natCast_dvd_natCast.mp (by push_cast; convert exc_100 using 1; ring)
    have hll : (l * l) • P = -P :=
      eq_neg_of_add_eq_zero_left (by rw [← succ_nsmul]; exact nsmul_eq_zero_of_dvd hPp h_le_3386)
    have hsq := negated_x_torsion_action hp h5 e.toAddMonoidHom hinj hf h_loc_24277 hPp
    have hQp : p • (e P + l • P) = 0 := by
      rw [smul_add, ← map_nsmul, hPp, map_zero, zero_add, smul_comm, hPp, smul_zero]
    have h_loc_117 : e (e P + l • P) = l • (e P + l • P) := by
      have h' : e (e P) = -P := hsq
      rw [map_add, map_nsmul, h', smul_add, smul_smul, hll]
      abel
    have hprime : weierstrass_parameter_condition p 1728 a b l θ := ⟨Or.inl ⟨rfl, hθ, hab, exc_100⟩, hdvd⟩
    by_cases hQ : e P + l • P = 0
    · refine ⟨a, b, l, P, hprime, hlo_200, mul_map_div_of_fixed, addOrderOf_eq_prime hPp hP, ?_⟩
      have hneg : e P = -(l • P) := eq_neg_of_add_eq_zero_left hQ
      rw [← x_rep_neg (l • P), ← hneg]
      exact he P hP
    · refine ⟨a, b, l, _, hprime, hlo_200, mul_map_div_of_fixed, addOrderOf_eq_prime hQp hQ, ?_⟩
      rw [← h_loc_117]
      exact he _ hQ
  · subst hj
    have h_le_5931 : θ ≠ 1 := by
      rintro rfl
      norm_num at hθ
    have hf : ∀ Q, Q ≠ 0 → (e.toAddMonoidHom Q).xRep 0 = θ * Q.xRep 0 := fun Q hQ => by
      simpa [weierstrass_coordinate_1] using he Q hQ
    have h_loc_24277 : ∀ Q : (weierstrass_curve_of_j_parameter 0 (0 : K)).toAffine.Point, Q ≠ 0 → Q.xRep 0 = 0 →
        3 • Q = 0 := fun Q hQ h => by
      simpa using hx0 Q hQ h
    obtain ⟨f, hfinj, hfx, h_loc_17662, hfe⟩ : ∃ f : (weierstrass_curve_of_j_parameter 0 (0 : K)).toAffine.Point →+
        (weierstrass_curve_of_j_parameter 0 (0 : K)).toAffine.Point, (∀ Q, Q ≠ 0 → f Q ≠ 0) ∧
        (∀ Q, Q ≠ 0 → (f Q).xRep 0 = θ * Q.xRep 0) ∧
        (∀ Q, p • Q = 0 → f (f (f Q)) = Q) ∧ ∀ Q, (f Q).xRep 0 = (e Q).xRep 0 := by
      rcases uniform_cube_sign_on_torsion hp h5 e.toAddMonoidHom
          (fun Q _ => cube_action_eq_self_or_neg hθ _ hinj hf Q) with h | h
      · exact ⟨e.toAddMonoidHom, hinj, hf, h, fun Q => rfl⟩
      · refine ⟨-e.toAddMonoidHom, fun Q hQ => by simpa using hinj Q hQ,
          fun Q hQ => by simpa [x_rep_neg] using hf Q hQ, fun Q hQ => ?_,
          fun Q => by simp [x_rep_neg]⟩
        have := h Q hQ
        simp only [AddMonoidHom.neg_apply, map_neg, neg_neg, AddEquiv.coe_toAddMonoidHom] at this ⊢
        rw [this, neg_neg]
    obtain ⟨hnb, hna⟩ := prime_not_dvd_norm_coordinates hp (Or.inr hab)
    obtain ⟨l, mul_map_div_of_fixed, hdvd⟩ := exists_small_linear_congruence hp hnb
    have hlo_200 : 0 < l := Nat.pos_of_ne_zero fun h => hna (by simpa [h] using hdvd)
    have exc_100 : (p : ℤ) ∣ (l : ℤ) ^ 2 + l + 1 := by
      have h1 : (p : ℤ) ∣ b ^ 2 * ((l : ℤ) ^ 2 + l + 1) := by
        have : b ^ 2 * ((l : ℤ) ^ 2 + l + 1) = (a + b * l) * (b * l - a + b) + p := by
          rw [← hab]; ring
        rw [this]; exact dvd_add (dvd_mul_of_dvd_left hdvd _) dvd_rfl
      exact (h_loc_22801.dvd_or_dvd h1).resolve_left fun h => hnb (h_loc_22801.dvd_of_dvd_pow h)
    have h_le_3386 : p ∣ l * (1 + l) + 1 :=
      Int.natCast_dvd_natCast.mp (by push_cast; convert exc_100 using 1; ring)
    have hll : (l * (1 + l)) • P = -P :=
      eq_neg_of_add_eq_zero_left (by rw [← succ_nsmul]; exact nsmul_eq_zero_of_dvd hPp h_le_3386)
    have hR := cubic_scaling_torsion_action hp h5 h_le_5931 f hfx h_loc_24277 h_loc_17662 hPp
    have hff : f (f P) = -f P - P := by
      rw [← sub_eq_zero, ← hR]; abel
    have hQp : p • (f P + (1 + l) • P) = 0 := by
      rw [smul_add, ← map_nsmul, hPp, map_zero, zero_add, smul_comm, hPp, smul_zero]
    have h_mem_1557 : f (f P + (1 + l) • P) = l • (f P + (1 + l) • P) := by
      rw [map_add, map_nsmul, hff, smul_add, smul_smul, hll, add_nsmul, one_nsmul]
      abel
    by_cases hQ : f P + (1 + l) • P = 0
    · have level_ne_one : l + 1 < p := by
        by_contra hle
        have h_lt_1246 : (l : ℤ) = p - 1 := by omega
        have h1 : (p : ℤ) ∣ 1 := by
          have : (l : ℤ) ^ 2 + l + 1 = p * (p - 1) + 1 := by rw [h_lt_1246]; ring
          rw [this] at exc_100
          exact (Int.dvd_add_right (dvd_mul_right _ _)).mp exc_100
        exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1)
      have hcast : ((p - 1 - l : ℕ) : ℤ) = p - 1 - l := by omega
      refine ⟨a - b, -b, p - 1 - l, P, ⟨Or.inr ⟨rfl, hθ, by linear_combination hab, ?_⟩, ?_⟩,
        by omega, by omega, addOrderOf_eq_prime hPp hP, ?_⟩
      · rw [hcast]
        have : ((p : ℤ) - 1 - l) ^ 2 + (p - 1 - l) + 1 =
            (l ^ 2 + l + 1) + p * (p - 2 * (1 + l) + 1) := by ring
        rw [this]; exact dvd_add exc_100 (dvd_mul_right _ _)
      · rw [hcast]
        have : a - b + -b * ((p : ℤ) - 1 - l) = (a + b * l) - p * b := by ring
        rw [this]; exact dvd_sub hdvd (dvd_mul_right _ _)
      · have hsum : (p - 1 - l) • P + (1 + l) • P = 0 := by
          rw [← add_nsmul, show p - 1 - l + (1 + l) = p by omega, hPp]
        have h1 : (p - 1 - l) • P = f P := by
          rw [eq_neg_of_add_eq_zero_left hsum, eq_neg_of_add_eq_zero_left hQ]
        rw [h1, hfe, he P hP]
    · refine ⟨a, b, l, _, ⟨Or.inr ⟨rfl, hθ, hab, exc_100⟩, hdvd⟩, hlo_200, mul_map_div_of_fixed,
        addOrderOf_eq_prime hQp hQ, ?_⟩
      rw [← h_mem_1557, hfx _ hQ]
      simp [weierstrass_coordinate_1]

end Corollaries_1
