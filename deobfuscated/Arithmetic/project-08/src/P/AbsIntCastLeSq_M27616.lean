module
public import P.ModularResidueNearOrthogonality_M00679

@[expose] public section

namespace Corollaries_1

open Real UpperHalfPlane

private lemma norm_theta_exponential_1 (p : ℕ) (τ : ℍ) (m : ℤ) :
    ‖Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))‖ =
      rexp (-(π * τ.im / (24 * p) * (m : ℝ) ^ 2)) := by
  rw [Complex.norm_exp]
  congr 1
  have h : 2 * π * Complex.I * τ * m ^ 2 / (48 * p) =
      ((π * (m : ℝ) ^ 2 / (24 * p) : ℝ) : ℂ) * (Complex.I * τ) := by
    push_cast; ring
  rw [h, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]
  ring

private lemma has_sum_exp_neg_abs {b : ℝ} (hb : 0 < b) :
    HasSum (fun m : ℤ => rexp (-(b * |(m : ℝ)|)))
      ((1 - rexp (-b))⁻¹ + rexp (-b) * (1 - rexp (-b))⁻¹) := by
  have hr0 : 0 ≤ rexp (-b) := (exp_pos _).le
  have hr1 : rexp (-b) < 1 := (exp_lt_exp.2 (by linarith : -b < 0)).trans_eq exp_zero
  apply HasSum.of_nat_of_neg_add_one
  · convert hasSum_geometric_of_lt_one hr0 hr1 using 1
    funext n
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [Int.cast_natCast, Nat.abs_cast]
    ring
  · convert (hasSum_geometric_of_lt_one hr0 hr1).mul_left (rexp (-b)) using 1
    funext n
    rw [← pow_succ', ← Real.exp_nat_mul]
    congr 1
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
    ring

private lemma geometric_sum_le_two_add_div {b : ℝ} (hb : 0 < b) :
    (1 - rexp (-b))⁻¹ + rexp (-b) * (1 - rexp (-b))⁻¹ ≤ 2 + 2 / b := by
  set r := rexp (-b) with hr
  have hr1 : r < 1 := (exp_lt_exp.2 (by linarith : -b < 0)).trans_eq exp_zero
  have computability_principle_3 : r * (1 + b) ≤ 1 := by
    calc r * (1 + b) ≤ r * rexp b := by
          gcongr; linarith [add_one_le_exp b]
      _ = 1 := by rw [hr, ← exp_add]; simp
  have h1 : r * b ≤ 1 - r := by linarith
  have h2 : 2 * r ≤ 2 * (1 - r) / b := by rw [le_div_iff₀ hb]; linarith
  have hsum : (1 - r)⁻¹ + r * (1 - r)⁻¹ = (1 + r) / (1 - r) := by ring
  rw [hsum, div_le_iff₀ (by linarith)]
  have h3 : (2 + 2 / b) * (1 - r) = 2 * (1 - r) + 2 * (1 - r) / b := by ring
  rw [h3]
  linarith

private lemma abs_int_cast_le_sq_1 (m : ℤ) : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have h : (1 : ℝ) ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
    nlinarith [sq_abs (m : ℝ)]

private lemma gaussian_tail_summable_and_le {a K : ℝ} (ha : 0 < a) (P : ℤ → Prop) [DecidablePred P]
    (hK : ∀ m, P m → K ≤ (m : ℝ) ^ 2) :
    Summable (fun m : ℤ => if P m then rexp (-(a * (m : ℝ) ^ 2)) else 0) ∧
      ∑' m : ℤ, (if P m then rexp (-(a * (m : ℝ) ^ 2)) else 0) ≤
        rexp (-(a / 2 * K)) * (2 + 4 / a) := by
  have hg := (has_sum_exp_neg_abs (half_pos ha)).mul_left (rexp (-(a / 2 * K)))
  have hle : ∀ m : ℤ, (if P m then rexp (-(a * (m : ℝ) ^ 2)) else 0) ≤
      rexp (-(a / 2 * K)) * rexp (-(a / 2 * |(m : ℝ)|)) := by
    intro m
    split_ifs with h
    · rw [← exp_add]
      apply exp_le_exp.2
      have := hK m h
      have := abs_int_cast_le_sq_1 m
      nlinarith
    · positivity
  have hnn : ∀ m : ℤ, 0 ≤ (if P m then rexp (-(a * (m : ℝ) ^ 2)) else 0) := by
    intro m; split_ifs <;> positivity
  have hs := Summable.of_nonneg_of_le hnn hle hg.summable
  refine ⟨hs, ?_⟩
  calc ∑' m : ℤ, (if P m then rexp (-(a * (m : ℝ) ^ 2)) else 0)
      ≤ ∑' m : ℤ, rexp (-(a / 2 * K)) * rexp (-(a / 2 * |(m : ℝ)|)) :=
        Summable.tsum_le_tsum hle hs hg.summable
    _ = rexp (-(a / 2 * K)) * ((1 - rexp (-(a / 2)))⁻¹ +
          rexp (-(a / 2)) * (1 - rexp (-(a / 2)))⁻¹) := hg.tsum_eq
    _ ≤ rexp (-(a / 2 * K)) * (2 + 4 / a) := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        calc _ ≤ 2 + 2 / (a / 2) := geometric_sum_le_two_add_div (half_pos ha)
          _ = 2 + 4 / a := by field_simp; ring

private lemma theta_sum_estimate (p : ℕ) (hp : 0 < p) (τ : ℍ) (P : ℤ → Prop) [DecidablePred P]
    (K : ℝ) (hK : ∀ m, P m → K ≤ (m : ℝ) ^ 2) :
    Summable (fun m : ℤ => if P m then
        Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)) else 0) ∧
      ‖∑' m : ℤ, if P m then Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)) else 0‖ ≤
        rexp (-(π * τ.im / (24 * p) / 2 * K)) * (2 + 4 / (π * τ.im / (24 * p))) := by
  have ha : 0 < π * τ.im / (24 * p) := by have := τ.im_pos; positivity
  obtain ⟨hs, hle⟩ := gaussian_tail_summable_and_le ha P hK
  have hn : (fun m : ℤ => ‖if P m then
      Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)) else 0‖) =
      fun m : ℤ => if P m then rexp (-(π * τ.im / (24 * p) * (m : ℝ) ^ 2)) else 0 := by
    funext m; split_ifs <;> simp [norm_theta_exponential_1]
  have hs' : Summable fun m : ℤ => ‖if P m then
      Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)) else 0‖ := hn ▸ hs
  refine ⟨hs'.of_norm, ?_⟩
  calc _ ≤ _ := norm_tsum_le_tsum_norm hs'
    _ = _ := by rw [hn]
    _ ≤ _ := hle

private lemma prime_le_abs_sub_of_cast_eq {p : ℕ} {m m' : ℤ} (h : (m : ZMod p) = m') (eva_108 : m ≠ m') :
    (p : ℤ) ≤ |m' - m| := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub m m' p).1 h
  by_contra hlt
  exact eva_108 (by linarith [Int.eq_zero_of_abs_lt_dvd hd (not_le.1 hlt)])

private lemma sq_ge_quarter_of_congruent {p : ℕ} (hp : 94 ≤ p) {m m' : ℤ} (h : (m : ZMod p) = m')
    (eva_108 : m ≠ m') (hm' : |m'| ≤ 47) : (p : ℝ) ^ 2 / 4 ≤ (m : ℝ) ^ 2 := by
  have h1 := prime_le_abs_sub_of_cast_eq h eva_108
  have h2 : |m' - m| ≤ |m'| + |m| := abs_sub _ _
  have h3 : (p : ℤ) ≤ 2 * |m| := by omega
  have h4 : (p : ℤ) ^ 2 ≤ 4 * m ^ 2 := by
    have := abs_nonneg m
    have h0 : (0 : ℤ) ≤ p := by positivity
    nlinarith [sq_abs m]
  have h5 : ((p : ℤ) : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by exact_mod_cast h4
  push_cast at h5
  linarith

private lemma modular_residue_norm_lower_bound_1 (p : ℕ) [Fact p.Prime] (hp : 94 ≤ p) (c : ZMod 48) (τ : ℍ) :
    rexp (-(π * τ.im / (24 * p) * 2209)) -
        rexp (-(π * τ.im / (24 * p) / 2 * ((p : ℝ) ^ 2 / 4))) *
          (2 + 4 / (π * τ.im / (24 * p))) ≤
      ‖modular_residue_value c τ (((c.val : ℤ)) : ZMod p)‖ := by
  have hp0 : 0 < p := by omega
  set c0 : ℤ := (c.val : ℤ) with hc0
  have h_lt_724 : c0 < 48 := by have := ZMod.val_lt c; omega
  have h_le_1839 : 0 ≤ c0 := by positivity
  have hcast : (c0 : ZMod 48) = c := by simp [hc0]
  set T : ℤ → ℂ := fun m => Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)) with hT
  obtain ⟨hsum, -⟩ := theta_sum_estimate p hp0 τ
    (fun m : ℤ => (m : ZMod 48) = c ∧ (m : ZMod p) = (c0 : ZMod p)) 0 (fun m _ => by positivity)
  obtain ⟨-, h_mem_588⟩ := theta_sum_estimate p hp0 τ
    (fun m : ℤ => m ≠ c0 ∧ (m : ZMod 48) = c ∧ (m : ZMod p) = (c0 : ZMod p)) ((p : ℝ) ^ 2 / 4)
    (fun m hm => sq_ge_quarter_of_congruent hp hm.2.2 hm.1 (by rw [abs_of_nonneg h_le_1839]; omega))
  have hsplit : modular_residue_value c τ (c0 : ZMod p) = T c0 + ∑' m : ℤ, if m ≠ c0 ∧ (m : ZMod 48) = c ∧
      (m : ZMod p) = (c0 : ZMod p) then T m else 0 := by
    unfold modular_residue_value
    rw [hsum.tsum_eq_add_tsum_ite c0]
    congr 1
    · simp [hcast, hT]
    · apply tsum_congr
      intro m
      by_cases hm : m = c0 <;> simp [hm, hT]
  rw [hsplit]
  have adj_101 : ‖T c0‖ = rexp (-(π * τ.im / (24 * p) * (c0 : ℝ) ^ 2)) := norm_theta_exponential_1 p τ c0
  have pol_110 : rexp (-(π * τ.im / (24 * p) * 2209)) ≤ ‖T c0‖ := by
    rw [adj_101]
    apply exp_le_exp.2
    have ha : 0 ≤ π * τ.im / (24 * p) := by have := τ.im_pos; positivity
    have hc : (c0 : ℝ) ^ 2 ≤ 2209 := by
      have h1 : (c0 : ℝ) ≤ 47 := by exact_mod_cast (by omega : c0 ≤ 47)
      have h2 : (0 : ℝ) ≤ c0 := by exact_mod_cast h_le_1839
      nlinarith
    nlinarith
  have h_loc_16003 := norm_sub_le (T c0 + ∑' m : ℤ, if m ≠ c0 ∧ (m : ZMod 48) = c ∧
      (m : ZMod p) = (c0 : ZMod p) then T m else 0) (∑' m : ℤ, if m ≠ c0 ∧
      (m : ZMod 48) = c ∧ (m : ZMod p) = (c0 : ZMod p) then T m else 0)
  rw [add_sub_cancel_right] at h_loc_16003
  linarith

private lemma modular_residue_norm_bound (p : ℕ) (hp : 0 < p) (c : ZMod 48) (τ : ℍ) (x : ZMod p) (K : ℝ)
    (hK : ∀ m : ℤ, (m : ZMod 48) = c ∧ (m : ZMod p) = x → K ≤ (m : ℝ) ^ 2) :
    ‖modular_residue_value c τ x‖ ≤
      rexp (-(π * τ.im / (24 * p) / 2 * K)) * (2 + 4 / (π * τ.im / (24 * p))) :=
  (theta_sum_estimate p hp τ _ K hK).2

private lemma gaussian_tail_error_bounds {p a : ℝ} (hp : 2 ^ 64 ≤ p) (ha : 1 / (8 * p) ≤ a) :
    rexp (-(a / 2 * (p ^ 2 / 4))) * (2 + 4 / a) ≤ rexp (-(a * 2209)) / 2 ∧
      4 * p ^ 2 * (rexp (-(a / 2 * (p ^ 2 / 4))) * (2 + 4 / a) * (2 + 4 / a)) ≤
        rexp (-(a * 2209)) ^ 2 := by
  have hp0 : 0 < p := by linarith [show (0 : ℝ) < 2 ^ 64 by norm_num]
  have hap : 1 ≤ 8 * p * a := by
    rw [div_le_iff₀ (by positivity)] at ha; linarith
  have ha0 : 0 < a := by nlinarith
  have hB : 2 + 4 / a ≤ 34 * p := by
    have : 4 / a ≤ 32 * p := by rw [div_le_iff₀ ha0]; linarith
    linarith
  have hB0 : 0 ≤ 2 + 4 / a := by positivity
  have hE : rexp (-(a / 2 * (p ^ 2 / 4))) ≤ rexp (-(p / 128)) * rexp (-(a * 4418)) := by
    rw [← exp_add]
    apply exp_le_exp.2
    have h1 : 4418 * 16 ≤ p ^ 2 := by nlinarith
    have h2 : p / 8 ≤ a * p ^ 2 := by nlinarith
    nlinarith
  have h_loc_15676 : 4624 * p ^ 4 ≤ rexp (p / 128) := by
    have h := pow_div_factorial_le_exp (x := p / 128) (by positivity) 5
    have h5 : (p / 128) ^ 5 / (Nat.factorial 5 : ℝ) = p ^ 4 * (p / (120 * 128 ^ 5)) := by
      norm_num [Nat.factorial]; ring
    have abv_100 : 4624 ≤ p / (120 * 128 ^ 5) := by
      rw [le_div_iff₀ (by norm_num)]; norm_num at hp ⊢; linarith
    have h7 : 4624 * p ^ 4 ≤ p ^ 4 * (p / (120 * 128 ^ 5)) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left abv_100 (by positivity)
    linarith
  have hinv : rexp (p / 128) * rexp (-(p / 128)) = 1 := by rw [← exp_add]; simp
  have hsq : rexp (-(a * 2209)) ^ 2 = rexp (-(a * 4418)) := by
    rw [sq, ← exp_add]; ring_nf
  have hmono : rexp (-(a * 4418)) ≤ rexp (-(a * 2209)) := exp_le_exp.2 (by nlinarith)
  have tan_101 : 0 < rexp (-(p / 128)) := exp_pos _
  have hr0 : 0 < rexp (-(a * 4418)) := exp_pos _
  constructor
  · have h_le_4208 : 68 * p ≤ rexp (p / 128) := by
      have h3 : 1 ≤ p ^ 3 := one_le_pow₀ (by linarith)
      have : 68 * p ≤ 4624 * p ^ 4 := by nlinarith
      linarith
    have h1 : 68 * p * rexp (-(p / 128)) ≤ 1 := by
      calc 68 * p * rexp (-(p / 128)) ≤ rexp (p / 128) * rexp (-(p / 128)) :=
            mul_le_mul_of_nonneg_right h_le_4208 tan_101.le
        _ = 1 := hinv
    calc rexp (-(a / 2 * (p ^ 2 / 4))) * (2 + 4 / a)
        ≤ rexp (-(p / 128)) * rexp (-(a * 4418)) * (34 * p) :=
          mul_le_mul hE hB hB0 (by positivity)
      _ = (68 * p * rexp (-(p / 128))) * rexp (-(a * 4418)) / 2 := by ring
      _ ≤ 1 * rexp (-(a * 4418)) / 2 := by gcongr
      _ ≤ rexp (-(a * 2209)) / 2 := by linarith
  · rw [hsq]
    have h_loc_20404 : (2 + 4 / a) * (2 + 4 / a) ≤ (34 * p) * (34 * p) :=
      mul_le_mul hB hB hB0 (by positivity)
    have h1 : 4 * p ^ 2 * ((34 * p) * (34 * p)) * rexp (-(p / 128)) ≤ 1 := by
      calc 4 * p ^ 2 * ((34 * p) * (34 * p)) * rexp (-(p / 128))
          = 4624 * p ^ 4 * rexp (-(p / 128)) := by ring
        _ ≤ rexp (p / 128) * rexp (-(p / 128)) := mul_le_mul_of_nonneg_right h_loc_15676 tan_101.le
        _ = 1 := hinv
    calc 4 * p ^ 2 * (rexp (-(a / 2 * (p ^ 2 / 4))) * (2 + 4 / a) * (2 + 4 / a))
        = 4 * p ^ 2 * ((2 + 4 / a) * (2 + 4 / a)) * rexp (-(a / 2 * (p ^ 2 / 4))) := by ring
      _ ≤ 4 * p ^ 2 * ((34 * p) * (34 * p)) * (rexp (-(p / 128)) * rexp (-(a * 4418))) := by
          gcongr
      _ = (4 * p ^ 2 * ((34 * p) * (34 * p)) * rexp (-(p / 128))) * rexp (-(a * 4418)) := by ring
      _ ≤ 1 * rexp (-(a * 4418)) := by gcongr
      _ = rexp (-(a * 4418)) := one_mul _

private lemma modular_residue_product_bound (p : ℕ) [Fact p.Prime] (τ : ℍ) {c c' : ZMod 48} (hcc : c ≠ c')
    (x : ZMod p) :
    ‖modular_residue_value c τ x‖ * ‖modular_residue_value c' τ x‖ ≤
      rexp (-(π * τ.im / (24 * p) / 2 * ((p : ℝ) ^ 2 / 4))) * (2 + 4 / (π * τ.im / (24 * p))) *
        (2 + 4 / (π * τ.im / (24 * p))) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hB : ∀ c : ZMod 48, ‖modular_residue_value c τ x‖ ≤ 2 + 4 / (π * τ.im / (24 * p)) := by
    intro c
    have := modular_residue_norm_bound p hp c τ x 0 (fun m _ => by positivity)
    simpa using this
  have h_loc_1940 : 0 ≤ rexp (-(π * τ.im / (24 * p) / 2 * ((p : ℝ) ^ 2 / 4))) *
      (2 + 4 / (π * τ.im / (24 * p))) := by
    have := τ.im_pos; positivity
  by_cases h : ∀ m : ℤ, (m : ZMod 48) = c ∧ (m : ZMod p) = x → (p : ℝ) ^ 2 / 4 ≤ (m : ℝ) ^ 2
  · exact mul_le_mul (modular_residue_norm_bound p hp c τ x _ h) (hB c') (norm_nonneg _) h_loc_1940
  · obtain ⟨m, hm'⟩ := not_forall.1 h
    obtain ⟨hm, hlt⟩ := not_imp.1 hm'
    have hlt' : (m : ℝ) ^ 2 < (p : ℝ) ^ 2 / 4 := not_le.1 hlt
    have h' : ∀ m' : ℤ, (m' : ZMod 48) = c' ∧ (m' : ZMod p) = x →
        (p : ℝ) ^ 2 / 4 ≤ (m' : ℝ) ^ 2 := by
      intro m' hm'
      by_contra has_independent_restrictions
      have eva_108 : m ≠ m' := by
        rintro rfl; exact hcc (hm.1.symm.trans hm'.1)
      have hd := prime_le_abs_sub_of_cast_eq (hm.2.trans hm'.2.symm) eva_108
      have hd' : (p : ℝ) ≤ |(m' : ℝ) - m| := by exact_mod_cast hd
      have hq : ((p : ℝ) / 2) ^ 2 = (p : ℝ) ^ 2 / 4 := by ring
      have h1 : |(m : ℝ)| < p / 2 := abs_lt_of_sq_lt_sq (by rw [hq]; exact hlt') (by positivity)
      have h2 : |(m' : ℝ)| < p / 2 :=
        abs_lt_of_sq_lt_sq (by rw [hq]; exact not_le.1 has_independent_restrictions) (by positivity)
      have h3 := abs_sub (m' : ℝ) m
      linarith
    calc ‖modular_residue_value c τ x‖ * ‖modular_residue_value c' τ x‖
        ≤ (2 + 4 / (π * τ.im / (24 * p))) * (rexp (-(π * τ.im / (24 * p) / 2 *
            ((p : ℝ) ^ 2 / 4))) * (2 + 4 / (π * τ.im / (24 * p)))) :=
          mul_le_mul (hB c) (modular_residue_norm_bound p hp c' τ x _ h') (norm_nonneg _)
            (by have := τ.im_pos; positivity)
      _ = _ := by ring

private def double_exponential_bound (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma two_pow_le_prime_threshold (k : ℕ) (hk : 6 ≤ k) : 2 ^ 64 ≤ double_exponential_bound k :=
  Nat.pow_le_pow_right (by norm_num)
    (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk))

private lemma degree_bound_eq_prime_bound : weierstrass_degree_bound_1 = double_exponential_bound 160 := rfl

private lemma two_pow_le_degree_bound : 2 ^ 64 ≤ weierstrass_degree_bound_1 :=
  degree_bound_eq_prime_bound ▸ two_pow_le_prime_threshold 160 (by norm_num)

theorem prime_residue_auxiliary_bound : modular_residue_near_orthogonality := by
  intro p _ τ hp _ hτ
  have h_loc_15676 : (2 : ℝ) ^ 64 ≤ p := by
    exact_mod_cast two_pow_le_degree_bound.trans hp
  have h_le_2102 : 94 ≤ p := by
    have : (94 : ℝ) ≤ p := le_trans (by norm_num) h_loc_15676
    exact_mod_cast this
  have hp0 : (0 : ℝ) < p := by linarith [show (0 : ℝ) < 2 ^ 64 by norm_num]
  have exh_100 : 1 ≤ log p := by
    rw [Real.le_log_iff_exp_le hp0]; linarith [exp_one_lt_d9]
  have ht : 1 ≤ τ.im := le_trans (one_le_pow₀ exh_100) hτ
  have ha : 1 / (8 * (p : ℝ)) ≤ π * τ.im / (24 * p) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 3 ≤ π * τ.im := by nlinarith [pi_gt_three]
    nlinarith [mul_nonneg (sub_nonneg.2 h3) hp0.le]
  obtain ⟨h1, h2⟩ := gaussian_tail_error_bounds h_loc_15676 ha
  have hnorm : ∀ c : ZMod 48, rexp (-(π * τ.im / (24 * p) * 2209)) / 2 ≤
      √(∑ x : ZMod p, ‖modular_residue_value c τ x‖ ^ 2) := by
    intro c
    apply Real.le_sqrt_of_sq_le
    have hl := modular_residue_norm_lower_bound_1 p h_le_2102 c τ
    calc (rexp (-(π * τ.im / (24 * p) * 2209)) / 2) ^ 2
        ≤ ‖modular_residue_value c τ (((c.val : ℤ)) : ZMod p)‖ ^ 2 := by
          gcongr; linarith
      _ ≤ ∑ x : ZMod p, ‖modular_residue_value c τ x‖ ^ 2 :=
          Finset.single_le_sum (f := fun x => ‖modular_residue_value c τ x‖ ^ 2)
            (fun _ _ => by positivity) (Finset.mem_univ _)
  refine ⟨fun c => ?_, fun c c' hcc => ?_⟩
  · have := hnorm c
    have hpos : 0 < rexp (-(π * τ.im / (24 * p) * 2209)) / 2 := by positivity
    have h3 : 0 < √(∑ x : ZMod p, ‖modular_residue_value c τ x‖ ^ 2) := lt_of_lt_of_le hpos this
    exact Real.sqrt_pos.1 h3
  · have hsum : ‖∑ x : ZMod p, modular_residue_value c τ x * (starRingEnd ℂ) (modular_residue_value c' τ x)‖ ≤
        ∑ x : ZMod p, ‖modular_residue_value c τ x‖ * ‖modular_residue_value c' τ x‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp
    have hcard : ∑ x : ZMod p, ‖modular_residue_value c τ x‖ * ‖modular_residue_value c' τ x‖ ≤
        (p : ℝ) * (rexp (-(π * τ.im / (24 * p) / 2 * ((p : ℝ) ^ 2 / 4))) *
          (2 + 4 / (π * τ.im / (24 * p))) * (2 + 4 / (π * τ.im / (24 * p)))) := by
      calc _ ≤ ∑ _x : ZMod p, rexp (-(π * τ.im / (24 * p) / 2 * ((p : ℝ) ^ 2 / 4))) *
            (2 + 4 / (π * τ.im / (24 * p))) * (2 + 4 / (π * τ.im / (24 * p))) :=
            Finset.sum_le_sum fun x _ => modular_residue_product_bound p τ hcc x
        _ = _ := by simp [ZMod.card]
    have hfin : (p : ℝ) * (rexp (-(π * τ.im / (24 * p) / 2 * ((p : ℝ) ^ 2 / 4))) *
          (2 + 4 / (π * τ.im / (24 * p))) * (2 + 4 / (π * τ.im / (24 * p)))) ≤
        (p : ℝ)⁻¹ * (rexp (-(π * τ.im / (24 * p) * 2209)) / 2) *
          (rexp (-(π * τ.im / (24 * p) * 2209)) / 2) := by
      calc _ = (4 * (p : ℝ) ^ 2 * (rexp (-(π * τ.im / (24 * p) / 2 * ((p : ℝ) ^ 2 / 4))) *
            (2 + 4 / (π * τ.im / (24 * p))) * (2 + 4 / (π * τ.im / (24 * p))))) /
            (4 * p) := by rw [eq_div_iff (by positivity)]; ring
        _ ≤ rexp (-(π * τ.im / (24 * p) * 2209)) ^ 2 / (4 * p) :=
            div_le_div_of_nonneg_right h2 (by positivity)
        _ = _ := by field_simp; ring
    calc _ ≤ _ := hsum
      _ ≤ _ := hcard
      _ ≤ _ := hfin
      _ ≤ _ := by
        gcongr
        · exact hnorm c
        · exact hnorm c'

end Corollaries_1
