module
public import P.ExistsUniformLocalFactorBound_M47726

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
  {F : residue_ring_mod_nat p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : residue_ring_mod_nat p}

private theorem norm_pow_succ_lt_one {w : ℂ} (hw : ‖w‖ < 1) (n : ℕ) : ‖w ^ (n + 1)‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hw (Nat.succ_ne_zero n)

private theorem one_sub_unit_mul_pow_ne_zero {u w : ℂ} (hu : ‖u‖ = 1) (hw : ‖w‖ < 1) (n : ℕ) :
    1 - u * w ^ (n + 1) ≠ 0 := by
  intro h
  have h' : ‖u * w ^ (n + 1)‖ < 1 := by
    rw [norm_mul, hu, one_mul]
    exact norm_pow_succ_lt_one hw n
  rw [← sub_eq_zero.mp h, norm_one] at h'
  exact lt_irrefl _ h'

private theorem summable_log_one_sub_pow {w : ℂ} (hw : ‖w‖ < 1) :
    Summable fun n : ℕ => Complex.log (1 - w ^ (n + 1)) := by
  have h : Summable fun n : ℕ => -w ^ (n + 1) := by
    refine Summable.of_norm ?_
    simpa [norm_pow] using
      (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hw)
  simpa [sub_eq_add_neg] using Complex.summable_log_one_add_of_summable h

private theorem exp_tsum_log_eq_tprod {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.exp (∑' n : ℕ, Complex.log (1 - w ^ (n + 1))) = ∏' n : ℕ, (1 - w ^ (n + 1)) :=
  Complex.cexp_tsum_eq_tprod
    (fun n => by simpa using one_sub_unit_mul_pow_ne_zero (u := 1) norm_one hw n)
    (summable_log_one_sub_pow hw)

private theorem discriminant_q_product (z : ℍ) :
    ModularForm.discriminant z = qParam 1 z * (∏' n : ℕ, (1 - qParam 1 z ^ (n + 1))) ^ 24 := by
  rw [ModularForm.discriminant_eq_q_prod,
    ← (ModularForm.multipliable_one_sub_pow (norm_qParam_lt_one one_pos z.2)).tprod_pow]

private theorem discriminant_eq_q_product {z : ℂ} (hz : 0 < z.im) :
    ModularForm.discriminant (ofComplex z) =
      qParam 1 z * (∏' n : ℕ, (1 - qParam 1 z ^ (n + 1))) ^ 24 := by
  rw [discriminant_q_product, ofComplex_apply_of_im_pos hz]

private theorem q_param_one_eq_pow (z : ℂ) : qParam 1 z = qParam p z ^ p := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private theorem q_param_mul_prime (z : ℂ) : qParam 1 ((p : ℂ) * z) = qParam p z ^ (p ^ 2) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private theorem q_param_shift_div_prime (z : ℂ) (κ : ZMod p) :
    qParam 1 ((z + (κ.val : ℂ)) / p) = ZMod.stdAddChar κ * qParam p z := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  simp only [qParam, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

private theorem prod_one_sub_std_add_char_mul (u : ℂ) :
    ∏ b : ZMod p, (1 - ZMod.stdAddChar b * u) = 1 - u ^ p := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hζ := Complex.isPrimitiveRoot_exp p hp.ne'
  have key := hζ.pow_sub_pow_eq_prod_sub_mul (1 : ℂ) u hp
  rw [one_pow] at key
  have h_loc_2541 : Finset.univ.image (fun b : ZMod p => ZMod.stdAddChar b) =
      Polynomial.nthRootsFinset p (1 : ℂ) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨b, rfl⟩ := hx
      rw [Polynomial.mem_nthRootsFinset hp, ← AddChar.map_nsmul_eq_pow]
      simp [nsmul_eq_mul]
    · rw [hζ.card_nthRootsFinset, Finset.card_image_of_injective _ ZMod.injective_stdAddChar,
        Finset.card_univ, ZMod.card]
  rw [key, ← h_loc_2541, Finset.prod_image fun a _ b _ h => ZMod.injective_stdAddChar h]

private theorem fourier_series_identity {T : ℂ} (hT : ‖T‖ < 1) (κ : ZMod p) :
    HasSum (fun x : ℕ × ZMod p => (if x.2 = ((x.1 : ZMod p) + 1) * κ then 1 else 0) *
        Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1)))
      (∑' n : ℕ, Complex.log (1 - (ZMod.stdAddChar κ * T) ^ (n + 1))) := by
  have hw : ‖ZMod.stdAddChar κ * T‖ < 1 := by
    rw [norm_mul, ZMod.stdAddChar_apply]
    simpa using hT
  have hg : Function.Injective fun n : ℕ => (n, ((n : ZMod p) + 1) * κ) :=
    fun _ _ h => (Prod.ext_iff.mp h).1
  rw [← hg.hasSum_iff]
  · convert (summable_log_one_sub_pow hw).hasSum using 1
    funext n
    simp only [Function.comp_apply, ↓reduceIte, one_mul]
    rw [mul_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    push_cast
    ring_nf
  · intro x hx
    split_ifs with h
    · exact absurd ⟨x.1, Prod.ext rfl h.symm⟩ hx
    · exact zero_mul _

private theorem prime_block_succ (n : ℕ) : p * n + (p - 1) + 1 = p * (n + 1) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rw [add_assoc, Nat.sub_add_cancel hp]
  ring

private theorem prime_progression_injective : Function.Injective fun n : ℕ => p * n + (p - 1) :=
  fun _ _ h => Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos (Nat.add_right_cancel h)

private theorem exists_prime_progression_of_cast {a : ℕ} (ha : (a : ZMod p) + 1 = 0) :
    ∃ n, p * n + (p - 1) = a := by
  rw [← Nat.cast_succ, ZMod.natCast_eq_zero_iff] at ha
  obtain ⟨m, hm⟩ := ha
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hm
      exact absurd hm (Nat.succ_ne_zero a)
    · exact h
  refine ⟨m - 1, ?_⟩
  have h := prime_block_succ (p := p) (m - 1)
  rw [Nat.sub_add_cancel hm1, ← hm] at h
  omega

private theorem prime_progression_cast_add_one (n : ℕ) : ((p * n + (p - 1) : ℕ) : ZMod p) + 1 = 0 := by
  rw [← Nat.cast_add_one, prime_block_succ, Nat.cast_mul, ZMod.natCast_self, zero_mul]

private theorem has_sum_log_cyclotomic_product {T : ℂ} (hT : ‖T‖ < 1) :
    HasSum (fun x : ℕ × ZMod p => (if (x.1 : ZMod p) + 1 = 0 ∧ x.2 = 0 then 1 else 0) *
        Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1)))
      (∑' n : ℕ, Complex.log (1 - (T ^ p) ^ (n + 1))) := by
  have hw : ‖T ^ p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hT (Fact.out : p.Prime).ne_zero
  have hg : Function.Injective fun n : ℕ => (p * n + (p - 1), (0 : ZMod p)) :=
    fun _ _ h => prime_progression_injective (Prod.ext_iff.mp h).1
  rw [← hg.hasSum_iff]
  · convert (summable_log_one_sub_pow hw).hasSum using 1
    funext n
    simp only [Function.comp_apply, prime_progression_cast_add_one, and_self, ↓reduceIte, one_mul,
      AddChar.map_zero_eq_one]
    rw [← pow_mul, prime_block_succ]
  · intro x hx
    split_ifs with h
    · obtain ⟨n, hn⟩ := exists_prime_progression_of_cast h.1
      exact absurd ⟨n, Prod.ext hn h.2.symm⟩ hx
    · exact zero_mul _

private theorem exists_log_sum_euler_product {T : ℂ} (hT : ‖T‖ < 1) :
    ∃ S, HasSum (fun x : ℕ × ZMod p => (if (x.1 : ZMod p) + 1 = 0 then 1 else 0) *
        Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1))) S ∧
      Complex.exp S = ∏' n : ℕ, (1 - (T ^ (p ^ 2)) ^ (n + 1)) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hw : ‖T ^ p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hT hp
  have hnorm : ∀ b : ZMod p, ‖ZMod.stdAddChar b‖ = 1 := fun b => by
    rw [ZMod.stdAddChar_apply]
    simp
  set h : ℕ × ZMod p → ℂ := fun x => Complex.log (1 - ZMod.stdAddChar x.2 * (T ^ p) ^ (x.1 + 1))
    with h_def
  have hsum : Summable h := by
    have h1 : Summable fun x : ℕ × ZMod p => -(T ^ p) ^ (x.1 + 1) * ZMod.stdAddChar x.2 := by
      refine summable_mul_of_summable_norm (f := fun n : ℕ => -(T ^ p) ^ (n + 1))
        (g := fun b : ZMod p => ZMod.stdAddChar b) ?_ Summable.of_finite
      simpa [norm_pow] using
        (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hw)
    refine (Complex.summable_log_one_add_of_summable h1).congr fun x => ?_
    simp only [h_def]
    ring_nf
  refine ⟨∑' x, h x, ?_, ?_⟩
  · have hg : Function.Injective fun x : ℕ × ZMod p => (p * x.1 + (p - 1), x.2) :=
      fun a b e => Prod.ext (prime_progression_injective (Prod.ext_iff.mp e).1) (Prod.ext_iff.mp e).2
    rw [← hg.hasSum_iff]
    · convert hsum.hasSum using 1
      funext x
      simp only [Function.comp_apply, prime_progression_cast_add_one, ↓reduceIte, one_mul, h_def]
      rw [← pow_mul, prime_block_succ]
    · intro x hx
      split_ifs with h1
      · obtain ⟨n, hn⟩ := exists_prime_progression_of_cast h1
        exact absurd ⟨(n, x.2), Prod.ext hn rfl⟩ hx
      · exact zero_mul _
  · have hlo_133 := hsum.hasSum.prod_fiberwise fun n => hasSum_fintype fun b => h (n, b)
    have height_bound_prod : HasProd (fun n : ℕ => 1 - (T ^ (p ^ 2)) ^ (n + 1)) (Complex.exp (∑' x, h x)) := by
      convert hlo_133.cexp using 1
      funext n
      simp only [Function.comp_apply, h_def, Complex.exp_sum]
      rw [Finset.prod_congr rfl fun b _ => Complex.exp_log (one_sub_unit_mul_pow_ne_zero (hnorm b) hw n),
        prod_one_sub_std_add_char_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 2
      ring
    exact height_bound_prod.tprod_eq.symm

private theorem exp_weighted_log_sum_shifted {T : ℂ} (hT : ‖T‖ < 1) (κ : ZMod p) (e : ℕ × ZMod p → ℤ) (k : ℤ)
    (he : ∀ x, (e x : ℂ) = N₀ * ((if x.2 = ((x.1 : ZMod p) + 1) * κ then 1 else 0) +
      (if (x.1 : ZMod p) + 1 = 0 ∧ x.2 = 0 then 1 else 0)) +
      k * (if (x.1 : ZMod p) + 1 = 0 ∧ x.2 = 0 then 1 else 0)) :
    Complex.exp (24 * ∑' x : ℕ × ZMod p,
        (e x : ℂ) * Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1))) =
      ((∏' n : ℕ, (1 - (ZMod.stdAddChar κ * T) ^ (n + 1))) *
        ∏' n : ℕ, (1 - (T ^ p) ^ (n + 1))) ^ (24 * N₀) *
        ((∏' n : ℕ, (1 - (T ^ p) ^ (n + 1))) ^ 24) ^ k := by
  have hw : ‖ZMod.stdAddChar κ * T‖ < 1 := by
    rw [norm_mul, ZMod.stdAddChar_apply]
    simpa using hT
  have hw' : ‖T ^ p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hT (Fact.out : p.Prime).ne_zero
  have hs : HasSum (fun x : ℕ × ZMod p =>
      (e x : ℂ) * Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1)))
      (N₀ * (∑' n : ℕ, Complex.log (1 - (ZMod.stdAddChar κ * T) ^ (n + 1)) +
        ∑' n : ℕ, Complex.log (1 - (T ^ p) ^ (n + 1))) +
        k * ∑' n : ℕ, Complex.log (1 - (T ^ p) ^ (n + 1))) := by
    convert (((fourier_series_identity hT κ).add (has_sum_log_cyclotomic_product hT)).mul_left (N₀ : ℂ)).add
      ((has_sum_log_cyclotomic_product hT).mul_left (k : ℂ)) using 1
    funext x
    rw [he x]
    ring
  rw [hs.tsum_eq, ← exp_tsum_log_eq_tprod hw, ← exp_tsum_log_eq_tprod hw',
    ← Complex.exp_add, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem exp_weighted_log_sum {T : ℂ} (hT : ‖T‖ < 1) (e : ℕ × ZMod p → ℤ) (k : ℤ)
    (he : ∀ x, (e x : ℂ) = N₀ * ((if (x.1 : ZMod p) + 1 = 0 then 1 else 0) +
      (if (x.1 : ZMod p) + 1 = 0 ∧ x.2 = 0 then 1 else 0)) +
      k * (if (x.1 : ZMod p) + 1 = 0 ∧ x.2 = 0 then 1 else 0)) :
    Complex.exp (24 * ∑' x : ℕ × ZMod p,
        (e x : ℂ) * Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1))) =
      ((∏' n : ℕ, (1 - (T ^ (p ^ 2)) ^ (n + 1))) *
        ∏' n : ℕ, (1 - (T ^ p) ^ (n + 1))) ^ (24 * N₀) *
        ((∏' n : ℕ, (1 - (T ^ p) ^ (n + 1))) ^ 24) ^ k := by
  have hw' : ‖T ^ p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hT (Fact.out : p.Prime).ne_zero
  obtain ⟨S, hS, h_loc_15994⟩ := exists_log_sum_euler_product (p := p) hT
  have hs : HasSum (fun x : ℕ × ZMod p =>
      (e x : ℂ) * Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1)))
      (N₀ * (S + ∑' n : ℕ, Complex.log (1 - (T ^ p) ^ (n + 1))) +
        k * ∑' n : ℕ, Complex.log (1 - (T ^ p) ^ (n + 1))) := by
    convert ((hS.add (has_sum_log_cyclotomic_product hT)).mul_left (N₀ : ℂ)).add
      ((has_sum_log_cyclotomic_product hT).mul_left (k : ℂ)) using 1
    funext x
    rw [he x]
    ring
  rw [hs.tsum_eq, ← h_loc_15994, ← exp_tsum_log_eq_tprod hw', ← Complex.exp_add,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem residue_det_zero_right (a : ℤ) (b : ZMod p) : (prime_residue_element a b 0).det = 0 := by
  simp [prime_residue_element, Matrix.det_fin_two]

private theorem residue_det_zero_left (b : ZMod p) (d : ℤ) : (prime_residue_element 0 b d).det = 0 := by
  simp [prime_residue_element, Matrix.det_fin_two]

private theorem residue_pairing_formula_1 (a : ℤ) (b : ZMod p) (d : ℤ) (ψ : residue_ring_mod_nat p) :
    zmod_two_by_two_matrix_pairing (prime_residue_element a b d) ψ = (a : ZMod p) * ψ 1 1 - b * ψ 1 0 + (d : ZMod p) * ψ 0 0 := by
  simp [zmod_two_by_two_matrix_pairing, prime_residue_element, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  ring

private theorem prime_residue_element_eq_zero_iff (a : ℤ) (b : ZMod p) (d : ℤ) :
    prime_residue_element a b d = 0 ↔ (a : ZMod p) = 0 ∧ b = 0 ∧ (d : ZMod p) = 0 := by
  rw [← Matrix.ext_iff]
  simp [prime_residue_element, Fin.forall_fin_two, and_assoc]

private theorem lift_differential_sum_eq (h0 : ∀ X : residue_ring_mod_nat p, X.det = 0 → X ≠ 0 →
      c ψ 0 X = if zmod_two_by_two_matrix_pairing X ψ = 0 then N₀ else 0)
    {X : residue_ring_mod_nat p} (hX : X.det = 0) {P Q : Prop} [Decidable P] [Decidable Q]
    (hP : zmod_two_by_two_matrix_pairing X ψ = 0 ↔ P) (hQ : X = 0 ↔ Q) :
    (c ψ 0 X : ℂ) = N₀ * ((if P then 1 else 0) + (if Q then 1 else 0)) +
      (c ψ 0 0 - 2 * N₀ : ℤ) * (if Q then 1 else 0) := by
  by_cases hq : Q
  · obtain rfl := hQ.2 hq
    have hp : P := hP.1 (by simp [zmod_two_by_two_matrix_pairing])
    simp only [hp, hq, ↓reduceIte]
    push_cast
    ring
  · rw [h0 X hX (mt hQ.1 hq)]
    by_cases hp : P <;> simp [hp, hq, hP]

omit [Fact p.Prime] in
private theorem root_of_unity_product_pow {z T E₁ E₂ : ℂ} {N : ℕ} (hz : z ^ N = 1) :
    (E₁ * E₂) ^ (24 * N) * T ^ (N * (1 + p)) = (z * T * E₁ ^ 24 * (T ^ p * E₂ ^ 24)) ^ N := by
  rw [show (z * T * E₁ ^ 24 * (T ^ p * E₂ ^ 24)) ^ N =
      z ^ N * ((E₁ * E₂) ^ (24 * N) * T ^ (N * (1 + p))) by ring, hz, one_mul]

theorem modular_expansion_condition_1.residue_modular_discriminant_power_identity (H : modular_expansion_condition_1 t N₀ m₀ c F) (ht : t ≠ 0) (hψ : ψ.det = t)
    (k : Fin 2) (τ : ℍ) :
    Complex.exp (24 * residue_theta_value k c ψ τ) * qParam p τ ^ (N₀ * (prime_residue_index ψ + p)) =
      (residue_modular_function k ψ τ * ModularForm.discriminant τ) ^ N₀ *
        (ModularForm.discriminant τ / qParam p τ ^ p) ^ (c ψ 0 0 - 2 * N₀) := by
  have hdvd : p ∣ N₀ := H.dvd_and_le_of_modular_expansion.1
  obtain ⟨-, -, szp_100⟩ := H
  obtain ⟨-, -, -, -, -, h0, -⟩ := szp_100 ψ hψ
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hT : ‖qParam p (τ : ℂ)‖ < 1 := norm_qParam_lt_one hp0 τ.2
  have hΔ : ModularForm.discriminant τ = qParam p (τ : ℂ) ^ p *
      (∏' n : ℕ, (1 - (qParam p (τ : ℂ) ^ p) ^ (n + 1))) ^ 24 := by
    rw [discriminant_q_product, q_param_one_eq_pow (p := p)]
  rw [(div_eq_iff (pow_ne_zero p (qParam_ne_zero _))).2 (hΔ.trans (mul_comm _ _))]
  have dif_105 : ψ 0 0 * ψ 1 1 - ψ 0 1 * ψ 1 0 = t := by rw [← hψ, Matrix.det_fin_two]
  have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  have h1 : (1 : Fin 2) ≠ 0 := by decide
  have ha : ∀ x : ℕ × ZMod p, (((x.1 + 1 : ℕ) : ℤ) : ZMod p) = (x.1 : ZMod p) + 1 := fun x => by
    rw [Int.cast_natCast, Nat.cast_succ]
  unfold residue_theta_value residue_modular_function prime_residue_index
  by_cases hlo_156 : ψ 1 0 = 0
  · have h_loc_19828 : ψ 0 0 ≠ 0 := fun h => ht (by rw [← dif_105, h, hlo_156]; ring)
    have h_loc_5274 : ψ 1 1 ≠ 0 := fun h => ht (by rw [← dif_105, h, hlo_156]; ring)
    have has_fderiv_at_im_of_has_deriv_at : 0 < ((p : ℂ) * τ).im := by simpa using mul_pos hp0 τ.im_pos
    simp only [hlo_156, ↓reduceIte]
    rw [exp_weighted_log_sum hT _ (c ψ 0 0 - 2 * N₀) ?_, discriminant_eq_q_product has_fderiv_at_im_of_has_deriv_at,
      q_param_mul_prime, hΔ, mul_right_comm]
    · congr 1
      ring
    · intro x
      rcases hk with rfl | rfl
      · simp only [↓reduceIte]
        refine lift_differential_sum_eq h0 (residue_det_zero_right _ _) ?_ ?_
        · rw [residue_pairing_formula_1, ha, Int.cast_zero, hlo_156]
          simp [h_loc_5274]
        · rw [prime_residue_element_eq_zero_iff, ha, Int.cast_zero]
          simp
      · simp only [h1, ↓reduceIte]
        refine lift_differential_sum_eq h0 (residue_det_zero_left _ _) ?_ ?_
        · rw [residue_pairing_formula_1, Int.cast_neg, ha, Int.cast_zero, hlo_156, zero_mul, mul_zero, sub_zero,
            zero_add, neg_mul, neg_eq_zero, mul_eq_zero, or_iff_left h_loc_19828]
        · rw [prime_residue_element_eq_zero_iff, Int.cast_neg, ha, Int.cast_zero, neg_eq_zero]
          exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨rfl, h.2, h.1⟩⟩
  · have hz : ∀ κ : ZMod p, ZMod.stdAddChar κ ^ N₀ = 1 := fun κ => by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff N₀ p).mpr hdvd,
        zero_mul, AddChar.map_zero_eq_one]
    simp only [hlo_156, ↓reduceIte]
    have has_fderiv_at_im_of_has_deriv_at : 0 < (((τ : ℂ) + ((if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0).val : ℂ)) /
        p).im := by
      rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
      exact div_pos τ.2 hp0
    rw [exp_weighted_log_sum_shifted hT (if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0) _
      (c ψ 0 0 - 2 * N₀) ?_, discriminant_eq_q_product has_fderiv_at_im_of_has_deriv_at, q_param_shift_div_prime, hΔ, mul_right_comm,
      root_of_unity_product_pow (hz _)]
    · intro x
      rcases hk with rfl | rfl
      · simp only [↓reduceIte]
        refine lift_differential_sum_eq h0 (residue_det_zero_right _ _) ?_ ?_
        · rw [residue_pairing_formula_1, ha, Int.cast_zero, mul_div_assoc', eq_div_iff hlo_156]
          constructor <;> intro h <;> linear_combination -h
        · rw [prime_residue_element_eq_zero_iff, ha, Int.cast_zero]
          simp
      · simp only [h1, ↓reduceIte]
        refine lift_differential_sum_eq h0 (residue_det_zero_left _ _) ?_ ?_
        · rw [residue_pairing_formula_1, Int.cast_neg, ha, Int.cast_zero, mul_div_assoc', eq_div_iff hlo_156]
          constructor <;> intro h <;> linear_combination -h
        · rw [prime_residue_element_eq_zero_iff, Int.cast_neg, ha, Int.cast_zero, neg_eq_zero]
          exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨rfl, h.2, h.1⟩⟩

end Corollaries_1
