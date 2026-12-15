module
public import P.ResidueClassWeight_M04603

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Real UpperHalfPlane Corollaries_1
open scoped Classical

namespace modular_character_sum_expansion

noncomputable def term (p : ℕ) (τ : ℍ) (m : ℤ) : ℂ :=
  Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))

lemma summable_norm_theta_terms_1 (p : ℕ) [Fact p.Prime] (τ : ℍ) : Summable fun m : ℤ => ‖term p τ m‖ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have key : ∀ m : ℤ, term p τ m =
      jacobiTheta₂_term m 0 (((1 / (24 * p) : ℝ) : ℂ) * τ) := by
    intro m
    simp only [term, jacobiTheta₂_term]
    congr 1
    push_cast
    ring
  have hs : Summable fun m : ℤ => jacobiTheta₂_term m 0 (((1 / (24 * p) : ℝ) : ℂ) * τ) := by
    rw [summable_jacobiTheta₂_term_iff, Complex.im_ofReal_mul, coe_im]
    exact mul_pos (by positivity) τ.im_pos
  simp_rw [key]
  exact summable_norm_iff.mpr hs

noncomputable def local_sq_error_cutoff_estimate (p : ℕ) (c : ZMod 48) (τ : ℍ) (x : ZMod p) (m : ℤ) : ℂ :=
  if (m : ZMod 48) = c ∧ (m : ZMod p) = x then term p τ m else 0

lemma modular_residue_value_eq_tsum (p : ℕ) (c : ZMod 48) (τ : ℍ) (x : ZMod p) :
    modular_residue_value c τ x = ∑' m : ℤ, local_sq_error_cutoff_estimate p c τ x m := rfl

lemma summable_norm_local_cutoff_error (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (x : ZMod p) :
    Summable fun m : ℤ => ‖local_sq_error_cutoff_estimate p c τ x m‖ :=
  (summable_norm_theta_terms_1 p τ).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => by unfold local_sq_error_cutoff_estimate; split_ifs <;> simp)

noncomputable def theta_lattice_summand (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p)
    (z : ℤ × ℤ) : ℂ :=
  if (z.1 : ZMod 48) = c ∧ (z.2 : ZMod 48) = c ∧ (z.1 : ZMod p) - (z.2 : ZMod p) = a then
    term p τ z.1 * starRingEnd ℂ (term p τ z.2) * residue_character_1 (-((z.1 : ZMod p) + (z.2 : ZMod p)) * b)
  else 0

lemma norm_residue_character_1 (p : ℕ) [Fact p.Prime] (t : ZMod p) : ‖residue_character_1 t‖ = 1 := by
  simp [residue_character_1, ZMod.stdAddChar_apply]

lemma twisted_residue_product_eq_tsum (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b x : ZMod p) :
    modular_residue_value c τ (x + a) * starRingEnd ℂ (modular_residue_value c τ x) * residue_character_1 (-(2 * x + a) * b) =
      ∑' z : ℤ × ℤ, local_sq_error_cutoff_estimate p c τ (x + a) z.1 * starRingEnd ℂ (local_sq_error_cutoff_estimate p c τ x z.2) *
        residue_character_1 (-(2 * x + a) * b) := by
  have h1 := summable_norm_local_cutoff_error p c τ (x + a)
  have h2 : Summable fun m : ℤ => ‖starRingEnd ℂ (local_sq_error_cutoff_estimate p c τ x m)‖ := by
    simpa only [Complex.norm_conj] using summable_norm_local_cutoff_error p c τ x
  rw [modular_residue_value_eq_tsum, modular_residue_value_eq_tsum, Complex.conj_tsum, tsum_mul_tsum_of_summable_norm h1 h2,
    tsum_mul_right]

lemma summable_twisted_residue_product (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b x : ZMod p) :
    Summable fun z : ℤ × ℤ => local_sq_error_cutoff_estimate p c τ (x + a) z.1 * starRingEnd ℂ (local_sq_error_cutoff_estimate p c τ x z.2) *
      residue_character_1 (-(2 * x + a) * b) := by
  have h2 : Summable fun m : ℤ => ‖starRingEnd ℂ (local_sq_error_cutoff_estimate p c τ x m)‖ := by
    simpa only [Complex.norm_conj] using summable_norm_local_cutoff_error p c τ x
  exact (summable_mul_of_summable_norm (summable_norm_local_cutoff_error p c τ (x + a)) h2).mul_right _

lemma residue_sum_eq_theta_summand (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p) (z : ℤ × ℤ) :
    ∑ x : ZMod p, local_sq_error_cutoff_estimate p c τ (x + a) z.1 * starRingEnd ℂ (local_sq_error_cutoff_estimate p c τ x z.2) *
      residue_character_1 (-(2 * x + a) * b) = theta_lattice_summand p c τ a b z := by
  rw [Finset.sum_eq_single (z.2 : ZMod p)]
  · have e : (z.1 : ZMod p) = (z.2 : ZMod p) + a ↔ (z.1 : ZMod p) - (z.2 : ZMod p) = a := sub_eq_iff_eq_add'.symm
    by_cases h : (z.1 : ZMod 48) = c ∧ (z.2 : ZMod 48) = c ∧ (z.1 : ZMod p) - (z.2 : ZMod p) = a
    · obtain ⟨h1, h2, h3⟩ := h
      have hw : -(2 * (z.2 : ZMod p) + a) * b = -((z.1 : ZMod p) + (z.2 : ZMod p)) * b := by
        rw [← h3]; ring
      rw [hw]
      simp [local_sq_error_cutoff_estimate, theta_lattice_summand, h1, h2, h3, e]
    · simp only [theta_lattice_summand, h, ↓reduceIte]
      simp only [local_sq_error_cutoff_estimate, and_true, e]
      by_cases h1 : (z.1 : ZMod 48) = c ∧ (z.1 : ZMod p) - (z.2 : ZMod p) = a
      · have h2 : (z.2 : ZMod 48) ≠ c := fun h2 => h ⟨h1.1, h2, h1.2⟩
        simp [h2]
      · simp [h1]
  · intro x _ hx
    simp [local_sq_error_cutoff_estimate, Ne.symm hx]
  · simp

noncomputable def pair_of_derivation_basis (c : ZMod 48) (k : ℤ × ℤ) : ℤ × ℤ :=
  ((c.val : ℤ) + 48 * k.2 + 48 * k.1, (c.val : ℤ) + 48 * k.2)

lemma pair_of_derivation_basis_injective (c : ZMod 48) : Function.Injective (pair_of_derivation_basis c) := by
  intro k l h
  simp only [pair_of_derivation_basis, Prod.ext_iff] at h
  ext <;> omega

lemma exists_lift_mod_forty_eight {m : ℤ} {c : ZMod 48} (h : (m : ZMod 48) = c) :
    ∃ s : ℤ, m = c.val + 48 * s := by
  have h0 : ((m - c.val : ℤ) : ZMod 48) = 0 := by
    push_cast
    rw [h, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 48).mp h0
  exact ⟨s, by push_cast at hs; linarith⟩

lemma theta_summand_support_subset (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p) :
    Function.support (theta_lattice_summand p c τ a b) ⊆ Set.range (pair_of_derivation_basis c) := by
  intro z hz
  have h : (z.1 : ZMod 48) = c ∧ (z.2 : ZMod 48) = c ∧ (z.1 : ZMod p) - (z.2 : ZMod p) = a := by
    by_contra h
    exact hz (by simp only [theta_lattice_summand, h, ↓reduceIte])
  obtain ⟨s, hs⟩ := exists_lift_mod_forty_eight h.1
  obtain ⟨t, ht⟩ := exists_lift_mod_forty_eight h.2.1
  exact ⟨(s - t, t), Prod.ext (by simp only [pair_of_derivation_basis]; linarith) (by simp only [pair_of_derivation_basis]; linarith)⟩

lemma theta_series_polynomial_expansion (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p) :
    Summable (theta_lattice_summand p c τ a b) := by
  refine Summable.of_norm_bounded
    (Summable.mul_norm (summable_norm_theta_terms_1 p τ) (summable_norm_theta_terms_1 p τ)) fun z => ?_
  unfold theta_lattice_summand
  split_ifs
  · simp [norm_residue_character_1]
  · simp only [norm_zero]
    positivity

lemma residue_character_neg_mul_eq_exp (p : ℕ) [Fact p.Prime] (u : ℤ) (b : ZMod p) :
    residue_character_1 (-(u : ZMod p) * b) =
      Complex.exp (((-u : ℤ) : ℂ) * (2 * π * Complex.I * ((48 : ZMod p)⁻¹ * b).val / p)) := by
  have e : (48 : ZMod p)⁻¹ * (-(u : ZMod p) * b) = (-u) • ((48 : ZMod p)⁻¹ * b) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [residue_character_1, e, AddChar.map_zsmul_eq_zpow, ZMod.stdAddChar_apply, ZMod.toCircle_apply,
    Complex.exp_int_mul]

lemma theta_summand_basis_formula (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p) (d j : ℤ) :
    theta_lattice_summand p c τ a b (pair_of_derivation_basis c (d, j)) =
      if ((48 * d : ℤ) : ZMod p) = a then
        (exp (-(48 * π * τ.im * d ^ 2 / p)) *
          exp (-(π * τ.im * ((2 * c.val : ℝ) + 48 * d + 96 * j) ^ 2 / (48 * p))) : ℂ) *
          Complex.exp (2 * π * Complex.I * ((2 * c.val : ℝ) + 48 * d + 96 * j) *
            (τ.re * d / p - ((48 : ZMod p)⁻¹ * b).val / p))
      else 0 := by
  have h_loc_7837 : (48 : ZMod 48) = 0 := rfl
  have h1 : (((c.val : ℤ) + 48 * j + 48 * d : ℤ) : ZMod 48) = c := by
    push_cast; rw [h_loc_7837, ZMod.natCast_zmod_val]; ring
  have h2 : (((c.val : ℤ) + 48 * j : ℤ) : ZMod 48) = c := by
    push_cast; rw [h_loc_7837, ZMod.natCast_zmod_val]; ring
  have h3 : ((((c.val : ℤ) + 48 * j + 48 * d : ℤ) : ZMod p) - (((c.val : ℤ) + 48 * j : ℤ) : ZMod p))
      = ((48 * d : ℤ) : ZMod p) := by push_cast; ring
  have hu : -((((c.val : ℤ) + 48 * j + 48 * d : ℤ) : ZMod p) + (((c.val : ℤ) + 48 * j : ℤ) : ZMod p))
      = -(((2 * c.val + 48 * d + 96 * j : ℤ)) : ZMod p) := by push_cast; ring
  simp only [theta_lattice_summand, pair_of_derivation_basis, h1, h2, h3, true_and]
  split_ifs
  · rw [hu, residue_character_neg_mul_eq_exp, term, term, ← Complex.exp_conj, ← Complex.exp_add,
      ← Complex.exp_add, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    have hτ : (τ : ℂ) = τ.re + τ.im * Complex.I := by
      rw [← coe_re, ← coe_im, Complex.re_add_im]
    simp only [map_div₀, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal, map_natCast,
      map_intCast, map_ofNat, map_add, hτ]
    push_cast
    linear_combination (2 * π * τ.im * ((((c.val : ℂ) + 48 * j + 48 * d) ^ 2 +
      ((c.val : ℂ) + 48 * j) ^ 2)) / (48 * p)) * Complex.I_sq
  · rfl

end modular_character_sum_expansion

open modular_character_sum_expansion in
theorem prime_modulus_criterion : modular_character_sum_expansion := by
  intro p _ c τ a b _
  have hs : ∀ x : ZMod p, Summable fun z : ℤ × ℤ => local_sq_error_cutoff_estimate p c τ (x + a) z.1 *
      starRingEnd ℂ (local_sq_error_cutoff_estimate p c τ x z.2) * residue_character_1 (-(2 * x + a) * b) :=
    summable_twisted_residue_product p c τ a b
  rw [character_sum, Finset.sum_congr rfl fun x _ => twisted_residue_product_eq_tsum p c τ a b x,
    ← Summable.tsum_finsetSum fun x _ => hs x, tsum_congr (residue_sum_eq_theta_summand p c τ a b),
    ← (pair_of_derivation_basis_injective c).tsum_eq (theta_summand_support_subset p c τ a b),
    Summable.tsum_prod (f := fun k => theta_lattice_summand p c τ a b (pair_of_derivation_basis c k)) ((theta_series_polynomial_expansion p c τ a b).comp_injective (pair_of_derivation_basis_injective c))]
  exact tsum_congr fun d => tsum_congr fun j => theta_summand_basis_formula p c τ a b d j

end w_arith.Variants_1.is_surjective_mod_prime
