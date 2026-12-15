module
public import P.HeightBoundOfDegreewiseEstimate_M32888

@[expose] public section

noncomputable section

open w_arith.V.EffectiveForm_1

namespace w_arith.scalar_extension_condition_1.symplectic_positivity_condition

private lemma mul_pow_le_larger_pow (t e : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ((t : ℝ) * x) ^ e ≤ ((t ^ e + e : ℕ) : ℝ) * x ^ (t ^ e + e) := by
  rw [mul_pow]
  gcongr
  · push_cast
    linarith [show (0 : ℝ) ≤ e from e.cast_nonneg]
  · omega

private lemma mul_pow_le_pow {n x y : ℝ} {k a : ℕ} (hn : n ≤ y) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : 1 ≤ y) (hka : k < a) : n * x ^ k ≤ y ^ a :=
  calc n * x ^ k ≤ y * y ^ k := by gcongr
    _ = y ^ (k + 1) := by ring
    _ ≤ y ^ a := pow_le_pow_right₀ hy hka

private def coordinate_offset (d h_loc_9676 c' : ℕ) : ℕ :=
  d + 2 * (h_loc_9676 + c' + 1) + (h_loc_9676 + c' + 1 + 1) * (d + 1) + 3

private def arithmetic_size_bound_1 (d m h_loc_9676 c' : ℕ) : ℕ :=
  (10 + h_loc_9676 + c' + m) ^ coordinate_offset d h_loc_9676 c' + coordinate_offset d h_loc_9676 c'

private lemma arithmetic_size_estimate_1 {d m h_loc_9676 c' D : ℕ} {κ C' : ℝ} (hD : 1 ≤ D) (h_le_1469 : 1 ≤ κ)
    (hκ : κ ≤ h_loc_9676 * (D : ℝ) ^ h_loc_9676) (integral_finset : 1 ≤ C') (hC : C' ≤ c' * (D : ℝ) ^ c') :
    (2 ^ d * D : ℝ) * (1 + m * C' * ((2 + 8 * (⌈8 * κ⌉₊ ^ d : ℕ) * κ) * C')) ≤
        (arithmetic_size_bound_1 d m h_loc_9676 c' : ℕ) * (D : ℝ) ^ arithmetic_size_bound_1 d m h_loc_9676 c' ∧
      (2 ^ d * D : ℝ) * (c' * (D : ℝ) ^ c') ≤
        (arithmetic_size_bound_1 d m h_loc_9676 c' : ℕ) * (D : ℝ) ^ arithmetic_size_bound_1 d m h_loc_9676 c' := by
  set a := h_loc_9676 + c' + 1
  set b := (a + 1) * (d + 1)
  set e := d + 2 * a + b + 3 with he
  set t := 10 + h_loc_9676 + c' + m
  have hc : arithmetic_size_bound_1 d m h_loc_9676 c' = t ^ e + e := rfl
  rw [hc]
  set x : ℝ := (D : ℝ)
  have hx : 1 ≤ x := Nat.one_le_cast.mpr hD
  set y : ℝ := t * x
  have ht : (10 + h_loc_9676 + c' + m : ℝ) ≤ y := by
    have : ((10 + h_loc_9676 + c' + m : ℕ) : ℝ) * 1 ≤ t * x := by gcongr
    push_cast at this
    linarith
  have h_mem_738 : (h_loc_9676 : ℝ) ≤ y := by linarith [(c' : ℕ).cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
  have hc' : (c' : ℝ) ≤ y := by linarith [h_loc_9676.cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
  have hm : (m : ℝ) ≤ y := by linarith [h_loc_9676.cast_nonneg (α := ℝ), c'.cast_nonneg (α := ℝ)]
  have h_le_4377 : 10 ≤ y := by linarith [h_loc_9676.cast_nonneg (α := ℝ), c'.cast_nonneg (α := ℝ)]
  have hy : 1 ≤ y := by linarith
  have hxy : x ≤ y := by
    have : 1 * x ≤ t * x := by gcongr; push_cast [t]; linarith
    linarith
  have h_le_8249 : κ ≤ y ^ a := hκ.trans (mul_pow_le_pow h_mem_738 (by linarith) hxy hy (by omega))
  have h_loc_2486 : C' ≤ y ^ a := hC.trans (mul_pow_le_pow hc' (by linarith) hxy hy (by omega))
  set Q : ℕ := ⌈8 * κ⌉₊ ^ d
  have h_loc_3705 : (1 : ℝ) ≤ Q := by
    have : 0 < ⌈8 * κ⌉₊ := Nat.lt_ceil.mpr (by push_cast; linarith)
    exact_mod_cast Nat.one_le_pow _ _ this
  have h_ne_zero_775 : (Q : ℝ) ≤ y ^ ((a + 1) * d) := by
    have hceil : (⌈8 * κ⌉₊ : ℝ) ≤ y ^ (a + 1) :=
      calc (⌈8 * κ⌉₊ : ℝ) ≤ 9 * κ := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 8 * κ)]
        _ ≤ y * y ^ a := by gcongr; linarith
        _ = y ^ (a + 1) := by ring
    rw [pow_mul]
    push_cast [Q]
    gcongr
  have hW : 2 + 8 * Q * κ ≤ y ^ b :=
    calc 2 + 8 * Q * κ ≤ 10 * Q * κ := by nlinarith
      _ ≤ y * y ^ ((a + 1) * d) * y ^ a := by gcongr
      _ = y ^ b := by ring
  have h2 : (2 : ℝ) ^ d * x ≤ y ^ (d + 1) :=
    calc (2 : ℝ) ^ d * x ≤ y ^ d * y := by gcongr; linarith
      _ = y ^ (d + 1) := by ring
  have hy1 : ∀ k : ℕ, (1 : ℝ) ≤ y ^ k := fun k => one_le_pow₀ hy
  have analytic_geometry : 0 ≤ C' := by linarith
  have h_ne_zero_699 : 0 ≤ 2 + 8 * (Q : ℝ) * κ := by positivity
  have h_le_4222 := mul_pow_le_larger_pow t e hx
  constructor
  · calc (2 : ℝ) ^ d * x * (1 + m * C' * ((2 + 8 * Q * κ) * C'))
        ≤ y ^ (d + 1) * (y ^ (2 * a + b + 1) + y ^ (2 * a + b + 1)) := by
          gcongr
          · exact hy1 _
          · calc (m : ℝ) * C' * ((2 + 8 * Q * κ) * C') ≤ y * y ^ a * (y ^ b * y ^ a) := by gcongr
              _ = y ^ (2 * a + b + 1) := by ring
      _ ≤ y ^ (d + 1) * (y * y ^ (2 * a + b + 1)) := by rw [← two_mul]; gcongr; linarith
      _ = y ^ e := by ring
      _ ≤ _ := h_le_4222
  · calc (2 : ℝ) ^ d * x * (c' * x ^ c') ≤ y ^ (d + 1) * y ^ a := by
          gcongr
          exact mul_pow_le_pow hc' (by linarith) hxy hy (by omega)
      _ = y ^ (d + 1 + a) := by ring
      _ ≤ y ^ e := pow_le_pow_right₀ hy (by omega)
      _ ≤ _ := h_le_4222

private lemma arithmetic_size_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) {i b d m h_loc_9676 c' : ℕ} (hd : d ≤ G^[i] b)
    (hm : m ≤ G^[i] b) (h_mem_738 : h_loc_9676 ≤ G^[i] b) (hc' : c' ≤ G^[i] b) : arithmetic_size_bound_1 d m h_loc_9676 c' ≤ G^[i + 12] b := by
  have h1 : h_loc_9676 + c' ≤ G^[i + 1] b := hG.lev_100 h_mem_738 hc'
  have ha : h_loc_9676 + c' + 1 ≤ G^[i + 2] b := hG.step_succ_le_step h1
  have harnack_imaginary_part : h_loc_9676 + c' + 1 + 1 ≤ G^[i + 3] b := hG.step_succ_le_step ha
  have exists_normalized_moment_derivative : d + 1 ≤ G^[i + 3] b := hG.up (hG.step_succ_le_step hd) (by omega)
  have hb : (h_loc_9676 + c' + 1 + 1) * (d + 1) ≤ G^[i + 4] b := hG.mat_101 harnack_imaginary_part exists_normalized_moment_derivative
  have h_loc_13632 : 2 * (h_loc_9676 + c' + 1) ≤ G^[i + 3] b := hG.mat_101 (hG.exists_uniform_auxiliary_threshold (by norm_num)) ha
  have hda : d + 2 * (h_loc_9676 + c' + 1) ≤ G^[i + 4] b := hG.lev_100 (hG.up hd (by omega)) h_loc_13632
  have h_le_8367 : d + 2 * (h_loc_9676 + c' + 1) + (h_loc_9676 + c' + 1 + 1) * (d + 1) ≤ G^[i + 5] b := hG.lev_100 hda hb
  have he : coordinate_offset d h_loc_9676 c' ≤ G^[i + 6] b :=
    hG.lev_100 h_le_8367 (hG.exists_uniform_auxiliary_threshold (i := i + 3) (by norm_num))
  have mem_base_of_mem_dvr_localizations : 10 + h_loc_9676 ≤ G^[i + 3] b := hG.lev_100 (hG.exists_uniform_auxiliary_threshold (by norm_num)) (hG.up h_mem_738 (by omega))
  have height_pair_one : 10 + h_loc_9676 + c' ≤ G^[i + 4] b := hG.lev_100 mem_base_of_mem_dvr_localizations (hG.up hc' (by omega))
  have ht : 10 + h_loc_9676 + c' + m ≤ G^[i + 5] b := hG.lev_100 height_pair_one (hG.up hm (by omega))
  have hp : (10 + h_loc_9676 + c' + m) ^ coordinate_offset d h_loc_9676 c' ≤ G^[i + 7] b := hG.pow_le_span_bounded_monomials (hG.up ht (by omega)) he
  exact hG.up (hG.lev_100 hp (hG.up he (by omega))) (by omega)

theorem iterate_bound_of_polynomial_growth {G : ℕ → ℕ} (hG : Num_100 G) {i b d m h_loc_9676 c' D : ℕ} {κ C' : ℝ} (hd : d ≤ G^[i] b)
    (hm : m ≤ G^[i] b) (h_mem_738 : h_loc_9676 ≤ G^[i] b) (hc' : c' ≤ G^[i] b) (hD : 1 ≤ D) (hκ₁ : 1 ≤ κ)
    (hκ : κ ≤ h_loc_9676 * (D : ℝ) ^ h_loc_9676) (hC₁ : 1 ≤ C') (hC : C' ≤ c' * (D : ℝ) ^ c') :
    (2 ^ d * D : ℝ) * (1 + m * C' * ((2 + 8 * (⌈8 * κ⌉₊ ^ d : ℕ) * κ) * C')) ≤
        (G^[i + 12] b : ℕ) * (D : ℝ) ^ G^[i + 12] b ∧
      (2 ^ d * D : ℝ) * (c' * (D : ℝ) ^ c') ≤ (G^[i + 12] b : ℕ) * (D : ℝ) ^ G^[i + 12] b := by
  obtain ⟨h₁, h₂⟩ := arithmetic_size_estimate_1 hD hκ₁ hκ hC₁ hC
  have hc := arithmetic_size_le_iterate hG hd hm h_mem_738 hc'
  have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD
  have hmono : ((arithmetic_size_bound_1 d m h_loc_9676 c' : ℕ) : ℝ) * (D : ℝ) ^ arithmetic_size_bound_1 d m h_loc_9676 c' ≤
      (G^[i + 12] b : ℕ) * (D : ℝ) ^ G^[i + 12] b := by
    gcongr
  exact ⟨h₁.trans hmono, h₂.trans hmono⟩

end w_arith.scalar_extension_condition_1.symplectic_positivity_condition
