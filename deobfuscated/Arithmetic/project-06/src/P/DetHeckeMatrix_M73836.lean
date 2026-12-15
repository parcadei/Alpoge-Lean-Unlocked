module
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.NumberTheory.Divisors

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix
open scoped MatrixGroups

def bounded_index_pairs_1 (M : ℕ) : Finset (ℕ × ℕ) :=
  (M.divisors ×ˢ Finset.range M).filter fun x => x.2 < x.1

def hecke_matrix (M : ℕ) (x : ℕ × ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(x.1 : ℤ), (x.2 : ℤ); 0, ((M / x.1 : ℕ) : ℤ)]

private theorem mem_divisor_pairs_iff {M : ℕ} {x : ℕ × ℕ} :
    x ∈ bounded_index_pairs_1 M ↔ x.1 ∣ M ∧ M ≠ 0 ∧ x.2 < M ∧ x.2 < x.1 := by
  simp [bounded_index_pairs_1, Nat.mem_divisors, and_assoc]

theorem det_hecke_matrix {M : ℕ} {x : ℕ × ℕ} (hx : x ∈ bounded_index_pairs_1 M) : (hecke_matrix M x).det = M := by
  obtain ⟨hdvd, -, -, -⟩ := mem_divisor_pairs_iff.mp hx
  rw [hecke_matrix, Matrix.det_fin_two_of]
  simp only [mul_zero, sub_zero]
  exact_mod_cast Nat.mul_div_cancel' hdvd

theorem exists_hecke_matrix_decomposition {M : ℕ} (hM : 0 < M) (Z : Matrix (Fin 2) (Fin 2) ℤ) (int_109 : Z.det = M) :
    ∃ x ∈ bounded_index_pairs_1 M, ∃ γ : SL(2, ℤ), Z = hecke_matrix M x * γ.1 := by
  have dif_105 : Z 0 0 * Z 1 1 - Z 0 1 * Z 1 0 = M := by rw [← int_109, Matrix.det_fin_two]
  have h_loc_9115 := Int.gcd_eq_gcd_ab (Z 1 0) (Z 1 1)
  obtain ⟨c', hc'⟩ : ((Z 1 0).gcd (Z 1 1) : ℤ) ∣ Z 1 0 := Int.gcd_dvd_left ..
  obtain ⟨d', hd'⟩ : ((Z 1 0).gcd (Z 1 1) : ℤ) ∣ Z 1 1 := Int.gcd_dvd_right ..
  have hg0 : (0 : ℤ) ≤ ((Z 1 0).gcd (Z 1 1) : ℤ) := Int.natCast_nonneg _
  generalize ((Z 1 0).gcd (Z 1 1) : ℤ) = g at h_loc_9115 hc' hd' hg0
  generalize Int.gcdA (Z 1 0) (Z 1 1) = A at h_loc_9115
  generalize Int.gcdB (Z 1 0) (Z 1 1) = B at h_loc_9115
  have h_loc_2405 : (M : ℤ) = (Z 0 0 * d' - Z 0 1 * c') * g := by
    rw [← dif_105, hc', hd']
    ring
  have h_lt_1269 : (0 : ℤ) < M := by exact_mod_cast hM
  have hg : 0 < g := by
    rcases hg0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at h_loc_2405
      omega
  have ha : 0 < Z 0 0 * d' - Z 0 1 * c' := by nlinarith
  generalize h_arg_1638 : Z 0 0 * d' - Z 0 1 * c' = a at h_loc_2405 ha
  have hunit : c' * A + d' * B = 1 := by
    have h1 : g * (c' * A + d' * B) = g * 1 := by rw [hc', hd'] at h_loc_9115; linear_combination -h_loc_9115
    exact mul_left_cancel₀ hg.ne' h1
  set b : ℤ := Z 0 0 * A + Z 0 1 * B with hb
  set k : ℤ := -(b / a) with hk
  let S : SL(2, ℤ) := ⟨!![d', A + d' * k; -c', B - c' * k], by
    rw [Matrix.det_fin_two_of]
    linear_combination hunit⟩
  have hr0 : 0 ≤ b % a := Int.emod_nonneg _ ha.ne'
  have hr1 : b % a < a := Int.emod_lt_of_pos _ ha
  have haM : a ≤ M := by nlinarith
  have h_loc_13906 : ((M / a.toNat : ℕ) : ℤ) = g := by
    have hM' : M = a.toNat * g.toNat := by
      have : ((a.toNat * g.toNat : ℕ) : ℤ) = M := by
        push_cast
        rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hg.le, h_loc_2405]
      exact_mod_cast this.symm
    rw [hM', Nat.mul_div_cancel_left _ (by omega)]
    exact Int.toNat_of_nonneg hg.le
  have hmem : (a.toNat, (b % a).toNat) ∈ bounded_index_pairs_1 M := by
    have hM' : M = a.toNat * g.toNat := by
      have : ((a.toNat * g.toNat : ℕ) : ℤ) = M := by
        push_cast
        rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hg.le, h_loc_2405]
      exact_mod_cast this.symm
    refine mem_divisor_pairs_iff.mpr ⟨⟨g.toNat, hM'⟩, hM.ne', ?_, ?_⟩ <;> simp only <;> omega
  have hH : hecke_matrix M (a.toNat, (b % a).toNat) = !![a, b % a; 0, g] := by
    rw [hecke_matrix]
    simp only [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hr0, h_loc_13906]
  have hZS : Z * S.1 = hecke_matrix M (a.toNat, (b % a).toNat) := by
    rw [hH]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_two, Int.emod_def]
    · linear_combination h_arg_1638
    · linear_combination -hb + k * h_arg_1638 + a * hk
    · linear_combination d' * hc' - c' * hd'
    · linear_combination -h_loc_9115 + k * (d' * hc' - c' * hd')
  refine ⟨_, hmem, S⁻¹, ?_⟩
  rw [← hZS, Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]

theorem hecke_representative_unique_2 {M : ℕ} {x y : ℕ × ℕ} (hx : x ∈ bounded_index_pairs_1 M) (hy : y ∈ bounded_index_pairs_1 M)
    (γ : SL(2, ℤ)) (h : hecke_matrix M x * γ.1 = hecke_matrix M y) : x = y := by
  obtain ⟨hxd, first_period_eq, h_arg_14135, h_arg_1245⟩ := mem_divisor_pairs_iff.mp hx
  obtain ⟨h_loc_14963, -, h_arg_10048, h_le_4318⟩ := mem_divisor_pairs_iff.mp hy
  have hex : 0 < M / x.1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero first_period_eq) hxd) (by omega)
  have h_loc_17223 : 0 < M / y.1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero first_period_eq) h_loc_14963) (by omega)
  have dif_105 : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact γ.2
  have symplectic_entry_eq_dot_product := congrFun (congrFun h 0) 0
  have h_loc_17818 := congrFun (congrFun h 0) 1
  have frame_sub_ne_zero := congrFun (congrFun h 1) 0
  have h_loc_8636 := congrFun (congrFun h 1) 1
  simp only [hecke_matrix, Int.natCast_ediv, Fin.isValue, Matrix.mul_apply, of_apply, cons_val',
    cons_val_fin_one, cons_val_zero, Fin.sum_univ_two, cons_val_one, zero_mul, zero_add,
    mul_eq_zero] at symplectic_entry_eq_dot_product h_loc_17818 frame_sub_ne_zero h_loc_8636
  have hex' : (0 : ℤ) < (M : ℤ) / (x.1 : ℤ) := by exact_mod_cast hex
  have h_loc_21074 : (0 : ℤ) < (M : ℤ) / (y.1 : ℤ) := by exact_mod_cast h_loc_17223
  have hr : γ.1 1 0 = 0 := frame_sub_ne_zero.resolve_left hex'.ne'
  rw [hr, mul_zero, sub_zero] at dif_105
  rw [hr, mul_zero, add_zero] at symplectic_entry_eq_dot_product
  have hs : 0 < γ.1 1 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hp : 0 < γ.1 0 0 := by nlinarith
  have hs1 : γ.1 1 1 = 1 := by nlinarith
  have hp1 : γ.1 0 0 = 1 := by nlinarith
  rw [hp1, mul_one] at symplectic_entry_eq_dot_product
  rw [hs1, mul_one] at h_loc_17818
  have h21 : (x.2 : ℤ) < x.1 := by exact_mod_cast h_arg_1245
  have h_ne_zero_751 : (y.2 : ℤ) < y.1 := by exact_mod_cast h_le_4318
  have h_loc_5468 : (0 : ℤ) ≤ x.2 := Int.natCast_nonneg _
  have h_loc_8562 : (0 : ℤ) ≤ y.2 := Int.natCast_nonneg _
  have hq : γ.1 0 1 = 0 := by
    rcases lt_trichotomy (γ.1 0 1) 0 with hq | hq | hq
    · nlinarith
    · exact hq
    · nlinarith
  rw [hq, mul_zero, zero_add] at h_loc_17818
  exact Prod.ext (by exact_mod_cast symplectic_entry_eq_dot_product) (by exact_mod_cast h_loc_17818)

private noncomputable def matrix_index_pair (M : ℕ) (Z : Matrix (Fin 2) (Fin 2) ℤ) : ℕ × ℕ :=
  Classical.epsilon fun x => x ∈ bounded_index_pairs_1 M ∧ ∃ γ : SL(2, ℤ), Z = hecke_matrix M x * γ.1

private theorem hecke_matrix_decomposition {M : ℕ} (hM : 0 < M) {Z : Matrix (Fin 2) (Fin 2) ℤ}
    (int_109 : Z.det = M) :
    matrix_index_pair M Z ∈ bounded_index_pairs_1 M ∧ ∃ γ : SL(2, ℤ), Z = hecke_matrix M (matrix_index_pair M Z) * γ.1 := by
  obtain ⟨x, hx, γ, h⟩ := exists_hecke_matrix_decomposition hM Z int_109
  exact Classical.epsilon_spec (p := fun x => x ∈ bounded_index_pairs_1 M ∧ ∃ γ : SL(2, ℤ),
    Z = hecke_matrix M x * γ.1) ⟨x, hx, γ, h⟩

private theorem hecke_reduction_inverse {M : ℕ} (hM : 0 < M) (g : SL(2, ℤ)) {x : ℕ × ℕ}
    (hx : x ∈ bounded_index_pairs_1 M) :
    matrix_index_pair M (g⁻¹.1 * hecke_matrix M (matrix_index_pair M (g.1 * hecke_matrix M x))) = x := by
  obtain ⟨hy, h_mem_1711, h1⟩ := hecke_matrix_decomposition hM (Z := g.1 * hecke_matrix M x)
    (by rw [Matrix.det_mul, g.2, one_mul, det_hecke_matrix hx])
  generalize matrix_index_pair M (g.1 * hecke_matrix M x) = y at hy h1 ⊢
  obtain ⟨hz, h_loc_19751, h2⟩ := hecke_matrix_decomposition hM (Z := g⁻¹.1 * hecke_matrix M y)
    (by rw [Matrix.det_mul, (g⁻¹).2, one_mul, det_hecke_matrix hy])
  generalize matrix_index_pair M (g⁻¹.1 * hecke_matrix M y) = z at hz h2 ⊢
  apply hecke_representative_unique_2 hz hx (h_loc_19751 * h_mem_1711)
  calc hecke_matrix M z * (h_loc_19751 * h_mem_1711).1 = hecke_matrix M z * h_loc_19751.1 * h_mem_1711.1 := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    _ = g⁻¹.1 * (hecke_matrix M y * h_mem_1711.1) := by rw [← h2, Matrix.mul_assoc]
    _ = hecke_matrix M x := by
        rw [← h1, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

theorem sum_representatives_left_invariant {β : Type*} [AddCommMonoid β] {M : ℕ} (hM : 0 < M)
    (Φ : Matrix (Fin 2) (Fin 2) ℤ → β)
    (hΦ : ∀ Z : Matrix (Fin 2) (Fin 2) ℤ, Z.det = M → ∀ γ : SL(2, ℤ), Φ (Z * γ.1) = Φ Z)
    (g : SL(2, ℤ)) :
    ∑ x ∈ bounded_index_pairs_1 M, Φ (g.1 * hecke_matrix M x) = ∑ x ∈ bounded_index_pairs_1 M, Φ (hecke_matrix M x) := by
  refine Finset.sum_nbij' (fun x => matrix_index_pair M (g.1 * hecke_matrix M x))
    (fun y => matrix_index_pair M (g⁻¹.1 * hecke_matrix M y)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact (hecke_matrix_decomposition hM (by rw [Matrix.det_mul, g.2, one_mul, det_hecke_matrix hx])).1
  · intro y hy
    exact (hecke_matrix_decomposition hM (by rw [Matrix.det_mul, (g⁻¹).2, one_mul, det_hecke_matrix hy])).1
  · intro x hx
    exact hecke_reduction_inverse hM g hx
  · intro y hy
    have := hecke_reduction_inverse hM g⁻¹ hy
    rwa [inv_inv] at this
  · intro x hx
    obtain ⟨hy, γ, h⟩ := hecke_matrix_decomposition hM (Z := g.1 * hecke_matrix M x)
      (by rw [Matrix.det_mul, g.2, one_mul, det_hecke_matrix hx])
    exact (congrArg Φ h).trans (hΦ _ (det_hecke_matrix hy) γ)

noncomputable def matrix_action_upper_half_plane (Z : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) : ℍ :=
  ofComplex (((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ))

private theorem integer_linear_form_ne_zero {u v : ℤ} (h : u ≠ 0 ∨ v ≠ 0) (τ : ℍ) : (u : ℂ) * τ + v ≠ 0 := by
  intro h0
  have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h0
  have twisted_real_part_cosine_bound := congrArg Complex.re h0
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, sub_zero, Complex.zero_re] at has_fderiv_at_im_of_has_deriv_at twisted_real_part_cosine_bound
  have hu : (u : ℝ) = 0 := by
    rcases mul_eq_zero.mp has_fderiv_at_im_of_has_deriv_at with h1 | h1
    · exact h1
    · exact absurd h1 τ.im_pos.ne'
  rw [hu, zero_mul, zero_add] at twisted_real_part_cosine_bound
  have hu' : u = 0 := by exact_mod_cast hu
  have hv' : v = 0 := by exact_mod_cast twisted_real_part_cosine_bound
  rcases h with h | h <;> contradiction

private theorem first_column_denominator_ne_zero {Z : Matrix (Fin 2) (Fin 2) ℤ} (int_109 : Z.det ≠ 0) (τ : ℍ) :
    (Z 0 0 : ℂ) - Z 1 0 * τ ≠ 0 := by
  have h : -Z 1 0 ≠ 0 ∨ Z 0 0 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply int_109
    rw [Matrix.det_fin_two, neg_eq_zero.mp hc.1, hc.2]
    ring
  have := integer_linear_form_ne_zero h τ
  push_cast at this
  convert this using 1
  ring

private theorem im_inverse_mobius (Z : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) :
    (((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ)).im =
      (Z.det : ℝ) * τ.im / Complex.normSq ((Z 0 0 : ℂ) - Z 1 0 * τ) := by
  rw [Complex.div_im, Matrix.det_fin_two]
  simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero, add_zero]
  push_cast
  rw [UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
  ring

theorem coe_matrix_action_upper_half_plane {Z : Matrix (Fin 2) (Fin 2) ℤ} (int_109 : 0 < Z.det) (τ : ℍ) :
    (matrix_action_upper_half_plane Z τ : ℂ) = ((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ) := by
  have has_fderiv_at_im_of_has_deriv_at : 0 < (((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ)).im := by
    rw [im_inverse_mobius]
    have hd : (0 : ℝ) < Z.det := by exact_mod_cast int_109
    exact div_pos (mul_pos hd τ.im_pos) (Complex.normSq_pos.mpr (first_column_denominator_ne_zero int_109.ne' τ))
  rw [matrix_action_upper_half_plane, ofComplex_apply_of_im_pos has_fderiv_at_im_of_has_deriv_at]

private theorem mobius_div_clear_denominator (N D p q r s : ℂ) (hD : D ≠ 0) :
    (p * (N / D) + q) / (r * (N / D) + s) = (p * N + q * D) / (r * N + s * D) := by
  rw [show p * (N / D) + q = (p * N + q * D) / D by field_simp,
    show r * (N / D) + s = (r * N + s * D) / D by field_simp, div_div_div_cancel_right₀ hD]

private theorem inverse_mobius_div_clear_denominator (N D a b c d : ℂ) (hD : D ≠ 0) :
    (d * (N / D) - b) / (a - c * (N / D)) = (d * N - b * D) / (a * D - c * N) := by
  rw [show d * (N / D) - b = (d * N - b * D) / D by field_simp,
    show a - c * (N / D) = (a * D - c * N) / D by field_simp, div_div_div_cancel_right₀ hD]

theorem matrix_action_mul_right_1 {Z : Matrix (Fin 2) (Fin 2) ℤ} (int_109 : 0 < Z.det) (γ : SL(2, ℤ)) (τ : ℍ) :
    matrix_action_upper_half_plane (Z * γ.1) τ = γ⁻¹ • matrix_action_upper_half_plane Z τ := by
  have dif_105 : 0 < (Z * γ.1).det := by rw [Matrix.det_mul, γ.2, mul_one]; exact int_109
  apply UpperHalfPlane.ext
  rw [coe_matrix_action_upper_half_plane dif_105, coe_specialLinearGroup_apply, coe_matrix_action_upper_half_plane int_109,
    mobius_div_clear_denominator _ _ _ _ _ _ (first_column_denominator_ne_zero int_109.ne' τ), Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  congr 1 <;> ring

theorem matrix_action_mul_smul {Z : Matrix (Fin 2) (Fin 2) ℤ} (int_109 : 0 < Z.det) (g : SL(2, ℤ)) (τ : ℍ) :
    matrix_action_upper_half_plane (g.1 * Z) (g • τ) = matrix_action_upper_half_plane Z τ := by
  have dif_105 : 0 < (g.1 * Z).det := by rw [Matrix.det_mul, g.2, one_mul]; exact int_109
  have hg : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.2
  have hD : (g.1 1 0 : ℂ) * τ + g.1 1 1 ≠ 0 := by
    refine integer_linear_form_ne_zero ?_ τ
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at hg
    simp at hg
  apply UpperHalfPlane.ext
  rw [coe_matrix_action_upper_half_plane dif_105, coe_specialLinearGroup_apply, coe_matrix_action_upper_half_plane int_109]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [inverse_mobius_div_clear_denominator _ _ _ _ _ _ hD]
  have h_loc_20745 : (g.1 0 0 : ℂ) * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by exact_mod_cast hg
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  congr 1
  · linear_combination ((Z 1 1 : ℂ) * τ - Z 0 1) * h_loc_20745
  · linear_combination ((Z 0 0 : ℂ) - Z 1 0 * τ) * h_loc_20745

end Corollaries_1
