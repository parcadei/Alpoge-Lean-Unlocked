module

public import P.GaloisApproximationBound_M15497

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane CongruenceSubgroup Complex
open scoped MatrixGroups ModularForm

private lemma cusp_form_fourier_has_sum {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (hf : has_fourier_coefficients f a)
    (τ : ℍ) : HasSum (fun n : ℕ ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ) := by
  have h1 : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  have hs := ModularForm.hasSum_qExpansion (f := f) one_pos h1 τ
  convert hs using 3 with n
  exact (hf n).symm

private noncomputable def translated_upper_half_plane_point (p : ℕ) (hp : 0 < p) (τ : ℍ) (j : ℕ) : ℍ :=
  UpperHalfPlane.mk ((τ + j) / p) (by
    have : (((τ : ℂ) + j) / p).im = τ.im / p := by simp [Complex.div_natCast_im]
    rw [this]; exact div_pos τ.im_pos (by exact_mod_cast hp))

private noncomputable def augment_witt_coordinates (p : ℕ) (hp : 0 < p) (τ : ℍ) : ℍ :=
  UpperHalfPlane.mk (p * τ) (by
    have : ((p : ℂ) * τ).im = p * τ.im := by simp
    rw [this]; exact mul_pos (by exact_mod_cast hp) τ.im_pos)

private lemma q_param_translate_pow (p : ℕ) (hp : 0 < p) (τ : ℍ) (j n : ℕ) :
    Function.Periodic.qParam 1 (translated_upper_half_plane_point p hp τ j) ^ n =
      Function.Periodic.qParam p τ ^ n * (cexp (2 * Real.pi * Complex.I / p) ^ n) ^ j := by
  simp only [Function.Periodic.qParam, translated_upper_half_plane_point, coe_mk, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

private lemma q_param_pow_period_mul (p : ℕ) (hp : 0 < p) (τ : ℍ) (m : ℕ) :
    Function.Periodic.qParam p τ ^ (p * m) = Function.Periodic.qParam 1 τ ^ m := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma q_param_dilate_pow (p : ℕ) (hp : 0 < p) (τ : ℍ) (k : ℕ) :
    Function.Periodic.qParam 1 (augment_witt_coordinates p hp τ) ^ k = Function.Periodic.qParam 1 τ ^ (p * k) := by
  simp only [Function.Periodic.qParam, augment_witt_coordinates, coe_mk, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma sum_root_of_unity_powers (p : ℕ) (hp : 0 < p) (n : ℕ) :
    ∑ j ∈ Finset.range p, (cexp (2 * Real.pi * Complex.I / p) ^ n) ^ j =
      if p ∣ n then (p : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp p hp.ne'
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd n).mpr h]
    simp
  · have h1 : cexp (2 * Real.pi * Complex.I / p) ^ n ≠ 1 :=
      fun h' ↦ h ((hζ.pow_eq_one_iff_dvd n).mp h')
    rw [geom_sum_eq h1, ← pow_mul, mul_comm n p, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div]

private lemma injective_nat_mul_left (p : ℕ) (hp : 0 < p) :
    Function.Injective (fun m : ℕ ↦ p * m) :=
  fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp h

private lemma dvd_indicator_eq_zero_off_range (p : ℕ) (F : ℕ → ℂ) (x : ℕ)
    (hx : x ∉ Set.range (fun m : ℕ ↦ p * m)) :
    (if p ∣ x then F x else 0) = 0 := by
  rw [ite_eq_right_iff]
  rintro ⟨c, rfl⟩
  exact absurd ⟨c, rfl⟩ hx

private lemma has_sum_cusp_translate_sum {M p : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : has_fourier_coefficients f a) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (p : ℂ) * a (p * m) * Function.Periodic.qParam 1 τ ^ m)
      (∑ j ∈ Finset.range p, f (translated_upper_half_plane_point p hp τ j)) := by
  have hj : ∀ j ∈ Finset.range p, HasSum (fun n : ℕ ↦ (a n : ℂ) *
      (Function.Periodic.qParam p τ ^ n * (cexp (2 * Real.pi * Complex.I / p) ^ n) ^ j))
      (f (translated_upper_half_plane_point p hp τ j)) := fun j _ ↦ by
    simpa [q_param_translate_pow] using cusp_form_fourier_has_sum f a hf (translated_upper_half_plane_point p hp τ j)
  have hF : HasSum (fun n : ℕ ↦ if p ∣ n then (p : ℂ) * a n * Function.Periodic.qParam p τ ^ n
      else 0) (∑ j ∈ Finset.range p, f (translated_upper_half_plane_point p hp τ j)) := by
    convert hasSum_sum hj using 1
    funext n
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_root_of_unity_powers p hp n]
    split_ifs <;> ring
  rw [← (injective_nat_mul_left p hp).hasSum_iff (dvd_indicator_eq_zero_off_range p _)] at hF
  convert hF using 1
  funext m
  simp [q_param_pow_period_mul p hp]

private lemma has_sum_cusp_dilation {M p : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : has_fourier_coefficients f a) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ if p ∣ m then (a (m / p) : ℂ) * Function.Periodic.qParam 1 τ ^ m else 0)
      (f (augment_witt_coordinates p hp τ)) := by
  rw [← (injective_nat_mul_left p hp).hasSum_iff (dvd_indicator_eq_zero_off_range p _)]
  convert cusp_form_fourier_has_sum f a hf (augment_witt_coordinates p hp τ) using 1
  funext k
  simp [q_param_dilate_pow, Nat.mul_div_cancel_left k hp]

private lemma sum_cusp_translates {M p : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : has_fourier_coefficients f a) (e : ℤ)
    (hrec : ∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) (τ : ℍ) :
    ∑ j ∈ Finset.range p, f (translated_upper_half_plane_point p hp τ j) =
      p * (e * f τ - p * f (augment_witt_coordinates p hp τ)) := by
  have h2 := (((cusp_form_fourier_has_sum f a hf τ).mul_left (e : ℂ)).sub
    ((has_sum_cusp_dilation hp f a hf τ).mul_left (p : ℂ))).mul_left (p : ℂ)
  refine (has_sum_cusp_translate_sum hp f a hf τ).unique ?_
  convert h2 using 1
  funext m
  rw [hrec m]
  split_ifs <;> push_cast <;> ring

private lemma denom_lower_unipotent (N : ℕ) (τ : ℍ) :
    denom (modular_matrix_2 N) τ = (N : ℂ) * τ + 1 := by
  rw [ModularGroup.denom_apply]
  simp [modular_matrix_2]

private lemma lower_unipotent_mem_gamma_zero (N : ℕ) : modular_matrix_2 N ∈ Gamma0 N := by
  rw [Gamma0_mem]
  simp [modular_matrix_2]

private lemma modular_matrix_factorization {p K : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 (p * K)) 2) (τ : ℍ)
    (j r : ℕ) (δ : SL(2, ℤ)) (hδ : δ ∈ Gamma0 (p * K))
    (h_loc_21243 : !![1, (j : ℤ); 0, (p : ℤ) ^ 1] * (modular_matrix_2 (p * K) : Matrix (Fin 2) (Fin 2) ℤ) =
      (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, (r : ℤ); 0, (p : ℤ) ^ 1]) :
    f (translated_upper_half_plane_point p hp (modular_matrix_2 (p * K) • τ) j) =
      (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f (translated_upper_half_plane_point p hp τ r) := by
  have symplectic_entry_eq_dot_product := congrFun (congrFun h_loc_21243 0) 0
  have h_loc_17818 := congrFun (congrFun h_loc_21243 0) 1
  have frame_sub_ne_zero := congrFun (congrFun h_loc_21243 1) 0
  have h_loc_8636 := congrFun (congrFun h_loc_21243 1) 1
  simp [modular_matrix_2, Matrix.mul_apply, Fin.sum_univ_two] at symplectic_entry_eq_dot_product h_loc_17818 frame_sub_ne_zero h_loc_8636
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hc : (((p * K : ℕ) : ℂ) * τ + 1) ≠ 0 := by
    rw [← denom_lower_unipotent]; exact denom_ne_zero _ _
  have hden : ((δ 1 0 : ℤ) : ℂ) * ((τ + r) / p) + ((δ 1 1 : ℤ) : ℂ) =
      ((p * K : ℕ) : ℂ) * τ + 1 := by
    field_simp
    have h_loc_20374 : ((δ 1 0 : ℤ) : ℂ) = p * (p * K) := by exact_mod_cast frame_sub_ne_zero.symm
    have h_loc_24256 : (p : ℂ) = (δ 1 0 : ℤ) * r + (δ 1 1 : ℤ) * p := by exact_mod_cast h_loc_8636
    push_cast
    linear_combination τ * h_loc_20374 - h_loc_24256
  have h_loc_15870 : ((δ 0 0 : ℤ) : ℂ) = 1 + j * (p * K) := by exact_mod_cast symplectic_entry_eq_dot_product.symm
  have h_loc_20178 : (j : ℂ) = (δ 0 0 : ℤ) * r + (δ 0 1 : ℤ) * p := by exact_mod_cast h_loc_17818
  have wed_100 : ((modular_matrix_2 (p * K) • τ : ℍ) : ℂ) = τ / (((p * K : ℕ) : ℂ) * τ + 1) := by
    rw [coe_specialLinearGroup_apply]
    simp [modular_matrix_2]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : δ • translated_upper_half_plane_point p hp τ r = translated_upper_half_plane_point p hp (modular_matrix_2 (p * K) • τ) j := by
    ext
    rw [coe_specialLinearGroup_apply]
    simp only [translated_upper_half_plane_point, coe_mk, wed_100]
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    rw [hden]
    push_cast at hc ⊢
    field_simp
    have nor_101 : (τ : ℂ) * p * K + 1 ≠ 0 := by convert hc using 1; ring
    rw [div_add' _ _ _ nor_101, div_left_inj' nor_101]
    linear_combination τ * h_loc_15870 - h_loc_20178
  rw [← exists_ad_nilpotent_eigenvector_of_row_pairings, SlashInvariantForm.slash_action_eqn_SL'' f hδ, ModularGroup.denom_apply]
  simp only [translated_upper_half_plane_point, coe_mk]
  rw [hden]
  norm_cast

private lemma cusp_translate_sum_transformation {p K : ℕ} (hp : p.Prime) (f : CuspForm (Gamma0 (p * K)) 2)
    (hU : gamma_zero_prime_power_coset_permutation) (τ : ℍ) :
    ∑ j ∈ Finset.range p, f (translated_upper_half_plane_point p hp.pos (modular_matrix_2 (p * K) • τ) j) =
      (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * ∑ j ∈ Finset.range p, f (translated_upper_half_plane_point p hp.pos τ j) := by
  obtain ⟨ρ, δ, hδ⟩ :=
    hU (p * K) p 1 hp (dvd_mul_right p K) (modular_matrix_2 (p * K)) (lower_unipotent_mem_gamma_zero _)
  have h_mem_921 : ∀ i, δ i ∈ Gamma0 (p * K) := fun i ↦ by
    simpa using mul_mem (Gamma1_in_Gamma0 _ (hδ i).1) (lower_unipotent_mem_gamma_zero (p * K))
  have hr : Finset.range p = Finset.range (p ^ 1) := by rw [pow_one]
  rw [Finset.mul_sum, hr, Finset.sum_range, Finset.sum_range,
    ← Equiv.sum_comp ρ (fun i ↦ (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f (translated_upper_half_plane_point p hp.pos τ i))]
  exact Finset.sum_congr rfl fun i _ ↦ modular_matrix_factorization hp.pos f τ i (ρ i) (δ i) (h_mem_921 i) (hδ i).2

private lemma cusp_dilation_transformation {p K : ℕ} (hp : p.Prime) (f : CuspForm (Gamma0 (p * K)) 2)
    (a : ℕ → ℤ) (hf : has_fourier_coefficients f a) (e : ℤ)
    (hrec : ∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) (hU : gamma_zero_prime_power_coset_permutation)
    (τ : ℍ) :
    f (augment_witt_coordinates p hp.pos (modular_matrix_2 (p * K) • τ)) =
      (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f (augment_witt_coordinates p hp.pos τ) := by
  have decode_assignment := sum_cusp_translates hp.pos f a hf e hrec (modular_matrix_2 (p * K) • τ)
  have E2 := sum_cusp_translates hp.pos f a hf e hrec τ
  have indexed_polynomial_row := cusp_translate_sum_transformation hp f hU τ
  have finitary_prime_condition : f (modular_matrix_2 (p * K) • τ) = (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f τ := by
    rw [SlashInvariantForm.slash_action_eqn_SL'' f (lower_unipotent_mem_gamma_zero _), denom_lower_unipotent]
    norm_cast
  have hp2 : (p : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
  apply mul_left_cancel₀ hp2
  linear_combination decode_assignment - indexed_polynomial_row - (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * E2 + (p : ℂ) * e * finitary_prime_condition

private lemma slash_modular_matrix_invariance {p K : ℕ} (hp : p.Prime) (f : CuspForm (Gamma0 (p * K)) 2)
    (a : ℕ → ℤ) (hf : has_fourier_coefficients f a) (e : ℤ)
    (hrec : ∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) (hU : gamma_zero_prime_power_coset_permutation) :
    (f : ℍ → ℂ) ∣[(2 : ℤ)] modular_matrix_2 K = f := by
  funext σ
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hd := denom_ne_zero (modular_matrix_2 K) σ
  rw [denom_lower_unipotent] at hd
  have h1 : augment_witt_coordinates p hp.pos (modular_matrix_2 (p * K) • translated_upper_half_plane_point p hp.pos σ 0) = modular_matrix_2 K • σ := by
    ext
    simp only [augment_witt_coordinates, translated_upper_half_plane_point, coe_mk, coe_specialLinearGroup_apply]
    simp [modular_matrix_2]
    field_simp
  have h2 : augment_witt_coordinates p hp.pos (translated_upper_half_plane_point p hp.pos σ 0) = σ := by
    ext
    simp only [augment_witt_coordinates, translated_upper_half_plane_point, coe_mk]
    field_simp
    simp
  have h3 : ((p * K : ℕ) : ℂ) * (translated_upper_half_plane_point p hp.pos σ 0 : ℂ) + 1 = (K : ℂ) * σ + 1 := by
    simp only [translated_upper_half_plane_point, coe_mk]
    push_cast
    field_simp
    simp
  have h := cusp_dilation_transformation hp f a hf e hrec hU (translated_upper_half_plane_point p hp.pos σ 0)
  rw [h1, h2, h3] at h
  rw [ModularForm.SL_slash_apply, h, denom_lower_unipotent, zpow_neg, zpow_two]
  field_simp

theorem weierstrass_prime_matrix_identity : weierstrass_polynomial_bound := by
  intro h_loc_21587 h_arg_3926 hU a M p e hp hL hrec h_loc_18412
  obtain ⟨K, rfl⟩ := h_loc_18412
  obtain ⟨hM1, ⟨f, hf⟩, stable_subspace_of_commuting_span⟩ := hL
  have hK : 1 ≤ K := Nat.pos_of_ne_zero (by rintro rfl; simp at hM1)
  apply stable_subspace_of_commuting_span p hp (dvd_mul_right p K)
  rw [Nat.mul_div_cancel_left K hp.pos]
  refine h_loc_21587 (p * K) K f a hM1 hK hf ?_
  let S : Subgroup SL(2, ℤ) :=
    { carrier := {γ | (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f}
      one_mem' := SlashAction.slash_one _ _
      mul_mem' := fun {x y} hx hy ↦ by
        rw [Set.mem_ofPred_eq, SlashAction.slash_mul, hx, hy]
      inv_mem' := fun {x} hx ↦ by
        rw [Set.mem_ofPred_eq]
        conv_lhs => rw [← hx, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] }
  have h0 : Gamma0 (p * K) ≤ S := fun γ hγ ↦ by
    show (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f
    rw [ModularForm.SL_slash]
    exact SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)
  have wed_100 : modular_matrix_2 K ∈ S := slash_modular_matrix_invariance hp f a hf e hrec hU
  have hle := sup_le h0 ((Subgroup.zpowers_le (H := S)).mpr wed_100)
  rw [h_arg_3926 K p hp] at hle
  exact fun γ hγ ↦ hle hγ

end Corollaries_1
