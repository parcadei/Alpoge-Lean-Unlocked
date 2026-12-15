module
public import P.ModularTransform_M58719

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup Matrix.GeneralLinearGroup
open scoped MatrixGroups ModularForm

private lemma sigma_upper_triangular (a b d : ℝ) (eventually_det_norm_controls_sum : 0 ≤ a * d) (c : ℂ) :
    σ (upper_triangular_element a b d) c = c := by
  unfold upper_triangular_element
  split_ifs with h
  · simp [σ]
  · have hpos : 0 < a * d := lt_of_le_of_ne eventually_det_norm_controls_sum (Ne.symm h)
    simp [σ, Matrix.det_fin_two, hpos]

private lemma sigma_special_linear (g : SL(2, ℤ)) (c : ℂ) : σ (g : GL (Fin 2) ℝ) c = c := by
  simp [σ]

private lemma modular_transform_add (M h l : ℕ) (g : SL(2, ℤ)) (G H : ℍ → ℂ) :
    modular_transform M h l g (G + H) = modular_transform M h l g G + modular_transform M h l g H := by
  unfold modular_transform
  simp only [SlashAction.add_slash, Finset.sum_add_distrib]
  split_ifs <;> abel

private lemma modular_transform_zero (M h l : ℕ) (g : SL(2, ℤ)) : modular_transform M h l g 0 = 0 := by
  unfold modular_transform
  simp [SlashAction.zero_slash]

private lemma modular_transform_smul (M h l : ℕ) (g : SL(2, ℤ)) (c : ℂ) (G : ℍ → ℂ) :
    modular_transform M h l g (c • G) = c • modular_transform M h l g G := by
  unfold modular_transform
  have h1 : ∀ j : ℕ, σ (upper_triangular_element 1 ((h * j : ℕ) : ℝ) l) c = c := fun j ↦
    sigma_upper_triangular _ _ _ (by positivity) c
  have h2 : σ ((g : GL (Fin 2) ℝ) * upper_triangular_element l 0 1) c = c := by
    rw [σ_mul, sigma_upper_triangular _ _ _ (by positivity), sigma_special_linear]
  simp only [ModularForm.smul_slash, h1, h2, Finset.smul_sum, smul_add]
  split_ifs <;> simp

private lemma modular_transform_sum {ι : Type*} (M h l : ℕ) (g : SL(2, ℤ)) (s : Finset ι)
    (G : ι → ℍ → ℂ) :
    modular_transform M h l g (∑ i ∈ s, G i) = ∑ i ∈ s, modular_transform M h l g (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [modular_transform_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, modular_transform_add, ih]

private lemma modular_transform_eq_identity {M h l : ℕ} {g : SL(2, ℤ)} (hg : g ∈ Gamma0 M) {F : ℍ → ℂ}
    (hF : ∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F) :
    modular_transform M h l g F = modular_transform M h l 1 F := by
  unfold modular_transform
  congr 1
  split_ifs
  · rfl
  · rw [SlashAction.slash_mul, ← ModularForm.SL_slash, hF g hg]
    simp

private lemma cusp_form_slash_eq {M : ℕ} (f : CuspForm (Gamma0 M) 2) :
    ∀ γ ∈ Gamma0 M, (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f := by
  intro γ hγ
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn f _ ⟨γ, hγ, rfl⟩

private lemma has_sum_q_expansion_one {N : ℕ} (f : CuspForm (Gamma0 N) 2) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (qExpansion 1 f).coeff m * Function.Periodic.qParam 1 (τ : ℂ) ^ m)
      (f τ) := by
  have h1 : (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  exact ModularForm.hasSum_qExpansion f one_pos h1 τ

private lemma modular_transform_of_hecke_recurrence (h_loc_18205 : prime_residue_condition_2) {M h l : ℕ} {e : ℤ} (a : ℕ → ℤ)
    (f : CuspForm (Gamma0 M) 2) (hf : has_fourier_coefficients f a) (hl : l.Prime) (hlh : ¬ l ∣ h)
    (hrec : ∀ n, a (l * n) = e * a n - if l ∣ n ∧ ¬ l ∣ M then l * a (n / l) else 0) :
    modular_transform M h l 1 f = (e : ℂ) • (f : ℍ → ℂ) := by
  have hf' : ∀ n : ℕ, (qExpansion 1 f).coeff n = (a n : ℂ) := hf
  have hsum : ∀ τ : ℍ,
      HasSum (fun n : ℕ ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ) := by
    intro τ
    simpa [hf'] using has_sum_q_expansion_one f τ
  funext τ
  refine (h_loc_18205.1 M h l f (fun n ↦ (a n : ℂ)) hl hlh hsum τ).unique ?_
  convert (hsum τ).mul_left (e : ℂ) using 1
  funext n
  rw [hrec n]
  split_ifs <;> push_cast <;> ring

private lemma coe_sl_to_gl_apply (g : SL(2, ℤ)) (i j : Fin 2) :
    (g : GL (Fin 2) ℝ) i j = (g i j : ℝ) := by
  simp

private lemma coe_special_linear_pow (g : SL(2, ℤ)) (k : ℕ) :
    ((g ^ k : SL(2, ℤ)) : GL (Fin 2) ℝ) = (g : GL (Fin 2) ℝ) ^ k :=
  map_pow (Matrix.SpecialLinearGroup.mapGL ℝ) g k

private lemma modular_matrix_pow (n k : ℕ) : modular_matrix_2 n ^ k = modular_matrix_2 (n * k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [modular_matrix_2]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;> simp [modular_matrix_2, Matrix.mul_apply, Fin.sum_univ_two]
    ring

private lemma exists_gamma_zero_translation (M : ℕ) :
    ∃ γ ∈ Gamma0 M, (γ : GL (Fin 2) ℝ) = upperRightHom (1 : ℝ) := by
  have h1 : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  rw [Subgroup.mem_strictPeriods_iff] at h1
  exact Subgroup.mem_map.1 h1

private lemma modular_shear_commute_translation {M h r : ℕ} (hh : h ≠ 0) (hM : M = h ^ 2 * r) (N : ℕ) :
    ∃ γ ∈ Gamma0 M, (γ : GL (Fin 2) ℝ) * upperRightHom ((h : ℝ)⁻¹) ^ N =
      upperRightHom ((h : ℝ)⁻¹) ^ N * ((modular_matrix_2 M : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
  have dif_105 : Matrix.det !![1 + (N : ℤ) * h * r, -((N : ℤ) ^ 2 * r); (M : ℤ), 1 - N * h * r] =
      1 := by
    simp [Matrix.det_fin_two, hM]
    ring
  obtain ⟨γ, hγ⟩ : ∃ γ : SL(2, ℤ),
      (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![1 + (N : ℤ) * h * r, -((N : ℤ) ^ 2 * r); (M : ℤ),
        1 - N * h * r] := ⟨⟨_, dif_105⟩, rfl⟩
  refine ⟨γ, Gamma0_mem.2 (by simp [hγ]), ?_⟩
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  ext i j
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, coe_sl_to_gl_apply, upperRightHom_apply]
  fin_cases i <;> fin_cases j <;> simp [modular_matrix_2, hM, hγ] <;> field_simp <;> ring

private lemma slash_mul_of_mem_gamma_zero {M : ℕ} {F : ℍ → ℂ} (hF : ∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M) (X : GL (Fin 2) ℝ) :
    F ∣[(2 : ℤ)] ((γ : GL (Fin 2) ℝ) * X) = F ∣[(2 : ℤ)] X := by
  rw [SlashAction.slash_mul, ← ModularForm.SL_slash, hF γ hγ]

private lemma slash_translation_modular_pow {M h : ℕ} (hh : h ≠ 0) (hM : h ^ 2 ∣ M) {F : ℍ → ℂ}
    (hF : ∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F) (N K : ℕ) :
    F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N * (modular_matrix_2 (M / h) : GL (Fin 2) ℝ) ^ K) =
      F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ (N % h) *
        (modular_matrix_2 (M / h) : GL (Fin 2) ℝ) ^ (K % h)) := by
  obtain ⟨r, hr⟩ := hM
  have h_loc_20222 : (modular_matrix_2 (M / h) : GL (Fin 2) ℝ) ^ h =
      ((modular_matrix_2 M : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
    rw [← coe_special_linear_pow, modular_matrix_pow]
    congr 2
    rw [hr, pow_two, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hh)]
    ring_nf
  have h_loc_16036 : upperRightHom ((h : ℝ)⁻¹) ^ h = upperRightHom (1 : ℝ) := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hh)]
  obtain ⟨h_arg_1131, h_loc_11227, h_arg_4611⟩ := exists_gamma_zero_translation M
  have hN : ∀ N q K : ℕ, F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ (N + h * q) *
      (modular_matrix_2 (M / h) : GL (Fin 2) ℝ) ^ K) = F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N *
      (modular_matrix_2 (M / h) : GL (Fin 2) ℝ) ^ K) := by
    intro N q K
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show N + h * (q + 1) = h + (N + h * q) by ring, pow_add, mul_assoc, h_loc_16036, ← h_arg_4611,
        slash_mul_of_mem_gamma_zero hF h_loc_11227, ih]
  have hK : ∀ N K q : ℕ, F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N *
      (modular_matrix_2 (M / h) : GL (Fin 2) ℝ) ^ (K + h * q)) = F ∣[(2 : ℤ)]
      (upperRightHom ((h : ℝ)⁻¹) ^ N * (modular_matrix_2 (M / h) : GL (Fin 2) ℝ) ^ K) := by
    intro N K q
    induction q with
    | zero => simp
    | succ q ih =>
      obtain ⟨γ, hγ, h_loc_11626⟩ := modular_shear_commute_translation hh hr N
      rw [show K + h * (q + 1) = h + (K + h * q) by ring, pow_add, ← mul_assoc, h_loc_20222, ← h_loc_11626,
        mul_assoc, slash_mul_of_mem_gamma_zero hF hγ, ih]
  conv_lhs => rw [← Nat.mod_add_div N h, ← Nat.mod_add_div K h]
  rw [hN, hK]

private lemma slash_eq_of_residue_classes {M h : ℕ} (hh : h ≠ 0) (hM : h ^ 2 ∣ M) {F : ℍ → ℂ}
    (hF : ∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F) {N N' K K' : ℕ} (hN : (N : ZMod h) = N')
    (hK : (K : ZMod h) = K') :
    F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N * (modular_matrix_2 (M / h) : GL (Fin 2) ℝ) ^ K) =
      F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N' *
        (modular_matrix_2 (M / h) : GL (Fin 2) ℝ) ^ K') := by
  rw [slash_translation_modular_pow hh hM hF N K, slash_translation_modular_pow hh hM hF N' K',
    (ZMod.natCast_eq_natCast_iff' N N' h).1 hN, (ZMod.natCast_eq_natCast_iff' K K' h).1 hK]

private lemma upper_right_pow_inv (h N : ℕ) :
    upperRightHom ((h : ℝ)⁻¹) ^ N = upperRightHom ((N : ℝ) / h) := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, div_eq_mul_inv]

private lemma sigma_modular_product (h M N K : ℕ) (c : ℂ) :
    σ (upperRightHom ((h : ℝ)⁻¹) ^ N * (modular_matrix_2 (M / h) : GL (Fin 2) ℝ) ^ K) c = c := by
  rw [← AddChar.map_nsmul_eq_pow, ← coe_special_linear_pow, σ_mul, sigma_special_linear]
  simp [σ, Matrix.det_fin_two]

theorem prime_residue_transform_condition : modular_prime_residue_condition := by
  intro h_loc_18205 h_arg_3926 h_loc_2605 formHeight_1 a M h l _ e t hM h_loc_8368 h_loc_9611 hl hlh hrec n
  obtain ⟨f, hf⟩ := h_loc_9611
  have hh : h ≠ 0 := NeZero.ne h
  have h_loc_110 : h ^ 2 ∣ M := (pow_dvd_pow h (by norm_num)).trans h_loc_8368
  have hcop : Nat.Coprime l h := (Nat.Prime.coprime_iff_not_dvd hl).2 hlh
  set root_system_element : (ZMod h)ˣ := ZMod.unitOfCoprime l hcop
  have h_loc_13597 : (root_system_element : ZMod h) = (l : ZMod h) := ZMod.coe_unitOfCoprime l hcop
  set l' : ℕ := ((root_system_element⁻¹ : (ZMod h)ˣ) : ZMod h).val
  have h_loc_3943 : (l' : ZMod h) = ((root_system_element⁻¹ : (ZMod h)ˣ) : ZMod h) := ZMod.natCast_zmod_val _
  have hll' : l * l' ≡ 1 [MOD h] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [h_loc_3943, ← h_loc_13597, Units.mul_inv]
  obtain ⟨g, hg, h_le_1198⟩ := h_arg_3926 M h l l' hM h_loc_8368 hl hlh hll'
  have hF := cusp_form_slash_eq f
  have h_le_214 : modular_transform M h l g f = (e : ℂ) • (f : ℍ → ℂ) :=
    (modular_transform_eq_identity hg hF).trans (modular_transform_of_hecke_recurrence h_loc_18205 a f hf hl hlh hrec)
  have exists_square_parameter_configuration : ∀ j k : ZMod h, modular_transform M h l g ((f : ℍ → ℂ) ∣[(2 : ℤ)]
      (upperRightHom ((h : ℝ)⁻¹) ^ j.val * (modular_matrix_2 (M / h) : GL (Fin 2) ℝ) ^ k.val)) =
      (e : ℂ) • ((f : ℍ → ℂ) ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ (j * root_system_element).val *
        (modular_matrix_2 (M / h) : GL (Fin 2) ℝ) ^ (k * ((root_system_element⁻¹ : (ZMod h)ˣ) : ZMod h)).val)) := by
    intro j k
    rw [h_le_1198 f hF, h_le_214, ModularForm.smul_slash, sigma_modular_product]
    congr 1
    refine slash_eq_of_residue_classes hh h_loc_110 hF ?_ ?_
    · push_cast
      simp [h_loc_13597]
    · push_cast
      simp [h_loc_3943]
  have htp : residue_series a M h t = ∑ x : (ZMod h)ˣ, ∑ k : ZMod h, ∑ j : ZMod h,
      (((h : ℂ)⁻¹ * ZMod.stdAddChar (-(t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k))) *
        ((h : ℂ)⁻¹ * ZMod.stdAddChar (-(j * (x : ZMod h))))) •
      ((f : ℍ → ℂ) ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ j.val *
        (modular_matrix_2 (M / h) : GL (Fin 2) ℝ) ^ k.val)) := by
    unfold residue_series
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h_loc_2605 M h f a x hM hf]
    simp only [ModularForm.SL_smul_slash, SlashAction.sum_slash, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [ModularForm.SL_slash, coe_special_linear_pow, SlashAction.slash_mul, upper_right_pow_inv]
  have hT : modular_transform M h l g (residue_series a M h t) = (e : ℂ) • residue_series a M h t := by
    rw [htp]
    simp only [modular_transform_sum, modular_transform_smul, exists_square_parameter_configuration, Finset.smul_sum, smul_smul]
    refine Fintype.sum_equiv (Equiv.mulLeft root_system_element⁻¹) _ _ fun x ↦ ?_
    refine Fintype.sum_equiv (Units.mulRight root_system_element⁻¹) _ _ fun k ↦ ?_
    refine Fintype.sum_equiv (Units.mulRight root_system_element) _ _ fun j ↦ ?_
    simp only [Equiv.coe_mulLeft, Units.mulRight_apply]
    congr 1
    have e1 : -(t * (((root_system_element⁻¹ * x)⁻¹ : (ZMod h)ˣ) : ZMod h) * (k * ((root_system_element⁻¹ : (ZMod h)ˣ) : ZMod h))) =
        -(t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k) := by
      rw [mul_inv_rev, inv_inv, Units.val_mul]
      linear_combination (-(t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k)) * root_system_element.mul_inv
    have e2 : -(j * (root_system_element : ZMod h) * ((root_system_element⁻¹ * x : (ZMod h)ˣ) : ZMod h)) = -(j * (x : ZMod h)) := by
      rw [Units.val_mul]
      linear_combination (-(j * (x : ZMod h))) * root_system_element.mul_inv
    rw [e1, e2]
    ring
  obtain ⟨G, hG⟩ := (formHeight_1 a M h hM h_loc_8368 ⟨f, hf⟩).2 t
  have h_loc_1853 : ∀ γ ∈ Gamma0 M, residue_series a M h t ∣[(2 : ℤ)] γ = residue_series a M h t := by
    rw [← hG]
    exact cusp_form_slash_eq G
  have pol_110 : modular_transform M h l 1 (residue_series a M h t) = (e : ℂ) • residue_series a M h t :=
    (modular_transform_eq_identity hg h_loc_1853).symm.trans hT
  have h_loc_3525 : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ (qExpansion 1 (residue_series a M h t)).coeff m *
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (residue_series a M h t τ) := by
    intro τ
    have := has_sum_q_expansion_one G τ
    rwa [hG] at this
  have h1 := h_loc_18205.1 M h l _ (fun m ↦ (qExpansion 1 (residue_series a M h t)).coeff m) hl hlh h_loc_3525
  have h2 : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ ((e : ℂ) * (qExpansion 1 (residue_series a M h t)).coeff m) *
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (modular_transform M h l 1 (residue_series a M h t) τ) := by
    intro τ
    rw [pol_110]
    simpa [mul_assoc] using (h_loc_3525 τ).mul_left (e : ℂ)
  have hcd := congrFun (h_loc_18205.2 _ _ _ h1 h2) n
  linear_combination hcd

end Corollaries_1
