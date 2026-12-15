module
public import P.LatticeFamilyBound_M30286
public import P.IntegralStructureIterationBound_M03232
public import P.UniformBasisBound_M24525
public import P.UniformBasisBound_M84485
public import P.ExistsBoundedPrescribedNorms_M26877

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain AbcStatement_1
open w_arith.V.EffectiveForm_1

namespace w_arith.scalar_extension_condition_1

variable {G : ℕ → ℕ} {i b g d : ℕ} {X : ApproximateRootTranslations g d}

theorem ApproximateRootTranslations.period_subring_compatibility.exists_bounded_prescribed_norms (hG : Num_100 G) (hg : g ≤ G^[i] b) (hd : d ≤ G^[i] b) {B : ℝ}
    (hB : 0 ≤ B) (h : X.period_subring_compatibility B) : ∃ e, X.PrescribedLocalNorms ((G^[i + 20] b : ℕ) * (B + X.size)) e := by
  obtain ⟨Λ, Λ', N, N', n', f, lam, f', h_loc_24045, hf, hf', hloc, hΛ, hN, hmul, homogeneous_pred, h_lt_96⟩ := h
  have h_loc_11017 := weighted_lattice_product_bound hB hf hf' hΛ hN hmul homogeneous_pred h_lt_96
  obtain ⟨N₀, hN₀, h_arg_5927, hidx⟩ := hf.index
  obtain ⟨P, hP, hlo_136, h_loc_21547⟩ := lattice_family_bound hG X.finrank_eq hd hf.mem hN₀ hidx
  set L : ℕ := G^[i + 10] b with hL
  set T : ℕ := G^[i + 15] b with hT
  have hm : 8 * g - 8 ≤ L := hG.up (eight_mul_genus_sub_eight_le_iterate hG hg) (by omega)
  have hn : 7 * (g - 1) ≤ L :=
    hG.up (hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i) (by norm_num)) (hG.up (hG.functional_sub_le_of_replacement hg) (by omega))) (by omega)
  have h_loc_102 : 9 ≤ L := hG.up (hG.exists_uniform_auxiliary_threshold (i := i) (by norm_num)) (by omega)
  have hC : T * (8 * L) ≤ G^[i + 20] b :=
    hG.up (hG.mat_101 (le_refl T) (hG.up (hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i + 8) (by norm_num)) (le_refl L))
      (by omega))) (by omega)
  have h_loc_1261 : (T : ℝ) * (8 * L) ≤ (G^[i + 20] b : ℕ) := by exact_mod_cast hC
  have h_loc_16964 : ((8 * g - 8 : ℕ) : ℝ) ≤ L := by exact_mod_cast hm
  have h_loc_14606 : (9 : ℝ) ≤ L := by exact_mod_cast h_loc_102
  have hsize : 1 ≤ X.size := one_le_prime_set_weight _
  have hD : 1 + Real.log |(discr X.F : ℝ)| ≤ X.size := log_discr_le_prime_weight _
  have exh_100 : Real.log N₀ ≤ B := by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast hN₀)]
    exact h_arg_5927
  set m : ℝ := ((8 * g - 8 : ℕ) : ℝ)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have h_lt_325 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  set B₁ := (2 * m + 8) * B + L * (B + X.size)
  have h_le_5605 : (2 * m + 8) * B ≤ B₁ := le_add_of_nonneg_right (by nlinarith)
  have h_le_143 : ∀ j a, ht (P j a) ≤ B₁ := fun j a =>
    (hP j a).trans (by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log N₀ + Real.log
      |(discr X.F : ℝ)| ≤ B + X.size) h_lt_325])
  have he := integral_structure_matrices.integral_structure_iteration_bound (i := i + 10) hG (h_loc_11017.mono h_le_5605) hm hn (by positivity) h_le_143
  refine ⟨fun j => ∑ a, P j a • f a, ⟨⟨h_loc_21547.trans hf.span_eq, he.mono ?_⟩, fun l hl => ?_⟩⟩
  · have h1 : B₁ + 1 ≤ 8 * L * (B + X.size) := by
      simp only [B₁]
      nlinarith [mul_nonneg h_lt_325 hB, mul_nonneg h_lt_325 (by linarith : (0 : ℝ) ≤ X.size)]
    have adj_101 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    show (T : ℝ) * (B₁ + 1) ≤ _
    calc (T : ℝ) * (B₁ + 1) ≤ T * (8 * L * (B + X.size)) := mul_le_mul_of_nonneg_left h1 adj_101
      _ = T * (8 * L) * (B + X.size) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h_loc_1261 (by linarith)
  · obtain ⟨hle, h_loc_12753⟩ := hloc l hl
    exact lattice_local_membership hlo_136 hle (fun c hc h hh => (X.place l hl).prime_tower_comparison hc hh) h_loc_12753

theorem polynomial_growth_condition_7.exists_bounded_prescribed_norms (hG : Num_100 G) (h : polynomial_growth_condition_7 G) (hg₂ : 2 ≤ g) (hg : g ≤ G^[i] b)
    (hd : d ≤ G^[i] b) (hX : X.dedekind_uniform_bound (genus_dimension g)) (he : ∃ J e, X.PrescribedLocalNorms J e) :
    ∃ e, X.PrescribedLocalNorms ((G^[i + 30] b : ℕ) * X.size) e := by
  obtain ⟨J, e, h_loc_19144⟩ := he
  set C₀ : ℕ := G^[i + 20] b with hC₀
  set b' : ℕ := G^[i + 23] b with hb'
  have h_le_6552 : 1 ≤ C₀ := hG.up (hG.one_le_log_norm_discr_sum (i := i)) (by omega)
  have hm : 4 * C₀ ≤ b' := hG.up (hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i + 19) (by norm_num)) (hG.up le_rfl (by omega)))
    (by omega)
  have h_loc_3150 : G b' = G^[i + 24] b := (Function.iterate_succ_apply' G (i + 23) b).symm
  have h_le_6582 : 4 * C₀ ≤ G^[i + 24] b := hm.trans (hG.iterate_le_size_add_mul (by omega) le_rfl)
  have hgb : g ≤ b' := hG.up hg (by omega)
  have hdb : d ≤ b' := hG.up hd (by omega)
  have hsize : 1 ≤ X.size := one_le_prime_set_weight _
  have h_loc_18580 : (1 : ℝ) ≤ (G^[i + 24] b : ℕ) := by exact_mod_cast (hG.up (hG.one_le_log_norm_discr_sum (i := i)) (by omega) :
    1 ≤ G^[i + 24] b)
  have h_le_2507 : ((4 * C₀ : ℕ) : ℝ) ≤ (G^[i + 24] b : ℕ) := by exact_mod_cast h_le_6582
  have h_loc_3807 : (1 : ℝ) ≤ C₀ := by exact_mod_cast h_le_6552
  obtain ⟨J', hJ', e', lie_bracket_eq_zero_of_ne⟩ := exists_le_of_halving (P := fun J => ∃ e, X.PrescribedLocalNorms J e)
    (B := (G^[i + 24] b : ℕ) * X.size) (by positivity) ⟨J, e, h_loc_19144⟩ fun J ⟨e, he⟩ blo_104 => by
      have h_loc_13515 : (G b' : ℝ) * X.size ≤ J := by rw [h_loc_3150]; exact blo_104
      have h_loc_19390 := h g d (4 * C₀) b' hg₂ (by omega) hgb hdb hm X hX J e he h_loc_13515
      have h4 : (4 * C₀ : ℝ) * X.size ≤ J := by
        push_cast at h_le_2507
        nlinarith
      have h_loc_16021 : 0 ≤ J := le_trans (by positivity) h4
      obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := ApproximateRootTranslations.period_subring_compatibility.exists_bounded_prescribed_norms hG hg hd (by positivity) h_loc_19390
      refine ⟨e', lie_bracket_eq_zero_of_ne.mono ?_⟩
      have hq : (C₀ : ℝ) * (J / ((4 * C₀ : ℕ) : ℝ)) = J / 4 := by
        push_cast
        field_simp
      calc ((G^[i + 20] b : ℕ) : ℝ) * (J / ((4 * C₀ : ℕ) : ℝ) + X.size)
          = J / 4 + C₀ * X.size := by rw [← hC₀, mul_add, hq]
        _ ≤ J / 2 := by linarith
  refine ⟨e', lie_bracket_eq_zero_of_ne.mono (hJ'.trans (mul_le_mul_of_nonneg_right ?_ (by linarith)))⟩
  exact_mod_cast hG.iterate_le_size_add_mul (by omega) le_rfl

end w_arith.scalar_extension_condition_1
