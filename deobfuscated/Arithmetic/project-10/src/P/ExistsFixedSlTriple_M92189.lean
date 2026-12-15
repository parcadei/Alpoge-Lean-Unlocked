module
public import P.GaloisApproximationBound_M15497
public import P.FgAdjoinAndIsTranscendenceBasis_M61364

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane CongruenceSubgroup ModularForm Function
open scoped MatrixGroups ModularForm

open Corollaries_1.ModularExpansion

private noncomputable def exists_fixed_sl_triple (G : ℍ → ℂ) (τ : ℍ) : Fin 3 → ℂ :=
  ![ModularForm.E₄ τ, ModularForm.E₆ τ, G τ]

private noncomputable def rational_power_series (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m =>
    if m = 0 then 1 else -(2 * k / bernoulli k) * (ArithmeticFunction.sigma (k - 1) m : ℚ)

private lemma eisenstein_rational_q_expansion {k : ℕ} (hk : 3 ≤ k) (valuation_condition_of_analytic_hypotheses : Even k) :
    has_fourier_expansion 1 (ModularForm.E hk)
      (PowerSeries.map (algebraMap ℚ ℂ) (rational_power_series k)) := by
  intro τ
  have := ModularForm.hasSum_qExpansion (ModularForm.E hk) one_pos (by simp) τ
  convert this using 2 with m
  rw [EisensteinSeries.E_qExpansion_coeff hk valuation_condition_of_analytic_hypotheses m]
  simp only [rational_power_series, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  split_ifs <;> push_cast <;> rfl

private lemma exists_relation_of_kernel_ne_zero (log_height_rat_cast_le_1 : curve_mvpolynomial_vanishing) {M : ℕ} (hM : 5 ≤ M)
    (g : CuspForm (Gamma1 M) 2) (definable_vector_combination : ℕ → ℤ) (hbg : ∀ n, (qExpansion 1 g).coeff n = definable_vector_combination n)
    (κ : ℂ) (hκ : κ ≠ 0) (bG : ℕ → ℤ)
    (hG : ∀ τ : ℍ, HasSum (fun n : ℕ => (bG n : ℂ) * Periodic.qParam 1 τ ^ n)
      (κ * level_modular_function M τ)) :
    ∃ (s t : Finset (Fin 3 →₀ ℕ)) (a b : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ),
      (∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k) ∧
      (∀ β ∈ t, 4 * β 0 + 6 * β 1 + 4 * β 2 = k + 4) ∧
      (∃ τ : ℍ, ∑ α ∈ s, (a α : ℂ) * mono α (exists_fixed_sl_triple (fun τ => κ * level_modular_function M τ) τ) ≠ 0) ∧
      ∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (exists_fixed_sl_triple (fun τ => κ * level_modular_function M τ) τ)) *
        g τ ^ 2 = ∑ β ∈ t, (b β : ℂ) * mono β (exists_fixed_sl_triple (fun τ => κ * level_modular_function M τ) τ) := by
  classical
  set BoundedAnalyticChart : ℍ → ℂ := fun τ => κ * level_modular_function M τ with h_loc_16545
  set g' : ModularForm (Gamma1 M) 2 := CuspForm.toModularFormₗ g
  have hg2 : ∀ τ, (g'.mul g') τ = g τ ^ 2 := fun τ => by
    rw [sq]
    rfl
  obtain ⟨A, B, k, hA, hB, ⟨h_lt_532, h_le_4907⟩, hrel⟩ := log_height_rat_cast_le_1 M (g'.mul g') hM
  set Q : Fin 3 → PowerSeries ℚ := ![rational_power_series 4, rational_power_series 6,
    PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk bG)] with hQ
  set h_loc_19614 : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk definable_vector_combination) with h_loc_21465
  set ι : PowerSeries ℚ →+* PowerSeries ℂ := PowerSeries.map (algebraMap ℚ ℂ) with hι
  have h_loc_19629 : ∀ i, has_fourier_expansion 1 (fun τ => exists_fixed_sl_triple BoundedAnalyticChart τ i) (ι (Q i)) := by
    intro i
    fin_cases i
    · exact eisenstein_rational_q_expansion (k := 4) (by norm_num) (by decide)
    · exact eisenstein_rational_q_expansion (k := 6) (by norm_num) (by decide)
    · intro τ
      simpa [exists_fixed_sl_triple, Q, ι, PowerSeries.coeff_map, BoundedAnalyticChart] using hG τ
  have hgexp : has_fourier_expansion 1 (g : ℍ → ℂ) (ι h_loc_19614) := by
    intro τ
    have : Fact (IsCusp OnePoint.infty (Gamma1 M : Subgroup (GL (Fin 2) ℝ))) :=
      ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (by simp)⟩
    have := ModularForm.hasSum_qExpansion g one_pos (by simp) τ
    simpa [h_loc_19614, ι, PowerSeries.coeff_map, hbg] using this
  have hmono : ∀ α, has_fourier_expansion 1 (fun τ => mono α (exists_fixed_sl_triple BoundedAnalyticChart τ)) (ι (mono α Q)) := by
    intro α
    rw [map_monomial_1]
    exact has_fourier_expansion.mono one_pos h_loc_19629 α
  have h_loc_7820 : ∀ (u : Finset (Fin 3 →₀ ℕ)) (e : (Fin 3 →₀ ℕ) → ℂ),
      has_fourier_expansion 1 (fun τ => ∑ α ∈ u, e α * mono α (exists_fixed_sl_triple BoundedAnalyticChart τ))
        (∑ α ∈ u, PowerSeries.C (e α) * ι (mono α Q)) :=
    fun u e => has_fourier_expansion_sum u _ _ fun α _ => (hmono α).expansion_const_mul (e α)
  set c : (Fin 3 →₀ ℕ) → ℂ := fun α => A.coeff α / κ ^ α 2 with hc
  set d : (Fin 3 →₀ ℕ) → ℂ := fun β => B.coeff β / κ ^ β 2 with hd
  have heval : ∀ (P : MvPolynomial (Fin 3) ℂ) (τ : ℍ),
      MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, level_modular_function M τ] P =
        ∑ α ∈ P.support, P.coeff α / κ ^ α 2 * mono α (exists_fixed_sl_triple BoundedAnalyticChart τ) := by
    intro P τ
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [mono, exists_fixed_sl_triple, BoundedAnalyticChart, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_pow]
    field_simp
  have h_loc_20671 : (∑ α ∈ A.support, PowerSeries.C (c α) * ι (mono α Q)) * (ι h_loc_19614 * ι h_loc_19614) =
      ∑ β ∈ B.support, PowerSeries.C (d β) * ι (mono β Q) := by
    refine has_fourier_expansion.plane_interpolation_bound one_pos ((h_loc_7820 _ c).mul one_pos (hgexp.mul one_pos hgexp)) ?_
    convert h_loc_7820 B.support d using 1
    funext τ
    rw [← heval B τ, ← hrel τ, heval A τ, hg2 τ, sq]
  have h_loc_16179 : ∀ n, ∑ α ∈ A.support, c α * (((mono α Q * (h_loc_19614 * h_loc_19614)).coeff n : ℚ) : ℂ) =
      ∑ β ∈ B.support, d β * (((mono β Q).coeff n : ℚ) : ℂ) := by
    intro n
    have := congrArg (PowerSeries.coeff n) h_loc_20671
    simpa [Finset.sum_mul, mul_assoc, ← map_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
      map_sum, ι] using this
  have h_ne_zero_861 : ∑ α ∈ A.support, PowerSeries.C (c α) * ι (mono α Q) ≠ 0 := by
    intro h0
    apply h_le_4907
    rw [heval A h_lt_532]
    have h1 := h_loc_7820 A.support c h_lt_532
    rw [h0] at h1
    have h2 : HasSum (fun _ : ℕ => (0 : ℂ)) (∑ α ∈ A.support, c α * mono α (exists_fixed_sl_triple BoundedAnalyticChart h_lt_532)) := by
      simpa using h1
    exact h2.unique hasSum_zero
  obtain ⟨n0, form_nonneg_of_mem⟩ : ∃ n, (∑ α ∈ A.support, PowerSeries.C (c α) * ι (mono α Q)).coeff n ≠ 0 := by
    by_contra! H
    exact h_ne_zero_861 (PowerSeries.ext fun n => by simpa using H n)
  set v : ℂ := ∑ α ∈ A.support, c α * (((mono α Q).coeff n0 : ℚ) : ℂ) with wed_100
  have height_cons_one_le_sum : v ≠ 0 := by
    simpa [v, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, ι] using form_nonneg_of_mem
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ ℂ, φ v ≠ 0 := by
    by_contra! H
    exact height_cons_one_le_sum ((Module.forall_dual_apply_eq_zero_iff ℚ v).mp H)
  have h_loc_10716 : ∀ (z : ℂ) (r : ℚ), φ (z * (r : ℂ)) = φ z * r := by
    intro z r
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  set a : (Fin 3 →₀ ℕ) → ℚ := fun α => φ (c α) with ha
  set b : (Fin 3 →₀ ℕ) → ℚ := fun β => φ (d β) with hb
  have h_mem_605 : ∑ α ∈ A.support, PowerSeries.C (a α) * (mono α Q * (h_loc_19614 * h_loc_19614)) =
      ∑ β ∈ B.support, PowerSeries.C (b β) * mono β Q := by
    ext n
    have := congrArg φ (h_loc_16179 n)
    simp only [map_sum, h_loc_10716] at this
    simpa [PowerSeries.coeff_C_mul, map_sum, a, b] using this
  have hw : ∀ {P : MvPolynomial (Fin 3) ℂ} {m : ℕ}, P.IsWeightedHomogeneous ![4, 6, 4] m →
      ∀ α ∈ P.support, 4 * α 0 + 6 * α 1 + 4 * α 2 = m := by
    intro P m hP α hα
    have := hP (MvPolynomial.mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, mul_comm] using this
  refine ⟨A.support, B.support, a, b, k, hw hA, hw hB, ?_, ?_⟩
  · by_contra! H
    have h1 : has_fourier_expansion 1 (fun _ => 0) (∑ α ∈ A.support, PowerSeries.C ((a α : ℚ) : ℂ) *
        ι (mono α Q)) := fun τ => by
      convert h_loc_7820 A.support (fun α => (a α : ℂ)) τ using 1
      exact (H τ).symm
    have h0 := congrArg (PowerSeries.coeff n0) (has_fourier_expansion.integral_frame_root_estimate one_pos h1)
    apply hφ
    have h3 : φ v = ∑ α ∈ A.support, a α * (mono α Q).coeff n0 := by
      simp only [v, map_sum, h_loc_10716, a]
    rw [h3]
    exact_mod_cast (by simpa [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, ι]
      using h0 : ∑ α ∈ A.support, ((a α : ℚ) : ℂ) * (((mono α Q).coeff n0 : ℚ) : ℂ) = 0)
  · intro τ
    have hL := (h_loc_7820 A.support (fun α => (a α : ℂ))).mul one_pos (hgexp.mul one_pos hgexp)
    have hR := h_loc_7820 B.support (fun β => (b β : ℂ))
    have h_loc_16342 : (∑ α ∈ A.support, PowerSeries.C ((a α : ℚ) : ℂ) * ι (mono α Q)) * (ι h_loc_19614 * ι h_loc_19614) =
        ∑ β ∈ B.support, PowerSeries.C ((b β : ℚ) : ℂ) * ι (mono β Q) := by
      have := congrArg ι h_mem_605
      simpa [map_sum, map_mul, Finset.sum_mul, mul_assoc, ι] using this
    have h1 := hL τ
    rw [h_loc_16342] at h1
    rw [sq]
    exact h1.unique (hR τ)

private lemma weighted_monomial_sum_smul (s : Finset (Fin 3 →₀ ℕ)) (a : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ)
    (hs : ∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k) (j : ℂ) (x : Fin 3 → ℂ) :
    ∑ α ∈ s, (a α : ℂ) * mono α ![j ^ 4 * x 0, j ^ 6 * x 1, j ^ 4 * x 2] =
      j ^ k * ∑ α ∈ s, (a α : ℂ) * mono α x := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [mono_weighted_scaling, hs α hα]
  ring

private lemma modular_form_smul_eq {k : ℤ} (f : ModularForm 𝒮ℒ k)
    (γ : SL(2, ℤ)) (τ : ℍ) : f (γ • τ) = denom γ τ ^ k * f τ :=
  SlashInvariantForm.slash_action_eqn'' f (γ := Matrix.SpecialLinearGroup.mapGL ℝ γ)
    (MonoidHom.mem_range.mpr ⟨γ, rfl⟩) τ

private lemma slash_triple_transformation (G : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    exists_fixed_sl_triple G (γ • τ) = ![denom γ τ ^ 4 * exists_fixed_sl_triple (G ∣[(4 : ℤ)] γ) τ 0,
      denom γ τ ^ 6 * exists_fixed_sl_triple (G ∣[(4 : ℤ)] γ) τ 1,
      denom γ τ ^ 4 * exists_fixed_sl_triple (G ∣[(4 : ℤ)] γ) τ 2] := by
  have hd := denom_ne_zero γ τ
  have h4 := modular_form_smul_eq ModularForm.E₄ γ τ
  have abv_100 := modular_form_smul_eq ModularForm.E₆ γ τ
  have hG : (G ∣[(4 : ℤ)] γ) τ = G (γ • τ) * denom γ τ ^ (-4 : ℤ) := SL_slash_apply _ _ _
  generalize denom γ τ = j at hd h4 abv_100 hG
  ext m
  fin_cases m
  · simpa [exists_fixed_sl_triple] using h4
  · simpa [exists_fixed_sl_triple] using abv_100
  · simp only [exists_fixed_sl_triple, Fin.reduceFinMk, Matrix.cons_val]
    rw [hG, zpow_neg]
    field_simp

private lemma weighted_homogeneous_sum_relation (g G : ℍ → ℂ) (γ : SL(2, ℤ)) (c : ℂ)
    (hg : g ∣[(2 : ℤ)] γ = c • g)
    (s t : Finset (Fin 3 →₀ ℕ)) (a b : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ)
    (hs : ∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k)
    (ht : ∀ β ∈ t, 4 * β 0 + 6 * β 1 + 4 * β 2 = k + 4)
    (hrel : ∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (exists_fixed_sl_triple G τ)) * g τ ^ 2 =
      ∑ β ∈ t, (b β : ℂ) * mono β (exists_fixed_sl_triple G τ)) (τ : ℍ) :
    (∑ α ∈ s, (a α : ℂ) * mono α (exists_fixed_sl_triple (G ∣[(4 : ℤ)] γ) τ)) * c ^ 2 * g τ ^ 2 =
      ∑ β ∈ t, (b β : ℂ) * mono β (exists_fixed_sl_triple (G ∣[(4 : ℤ)] γ) τ) := by
  have hd := denom_ne_zero γ τ
  have h1 := hrel (γ • τ)
  have h_mem_1895 : (g ∣[(2 : ℤ)] γ) τ = g (γ • τ) * denom γ τ ^ (-2 : ℤ) := SL_slash_apply _ _ _
  rw [hg] at h_mem_1895
  rw [slash_triple_transformation, weighted_monomial_sum_smul s a k hs, weighted_monomial_sum_smul t b (k + 4) ht] at h1
  generalize denom γ τ = j at hd h1 h_mem_1895
  simp only [Pi.smul_apply, smul_eq_mul, zpow_neg] at h_mem_1895
  have h_loc_19002 : g (γ • τ) = j ^ 2 * (c * g τ) := by
    rw [h_mem_1895]
    field_simp
  rw [h_loc_19002] at h1
  have hj : j ^ (k + 4) ≠ 0 := pow_ne_zero _ hd
  apply mul_left_cancel₀ hj
  rw [← h1]
  ring

private lemma weighted_homogeneous_sum_transformation {M N : ℕ} (g : CuspForm (Gamma1 M) 2) (G : ℍ → ℂ) (z : ℂ)
    (hg : (g : ℍ → ℂ) ∣[(2 : ℤ)] modular_matrix_2 N = z • (g : ℍ → ℂ))
    (s t : Finset (Fin 3 →₀ ℕ)) (a b : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ)
    (hs : ∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k)
    (ht : ∀ β ∈ t, 4 * β 0 + 6 * β 1 + 4 * β 2 = k + 4)
    (hrel : ∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (exists_fixed_sl_triple G τ)) * g τ ^ 2 =
      ∑ β ∈ t, (b β : ℂ) * mono β (exists_fixed_sl_triple G τ)) (i : ℕ) :
    (∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (exists_fixed_sl_triple (G ∣[(4 : ℤ)] (modular_matrix_2 N ^ i)) τ)) *
      (z ^ i) ^ 2 * g τ ^ 2 =
        ∑ β ∈ t, (b β : ℂ) * mono β (exists_fixed_sl_triple (G ∣[(4 : ℤ)] (modular_matrix_2 N ^ i)) τ)) ∧
    ((∃ τ : ℍ, ∑ α ∈ s, (a α : ℂ) * mono α (exists_fixed_sl_triple G τ) ≠ 0) →
      ∃ τ : ℍ, ∑ α ∈ s, (a α : ℂ) * mono α (exists_fixed_sl_triple (G ∣[(4 : ℤ)] (modular_matrix_2 N ^ i)) τ) ≠ 0) := by
  have hgi : ∀ n : ℕ, (g : ℍ → ℂ) ∣[(2 : ℤ)] (modular_matrix_2 N ^ n) = z ^ n • (g : ℍ → ℂ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, SlashAction.slash_mul, ih, SL_smul_slash, hg, smul_smul, pow_succ]
  refine ⟨weighted_homogeneous_sum_relation g G _ _ (hgi i) s t a b k hs ht hrel, ?_⟩
  rintro ⟨τ₀, h_loc_6163⟩
  refine ⟨(modular_matrix_2 N ^ i)⁻¹ • τ₀, fun h0 => h_loc_6163 ?_⟩
  have := slash_triple_transformation G (modular_matrix_2 N ^ i) ((modular_matrix_2 N ^ i)⁻¹ • τ₀)
  rw [smul_inv_smul] at this
  rw [this, weighted_monomial_sum_smul s a k hs, h0, mul_zero]

private lemma has_fourier_expansion_monomial_sum {h : ℝ} (hh : 0 < h) {G : ℍ → ℂ} {c : Fin 3 → PowerSeries ℂ}
    (h0 : has_fourier_expansion h ModularForm.E₄ (c 0)) (h1 : has_fourier_expansion h ModularForm.E₆ (c 1))
    (h2 : has_fourier_expansion h G (c 2)) (s : Finset (Fin 3 →₀ ℕ)) (a : (Fin 3 →₀ ℕ) → ℚ) :
    has_fourier_expansion h (fun τ => ∑ α ∈ s, (a α : ℂ) * mono α (exists_fixed_sl_triple G τ))
      (∑ α ∈ s, PowerSeries.C (a α : ℂ) * mono α c) := by
  refine has_fourier_expansion_sum s _ _ fun α _ => ?_
  have hF : ∀ j, has_fourier_expansion h (![⇑ModularForm.E₄, ⇑ModularForm.E₆, G] j) (c j) := by
    intro j; fin_cases j <;> assumption
  refine ((has_fourier_expansion.mono hh hF α).expansion_const_mul (a α : ℂ)).congr fun τ => ?_
  congr 2
  funext j; fin_cases j <;> rfl

theorem weierstrass_polynomial_specialization : weierstrass_polynomial_hypothesis_1 := by
  intro log_height_rat_cast_le_1 parabolic_lie_automorphism_exp_of_nilpotent_ad M h _ g b t h_le_2099 h_loc_13404 hg0 hb h_exists_63 u
  rcases Nat.lt_or_ge h 2 with h1 | h2
  · have : h = 1 := by have := NeZero.pos h; omega
    subst this
    exact Subsingleton.elim _ _
  obtain ⟨κ, hκ, hE⟩ := parabolic_lie_automorphism_exp_of_nilpotent_ad
  obtain ⟨bG, r, hG, hS⟩ := hE M h h_le_2099 (by omega)
  have h_loc_17350 : 5 ≤ M := by have := Nat.div_le_self M h; omega
  obtain ⟨s, tt, a, map_polynomial_family_comp, k, hs, ht, eva_108, hrel⟩ := exists_relation_of_kernel_ne_zero log_height_rat_cast_le_1 h_loc_17350 g b hb κ hκ bG hG
  set N := M / h with hN
  set linear_independent_and_pow_smul_mem_span : ℍ → ℂ := fun τ => κ * level_modular_function M τ with hGf
  have h_loc_4606 : (0 : ℝ) < h := by exact_mod_cast NeZero.pos h
  have hpos : 0 < h := NeZero.pos h
  have h_loc_8735 : ∀ (i : ℕ) (τ : ℍ), (linear_independent_and_pow_smul_mem_span ∣[(4 : ℤ)] (modular_matrix_2 N ^ i)) τ =
      κ * (level_modular_function M ∣[(4 : ℤ)] (modular_matrix_2 N ^ i)) τ := by
    intro i τ
    have : linear_independent_and_pow_smul_mem_span = κ • level_modular_function M := rfl
    rw [this, SL_smul_slash]
    rfl
  let S : ℕ → PowerSeries ℂ := fun i => PowerSeries.mk fun n =>
    ∑ d : ZMod h, (r n (i * d) : ℂ) * ZMod.stdAddChar d
  have h_loc_15994 : ∀ i : ℕ, i.Coprime h → has_fourier_expansion h (linear_independent_and_pow_smul_mem_span ∣[(4 : ℤ)] (modular_matrix_2 N ^ i)) (S i) := by
    intro i hi τ
    simpa [S, h_loc_8735, PowerSeries.coeff_mk] using hS i hi τ
  let CoordinateDifferentiation : PowerSeries ℚ := expansion_of_width_one h (rational_power_series 4)
  let IntegralSpecialization_1 : PowerSeries ℚ := expansion_of_width_one h (rational_power_series 6)
  have submodule_criterion_eq : has_fourier_expansion h ModularForm.E₄ (PowerSeries.map (algebraMap ℚ ℂ) CoordinateDifferentiation) := by
    simpa [CoordinateDifferentiation, map_width_one_expansion] using (eisenstein_rational_q_expansion (k := 4) (by norm_num) (by decide)).expansion_of_width_one hpos
  have h_le_8454 : has_fourier_expansion h ModularForm.E₆ (PowerSeries.map (algebraMap ℚ ℂ) IntegralSpecialization_1) := by
    simpa [IntegralSpecialization_1, map_width_one_expansion] using (eisenstein_rational_q_expansion (k := 6) (by norm_num) (by decide)).expansion_of_width_one hpos
  have : Fact (IsCusp OnePoint.infty (Gamma1 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (by simp)⟩
  have hg1 : has_fourier_expansion 1 g (qExpansion 1 g) := fun τ =>
    ModularForm.hasSum_qExpansion g one_pos (by simp) τ
  let matrix_radius_condition : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk b)
  have h_loc_10351 : PowerSeries.map (algebraMap ℚ ℂ) matrix_radius_condition = qExpansion 1 g := by
    ext n
    simp [matrix_radius_condition, hb]
  let h_loc_7309 : PowerSeries ℚ := expansion_of_width_one h (matrix_radius_condition * matrix_radius_condition)
  let h_loc_14346 : PowerSeries ℂ := PowerSeries.map (algebraMap ℚ ℂ) h_loc_7309
  have hg2 : has_fourier_expansion h (fun τ => g τ ^ 2) h_loc_14346 := by
    have := ((hg1.mul one_pos hg1).expansion_of_width_one hpos).congr fun τ => (sq (g τ)).symm
    simpa [h_loc_14346, h_loc_7309, map_width_one_expansion, h_loc_10351] using this
  have differential_eq : h_loc_14346 ≠ 0 := by
    have hq : qExpansion 1 g ≠ 0 := by
      intro h0
      apply hg0
      ext τ
      simpa [h0] using (hg1 τ).tsum_eq.symm
    simp only [h_loc_14346, h_loc_7309, map_width_one_expansion, map_mul, h_loc_10351]
    exact expansion_ne_zero_1 hpos (mul_ne_zero hq hq)
  let V : (ZMod h)ˣ → Fin 3 → PowerSeries ℂ := fun w =>
    ![PowerSeries.map (algebraMap ℚ ℂ) CoordinateDifferentiation, PowerSeries.map (algebraMap ℚ ℂ) IntegralSpecialization_1,
      S ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val]
  let X : (ZMod h)ˣ → PowerSeries ℂ := fun w =>
    ∑ α ∈ s, PowerSeries.C (a α : ℂ) * mono α (V w)
  let Y : (ZMod h)ˣ → PowerSeries ℂ := fun w =>
    ∑ β ∈ tt, PowerSeries.C (map_polynomial_family_comp β : ℂ) * mono β (V w)
  have hz : ∀ (x : ZMod h) (n : ℕ), ZMod.stdAddChar x ^ n = ZMod.stdAddChar ((n : ZMod h) * x) :=
    fun x n => by rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  have hB : ∀ w : (ZMod h)ˣ,
      X w * PowerSeries.C (ZMod.stdAddChar (2 * t * ((w⁻¹ : (ZMod h)ˣ) : ZMod h))) * h_loc_14346 -
        Y w = 0 := by
    intro w
    obtain ⟨i, hi⟩ : ∃ i : ℕ, i = ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val := ⟨_, rfl⟩
    have hcop : i.Coprime h := hi ▸ ZMod.val_coe_unit_coprime _
    obtain ⟨h_loc_22248, -⟩ := weighted_homogeneous_sum_transformation g linear_independent_and_pow_smul_mem_span (ZMod.stdAddChar t) h_exists_63 s tt a map_polynomial_family_comp k hs ht hrel i
    have h_ne_zero_631 := h_loc_15994 i hcop
    subst hi
    have hX := has_fourier_expansion_monomial_sum (c := V w) h_loc_4606 submodule_criterion_eq h_le_8454 h_ne_zero_631 s a
    have hY := has_fourier_expansion_monomial_sum (c := V w) h_loc_4606 submodule_criterion_eq h_le_8454 h_ne_zero_631 tt map_polynomial_family_comp
    have h_loc_20426 : (ZMod.stdAddChar t ^ ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val) ^ 2 =
        ZMod.stdAddChar (2 * t * ((w⁻¹ : (ZMod h)ˣ) : ZMod h)) := by
      rw [← pow_mul, hz]
      congr 1
      push_cast [ZMod.natCast_val, ZMod.cast_id]
      ring
    have hc := has_fourier_expansion_const_1 (h : ℝ) ((ZMod.stdAddChar t ^ ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val) ^ 2)
    rw [h_loc_20426] at hc
    have szp_100 := ((hX.mul h_loc_4606 hc).mul h_loc_4606 hg2).fg_adjoin_and_is_transcendence_basis hY
    have h0 : has_fourier_expansion h (fun _ => 0)
        (X w * PowerSeries.C (ZMod.stdAddChar (2 * t * ((w⁻¹ : (ZMod h)ˣ) : ZMod h))) * h_loc_14346 -
          Y w) :=
      szp_100.congr fun τ => by
        have := h_loc_22248 τ
        rw [h_loc_20426] at this
        rw [this, sub_self]
    exact has_fourier_expansion.integral_frame_root_estimate h_loc_4606 h0
  let CP : PowerSeries ℚ →+* PowerSeries (Polynomial ℚ) := PowerSeries.map Polynomial.C
  let T : PowerSeries (Polynomial ℚ) := PowerSeries.mk fun n =>
    ∑ d : ZMod h, Polynomial.C (r n d) * Polynomial.X ^ d.val
  let theta_relation_polynomial : Fin 3 → PowerSeries (Polynomial ℚ) := ![CP CoordinateDifferentiation, CP IntegralSpecialization_1, T]
  let Φ : PowerSeries (Polynomial ℚ) :=
    (∑ α ∈ s, PowerSeries.C (Polynomial.C (a α)) * mono α theta_relation_polynomial) *
      PowerSeries.C (Polynomial.X ^ (2 * t).val) * CP h_loc_7309 -
    ∑ β ∈ tt, PowerSeries.C (Polynomial.C (map_polynomial_family_comp β)) * mono β theta_relation_polynomial
  let ev : (ZMod h)ˣ → PowerSeries (Polynomial ℚ) →+* PowerSeries ℂ := fun w =>
    PowerSeries.map (Polynomial.aeval (ZMod.stdAddChar (w : ZMod h))).toRingHom
  have h_loc_22423 : ∀ w (Q : PowerSeries ℚ), ev w (CP Q) = PowerSeries.map (algebraMap ℚ ℂ) Q := by
    intro w Q
    ext n
    simp [ev, CP]
  have h_loc_2882 : ∀ w, (fun j => ev w (theta_relation_polynomial j)) = V w := by
    intro w
    funext j
    fin_cases j
    · exact h_loc_22423 w CoordinateDifferentiation
    · exact h_loc_22423 w IntegralSpecialization_1
    · ext n
      simp only [ev, theta_relation_polynomial, T, V, S, PowerSeries.coeff_map]
      simp [map_sum, period_endomorphism_descent]
  have exi_115 : ∀ w, ev w Φ =
      X w * PowerSeries.C (ZMod.stdAddChar (2 * t * (w : ZMod h))) * h_loc_14346 - Y w := by
    intro w
    have h_loc_9742 : ∀ q : ℚ, ev w (PowerSeries.C (Polynomial.C q)) = PowerSeries.C (q : ℂ) := by
      intro q
      simp only [ev, PowerSeries.map_C]
      congr 1
      simp
    have h_loc_16563 : ev w (PowerSeries.C (Polynomial.X ^ (2 * t).val)) =
        PowerSeries.C (ZMod.stdAddChar (2 * t * (w : ZMod h))) := by
      simp only [ev, PowerSeries.map_C]
      congr 1
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, Polynomial.aeval_X]
      rw [hz, ZMod.natCast_zmod_val, mul_comm]
    simp only [Φ, map_sub, map_mul, map_sum, map_monomial_1, h_loc_2882, h_loc_22423, h_loc_9742, h_loc_16563, X, Y, h_loc_14346]
  have h_lt_42 : ev 1 Φ = 0 := by
    rw [exi_115]
    simpa using hB 1
  have h_loc_24231 : ∀ w, ev w Φ = 0 := by
    intro w
    ext n
    have h1 := congrArg (PowerSeries.coeff n) h_lt_42
    simp only [ev, PowerSeries.coeff_map, map_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Units.val_one] at h1 ⊢
    exact aeval_std_add_char_unit_eq_zero h1 w
  have key := (exi_115 u).symm.trans (h_loc_24231 u)
  have grading_compatibility_of_conjugation := hB u
  have h_loc_20584 : X u ≠ 0 := by
    obtain ⟨-, hne'⟩ := weighted_homogeneous_sum_transformation g linear_independent_and_pow_smul_mem_span (ZMod.stdAddChar t) h_exists_63 s tt a map_polynomial_family_comp k hs ht hrel
      ((u⁻¹ : (ZMod h)ˣ) : ZMod h).val
    obtain ⟨h_le_5033, hτ1⟩ := hne' eva_108
    exact (has_fourier_expansion_monomial_sum (c := V u) h_loc_4606 submodule_criterion_eq h_le_8454 (h_loc_15994 _ (ZMod.val_coe_unit_coprime _)) s a).local_factor_congruence
      hτ1
  have hdiff : X u * h_loc_14346 * (PowerSeries.C (ZMod.stdAddChar (2 * t * (u : ZMod h))) -
      PowerSeries.C (ZMod.stdAddChar (2 * t * ((u⁻¹ : (ZMod h)ˣ) : ZMod h)))) = 0 := by
    linear_combination key - grading_compatibility_of_conjugation
  rcases mul_eq_zero.mp hdiff with h0 | h0
  · exact absurd h0 (mul_ne_zero h_loc_20584 differential_eq)
  · have h1 := congrArg (PowerSeries.coeff 0) (sub_eq_zero.mp h0)
    simp only [PowerSeries.coeff_zero_C] at h1
    have h2 := ZMod.injective_stdAddChar h1
    have hu : ((u⁻¹ : (ZMod h)ˣ) : ZMod h) * u = 1 := Units.inv_mul u
    calc 2 * t * ((u : ZMod h) ^ 2 - 1)
        = (2 * t * (u : ZMod h) - 2 * t * ((u⁻¹ : (ZMod h)ˣ) : ZMod h)) * u := by
          linear_combination (2 * t) * hu
      _ = 0 := by rw [h2, sub_self, zero_mul]

end Corollaries_1
