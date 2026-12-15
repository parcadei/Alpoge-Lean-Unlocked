module
public import P.ArithmeticProductNonneg_M56968
public import P.HeightPowLeMul_M49556

public section
noncomputable section
namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.FiniteIndexData
  ArithmeticPolynomials_6
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData GrowthDualityHypotheses pull)
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open Fintype (card)

theorem integral_polynomial_height_bound : arithmetic_evaluation_bound := by
  rintro hH hT - G G' hL hW hS h_le_7064 hK hA ι _ _ 𝒟 u g h_loc_11149 F _ _ con_105 J γ x τ blo_104 house_zero_2 hE hτ hγ h_loc_2456
  by_contra hlt
  rw [not_lt] at hlt
  obtain ⟨d, hd⟩ : ∃ d, d = finrank ℚ F := ⟨_, rfl⟩
  rw [← hd] at con_105 hlt
  have exists_normalized_moment_derivative : 1 ≤ d := hd ▸ Module.finrank_pos
  have hg1 : 1 ≤ g := exists_normalized_moment_derivative.trans con_105
  obtain ⟨t, h_le_4013, h_loc_5765⟩ := hK ι 𝒟 g h_loc_11149
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = g * (d * t * g + 1) := ⟨_, rfl⟩
  obtain ⟨e, k, h_le_7055, h_loc_5765⟩ := h_loc_5765 a
  obtain ⟨integral_and_residue_independent, hgs⟩ : ∃ integral_and_residue_independent : ℕ, integral_and_residue_independent = d + a + e + k + g := ⟨_, rfl⟩
  obtain ⟨bs, hbs⟩ : ∃ bs : ℕ, bs = G g + g + a + e + 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = d * (G g * g) := ⟨_, rfl⟩
  obtain ⟨exists_parity_witness, h_loc_1877⟩ : ∃ exists_parity_witness : ℕ, exists_parity_witness = G integral_and_residue_independent + g + 2 + bs + 2 * B + a * g + e * B := ⟨_, rfl⟩
  obtain ⟨ρ, hρ, hW'⟩ := hW d (ι ⊕ Fin 3) ({l // l ∉ 𝒟.T} ⊕ Fin 2) 2 1 exists_parity_witness two_pos (by omega)
  set N := d + card (ι ⊕ Fin 3) + card ({l // l ∉ 𝒟.T} ⊕ Fin 2) + 2 + 1 + exists_parity_witness with hN
  have h_le_2509 : G N * bs ≤ G' g := by
    refine (prime_power_window_parameter_bound hL.1 hg1 con_105 h_le_4013 ha h_le_7055 hgs hbs hB h_loc_1877 ?_).trans (hL.2 g)
    have h1 := h_loc_11149.card_le
    have h2 : card {l // l ∉ 𝒟.T} ≤ card ι := Fintype.card_subtype_le _
    simp only [hN, Fintype.card_sum, Fintype.card_fin]
    omega
  have h_le_8600 : 1 ≤ number_field_log_bound F := (hH F).1
  have h_loc_1131 : ∀ y : 𝓞 F, 0 ≤ lie_hom_of_commutator y := fun y => ((hH F).2 y y).2.2.2.1
  have h_le_4422 : (1 : ℝ) ≤ G N := by
    have := hL.1.2 N
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by positivity)).trans this
  obtain ⟨-, hJ1, h_loc_6198, h_arg_92⟩ := positive_and_scaled_bounds (bs := (bs : ℝ)) hρ h_le_4422
    (by exact_mod_cast (by omega : 1 ≤ bs))
    (by exact_mod_cast h_le_2509) h_le_8600 blo_104
  have h_loc_16021 : 0 < J := by linarith
  have h_le_4907 : ∀ l, 0 ≤ τ l := fun l =>
    (mul_nonneg_iff_of_pos_right h_loc_16021).mp ((h_loc_1131 (x l)).trans (hτ l).1)
  have h_loc_5555 : ∀ n : ℕ, n ≤ exists_parity_witness → ∀ r : ℝ, r ≤ n * J → r ≤ exists_parity_witness * J := fun n hn r hr =>
    hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h_loc_16021.le)
  have h_loc_4299 : lie_hom_of_commutator (aeval x 𝒟.E) ≤ G g * (g * J) := by
    have hb : Bounded_1 g (rename Sum.inr 𝒟.E : MvPolynomial (Empty ⊕ ι) ℤ) :=
      (bombieri_lang_height_conjecture_holds_1 ι (Empty ⊕ ι) g 0 𝒟.E 0).2.2.2.2.2.2.2.2.2.1 h_loc_11149.bounded_family Sum.inr
    have h := ((hS Empty ι _ g hb).2 F (fun c => c.elim) (g * J)
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hg1) hJ1) (fun c => c.elim)).2 x
      (fun l => (hτ l).1.trans (mul_le_mul_of_nonneg_right (hτ l).2 h_loc_16021.le))
    have e' : V.eval_nested_mv_polynomial (fun c : Empty => c.elim) x (rename Sum.inr 𝒟.E) = aeval x 𝒟.E := by
      simp [V.eval_nested_mv_polynomial, eval₂_rename, aeval_def, algebraMap_int_eq]
    rwa [e'] at h
  obtain ⟨symplectic_comparison_of_auxiliary_bounds, h_le_5623, first_period_eq, h_loc_14393, h_loc_21204, h_arg_118⟩ := exists_nonzero_norm_witness hH hE h_loc_4299
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = Algebra.norm ℤ (aeval x 𝒟.E) := ⟨_, rfl⟩
  rw [← hM] at h_le_5623 first_period_eq h_loc_14393 h_loc_21204
  rw [← hd] at h_loc_21204 h_arg_118
  have h_loc_13168 : (d : ℝ) * (G g * (g * J)) = B * J := by rw [hB]; push_cast; ring
  rw [h_loc_13168] at h_loc_21204
  have h_le_8058 : lie_hom_of_commutator symplectic_comparison_of_auxiliary_bounds ≤ ((2 * B : ℕ) : ℝ) * J := by push_cast; linarith
  obtain ⟨U, hU⟩ : ∃ U : 𝓞 F, U = x u ^ a * (M : 𝓞 F) ^ e := ⟨_, rfl⟩
  have h_le_8002 : lie_hom_of_commutator U ≤ ((a * g + e * B : ℕ) : ℝ) * J := by
    have h := ((hH F).2 (x u ^ a) ((M : 𝓞 F) ^ e)).1
    have ha' := height_pow_le_mul hH (x u) a
    have lie_bracket_eq_zero_of_ne := height_pow_le_mul hH (M : 𝓞 F) e
    have hxu := mul_le_mul_of_nonneg_left ((hτ u).1.trans (mul_le_mul_of_nonneg_right (hτ u).2
      h_loc_16021.le)) (Nat.cast_nonneg (α := ℝ) a)
    have h_le_2281 := mul_le_mul_of_nonneg_left (h_loc_14393 ▸ h_loc_21204) (Nat.cast_nonneg (α := ℝ) e)
    rw [hU]
    push_cast
    linarith
  obtain ⟨z, hz⟩ : ∃ z : ι ⊕ Fin 3 → 𝓞 F, z = Sum.elim x ![symplectic_comparison_of_auxiliary_bounds, (M : 𝓞 F), U] := ⟨_, rfl⟩
  obtain ⟨τ', hτ'⟩ : ∃ τ' : ι ⊕ Fin 3 → ℝ, τ' = Sum.elim τ ![lie_hom_of_commutator symplectic_comparison_of_auxiliary_bounds / J, derivation_finset_prod M / J, lie_hom_of_commutator U / J] :=
    ⟨_, rfl⟩
  obtain ⟨h_loc_3605, hγs⟩ : ∃ h_loc_3605 : ℝ, h_loc_3605 = d * (a * γ + t * g + e * τ' (.inr 1)) := ⟨_, rfl⟩
  have h_size : ∀ l, lie_hom_of_commutator (z l) ≤ τ' l * J ∧ τ' l ≤ exists_parity_witness := by
    have height_ratio_le : ∀ (n : ℕ) (y : ℝ), n ≤ exists_parity_witness → y ≤ n * J → y ≤ y / J * J ∧ y / J ≤ exists_parity_witness :=
      fun n y hn hy => ⟨(div_mul_cancel₀ y h_loc_16021.ne').ge, (div_le_iff₀ h_loc_16021).mpr (h_loc_5555 n hn y hy)⟩
    rw [hz, hτ']
    rintro (l | i)
    · exact ⟨(hτ l).1, (hτ l).2.trans (by exact_mod_cast (by omega : g ≤ exists_parity_witness))⟩
    · fin_cases i
      · exact height_ratio_le _ _ (by omega) h_le_8058
      · simpa [h_loc_14393] using height_ratio_le B (derivation_finset_prod M) (by omega) h_loc_21204
      · exact height_ratio_le _ _ (by omega) h_le_8002
  have h_rel : ∀ q, (map (Int.castRingHom (𝓞 F)) (witt_rational_substitution 𝒟.rel 𝒟.E u a e q)).totalDegree ≤ exists_parity_witness ∧
      (∀ m, lie_hom_of_commutator ((map (Int.castRingHom (𝓞 F)) (witt_rational_substitution 𝒟.rel 𝒟.E u a e q)).coeff m) ≤ ρ * J) ∧
      eval z (map (Int.castRingHom (𝓞 F)) (witt_rational_substitution 𝒟.rel 𝒟.E u a e q)) = 0 := by
    intro q
    have hq := bounded_witt_rational_substitution (h_le_7064 ι 𝒟 g h_loc_11149).2.1 h_loc_11149.bounded_family u a e q
    rw [← hbs] at hq
    refine ⟨(Finset.sup_mono (support_map_subset _ _)).trans (hq.1.trans (by omega)),
      fun m => ?_, ?_⟩
    · rw [coeff_map, eq_intCast, ((hH F).2 0 0).2.2.2.2.2.2.2.2.2]
      exact (log_coeff_le_mul_log hq m).trans h_arg_92
    · rw [hz, hU]
      exact aeval_witt_rational_substitution _ _ u a e x symplectic_comparison_of_auxiliary_bounds _ (fun i => house_zero_2 _ ⟨i, rfl⟩) h_le_5623 q
  have h_ne_zero_589 : Algebra.norm ℤ (x u) ≠ 0 := by
    intro h0
    have hlo_200 : derivation_finset_prod 0 = 0 := by simp [derivation_finset_prod]
    rw [h0, hlo_200] at hlt
    have : 0 < ((d : ℝ) * γ + 1 / g) * J := mul_pos (add_pos_of_nonneg_of_pos
      (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) h_loc_16021
    linarith
  have h_lt_1288 : ∀ j < 1, (fun _ => 1) j ≤ exists_parity_witness ∧ 0 ≤ (fun _ : ℕ => h_loc_3605) j ∧
      (fun _ : ℕ => h_loc_3605) j + 1 / (exists_parity_witness : ℝ) ≤
      ((fun _ => 1 : ℕ → ℕ) j : ℝ) * (derivation_finset_prod (Algebra.norm ℤ (z ((fun _ => .inr 2) j))) / J) := by
    intro j _
    have h_loc_7225 : τ' (.inr 1) = derivation_finset_prod M / J := by rw [hτ']; rfl
    refine ⟨show 1 ≤ exists_parity_witness by omega, ?_, ?_⟩
    · rw [hγs, h_loc_7225]
      have := arithmetic_product_nonneg M
      positivity
    · have h_loc_11508 : z (.inr 2) = U := by rw [hz]; rfl
      have h_le_6398 : Algebra.norm ℤ (M : 𝓞 F) = M ^ d := by
        rw [← eq_intCast (algebraMap ℤ     (𝓞 F)), Algebra.norm_algebraMap, RingOfIntegers.rank, hd]
      simp only [Nat.cast_one, one_mul]
      rw [h_loc_11508, hU, map_mul, map_pow, map_pow, h_le_6398, derivation_prod_pow_mul_pow h_ne_zero_589 (pow_ne_zero _ first_period_eq),
        arithmetic_derivation_pow first_period_eq, le_div_iff₀ h_loc_16021, hγs, h_loc_7225]
      exact arithmetic_matrix_estimate ha (by omega)          (by omega) h_loc_16021 hlt
  obtain ⟨p, hp, s, h_loc_18412, hkp, height_bound_prod, h_loc_13536⟩ := hW' F hd.symm J z
    (fun q => map (Int.castRingHom (𝓞 F)) (witt_rational_substitution 𝒟.rel 𝒟.E u a e q)) (fun _ => .inr 2)
    (fun _ => 1) τ' (fun _ => h_loc_3605) M h_loc_6198 h_size h_rel h_lt_1288 first_period_eq (h_loc_5555 _ (by omega) _ h_loc_21204)
  have h_loc_4687 : ∀ i, IsUnit (s i (aeval x 𝒟.E)) :=
    witt_vector_prime_reduction s height_bound_prod _ (hM ▸ h_loc_18412)
  have h_loc_7863 : ∀ i, IsUnit (s i (M : 𝓞 F)) := fun i => by
    rw [map_intCast]
    exact witt_int_cast_unit_of_not_dvd h_loc_18412
  have h_loc_2113 : ∀ i, witt_polynomial_system (Set.range 𝒟.rel) 𝒟.E (fun l => s i (x l)) := fun i => by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨l, rfl⟩
      rw [aev_103, house_zero_2 _ ⟨l, rfl⟩, map_zero]
    · rw [aev_103]
      exact witt_coeff_zero_ne_of_unit (h_loc_4687 i)
  have hY : ∀ i : Fin d, ∃ Y B' : AnalyticCoordinateData (PrimeLocalAnalysis.padic_matrix_set_transform p) 2 ι,
      Y ∈ weight_filtration_1 p _ _ τ (a * γ + t * g) ∧ Y ∈ weight_filtration_1 p _ _ 1 k ∧ B' ∈ weight_filtration_1 p _ _ 1 k ∧
      padic_polynomial_hom p _ 𝒟.E ^ e * (Y - padic_polynomial_hom p _ (X u) ^ a * B') ∈ analytic_coordinate_submodule p _ 𝒟.rel k ∧
      ev _ _ (fun l => s i (x l)) Y ≠ 0 := fun i => by
    obtain ⟨P, R, h_loc_6642, hP1, hR1, hP0, hPR⟩ := h_loc_2456 p (by omega) _ (h_loc_2113 i)
    exact h_loc_5765 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (by omega) u τ g γ P R _ (fun l => ⟨h_le_4907 l, (hτ l).2⟩) h_loc_6642 hP1
      hR1 hPR (h_loc_2113 i) hP0
  choose Y B' h_loc_22259 using hY
  have h_loc_11623 : τ' ∘ Sum.inl = τ := by rw [hτ']; rfl
  have hmem := hA ι {l // l ∉ 𝒟.T} 𝒟.rel 𝒟.E u d a e k integral_and_residue_independent (by omega)
    (h_loc_11149.bounded_family.1.trans (by omega)) exists_parity_witness (by omega) p (PrimeLocalAnalysis.padic_matrix_set_transform p) τ' (a * γ + t * g)
    (fun _ => h_loc_3605) Y B' (fun i => ⟨h_loc_11623 ▸ (h_loc_22259 i).1, (h_loc_22259 i).2.1, (h_loc_22259 i).2.2.1, (h_loc_22259 i).2.2.2.1⟩)
    (by rw [hγs])
  have h_loc_7823 : (fun q : ({l // l ∉ 𝒟.T} ⊕ Fin 2) × Fin d => eval₂ ((WittVector.map C).comp (s q.2))
      (fun l => exists_universal_support_polynomial p (fun _ => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (l, q.2))
      (map (Int.castRingHom (𝓞 F)) (witt_rational_substitution 𝒟.rel 𝒟.E u a e q.1))) =
      fun q => aeval (fun l => exists_universal_support_polynomial p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (l, q.2))
        (witt_rational_substitution 𝒟.rel 𝒟.E u a e q.1) := by
    funext q
    rw [eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  have hzero' := h_loc_13536 _ (by rw [h_loc_7823]; exact hmem)
  refine (Finset.prod_ne_zero_iff.mpr fun i _ => ?_) ((map_prod _ _ _).symm.trans hzero')
  have positive_matrix_family_data := ((hT p (PrimeLocalAnalysis.padic_matrix_set_transform p) 2).2.2.2.1 (fun l : ι => (Sum.inl l, i))
    (fun l l' h => Sum.inl_injective (Prod.ext_iff.mp h).1)).2.2.1 (PrimeLocalAnalysis.padic_matrix_set_transform p)
    (fun q => s q.2 (z q.1)) (Y i)
  rw [map_mul, map_pow, eval_witt_variable_2, positive_matrix_family_data]
  refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ?_)) ?_
  · have h_le_8236 : z (.inr 1) = (M : 𝓞 F) := by rw [hz]; rfl
    rw [h_le_8236]
    exact witt_coeff_zero_ne_of_unit (h_loc_7863                       i)
  · have hx : (fun q => s q.2 (z q.1)) ∘ (fun l : ι => (Sum.inl l, i)) = fun l => s i (x l) := by
      rw [hz]; rfl
    rw [hx]
    exact (h_loc_22259 i).2.2.2.2

end w_arith.scalar_extension_condition_1.EffectiveForm_1
