import P.ResidueModelPolynomialVectorCondition_M19499
import P.EffectiveFormBoundMono_M43362

namespace w_arith.HeightTransfer_1

open MvPolynomial NumberField Height Module V.EffectiveForm_1

variable {M r N : ℕ} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ}

theorem EquivariantResidueModel.Wei_100.leading_term_add_of_vanish {X : EquivariantResidueModel M} {m k : ℕ} {f : X.K} (h : X.Wei_100 B m k f) (l : ℕ) :
    X.Wei_100 B m (k + l) f := fun O b a c d => (h O b a c d).imp fun u hu => ⟨hu.1, by
  convert mul_mem (pow_mem (d 0) l) hu.2.1 using 1
  rw [X.one, pow_add, one_div, inv_pow]
  field_simp, hu.2.2⟩

theorem EquivariantResidueModel.residue_model_polynomial_vector_condition.polynomial_condition_of_system {X : EquivariantResidueModel M} {a b : ℕ} {v : Fin N → X.K} (h : X.residue_model_polynomial_vector_condition B a b v) : X.residue_model_polynomial_condition_2 B a b v := by
  obtain ⟨s, q, hs, hq, h⟩ := h
  refine fun t => ⟨s, q ^ t, hs, pow_ne_zero t hq, fun i => ?_⟩
  convert ((h i).pow t).leading_term_add_of_vanish s using 1 <;> ring

theorem exists_small_log_parameters {G : ℕ → ℕ} (hG : Num_100 G) (g : ℕ) : ∃ t, 0 < t ∧ t * g + t + g + 4 ≤ G^[6] g ∧
    2 * g + 1 ≤ G^[6] g ∧ (t : ℝ) * (1 / (g + 1)) = 2 * (g + 3) := by
  have two : g + 2 ≤ G^[1] g := hG.add_two_le_majorant_1 g
  have four : g + 4 ≤ G^[2] g := le_trans (by omega) (hG.lev_100 two two)
  have h : 2 * (g + 1) * (g + 3) ≤ G^[3] g := hG.mat_101 (le_trans (by omega) (hG.lev_100 two two)) (by omega)
  have h' := hG.lev_100 (hG.lev_100 (hG.mat_101 h (hG.le_iterate_of_growth 3 g)) (hG.up h (by norm_num))) (hG.up four (by norm_num))
  refine ⟨2 * (g + 1) * (g + 3), by positivity, h', hG.up (le_trans (by omega) (hG.lev_100 two two)) (by norm_num), ?_⟩
  push_cast
  field_simp

variable {G G' : ℕ → ℕ}

theorem power_growth_estimate (hL : Lift G G') (g d : ℕ) : G (G^[6] g + d) ≤ G' (g + d) := hL.le (hL.1.apply_le_iterate_succ (hL.1.lev_100
  (hL.1.iterate_le_size_add_mul le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hL.1.le_iterate_of_growth 6 _)))) (by norm_num)

theorem height_estimate_of_lift (adj : packing_polynomial_relation_1) (hL : Lift G G') (height_bound_of_error_estimate : height_bound_condition G) : number_field_mv_polynomial_hypothesis G' := by
  intro g M r N a b B e p X hd hX hab ne polynomial_condition_of_system F _ _ y hy
  obtain ⟨t, t₀, ht, -, hε⟩ := exists_small_log_parameters hL.1 g
  obtain ⟨q, hq, sec⟩ := adj M r N _ _ B e X _ (fun j => (hd.2.1 j).1) ne (polynomial_condition_of_system t)
  have hn : X.n ≤ g + 1 := by have := X.independent_germ_family_bound; have := hd.1; omega
  refine (height_bound_of_error_estimate (G^[6] g) M r N (a * t + 1) (b * t + 1 + (X.n + 1)) B e _ X q (hd.pow t (by omega) (by omega))
    (hX.mono (by omega)) (by nlinarith) ne hq (fun i => by simpa only [map_pow] using sec i) F y hy).imp
    (exceptional_mono_1 (power_growth_estimate hL g _)) fun h => ?_
  rw [log_height_aeval_pow] at h
  have t₁ : (1 : ℝ) ≤ t := Nat.one_le_cast.2 t₀
  have hb : (G (G^[6] g + finrank ℚ F) : ℝ) ≤ t * G' (g + finrank ℚ F) :=
    (Nat.cast_le.2 (power_growth_estimate hL g _)).trans (le_mul_of_one_le_left (by positivity) t₁)
  have one : (1 / ((G^[6] g : ℕ) + 1) : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  have hn' : (X.n : ℝ) ≤ g + 1 := by exact_mod_cast hn
  have g₀ : (0 : ℝ) ≤ g := g.cast_nonneg
  refine le_of_mul_le_mul_left (h.trans ?_) (one_pos.trans_le t₁)
  rw [mul_add (t : ℝ), mul_add (t : ℝ), ← mul_assoc, ← mul_assoc, mul_add (t : ℝ), mul_add (t : ℝ), hε]
  push_cast
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (count_add_log_discr_nonneg y))
    (mul_le_mul_of_nonneg_right (by linarith) (logHeight_nonneg y))) hb

theorem polynomial_transfer_of_lift (adj : packing_polynomial_relation_1) (hL : Lift G G') (transfer : polynomial_eval_log_height_bound G) : number_field_polynomial_condition_198 G' := by
  intro g M r N a b B e p hd hab F _ _ y hy ne polynomial_condition_of_system
  obtain ⟨t, t₀, ht, exi_138, hε⟩ := exists_small_log_parameters hL.1 g
  have g₀ : (0 : ℝ) ≤ g := g.cast_nonneg
  refine (transfer (G^[6] g) M r N B e p (a + 1 / (g + 1)) (b + 1 / (g + 1) / 2)
    (by simpa using hd.pow 1 (g' := G^[6] g) (by omega) (by omega)) (by positivity) (by positivity) F y hy ne
    fun X pos sp rel => ?_).trans ?_
  · obtain ⟨q, hq, sec⟩ := adj M r N _ _ B e X _ (fun j => (hd.2.1 j).1) (ne.imp fun l hl h => hl (sp _ h))
      (polynomial_condition_of_system X pos sp (fun ρ h => rel ρ (effective_form_bound_mono (by omega) h)) t)
    have hn : X.n ≤ g + 1 := by have := X.independent_germ_family_bound; have := hd.1; omega
    have hn' : (X.n : ℝ) ≤ g + 1 := by exact_mod_cast hn
    refine ⟨t, _, _, q, t₀, by nlinarith, ?_, ?_, hq, sec⟩ <;> push_cast <;> linarith
  · have : (1 / ((G^[6] g : ℕ) + 1) : ℝ) ≤ 1 / (g + 1) / 2 := by
      rw [div_div]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : (g + 1) * 2 ≤ G^[6] g + 1))
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (logHeight_nonneg y)))
      (Nat.cast_le.2 (power_growth_estimate hL g _))

end w_arith.HeightTransfer_1
