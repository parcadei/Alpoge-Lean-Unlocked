import P.FiltrationBreakpoints_M92743
import P.ContainsSpecialLinear_M07161
import P.WittFiltrationFinsetProd_M68862

namespace w_arith.ProjectiveHeights_1

open MvPolynomial NumberField Height Module V.EffectiveForm_1 HeightTransfer_1 Brody_1 ArithmeticExtensions_1

variable {K G G₁ G' : ℕ → ℕ}

theorem height_condition_of_lift (mono : filtration_extension_condition) (exists_small_relation_of_card_bound : intermediate_field_condition) (adj : packing_polynomial_relation_1) (lift : Lift K G) (integral_coordinate_specialization : subgroup_growth_of_polynomial_size_bounds K)
    (hL : Lift G G') (height_bound_of_error_estimate : valuation_condition_on_number_fields_1 G) : height_alternative_with_auxiliary_family G' := by
  intro g M r m B e X f hd hX m₀ hm ne sec ind F _ _ y hy
  have hG := hL.1
  have hM := hd.1
  have hn := X.independent_germ_family_bound
  obtain ⟨a, ha, s, q, s₀, q₀, effective_form_of_parameter_identities⟩ : ∃ a ≤ G g, X.residue_model_polynomial_vector_condition B a 0 X.x := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · exact ⟨0, Nat.zero_le _, 1, 1, one_pos, one_ne_zero, fun i O _ hO => absurd (X.valuation_subring_eq_top_of_dim_zero n₀ O hO.1) hO.2.1⟩
    have two : g + 2 ≤ K^[1] g := lift.1.add_two_le_majorant_1 g
    exact polynomial_criterion_of_many_equations (Q := fun g X B => ∃ v ≤ K^[4] g, residue_polynomial_condition X B v) lift exists_small_relation_of_card_bound integral_coordinate_specialization
      (fun _ _ _ _ _ _ _ integral_and_residue_independent _ _ _ _ ⟨v, wed_100, h⟩ => ⟨v, wed_100.trans (lift.1.iterate_le_size_add_mul le_rfl integral_and_residue_independent), h⟩) g g M r B e X le_rfl
      hd hX ne n₀ ⟨_, lift.1.up (lift.1.pow_le_span_bounded_monomials (lift.1.mat_101 (show X.n ≤ K^[1] g by omega) (hm.trans (by omega)))
        (lift.1.up (show X.n ≤ K^[1] g by omega) (by norm_num))) (by norm_num), mono M r m B X f n₀ m₀ sec ind⟩
  obtain ⟨t, ht⟩ : ∃ t, t = X.n + 3 := ⟨_, rfl⟩
  obtain ⟨w, w₀, hw⟩ := adj M r (M + 1) (a * t) 0 B e X (fun i => X.x i ^ t) (fun j => (hd.2.1 j).1) ne
    ⟨s, q ^ t, s₀, pow_ne_zero _ q₀, fun i => by
      have := (effective_form_of_parameter_identities i).pow t
      rwa [mul_pow, ← pow_mul, mul_comm s t, pow_mul, mul_right_comm, zero_mul, zero_mul, ← zero_mul s] at this⟩
  have two : g + 2 ≤ G^[1] g := hG.add_two_le_majorant_1 g
  have four : 2 * g + 4 ≤ G^[2] g := le_trans (by omega) (hG.lev_100 two two)
  have wt : a * t ≤ G^[3] g := hG.mat_101 (hG.up (i := 1) ha (by norm_num)) (by omega)
  have exi_138 : a * t + (2 * g + 4) ≤ G^[4] g := hG.lev_100 wt (hG.up four (by norm_num))
  have hb : G (G^[4] g + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le (hG.apply_le_iterate_succ (hG.lev_100
    (hG.iterate_le_size_add_mul le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.le_iterate_of_growth 4 _)))) (by norm_num)
  have ha' : G^[4] g ≤ G' g := hL.le le_rfl (by norm_num)
  have he : G (G^[4] g) ≤ G' g := hL.le (hG.apply_le_iterate_succ le_rfl) (by norm_num)
  generalize G^[4] g = u at *
  refine (height_bound_of_error_estimate u M r (M + 1) (a * t + 1) (0 + (X.n + 1)) B e (fun i => MvPolynomial.X i ^ t) X w
    ⟨by omega, fun j => ⟨(hd.2.1 j).1, effective_form_bound_mono (by omega) (hd.2.1 j).2⟩,
      fun i => effective_form_bound_mono (by omega) (bounded_pow_1 (degree_coeff_bound_variable i) t)⟩ (hX.mono (by omega)) (by omega) ne w₀
    (fun i => by simpa only [map_pow, aeval_X] using hw i) F y hy).imp (exceptional_mono_1 he) fun h => ?_
  rw [log_height_aeval_pow] at h
  simp only [aeval_X] at h
  have hc : 0 ≤ count_1 B e y := finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have one : (1 / ((u : ℕ) + 1) : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  have r₁ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (show a * t + 1 ≤ G' g by omega)) hc
  have r₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hb) (zero_le_one.trans (one_le_one_add_log_discr_1 F))
  have r₃ := mul_le_mul_of_nonneg_right one (logHeight_nonneg y)
  have r₄ : (t : ℝ) = X.n + 3 := by exact_mod_cast ht
  rw [r₄, show ((0 + (X.n + 1) : ℕ) : ℝ) = X.n + 1 by simp] at h
  change _ * logHeight y ≤ _ at h
  linarith

def height_discriminant_alternative (G : ℕ → ℕ) : Prop := ∀ (g M : ℕ) (X : EquivariantResidueModel M), M ≤ g → X.Pol_100 g → (0 < X.n → SearchHeights_1.projective_valuation_matrix_condition X.K) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises_1 X.x y → Exceptional_1 (G g) (y ∘ X.T) ∨
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem exists_countable_alg_closed_coeff_field {m₀ : ℕ → ℕ} (levels : FiltrationBreakpoints m₀) (pos : ∀ n, 0 < n → 0 < m₀ n) (le : ∀ n, m₀ n ≤ G n)
    (hL : Lift G G') (level : height_alternative_with_auxiliary_family G) : height_discriminant_alternative G' := by
  intro g M X hM hX gen F _ _ y hy
  have hG := hL.1
  have hn := X.independent_germ_family_bound
  have two : g + 2 ≤ G^[1] g := hG.add_two_le_majorant_1 g
  have neg_eq_of_pairing_le_neg_two : g + 2 ≤ G^[2] g := hG.up two (by norm_num)
  obtain ⟨m, f, m₁, m₂, sec, ind⟩ : ∃ (m : ℕ) (f : Fin (X.n + 1) → X.K), 0 < m ∧ m ≤ G^[2] g ∧
      (∀ i, X.Wei_100 (fun _ : Fin 1 => 1) m 0 (f i)) ∧ AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0 := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · have : IsEmpty (Fin X.n) := n₀ ▸ Fin.isEmpty
      exact ⟨1, 1, one_pos, by omega, fun i O _ hO => absurd (X.valuation_subring_eq_top_of_dim_zero n₀ O hO.1) hO.2.1,
        algebraicIndependent_empty_type⟩
    obtain ⟨f, reg, ind⟩ := levels M X n₀ (gen n₀)
    exact ⟨_, f, pos _ n₀, (le _).trans (hG.apply_le_iterate_succ (show X.n ≤ G^[1] g by omega)), fun i => (reg i).weighted_frame_of_homogeneous_eval, ind⟩
  have hb : G (G^[2] g + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le (hG.apply_le_iterate_succ (hG.lev_100
    (hG.iterate_le_size_add_mul le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.le_iterate_of_growth 2 _)))) (by norm_num)
  refine (level (G^[2] g) M 1 m (fun _ => 1) (fun _ => 0) X f
    ⟨by omega, fun _ => ⟨isHomogeneous_one _ _, bounded_of_variable_or_constant⟩, (·.elim0)⟩ (hX.mono (by omega)) m₁ m₂ ⟨0, by simp⟩ sec
    ind F y hy).imp (exceptional_mono_1 (hL.le (hG.apply_le_iterate_succ le_rfl) (by norm_num))) fun h => ?_
  rw [show count_1 (fun _ : Fin 1 => (1 : MvPolynomial (Fin (M + 1)) ℤ)) (fun _ => 0) y = 0 by simp [count_1], mul_zero,
    zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hb) (zero_le_one.trans (one_le_one_add_log_discr_1 F)))

theorem valuation_bound_of_relation (hG : Num_100 G) (le : ∀ b, G b ≤ G₁ b) (hL : Lift G₁ G') (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) (exists_supported_symplectic_reduction : polynomial_relation_condition_1 G G₁)
    (field : height_discriminant_alternative G) : log_height_bound_of_nonvanishing G' := by
  intro g M hM F _ _ y hy
  obtain ⟨s, X, a, b, hX, sp, free⟩ := exists_supported_symplectic_reduction (g + 2) M F y (by omega) hy
  have h₁ := hL.1
  have top : s ≤ G₁^[2] g := (hG.le_iterate_of_growth 9 s).trans (b.trans (h₁.apply_le_iterate_succ (h₁.add_two_le_majorant_1 g)))
  have one : G s ≤ G^[9] s := hG.up (i := 1) le_rfl (by norm_num)
  by_cases gen : 0 < X.n → SearchHeights_1.projective_valuation_matrix_condition X.K
  · have hb : G (s + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le ((le _).trans (h₁.apply_le_iterate_succ (h₁.lev_100 (top.trans
      (h₁.iterate_le_size_add_mul le_rfl (Nat.le_add_right _ _))) ((Nat.le_add_left _ _).trans (h₁.le_iterate_of_growth 2 _))))) (by norm_num)
    exact .inl (((field s M X (by omega) hX gen F y sp).resolve_left fun h => free (exceptional_mono_1 one h)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hb) (zero_le_one.trans (one_le_one_add_log_discr_1 F))))
  rw [Classical.not_imp] at gen
  refine .inr ⟨X, gen.1, hX.mono (hL.le top (by norm_num)), sp, fun ρ hρ zero => ?_, gen.2⟩
  by_contra h
  obtain ⟨H, H₀, H₁, H₂⟩ := exists_bihomogeneous_coordinates.2.2.2.2.2.2.2.2.1 X.reconstruction_field s _ X.x X.T ρ rfl hX (effective_form_bound_mono (by omega) hρ) h
  exact free ⟨H, H₀, effective_form_bound_mono one H₁, H₂ F y sp zero⟩

end w_arith.ProjectiveHeights_1
