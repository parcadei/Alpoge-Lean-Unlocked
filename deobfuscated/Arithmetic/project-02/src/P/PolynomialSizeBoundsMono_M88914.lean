import P.DifferentialValuationTransfer_M41286
import P.Jump_M35996

open NumberField Module w_arith.V.EffectiveForm_1

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1
open Cone

theorem arithmetic_bound_mono_1 (sums_1 : DenseRationalPlaceSystem.number_field_absolute_value_condition_12) {g r r' : ℕ} {ε ε' B B' : ℝ} (h : sharp_mordell_bound_3 g r ε B)
    (hr : r' ≤ r) (hε : ε ≤ ε') (hB : B ≤ B') : sharp_mordell_bound_3 g r' ε' B' := by
  intro F _ _ hF A S hA hS
  obtain ⟨E, _, _, _, μ, ν, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A S hA hS
  refine ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, h₁, h₂, h₃, h₄.trans ?_⟩
  have p := (sums_1.1 F S S).1
  have d : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

theorem polynomial_size_bounds_mono_2 {Q : System} {s s' : ℕ} (h : Q.Pol_100 s) (hs : s ≤ s') : Q.Pol_100 s' :=
  have b : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, Bounded_1 s P → Bounded_1 s' P := fun hP =>
    ⟨hP.1.trans hs, hP.2.trans (Nat.pow_le_pow_right two_pos hs)⟩
  ⟨h.1.trans hs, fun i => ⟨b (h.2 i).1, fun S => ⟨b ((h.2 i).2 S).1, b ((h.2 i).2 S).2⟩⟩⟩

theorem log_parameter_lower_bound {H : ℕ → ℕ} (hH : Num_100 H) {g s : ℕ} (hg : g ≤ s) :
    2 ^ (4 * g + 4) ^ 2 ≤ H^[6] s ∧ small g ≤ H^[6] s := by
  have four : 4 ≤ H^[2] s := le_trans (by norm_num) (hH.thousand_le_majorant s)
  have a : 4 * g ≤ H^[3] s := hH.mat_101 four (hg.trans (hH.le_iterate_of_growth 2 s))
  have b : 4 * g + 4 ≤ H^[4] s := hH.lev_100 a (hH.up four (by norm_num))
  have c : 4 ≤ H^[4] s := hH.up four (by norm_num)
  exact ⟨hH.two_pow_succ_le_of_scale_separation (hH.pow_le_span_bounded_monomials b (by omega)), hH.factorial_mul_exp_pow_le (hH.pow_le_span_bounded_monomials (x := 4 * g + 2) (by omega) c)⟩

theorem height_bound_of_prime_power_window (sums_1 : DenseRationalPlaceSystem.number_field_absolute_value_condition_12) (exists_universal_chart_overlap : polynomial_system_property) (exists_bihomogeneous_coordinates : system_principle System.EquivariantRadialContraction)
    (filtered_piece_le_homogeneous_image : system_principle System.DifferentialExactness) (h_arg_5889 : valuation_derivation_condition_2) {G : ℕ → ℕ} (hG : Num_100 G) (height : function_field_height_of_differential_exactness G)
    {s g : ℕ} (pos : 0 < g) (hg : g ≤ s) : sharp_mordell_bound_3 g s (1 / (s + 1)) (jump_1 (jump_1 G) s) := by
  have hH := hG.jump_1
  have le : s ≤ jump_1 G s := (hH.weight_lt_of_boundary_bound s).le
  have h := h_arg_5889 g (jump_1 G s) (1 / ((jump_1 G s : ℕ) + 1)) (G (jump_1 G s)) pos fun S hS => by
    obtain ⟨Q, co, cell, hQ, size⟩ := exists_universal_chart_overlap G (jump_1 G) ⟨hG, fun _ => le_rfl⟩ g S pos hS
    exact ⟨Q, co, cell, hQ, height _ Q (polynomial_size_bounds_mono_2 size (hH.1 hg)) (exists_bihomogeneous_coordinates g S Q co cell pos hQ) (filtered_piece_le_homogeneous_image g S Q co cell pos hQ)⟩
  refine arithmetic_bound_mono_1 sums_1 h le (by gcongr) ?_
  obtain ⟨c₁, c₂⟩ := log_parameter_lower_bound hH hg
  have one : jump_1 G s ≤ (jump_1 G)^[1] s := le_rfl
  have a : G (jump_1 G s) ≤ (jump_1 G)^[2] s := (hG.le_jump_of_two_iterate_bounds _).trans (hH.apply_le_iterate_succ one)
  have b : 2 ^ (4 * g + 4) ^ 2 + (small g + small g) ≤ (jump_1 G)^[8] s :=
    hH.lev_100 (hH.up c₁ (by norm_num)) (hH.lev_100 c₂ c₂)
  have c := hH.lev_100 (hH.up a (by norm_num : 2 ≤ 9)) (hH.mat_101 (hH.up one (by norm_num)) b)
  have d := (hH.up c (by norm_num : 9 + 1 ≤ 99 ^ 1)).trans (hH.iterate_pow_le_jump (by norm_num) s)
  rw [← two_mul] at d
  exact_mod_cast d

theorem sharp_mordell_count_of_sharp_mordell_bounds (sums_1 : DenseRationalPlaceSystem.number_field_absolute_value_condition_12) {H : ℕ → ℕ}
    (h : ∀ s g, 0 < g → g ≤ s → sharp_mordell_bound_3 g s (1 / (s + 1)) (H s)) : sharp_mordell_count_condition := by
  intro g r pos ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨_, arithmetic_bound_mono_1 sums_1 (h (g + r + n) g pos (by omega)) (by omega) (le_trans ?_ hn.le) le_rfl⟩
  gcongr
  omega

end w_arith.PolynomialLinearAlgebra_1.Genus_1
