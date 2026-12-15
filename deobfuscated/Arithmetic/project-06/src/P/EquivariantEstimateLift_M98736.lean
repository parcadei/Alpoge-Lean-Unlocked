import P.IterateUpperBound_M49271
import P.EffectiveFormBoundMono_M12997

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.AffineRatioCover
open w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.multivariate_height_bound_1
open Fintype (card)

namespace lift_equivariant_estimates

theorem log_height_error_estimate {m k g g₁ R : ℕ} {hp hf H S FS d E T : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H) (hR : 0 < R)
    (hpf : hp ≤ hf) (hsum : hf ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (h_mem_2241 : FS ≤ m * ((1 / (g₁ + 1) : ℝ) * H + d * E)) (hm : m * (g + 1) ≤ g₁ + 1)
    (hT : m * E + (m + 2) * R ≤ T) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + T := by
  have has_matrix_derivative_at_ratio : 0 < d := by linarith
  have hm' : (m : ℝ) * (g + 1) ≤ g₁ + 1 := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hg₁ : (0 : ℝ) < g₁ + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g₁ + 1) : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ hg₁ hg, one_mul]
    exact hm'
  have exh_100 : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have h2 : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
    mul_le_mul_of_nonneg_left exh_100 (by positivity)
  have h3 : ((m : ℝ) * E + (m + 2) * R) * d ≤ T * d := mul_le_mul_of_nonneg_right hT has_matrix_derivative_at_ratio.le
  rw [div_le_iff₀ has_matrix_derivative_at_ratio]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + T) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + T * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

theorem recursive_complexity_step (hT : dedekind_factorial_bound_context_condition) (F : Type) [Field F] [NumberField F] {m R a b : ℕ}
    (h : 2 * (m * a + (m + 2) * R) ≤ b) :
    (m : ℝ) * recursive_complexity_bound a F + (m + 2) * R ≤ recursive_complexity_bound b F := by
  obtain ⟨-, hmono, has_independent_restrictions, -, hmul⟩ := hT F
  set s := m * a + (m + 2) * R
  have h1 : (m : ℝ) * recursive_complexity_bound a F ≤ recursive_complexity_bound s F :=
    (hmul a m).trans (hmono _ _ (Nat.le_add_right _ _))
  have h2 : ((m : ℝ) + 2) * R ≤ recursive_complexity_bound s F := by
    have := has_independent_restrictions ((m + 2) * R)
    push_cast at this
    exact this.trans (hmono _ s (Nat.le_add_left _ (m * a)))
  have h3 : ((2 : ℕ) : ℝ) * recursive_complexity_bound s F ≤ recursive_complexity_bound b F := (hmul s 2).trans (hmono _ _ h)
  push_cast at h3
  linarith

theorem double_window_estimate {G G' : ℕ → ℕ} (hL : Lift G G') {g m R : ℕ} (hm : m ≤ g) (hR : R ≤ G g) :
    2 * (m * G (G g) + (m + 2) * R) ≤ G' g := by
  have hG := hL.1
  have hg : g ≤ G^[0] g := le_rfl
  have h_le_422 : G g ≤ G^[1] g := apply_le_iterate_succ hG hg
  have h_le_6187 : G (G g) ≤ G^[2] g := apply_le_iterate_succ hG h_le_422
  have par_101 : m ≤ G^[2] g := hm.trans (maj_100 hG (Nat.zero_le 2) g)
  have h3 : m * G (G g) ≤ G^[3] g := (add_mul_le_iterate hG par_101 h_le_6187).2
  have hm1 : m + 2 ≤ G^[1] g := (Nat.add_le_add_right hm 2).trans (add_two_le_majorant_1 hG g)
  have h2 : (m + 2) * R ≤ G^[3] g :=
    (add_mul_le_iterate hG hm1 (hR.trans h_le_422)).2.trans (maj_100 hG (by norm_num) g)
  have h4 := (add_mul_le_iterate hG h3 h2).1
  have h5 := (add_mul_le_iterate hG h4 h4).1
  rw [Nat.two_mul]
  exact h5.trans ((maj_100 hG (by norm_num : 5 ≤ 99) g).trans (hL.2 g))

theorem zero_family_estimate_of_vojta (hT : dedekind_factorial_bound_context_condition) (h_loc_10044 : arithmetic_mv_polynomial_condition_1) {B g : ℕ} {P : Pair} {m k N : ℕ}
    {f : Fin N → P.K} {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {q : P.K} (hf : f = 0)
    (hpq : ∀ i, q * f i = aeval P.x (p i)) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F)
    (hy : Specialises_1 P.x y) :
    logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.projective_height_1 y + (k + 1 / (g + 1) : ℝ) *
      (logHeight y / finrank ℚ F) + recursive_complexity_bound B F := by
  have house_zero_2 : (fun i => aeval y (p i)) = 0 := by
    funext i
    exact hy _ (by rw [← hpq i, hf, Pi.zero_apply, mul_zero])
  rw [house_zero_2, logHeight_zero, zero_div]
  have := (h_loc_10044 P F y).2.1
  have := logHeight_nonneg y
  have : (0 : ℝ) ≤ recursive_complexity_bound B F := (Nat.cast_nonneg B).trans ((hT F).2.2.1 B)
  positivity

end lift_equivariant_estimates

open lift_equivariant_estimates in
theorem equivariant_estimate_lift : lift_equivariant_estimates := by
  classical
  intro hT h_loc_2605 h_loc_10044 G G' hL h_loc_2020 h_arg_10365 h_loc_16887 h_loc_9818 g P T m k N f 𝒞 p q h_loc_6143 h_loc_24806 hCB _ hpq F _ _ y hy
  have hG := hL.1
  obtain ⟨hb1, hb2, -, h_loc_15306⟩ := descent_growth_bounds hL g
  by_cases hf : f = 0
  · exact Or.inr (zero_family_estimate_of_vojta hT h_loc_10044 hf hpq F y hy)
  obtain ⟨n, R, u, h_loc_2025, hnR, h_arg_9559, h_arg_11548, hR, hu, blo_104, h_arg_4981⟩ := h_loc_16887 g P T m k N f 𝒞 hf h_loc_24806 h_loc_6143 hCB
  have hg₁ : g ≤ G g := (Nat.le_add_right g 2).trans (add_two_le_majorant_1 hG g)
  obtain ⟨h_arg_1104, h_arg_13243, h_arg_11159⟩ := h_loc_9818 (G g) P T (Fin n) u (pair_bound_mono hg₁ h_loc_24806) h_loc_6143
    (by rw [Fintype.card_fin]; omega) (fun β i => quot_of_size_mono hg₁ (hu β i)) blo_104
  let E : FinitelyIndexedField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h_loc_24806.2.1 }
  have h_le_5658 : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (add_two_le_majorant_1 hG _)
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T (h_loc_24806.2.1.injective.of_comp)
  have hM : P.M + 1 ≤ G g := by have := h_loc_24806.1; have := add_two_le_majorant_1 hG g; omega
  have map_product_le_add_degree_1 : E.Inv_100 (G g + G (G g)) P.x :=
    ⟨by simp only [E, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega,
      fun l => alg_111 (by omega) (h_loc_24806.2.2.1 l)⟩
  have h_loc_15553 : subgroup_growth_condition (G g + G (G g)) E.y (h_loc_2025 ∪ h_arg_1104) := by
    refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add h_arg_9559.1 h_arg_13243.1), fun a ha => ?_⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · exact alg_111 (by omega) (h_arg_9559.2 a ha)
    · exact alg_111 (by omega) (h_arg_13243.2 a ha)
  obtain ⟨h, h_loc_16671, log_height_linear_family, h_arg_12494⟩ := h_arg_10365 E _ (Fin (P.M + 1)) P.x (h_loc_2025 ∪ h_arg_1104) map_product_le_add_degree_1 P.integral_comparison_eq h_loc_15553
  by_cases hyh : aeval y h = 0
  · obtain ⟨H, h_ne_zero_173, h_le_2196, h_loc_9833⟩ := h_loc_2020.2.2.2.2.2.2.2.2.1 E (G (G g + G (G g))) (Fin (P.M + 1)) P.x T h rfl
      (fun l => alg_111 ((hg₁.trans h_le_5658).trans ((Nat.le_add_left _ _).trans
        ((Nat.le_add_right _ 2).trans (add_two_le_majorant_1 hG _)))) (h_loc_24806.2.2.1 l)) h_loc_16671 log_height_linear_family
    exact Or.inl ⟨H, h_ne_zero_173, effective_form_bound_mono hb2 h_le_2196, h_loc_9833 F y hy hyh⟩
  obtain ⟨z, h_loc_22566, hzx⟩ := h_arg_12494 F y hy hyh
  have com_102 : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  rcases h_arg_11159 F z (fun a ha => h_loc_22566 a (Finset.mem_union_right _ ha)) with hE | h_mem_2241
  · refine Or.inl (exceptional_mono_1 hb1 ?_)
    convert hE using 1
    funext i
    exact ((hzx (T i)).2).symm
  right
  obtain ⟨hfz, h_loc_7022, h_loc_19454, h_ne_zero_105, local_derivative, h_arg_5162, h_loc_12512⟩ := h_arg_4981 F z (fun a ha => h_loc_22566 a (Finset.mem_union_left _ ha))
  rw [com_102] at h_loc_12512 h_ne_zero_105
  have hy0 : y ≠ 0 := by
    intro h0
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simp [h0] at this
  have hS := h_loc_2605 F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R _ y _ _ _ local_derivative h_arg_5162 hR hfz hy0 h_loc_7022 h_loc_19454
    ((h_loc_10044 P F y).2.2 h_ne_zero_105) h_loc_12512
  have hmem : ∀ i, f i ∈ z.A := fun i => h_loc_22566 _ (Finset.mem_union_left _ (h_arg_11548 i))
  have hxA : ∀ b, P.x b ∈ z.A := fun b => (hzx b).1
  have hpf : logHeight (fun i => aeval y (p i)) ≤ logHeight (fun i => z.val (f i)) := by
    refine log_height_le_of_proportional hfz fun i j => ?_
    have hK : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by
      rw [← hpq i, ← hpq j]
      ring
    have hi := specialize_mv_polynomial z P.x hxA (p i)
    have hj := specialize_mv_polynomial z P.x hxA (p j)
    rw [com_102] at hi hj
    rw [← hi.2, ← hj.2, ← residue_congr_mul z hi.1 (hmem j), ← residue_congr_mul z hj.1 (hmem i), hK]
  have h_loc_6799 : ∑ l : Fin m, adelic_height (fun a => z.val (P.der_117 (u a))) (fun a i => z.val (u a i)) (local_derivative l)
      (h_arg_5162 l) ≤ m * ((1 / (G g + 1) : ℝ) * logHeight y + finrank ℚ F * recursive_complexity_bound (G (G g)) F) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m)) _ _ fun l _ => h_mem_2241 (local_derivative l) (h_arg_5162 l)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, com_102] at this
    exact_mod_cast this
  have exists_homogeneous_specialization : m ≤ g := by have := hCB.1; omega
  rw [(h_loc_10044 P F y).1]
  exact log_height_error_estimate (by exact_mod_cast Module.finrank_pos) (logHeight_nonneg y) hR hpf hS h_loc_6799
    (by exact_mod_cast h_loc_15306 m exists_homogeneous_specialization) (recursive_complexity_step hT F (double_window_estimate hL exists_homogeneous_specialization (by omega)))

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
