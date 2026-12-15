import P.IterateUpperBound_M49271

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open NumberField Height MvPolynomial Module w_arith.V
open AbcStatement_1 (ht)
open w_arith.V.EffectiveForm_1 (Num_100 Lift Bounded_1 Exceptional_1 quot_of_size_height_bound effective_growth_condition_2 coordinate_minor)
open Fintype (card)

private theorem effective_form_bound_mono {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : e ≤ e') (hH : Bounded_1 e H) :
    Bounded_1 e' H :=
  ⟨hH.1.trans h, hH.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional_1 e t) : Exceptional_1 e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, effective_form_bound_mono h hb, hz⟩

private theorem le_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  exact le_trans (by omega) (h1.trans (hG.2 b))

private theorem iterate_le_size_add_mul {G : ℕ → ℕ} (hG : Num_100 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (le_prime_power_window hG) hij b

private theorem pol_103 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    2 * (g + 1) ^ g * G (G g) * G g ≤ G' g := by
  obtain ⟨hG, hG'⟩ := hL
  set A := G (G g) with hA
  have hg2 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h_mem_251 : G g ≤ A := le_prime_power_window hG _
  have h4 : 4 ≤ (g + 2) ^ (g + 2) :=
    calc 4 ≤ (g + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega : 2 ≤ g + 2) (by omega : 2 ≤ g + 2)
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hgg : (g + 1) ^ g ≤ A := by
    calc (g + 1) ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ A := hg2.trans h_mem_251
  have height_bound_prod : 2 * (g + 1) ^ g * A * G g ≤ (A + 2) ^ 4 := by
    calc 2 * (g + 1) ^ g * A * G g ≤ (A + 2) * (A + 2) * (A + 2) * (A + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
      _ = (A + 2) ^ 4 := by ring
  calc 2 * (g + 1) ^ g * A * G g ≤ (A + 2) ^ 4 := height_bound_prod
    _ ≤ (A + 2) ^ (A + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G A := hG.2 A
    _ = G^[3] g := by simp [hA, Function.iterate_succ_apply']
    _ ≤ G^[99] g := iterate_le_size_add_mul hG (by norm_num) g
    _ ≤ G' g := hG' g

theorem diagonal_growth_estimate : size_function_condition := by
  intro hT hle G G' hL hq even_theta_relations_of_arithmetic_data h_loc_21909 g σ ν _ _ _ _ ρ hcard hρ F _ _ x v htan
  have hGG' : G g ≤ G' g := (iterate_le_size_add_mul hL.1 (by norm_num : 1 ≤ 99) g).trans (hL.2 g)
  obtain ⟨-, hmono, homogeneous_component_eq_self_1, -, hmul⟩ := hT F
  set d := finrank ℚ F with hd
  have has_matrix_derivative_at_ratio : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  set T : ℝ := recursive_complexity_bound (G g) F with h_arg_14208
  have continuous_matrix_eq : (1 : ℝ) ≤ G g := by
    have : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (hL.1.2 g)
    exact_mod_cast this
  have pol_110 : 1 ≤ T := continuous_matrix_eq.trans (homogeneous_component_eq_self_1 (G g))
  set S : ℝ := ∑ l, ht (x l)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => div_nonneg (zero_le_logHeight₁ _) has_matrix_derivative_at_ratio.le
  have h_loc_544 : 0 ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _)
  have h_loc_18580 : (0 : ℝ) ≤ d * recursive_complexity_bound (G' g) F :=
    mul_nonneg has_matrix_derivative_at_ratio.le ((Nat.cast_nonneg _).trans (homogeneous_component_eq_self_1 (G' g)))
  by_cases wed_100 : EffectiveForm_1.coset_condition_genus g x v
  · by_cases h_loc_15676 : T ≤ S
    · exact .inl (exceptional_mono_1 hGG' (h_loc_21909 g σ ν ρ hcard hρ F x v htan wed_100 h_loc_15676))
    · right
      intro a b _ _
      push Not at h_loc_15676
      have hquot := (even_theta_relations_of_arithmetic_data g σ ν F ρ x v hcard hρ htan).2.2
      have blo_104 : ∀ I : σ → σ ⊕ ν, logHeight₁ (coordinate_minor x v I) ≤ d * (G (G g) * (1 + S)) := by
        intro I
        have h := hq (G g) F (σ ⊕ ν) x (coordinate_minor x v I) (hquot I)
        have : logHeight₁ (coordinate_minor x v I) = d * ht (coordinate_minor x v I) := by
          simp only [ht, ← hd]; field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_left h has_matrix_derivative_at_ratio.le
      have pairing_sub_left := hle F (σ → σ ⊕ ν) σ (coordinate_minor x v) (fun I s => x (I s)) a b
      have h_loc_9729 : (card (σ → σ ⊕ ν) : ℝ) ≤ ((g + 1) ^ g : ℕ) := by
        rw [Fintype.card_fun]
        have h1 : card σ ≤ g := le_trans (by rw [Fintype.card_sum]; omega) hcard
        have h2 : card (σ ⊕ ν) ≤ g + 1 := by omega
        exact_mod_cast (Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right (by omega) h1)
      have hc : ((2 * (g + 1) ^ g * G (G g) : ℕ) : ℝ) * T ≤ recursive_complexity_bound (G' g) F :=
        (hmul (G g) (2 * (g + 1) ^ g * G (G g))).trans (hmono _ _ (pol_103 hL g))
      have h_loc_17092 : (0 : ℝ) ≤ G (G g) := Nat.cast_nonneg _
      calc adelic_height (coordinate_minor x v) (fun I s => x (I s)) a b
          ≤ ∑ I : σ → σ ⊕ ν, logHeight₁ (coordinate_minor x v I) := pairing_sub_left
        _ ≤ ∑ _I : σ → σ ⊕ ν, d * (G (G g) * (1 + S)) := Finset.sum_le_sum fun I _ => blo_104 I
        _ = card (σ → σ ⊕ ν) * (d * (G (G g) * (1 + S))) := by simp
        _ ≤ ((g + 1) ^ g : ℕ) * (d * (G (G g) * (2 * T))) := by
          gcongr
          linarith
        _ = d * (((2 * (g + 1) ^ g * G (G g) : ℕ) : ℝ) * T) := by push_cast; ring
        _ ≤ d * recursive_complexity_bound (G' g) F := mul_le_mul_of_nonneg_left hc has_matrix_derivative_at_ratio.le
        _ ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + d * recursive_complexity_bound (G' g) F := by linarith
  · right
    intro a b ha hb
    have hnot : ¬ ((1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) <
        adelic_height (coordinate_minor x v) (fun I s => x (I s)) a b) := fun h => wed_100 ⟨a, b, ha, hb, h⟩
    push Not at hnot
    linarith

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
