module
public import P.AbsoluteValueExtensionLaws_M72557

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.local_valuation_condition_7
open AbcStatement_1 NumberField Height Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1 w_arith.V.SchemeSetting_1 ProperIntegralVariety

variable {G : ℕ → ℕ}

def triple_iterate_succ (G : ℕ → ℕ) (g : ℕ) : ℕ := G^[3] (g + 1)

def growth_index_1 (G : ℕ → ℕ) (g : ℕ) : ℕ := (g + 1) * G (triple_iterate_succ G g)

def iterated_genus_bound (G : ℕ → ℕ) (e : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ := e (growth_index_1 G g) d + G (growth_index_1 G g)

private theorem add_two_le_window (hG : Num_100 G) (c : ℕ) : c + 2 ≤ G c :=
  (Nat.le_self_pow (by omega) (c + 2)).trans (hG.2 c)

private theorem add_two_sq_le_window (hG : Num_100 G) (c : ℕ) : (c + 2) * (c + 2) ≤ G c := by
  calc (c + 2) * (c + 2) = (c + 2) ^ 2 := (sq _).symm
    _ ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G c := hG.2 c

private theorem maj_100 (hG : Num_100 G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  hG.1.monotone_iterate_of_le_map (by have := add_two_le_window hG b; omega) hij

private theorem apply_le_iterate_succ_2 (hG : Num_100 G) {x b k : ℕ} (hx : x ≤ G^[k] b) :
    G x ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem add_le_iterate_succ_of_le_iterate (hG : Num_100 G) {x y b k : ℕ} (hx : x ≤ G^[k] b)
    (hy : y ≤ G^[k] b) :
    x + y ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  have := add_two_sq_le_window hG (G^[k] b)
  nlinarith

private theorem mul_le_next_iterate_1 (hG : Num_100 G) {x y b k : ℕ} (hx : x ≤ G^[k] b)
    (hy : y ≤ G^[k] b) :
    x * y ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  have := add_two_sq_le_window hG (G^[k] b)
  have := Nat.mul_le_mul hx hy
  nlinarith

private theorem factorial_le_prime_power_window (hG : Num_100 G) (n : ℕ) : n.factorial ≤ G n :=
  calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (n + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G n := hG.2 n

private theorem iterate_bounds_of_prime_power_window (hG : Num_100 G) {g b : ℕ} (hg : g ≤ b) :
    g + 1 ≤ G^[1] b ∧ G (triple_iterate_succ G g) ≤ G^[5] b ∧ growth_index_1 G g ≤ G^[6] b := by
  have h1 : g + 1 ≤ G^[1] b := by
    have := add_two_le_window hG g
    have := hG.1 hg
    simp only [Function.iterate_one]
    omega
  have h4 : triple_iterate_succ G g ≤ G^[4] b := by
    unfold triple_iterate_succ
    rw [show 4 = 3 + 1 from rfl, Function.iterate_add_apply]
    exact hG.1.iterate 3 h1
  have h5 : G (triple_iterate_succ G g) ≤ G^[5] b := apply_le_iterate_succ_2 hG h4
  refine ⟨h1, h5, ?_⟩
  exact mul_le_next_iterate_1 hG (h1.trans (maj_100 hG b (by omega))) h5

private theorem theta_table_size_le_iterate (hG : Num_100 G) {g d b : ℕ} (hg : g ≤ b) (hd : d ≤ b) :
    G (growth_index_1 G g + d) + (d * G (triple_iterate_succ G g) + 2 * d * (G (triple_iterate_succ G g)).factorial) ≤
      G^[9] b := by
  obtain ⟨-, h5, abv_100⟩ := iterate_bounds_of_prime_power_window hG hg
  have h_le_5719 : d ≤ G^[5] b := hd.trans (maj_100 hG b (Nat.zero_le 5))
  have h_loc_124 : d ≤ G^[6] b := hd.trans (maj_100 hG b (Nat.zero_le 6))
  have hf : (G (triple_iterate_succ G g)).factorial ≤ G^[6] b :=
    (factorial_le_prime_power_window hG _).trans (apply_le_iterate_succ_2 hG h5)
  have h_loc_17252 : 2 * d ≤ G^[6] b := by
    rw [two_mul]
    exact add_le_iterate_succ_of_le_iterate hG h_le_5719 h_le_5719
  have hdn : d * G (triple_iterate_succ G g) ≤ G^[7] b :=
    (mul_le_next_iterate_1 hG h_le_5719 h5).trans (maj_100 hG b (by omega))
  have transformed_vector_eigenvalue : 2 * d * (G (triple_iterate_succ G g)).factorial ≤ G^[7] b := mul_le_next_iterate_1 hG h_loc_17252 hf
  have hsum : d * G (triple_iterate_succ G g) + 2 * d * (G (triple_iterate_succ G g)).factorial ≤ G^[8] b :=
    add_le_iterate_succ_of_le_iterate hG hdn transformed_vector_eigenvalue
  have hs : G (growth_index_1 G g + d) ≤ G^[8] b :=
    apply_le_iterate_succ_2 hG (add_le_iterate_succ_of_le_iterate hG abv_100 h_loc_124)
  exact add_le_iterate_succ_of_le_iterate hG hs hsum

private theorem log_factorial_estimate (d N : ℕ) :
    (d : ℝ) * N + 2 * d * Real.log (N.factorial : ℝ) ≤ (d : ℝ) * N + 2 * d * (N.factorial : ℝ) := by
  have hpos : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have exh_100 := Real.log_le_sub_one_of_pos hpos
  have hd : (0 : ℝ) ≤ 2 * d := by positivity
  nlinarith

theorem degree_cost_le_iterate (hG : Num_100 G) (e : ℕ → ℕ → ℕ) (g d : ℕ) :
    g + 1 ≤ triple_iterate_succ G g ∧ G (G (G g)) ≤ triple_iterate_succ G g ∧ 0 < G (triple_iterate_succ G g) ∧ G (triple_iterate_succ G g) ≤ growth_index_1 G g ∧
      (g + 1) * G (triple_iterate_succ G g) ≤ growth_index_1 G g + 1 ∧ e (growth_index_1 G g) d ≤ iterated_genus_bound G e g d ∧
      G (triple_iterate_succ G g) ≤ iterated_genus_bound G e g d := by
  have hc : ∀ c, c + 2 ≤ G c := add_two_le_window hG
  have hi : g + 1 ≤ triple_iterate_succ G g := by
    have := maj_100 hG (g + 1) (Nat.zero_le 3)
    simpa [triple_iterate_succ] using this
  have h3 : G (G (G g)) ≤ triple_iterate_succ G g := by
    have : G^[3] g ≤ G^[3] (g + 1) := hG.1.iterate 3 (Nat.le_succ g)
    simpa [triple_iterate_succ] using this
  have hp : 0 < G (triple_iterate_succ G g) := by have := hc (triple_iterate_succ G g); omega
  have h12 : G (triple_iterate_succ G g) ≤ growth_index_1 G g := by
    unfold growth_index_1
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos g)
  refine ⟨hi, h3, hp, h12, ?_, Nat.le_add_right _ _, ?_⟩
  · unfold growth_index_1; omega
  · unfold iterated_genus_bound
    have : triple_iterate_succ G g ≤ growth_index_1 G g := by have := hc (triple_iterate_succ G g); omega
    have := hG.1 this
    omega

theorem height_estimate_of_affine_bound {H X S E₀ : ℝ} {g a b d : ℕ} (hH : 0 ≤ H) (ha : 0 < a) (hab : (g + 1) * a ≤ b + 1)
    (h_cont_93 : H ≤ a * (X + d * a)) (hS : S ≤ 1 / (b + 1) * H + E₀) : S ≤ 1 / (g + 1) * X + (E₀ + d * a) := by
  have hb : (0 : ℝ) < (g + 1) * a := by positivity
  have hab' : ((g + 1 : ℕ) : ℝ) * a ≤ (b + 1 : ℕ) := by exact_mod_cast hab
  push_cast at hab'
  have hb1 : (0 : ℝ) < b + 1 := by linarith
  have hda : (0 : ℝ) ≤ d * a := by positivity
  have h1 : 1 / (b + 1) * H ≤ 1 / ((g + 1) * a) * H := by
    apply mul_le_mul_of_nonneg_right _ hH
    exact one_div_le_one_div_of_le hb hab'
  have h2 : 1 / ((g + 1) * a) * H ≤ 1 / (g + 1) * X + d * a / (g + 1) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hb]
    have : (1 / (g + 1 : ℝ) * X + d * a / (g + 1)) * ((g + 1) * a) = a * (X + d * a) := by
      field_simp
    rw [this]; exact h_cont_93
  have h3 : d * a / (g + 1 : ℝ) ≤ d * a := div_le_self hda (by linarith)
  linarith

theorem iterate_growth_bounds_1 {G' : ℕ → ℕ} (h : Lift G G') (g d : ℕ) :
    G (iterated_genus_bound G (faltings_coset_bound G) g d) ≤ faltings_coset_bound G' g d ∧ ∀ L : ℝ, 0 ≤ L →
      L + G (growth_index_1 G g + d) + (d * G (triple_iterate_succ G g) + 2 * d * Real.log (G (triple_iterate_succ G g)).factorial) ≤
        L + G' (g + d) := by
  have hG := h.1
  have hb : G^[9] (g + d) ≤ G' (g + d) := (maj_100 hG _ (by omega)).trans (h.2 _)
  refine ⟨?_, fun L _ => ?_⟩
  · obtain ⟨-, -, abv_100⟩ := iterate_bounds_of_prime_power_window hG (Nat.le_add_right g d)
    have h_loc_124 : d ≤ G^[6] (g + d) :=
      (Nat.le_add_left d g).trans (maj_100 hG _ (Nat.zero_le 6))
    have h_loc_9582 : G (growth_index_1 G g + d) ≤ G^[8] (g + d) :=
      apply_le_iterate_succ_2 hG (add_le_iterate_succ_of_le_iterate hG abv_100 h_loc_124)
    have h_loc_20698 : G (growth_index_1 G g) ≤ G^[8] (g + d) :=
      (apply_le_iterate_succ_2 hG abv_100).trans (maj_100 hG _ (by omega))
    have hlo_156 := apply_le_iterate_succ_2 hG (add_le_iterate_succ_of_le_iterate hG h_loc_9582 h_loc_20698)
    unfold iterated_genus_bound faltings_coset_bound
    exact hlo_156.trans ((maj_100 hG _ (by omega)).trans (h.2 _))
  · have hn := (theta_table_size_le_iterate hG (Nat.le_add_right g d) (Nat.le_add_left d g)).trans hb
    have hn' := (Nat.cast_le (α := ℝ)).2 hn
    have hE := log_factorial_estimate d (G (triple_iterate_succ G g))
    push_cast at hn'
    linarith

theorem log_factorial_growth_bound {G' : ℕ → ℕ} (h : Lift G G') (g d : ℕ) :
    G (iterated_genus_bound G (fun g _ => G g) g d) ≤ G' g ∧ ∀ L : ℝ, 0 ≤ L →
      G (growth_index_1 G g + d) * (1 + L) + (d * G (triple_iterate_succ G g) + 2 * d * Real.log (G (triple_iterate_succ G g)).factorial) ≤
        G' (g + d) * (1 + L) := by
  have hG := h.1
  refine ⟨?_, fun L hL => ?_⟩
  · obtain ⟨-, -, abv_100⟩ := iterate_bounds_of_prime_power_window hG (le_refl g)
    have h7 : G (growth_index_1 G g) ≤ G^[7] g := apply_le_iterate_succ_2 hG abv_100
    have h_loc_102 := apply_le_iterate_succ_2 hG (add_le_iterate_succ_of_le_iterate hG h7 h7)
    unfold iterated_genus_bound
    exact h_loc_102.trans ((maj_100 hG _ (by omega)).trans (h.2 _))
  · have hb : G^[9] (g + d) ≤ G' (g + d) := (maj_100 hG _ (by omega)).trans (h.2 _)
    have hn := (theta_table_size_le_iterate hG (Nat.le_add_right g d) (Nat.le_add_left d g)).trans hb
    have hn' := (Nat.cast_le (α := ℝ)).2 hn
    have hE := log_factorial_estimate d (G (triple_iterate_succ G g))
    have exh_100 : 0 ≤ Real.log ((G (triple_iterate_succ G g)).factorial : ℝ) := Real.log_natCast_nonneg _
    push_cast at hn'
    have h_loc_1940 : (0 : ℝ) ≤
        d * G (triple_iterate_succ G g) + 2 * d * Real.log ((G (triple_iterate_succ G g)).factorial : ℝ) := by
      positivity
    nlinarith

end w_arith.MonotoneChainCompleteness.local_valuation_condition_7
