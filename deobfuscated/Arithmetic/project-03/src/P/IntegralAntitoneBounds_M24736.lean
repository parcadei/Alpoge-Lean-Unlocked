module
public import P.ExistsQuarticDuplicationMatrix_M46938

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1
open Finset Real
open scoped Classical

private theorem separated_scales_bound {m : ℤ → ℝ} (hm : Monotone m) {lo ρ : ℝ}
    (h_arg_13250 : ∀ l, lo ≤ m l) (hρ : 0 < ρ) (G : Finset ℤ) (hG : ∀ l ∈ G, m l ≤ ρ * m (l + 5))
    (commuting_matrix_polynomial_relation : ∀ x ∈ G, ∀ y ∈ G, x < y → x + 5 ≤ y) :
    ∀ b, (∀ x ∈ G, x + 5 ≤ b) → lo * (1 / ρ) ^ #G ≤ m b := by
  induction G using Finset.induction_on_max with
  | empty => intro b _; simpa using h_arg_13250 b
  | insert a s is_unit_of_invertible_change ih =>
    intro b hb
    have fderiv_coordinate_change : a ∉ s := fun h => lt_irrefl a (is_unit_of_invertible_change a h)
    rw [Finset.card_insert_of_notMem fderiv_coordinate_change, pow_succ, ← mul_assoc]
    have h1 : lo * (1 / ρ) ^ #s ≤ m a := by
      refine ih (fun l hl => hG l (Finset.mem_insert_of_mem hl))
        (fun x hx y hy => commuting_matrix_polynomial_relation x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)) a
        (fun x hx => commuting_matrix_polynomial_relation x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self a s) (is_unit_of_invertible_change x hx))
    have h2 : m a ≤ ρ * m (a + 5) := hG a (Finset.mem_insert_self a s)
    have h3 : m (a + 5) ≤ m b := hm (hb a (Finset.mem_insert_self a s))
    have h4 : m a * (1 / ρ) ≤ m (a + 5) := by
      rw [mul_one_div, div_le_iff₀ hρ]; linarith
    calc lo * (1 / ρ) ^ #s * (1 / ρ) ≤ m a * (1 / ρ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ m b := h4.trans h3

private theorem card_log_growth_le {m : ℤ → ℝ} (hm : Monotone m) {lo hi ρ : ℝ} (hlo : 0 < lo)
    (h_arg_13250 : ∀ l, lo ≤ m l) (h_loc_293 : ∀ l, m l ≤ hi) (hρ : 0 < ρ) (F : Finset ℤ)
    (hF : ∀ l ∈ F, m l ≤ ρ * m (l + 5)) : (#F : ℝ) * Real.log (1 / ρ) ≤ 5 * Real.log (hi / lo) := by
  have hhi : 0 < hi := hlo.trans_le ((h_arg_13250 0).trans (h_loc_293 0))
  have h_loc_5256 : ∀ r : ℤ, (#(F.filter fun l => l % 5 = r) : ℝ) * Real.log (1 / ρ) ≤ Real.log (hi / lo) := by
    intro r
    set G := F.filter fun l => l % 5 = r
    obtain ⟨M, hM⟩ := G.bddAbove
    have key := separated_scales_bound hm h_arg_13250 hρ G
      (fun l hl => hF l (Finset.mem_filter.1 hl).1)
      (fun x hx y hy hxy => by
        have := (Finset.mem_filter.1 hx).2
        have := (Finset.mem_filter.1 hy).2
        omega)
      (M + 5) (fun x hx => by have := hM hx; omega)
    have hle : lo * (1 / ρ) ^ #G ≤ hi := key.trans (h_loc_293 _)
    have hpos : 0 < lo * (1 / ρ) ^ #G := by positivity
    have := Real.log_le_log hpos hle
    rw [Real.log_mul hlo.ne' (by positivity), Real.log_pow] at this
    rw [Real.log_div hhi.ne' hlo.ne']
    linarith
  have hcard : #F = ∑ r ∈ Finset.Ico (0 : ℤ) 5, #(F.filter fun l => l % 5 = r) :=
    Finset.card_eq_sum_card_fiberwise fun l _ => by
      simp only [Finset.coe_Ico, Set.mem_Ico]; omega
  rw [hcard, Nat.cast_sum, Finset.sum_mul]
  calc ∑ r ∈ Finset.Ico (0 : ℤ) 5, (#(F.filter fun l => l % 5 = r) : ℝ) * Real.log (1 / ρ)
      ≤ ∑ _r ∈ Finset.Ico (0 : ℤ) 5, Real.log (hi / lo) := Finset.sum_le_sum fun r _ => h_loc_5256 r
    _ = 5 * Real.log (hi / lo) := by simp

private theorem clog_lt_of_le_half {d d' : ℝ} (hd' : 0 < d') (h : d' ≤ d / 2) :
    Int.clog 2 d' < Int.clog 2 d := by
  have h2 : (1 : ℕ) < 2 := by norm_num
  have hd : d ≤ ((2 : ℕ) : ℝ) ^ Int.clog 2 d := Int.self_le_zpow_clog h2 d
  have : d' ≤ ((2 : ℕ) : ℝ) ^ (Int.clog 2 d - 1) := by
    rw [zpow_sub_one₀ (by norm_num)]
    push_cast at hd ⊢
    linarith
  have := (Int.le_zpow_iff_clog_le h2 hd').mp this
  omega

private theorem integral_antitone_bounds {t : ℝ} (h0 : 0 ≤ t) (abv_100 : t ≤ 6) :
    ((min ⌊t⌋₊ 5 : ℕ) : ℝ) ≤ t ∧ t ≤ ((min ⌊t⌋₊ 5 : ℕ) : ℝ) + 1 := by
  have hf : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le h0
  have hf' : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  rcases le_total ⌊t⌋₊ 5 with h | h
  · rw [min_eq_left h]; exact ⟨hf, hf'.le⟩
  · rw [min_eq_right h]
    have : (5 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast h
    push_cast
    constructor <;> linarith

private theorem sq_sub_le_of_same_bin {δ u v w₀ : ℝ} (hδ : 0 < δ) (h1 : 0 ≤ (u - w₀) * 6 / δ)
    (h2 : (u - w₀) * 6 / δ ≤ 6) (h3 : 0 ≤ (v - w₀) * 6 / δ) (h4 : (v - w₀) * 6 / δ ≤ 6)
    (he : min ⌊(u - w₀) * 6 / δ⌋₊ 5 = min ⌊(v - w₀) * 6 / δ⌋₊ 5) : (u - v) ^ 2 ≤ δ ^ 2 / 36 := by
  obtain ⟨a1, a2⟩ := integral_antitone_bounds h1 h2
  obtain ⟨evr_100, blm_100⟩ := integral_antitone_bounds h3 h4
  rw [he] at a1 a2
  have shifted_commutator_sandwich_eq_zero : (u - w₀) * 6 / δ - (v - w₀) * 6 / δ = (u - v) * 6 / δ := by ring
  have mul_106 : |(u - v) * 6 / δ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_div, abs_mul, abs_of_pos hδ, abs_of_pos (by norm_num : (0 : ℝ) < 6), div_le_one hδ] at mul_106
  have scaled_product_le_scaled_sq : 0 ≤ |u - v| := abs_nonneg _
  rw [← sq_abs]
  nlinarith

private theorem card_le_pow_of_distance_scales (S : Finset ℂ) (D : ℝ) (hD : 0 ≤ D)
    (hS : ∀ a ∈ S, (#((S.erase a).image fun b => Int.clog 2 ‖a - b‖) : ℝ) ≤ D) : (#S : ℝ) ≤ 36 ^ D := by
  induction hn : #S using Nat.strong_induction_on generalizing S D with
  | _ n ih =>
  subst hn
  rcases le_or_gt #S 1 with h1 | h1
  · calc (#S : ℝ) ≤ 1 := by exact_mod_cast h1
      _ ≤ 36 ^ D := Real.one_le_rpow (by norm_num) hD
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1
  obtain ⟨exists_coordinate_slice_degree_lt_three, hpq, hmax⟩ :=
    Finset.exists_max_image (S ×ˢ S) (fun z => ‖z.1 - z.2‖) ⟨(x, y), mem_product.mpr ⟨hx, hy⟩⟩
  have hp : exists_coordinate_slice_degree_lt_three.1 ∈ S := (mem_product.mp hpq).1
  have hq : exists_coordinate_slice_degree_lt_three.2 ∈ S := (mem_product.mp hpq).2
  set δ := ‖exists_coordinate_slice_degree_lt_three.1 - exists_coordinate_slice_degree_lt_three.2‖ with hδ
  have hle : ∀ a ∈ S, ∀ b ∈ S, ‖a - b‖ ≤ δ := fun a ha b hb => hmax (a, b) (mem_product.mpr ⟨ha, hb⟩)
  have h_lt_109 : 0 < δ := lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) (hle x hx y hy)
  have nonproportional_of_distinct_unit_residues : ∀ a ∈ S, ∃ b ∈ S, b ≠ a ∧ δ / 2 ≤ ‖a - b‖ := by
    intro a ha
    have h_loc_16003 : δ ≤ ‖a - exists_coordinate_slice_degree_lt_three.1‖ + ‖a - exists_coordinate_slice_degree_lt_three.2‖ := by
      calc δ = ‖(a - exists_coordinate_slice_degree_lt_three.2) - (a - exists_coordinate_slice_degree_lt_three.1)‖ := by rw [hδ]; congr 1; ring
        _ ≤ ‖a - exists_coordinate_slice_degree_lt_three.2‖ + ‖a - exists_coordinate_slice_degree_lt_three.1‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    by_cases h : δ / 2 ≤ ‖a - exists_coordinate_slice_degree_lt_three.1‖
    · refine ⟨exists_coordinate_slice_degree_lt_three.1, hp, ?_, h⟩
      intro he
      rw [he, sub_self, norm_zero] at h
      linarith
    · refine ⟨exists_coordinate_slice_degree_lt_three.2, hq, ?_, by linarith⟩
      intro he
      rw [he, sub_self, norm_zero, add_zero] at h_loc_16003
      linarith
  have hD1 : 0 ≤ D - 1 := by
    obtain ⟨b, hb, hba, -⟩ := nonproportional_of_distinct_unit_residues x hx
    have h3 : 1 ≤ #((S.erase x).image fun b => Int.clog 2 ‖x - b‖) :=
      card_pos.mpr ⟨_, mem_image.mpr ⟨b, mem_erase.mpr ⟨hba, hb⟩, rfl⟩⟩
    have h4 := hS x hx
    have h5 : (1 : ℝ) ≤ (#((S.erase x).image fun b => Int.clog 2 ‖x - b‖) : ℝ) := by exact_mod_cast h3
    linarith
  obtain ⟨x₀, h_mem_1622, hx₀⟩ := Finset.exists_min_image S (fun z => z.re) ⟨x, hx⟩
  obtain ⟨y₀, h_mem_89, hy₀⟩ := Finset.exists_min_image S (fun z => z.im) ⟨x, hx⟩
  set cell : ℂ → ℕ × ℕ :=
    fun z => (min ⌊(z.re - x₀.re) * 6 / δ⌋₊ 5, min ⌊(z.im - y₀.im) * 6 / δ⌋₊ 5) with hcell
  have twisted_real_part_cosine_bound : ∀ a ∈ S, 0 ≤ (a.re - x₀.re) * 6 / δ ∧ (a.re - x₀.re) * 6 / δ ≤ 6 := by
    intro a ha
    have h0 : 0 ≤ a.re - x₀.re := sub_nonneg.mpr (hx₀ a ha)
    have h1 : a.re - x₀.re ≤ δ := by
      have := Complex.abs_re_le_norm (a - x₀)
      rw [Complex.sub_re] at this
      linarith [le_abs_self (a.re - x₀.re), hle a ha x₀ h_mem_1622]
    exact ⟨by positivity, by rw [div_le_iff₀ h_lt_109]; linarith⟩
  have has_fderiv_at_im_of_has_deriv_at : ∀ a ∈ S, 0 ≤ (a.im - y₀.im) * 6 / δ ∧ (a.im - y₀.im) * 6 / δ ≤ 6 := by
    intro a ha
    have h0 : 0 ≤ a.im - y₀.im := sub_nonneg.mpr (hy₀ a ha)
    have h1 : a.im - y₀.im ≤ δ := by
      have := Complex.abs_im_le_norm (a - y₀)
      rw [Complex.sub_im] at this
      linarith [le_abs_self (a.im - y₀.im), hle a ha y₀ h_mem_89]
    exact ⟨by positivity, by rw [div_le_iff₀ h_lt_109]; linarith⟩
  have h_loc_19963 : ∀ a ∈ S, ∀ b ∈ S, cell a = cell b → ‖a - b‖ ≤ δ / 4 := by
    intro a ha b hb he
    simp only [hcell, Prod.mk.injEq] at he
    have hr := sq_sub_le_of_same_bin h_lt_109 (twisted_real_part_cosine_bound a ha).1 (twisted_real_part_cosine_bound a ha).2 (twisted_real_part_cosine_bound b hb).1 (twisted_real_part_cosine_bound b hb).2 he.1
    have hi := sq_sub_le_of_same_bin h_lt_109 (has_fderiv_at_im_of_has_deriv_at a ha).1 (has_fderiv_at_im_of_has_deriv_at a ha).2 (has_fderiv_at_im_of_has_deriv_at b hb).1 (has_fderiv_at_im_of_has_deriv_at b hb).2 he.2
    have hn : ‖a - b‖ ^ 2 = (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
    rw [← not_lt]
    intro hc
    nlinarith [norm_nonneg (a - b)]
  have exists_square_parameter_configuration : ∀ c, ∀ a ∈ S.filter (fun z => cell z = c),
      (#(((S.filter (fun z => cell z = c)).erase a).image fun b => Int.clog 2 ‖a - b‖) : ℝ) ≤ D - 1 := by
    intro c a h_loc_10277
    have ha : a ∈ S := (mem_filter.mp h_loc_10277).1
    obtain ⟨b, hb, hba, h_le_8549⟩ := nonproportional_of_distinct_unit_residues a ha
    have h_exists_139 : Int.clog 2 ‖a - b‖ ∈ (S.erase a).image fun b => Int.clog 2 ‖a - b‖ :=
      mem_image.mpr ⟨b, mem_erase.mpr ⟨hba, hb⟩, rfl⟩
    have hsub : (((S.filter (fun z => cell z = c)).erase a).image fun b => Int.clog 2 ‖a - b‖) ⊆
        ((S.erase a).image fun b => Int.clog 2 ‖a - b‖).erase (Int.clog 2 ‖a - b‖) := by
      intro k hk
      obtain ⟨a', ha', rfl⟩ := mem_image.mp hk
      obtain ⟨h_arg_12176, h_arg_1808⟩ := mem_erase.mp ha'
      obtain ⟨h_le_4858, h_loc_11813⟩ := mem_filter.mp h_arg_1808
      refine mem_erase.mpr ⟨?_, mem_image.mpr ⟨a', mem_erase.mpr ⟨h_arg_12176, h_le_4858⟩, rfl⟩⟩
      have hpos : 0 < ‖a - a'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h_arg_12176))
      have nonvanishing_on_closed_ball_of_frequently : ‖a - a'‖ ≤ δ / 4 := h_loc_19963 a ha a' h_le_4858 ((mem_filter.mp h_loc_10277).2.trans h_loc_11813.symm)
      exact (clog_lt_of_le_half hpos (by linarith)).ne
    have h1 := card_le_card hsub
    rw [card_erase_of_mem h_exists_139] at h1
    have h2 := hS a ha
    have h3 : 1 ≤ #((S.erase a).image fun b => Int.clog 2 ‖a - b‖) := card_pos.mpr ⟨_, h_exists_139⟩
    have h4 : (#(((S.filter (fun z => cell z = c)).erase a).image fun b => Int.clog 2 ‖a - b‖) : ℝ) ≤
        (#((S.erase a).image fun b => Int.clog 2 ‖a - b‖) : ℝ) - 1 := by
      rw [← Nat.cast_one, ← Nat.cast_sub h3]; exact_mod_cast h1
    linarith
  have h_loc_16423 : ∀ c, (#(S.filter (fun z => cell z = c)) : ℝ) ≤ 36 ^ (D - 1) := by
    intro c
    have hlt : #(S.filter (fun z => cell z = c)) < #S := by
      apply card_lt_card
      rw [Finset.filter_ssubset]
      by_cases h : cell exists_coordinate_slice_degree_lt_three.1 = c
      · refine ⟨exists_coordinate_slice_degree_lt_three.2, hq, fun h' => ?_⟩
        have := h_loc_19963 exists_coordinate_slice_degree_lt_three.1 hp exists_coordinate_slice_degree_lt_three.2 hq (h.trans h'.symm)
        linarith
      · exact ⟨exists_coordinate_slice_degree_lt_three.1, hp, h⟩
    exact ih _ hlt _ (D - 1) hD1 (exists_square_parameter_configuration c) rfl
  have hmaps : Set.MapsTo cell ↑S ↑(range 6 ×ˢ range 6) := by
    intro z _
    rw [mem_coe, mem_product, mem_range, mem_range]
    exact ⟨(min_le_right _ _).trans_lt (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  push_cast
  calc ∑ c ∈ range 6 ×ˢ range 6, (#(S.filter (fun z => cell z = c)) : ℝ)
      ≤ ∑ _c ∈ range 6 ×ˢ range 6, (36 : ℝ) ^ (D - 1) := sum_le_sum fun c _ => h_loc_16423 c
    _ = 36 ^ D := by
      rw [sum_const, card_product, card_range, nsmul_eq_mul, Real.rpow_sub_one (by norm_num : (36 : ℝ) ≠ 0)]
      push_cast
      ring

private theorem sum_two_balls_le {X : Finset ℂ} {ν : ℂ → ℝ} (hν : ∀ y ∈ X, 0 ≤ ν y) {x x' : ℂ} {r R : ℝ}
    (h₁ : 2 * r < ‖x - x'‖) (h₂ : ‖x - x'‖ + r ≤ R) :
    (∑ y ∈ X with ‖y - x‖ ≤ r, ν y) + (∑ y ∈ X with ‖y - x'‖ ≤ r, ν y) ≤ ∑ y ∈ X with ‖y - x‖ ≤ R, ν y := by
  rw [← Finset.sum_union]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro y hy
      simp only [Finset.mem_union, Finset.mem_filter] at hy ⊢
      rcases hy with ⟨h_loc_20036, hy⟩ | ⟨h_loc_20036, hy⟩
      · exact ⟨h_loc_20036, by linarith [norm_nonneg (x - x')]⟩
      · refine ⟨h_loc_20036, ?_⟩
        calc ‖y - x‖ = ‖(y - x') + (x' - x)‖ := by congr 1; ring
          _ ≤ ‖y - x'‖ + ‖x' - x‖ := norm_add_le _ _
          _ ≤ R := by rw [norm_sub_rev x' x]; linarith
    · intro y hy _
      exact hν y (Finset.mem_filter.1 hy).1
  · rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [Finset.mem_filter] at hy hy'
    have : ‖x - x'‖ ≤ ‖y - x'‖ + ‖y - x‖ := by
      calc ‖x - x'‖ = ‖(y - x') - (y - x)‖ := by congr 1; ring
        _ ≤ ‖y - x'‖ + ‖y - x‖ := norm_sub_le _ _
    linarith [hy.2, hy'.2]

private theorem scale_parameter_bound_1 {θ As h_arg_14473 scale_dominates_family h_arg_13293 AnalyticParametrization h_arg_12193 local_basis_condition h_arg_2009 : ℝ} (hθ : 0 < θ) (h_loc_10794 : θ < 1 / 4)
    (hAs : 0 ≤ As) (h_loc_4532 : 0 ≤ h_arg_14473) (hBs : 0 ≤ AnalyticParametrization) (h_loc_5615 : 0 ≤ h_arg_12193) (hA : As + h_arg_14473 ≤ scale_dominates_family) (hA' : As + h_arg_14473 ≤ h_arg_13293)
    (hB : AnalyticParametrization + h_arg_12193 ≤ local_basis_condition) (hB' : AnalyticParametrization + h_arg_12193 ≤ h_arg_2009) (ha : (1 - θ) * scale_dominates_family < As ∨ (1 - θ) * local_basis_condition < AnalyticParametrization)
    (ha' : (1 - θ) * h_arg_13293 < h_arg_14473 ∨ (1 - θ) * h_arg_2009 < h_arg_12193) : As < 2 * θ * scale_dominates_family ∨ AnalyticParametrization < 2 * θ * local_basis_condition := by
  have h_le_5931 : 0 < 1 - θ := by linarith
  rcases ha with ha | ha <;> rcases ha' with ha' | ha'
  · exfalso
    have e₁ : (1 - θ) * (As + h_arg_14473) ≤ (1 - θ) * scale_dominates_family := mul_le_mul_of_nonneg_left hA h_le_5931.le
    have e₂ : (1 - θ) * (As + h_arg_14473) ≤ (1 - θ) * h_arg_13293 := mul_le_mul_of_nonneg_left hA' h_le_5931.le
    have e₃ : θ * (As + h_arg_14473) ≤ (As + h_arg_14473) / 4 := by nlinarith
    nlinarith
  · right
    have h_loc_2742 : 0 ≤ h_arg_2009 := by linarith
    have e₁ : AnalyticParametrization < θ * h_arg_2009 := by linarith
    have e₂ : θ * h_arg_2009 ≤ h_arg_2009 / 4 := by nlinarith
    have e₃ : h_arg_2009 < 2 * local_basis_condition := by linarith
    have e₄ : θ * h_arg_2009 < θ * (2 * local_basis_condition) := mul_lt_mul_of_pos_left e₃ hθ
    linarith
  · left
    have h_le_7892 : 0 ≤ h_arg_13293 := by linarith
    have e₁ : As < θ * h_arg_13293 := by linarith
    have e₂ : θ * h_arg_13293 ≤ h_arg_13293 / 4 := by nlinarith
    have e₃ : h_arg_13293 < 2 * scale_dominates_family := by linarith
    have e₄ : θ * h_arg_13293 < θ * (2 * scale_dominates_family) := mul_lt_mul_of_pos_left e₃ hθ
    linarith
  · exfalso
    have e₁ : (1 - θ) * (AnalyticParametrization + h_arg_12193) ≤ (1 - θ) * local_basis_condition := mul_le_mul_of_nonneg_left hB h_le_5931.le
    have e₂ : (1 - θ) * (AnalyticParametrization + h_arg_12193) ≤ (1 - θ) * h_arg_2009 := mul_le_mul_of_nonneg_left hB' h_le_5931.le
    have e₃ : θ * (AnalyticParametrization + h_arg_12193) ≤ (AnalyticParametrization + h_arg_12193) / 4 := by nlinarith
    nlinarith

private theorem monotone_ball_mass {X : Finset ℂ} {ν : ℂ → ℝ} {lo : ℝ} (hlo : 0 < lo) (hν : ∀ y ∈ X, lo ≤ ν y)
    (hs : ∑ y ∈ X, ν y ≤ 1) {x : ℂ} (hx : x ∈ X) (k : ℤ) :
    Monotone (fun l : ℤ => ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ (l + k), ν y) ∧
    (∀ l : ℤ, lo ≤ ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ (l + k), ν y) ∧
    (∀ l : ℤ, ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ (l + k), ν y ≤ 1) := by
  have h0 : ∀ y ∈ X, 0 ≤ ν y := fun y hy => hlo.le.trans (hν y hy)
  refine ⟨fun l l' hll => ?_, fun l => ?_, fun l => ?_⟩
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, hy.2.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))⟩
    · intro y hy _
      exact h0 y (Finset.mem_filter.1 hy).1
  · calc lo ≤ ν x := hν x hx
      _ ≤ _ := Finset.single_le_sum (f := ν) (fun y hy => h0 y (Finset.mem_filter.1 hy).1)
          (Finset.mem_filter.2 ⟨hx, by simp only [sub_self, norm_zero]; positivity⟩)
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun y hy _ => h0 y hy)).trans hs

private theorem card_exceptional_set_mul_threshold_le {X : Finset ℂ} {ν : ℂ → ℝ} {θ lo : ℝ} (h_loc_10794 : θ < 1)
    (hlo : 0 < lo) (hν : ∀ y ∈ X, lo ≤ ν y) (hs : ∑ y ∈ X, ν y ≤ 1) {x : ℂ} (hx : x ∈ X) :
    ((phase_index_set X ν θ x).ncard : ℝ) * θ ≤ 5 * Real.log (1 / lo) := by
  obtain ⟨hmono, h_arg_13250, h_loc_293⟩ := monotone_ball_mass hlo hν hs hx 0
  have h_le_1780 : lo ≤ 1 := (h_arg_13250 0).trans (h_loc_293 0)
  have exh_100 : 0 ≤ Real.log (1 / lo) := Real.log_nonneg (by rw [le_div_iff₀ hlo]; linarith)
  by_cases hfin : (phase_index_set X ν θ x).Finite
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    have key := card_log_growth_le hmono hlo h_arg_13250 h_loc_293 (ρ := 1 - θ) (by linarith)
      hfin.toFinset (fun l hl => by
        rw [Set.Finite.mem_toFinset] at hl
        simp only [phase_index_set, Set.mem_ofPred_eq] at hl
        simpa only [add_zero] using hl)
    have h_le_4852 : θ ≤ Real.log (1 / (1 - θ)) := by
      rw [one_div, Real.log_inv]
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - θ by linarith)]
    calc (#hfin.toFinset : ℝ) * θ ≤ #hfin.toFinset * Real.log (1 / (1 - θ)) :=
          mul_le_mul_of_nonneg_left h_le_4852 (Nat.cast_nonneg _)
      _ ≤ 5 * Real.log (1 / lo) := key
  · rw [Set.Infinite.ncard hfin]
    simp only [Nat.cast_zero, zero_mul]
    positivity

theorem complex_log_sum_property : dyadic_scale_and_exception_count_bounds := by
  intro θ N X₁ X₂ ν₁ ν₂ hθ h_loc_10794 hN hν₁ hν₂ hs₁ hs₂
  have lie_103 : (0 : ℝ) < N := by exact_mod_cast hN
  have h_loc_492 : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have h_loc_19705 : (0 : ℝ) < 1 / (N : ℝ) ^ 2 := by positivity
  have h_loc_21928 : Real.log (1 / (1 / (N : ℝ))) = Real.log N := by rw [one_div_one_div]
  have h_loc_15614 : Real.log (1 / (1 / (N : ℝ) ^ 2)) = 2 * Real.log N := by
    rw [one_div_one_div, Real.log_pow]; norm_num
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have := card_exceptional_set_mul_threshold_le (θ := θ) (by linarith) h_loc_492 hν₁ hs₁ hx
    rw [h_loc_21928] at this
    rw [le_div_iff₀ hθ]
    linarith
  · have := card_exceptional_set_mul_threshold_le (θ := θ) (by linarith) h_loc_19705 hν₂ hs₂ hx
    rw [h_loc_15614] at this
    rw [le_div_iff₀ hθ]
    linarith
  intro σ c hc
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hj : ⌊Real.logb 2 ‖c‖⌋ = Int.log 2 ‖c‖ := by exact_mod_cast Real.floor_logb_natCast (b := 2) hc0.le
  set j := ⌊Real.logb 2 ‖c‖⌋ with h_loc_22285
  have hcj : (2 : ℝ) ^ j ≤ ‖c‖ := by
    rw [hj]; exact_mod_cast Int.zpow_log_le_self (b := 2) (by norm_num) hc0
  have h_lt_1152 : ‖c‖ < 2 * (2 : ℝ) ^ j := by
    have := Int.lt_zpow_succ_log_self (R := ℝ) (b := 2) (by norm_num) ‖c‖
    push_cast at this
    rw [zpow_add₀ two_ne_zero, zpow_one] at this
    rw [hj]
    linarith
  have hL : 0 < Real.log (1 / (2 * θ)) :=
    Real.log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
  have hD : 0 ≤ 15 * Real.log N / Real.log (1 / (2 * θ)) :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hN))) hL.le
  apply card_le_pow_of_distance_scales _ _ hD
  intro a ha
  obtain ⟨ha₁, ha₂, h_loc_9509⟩ : σ - a ∈ X₁ ∧ a * c ∈ X₂ ∧
      j ∉ Set.image2 (· - ·) (phase_index_set X₂ ν₂ θ (a * c)) (phase_index_set X₁ ν₁ θ (σ - a)) := by
    simp only [Finset.mem_filter, Finset.mem_image] at ha
    obtain ⟨⟨y, hy, rfl⟩, h₂, h₃⟩ := ha
    exact ⟨by simpa using hy, h₂, h₃⟩
  obtain ⟨mono₁, lo₁, hi₁⟩ := monotone_ball_mass h_loc_492 hν₁ hs₁ ha₁ (-2)
  obtain ⟨mono₂, lo₂, hi₂⟩ := monotone_ball_mass h_loc_19705 hν₂ hs₂ ha₂ (j + -2)
  have h_le_5456 : ∀ y ∈ X₁, 0 ≤ ν₁ y := fun y hy => h_loc_492.le.trans (hν₁ y hy)
  have h_le_2741 : ∀ y ∈ X₂, 0 ≤ ν₂ y := fun y hy => h_loc_19705.le.trans (hν₂ y hy)
  set S := ((X₁.image (σ - ·)).filter fun a => a * c ∈ X₂ ∧
    j ∉ Set.image2 (· - ·) (phase_index_set X₂ ν₂ θ (a * c)) (phase_index_set X₁ ν₁ θ (σ - a))) with hS
  let m₁ : ℤ → ℝ := fun l => ∑ y ∈ X₁ with ‖y - (σ - a)‖ ≤ (2 : ℝ) ^ (l + -2), ν₁ y
  let m₂ : ℤ → ℝ := fun l => ∑ y ∈ X₂ with ‖y - a * c‖ ≤ (2 : ℝ) ^ (l + (j + -2)), ν₂ y
  set L := (S.erase a).image fun b => Int.clog 2 ‖a - b‖ with h_loc_21268
  have hsub : L ⊆ L.filter (fun k => m₁ k < 2 * θ * m₁ (k + 5)) ∪ L.filter (fun k => m₂ k < 2 * θ * m₂ (k + 5)) := by
    intro k hk
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨hba, h_le_3715⟩ := Finset.mem_erase.1 hb
    obtain ⟨hb₁, hb₂, h_arg_7495⟩ : σ - b ∈ X₁ ∧ b * c ∈ X₂ ∧
        j ∉ Set.image2 (· - ·) (phase_index_set X₂ ν₂ θ (b * c)) (phase_index_set X₁ ν₁ θ (σ - b)) := by
      simp only [hS, Finset.mem_filter, Finset.mem_image] at h_le_3715
      obtain ⟨⟨y, hy, rfl⟩, h₂, h₃⟩ := h_le_3715
      exact ⟨by simpa using hy, h₂, h₃⟩
    have hd : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hba))
    set k := Int.clog 2 ‖a - b‖ with h_arg_1200
    set l := k + -2 with h_arg_66
    have hu : (0 : ℝ) < 2 ^ l := zpow_pos two_pos l
    have wed_100 : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
    have height_linear_forms_le : ‖a - b‖ ≤ 4 * (2 : ℝ) ^ l := by
      have := Int.self_le_zpow_clog (R := ℝ) (b := 2) (by norm_num) ‖a - b‖
      push_cast at this
      rw [← h_arg_1200, show k = l + 2 by omega, zpow_add₀ two_ne_zero] at this
      linarith
    have hei_109 : 2 * (2 : ℝ) ^ l < ‖a - b‖ := by
      have := Int.zpow_pred_clog_lt_self (R := ℝ) (b := 2) (by norm_num) hd
      push_cast at this
      rw [← h_arg_1200, show k - 1 = l + 1 by omega, zpow_add₀ two_ne_zero, zpow_one] at this
      linarith
    have p₅ : (2 : ℝ) ^ (l + 5) = 32 * 2 ^ l := by rw [zpow_add₀ two_ne_zero]; norm_num; ring
    have pj : (2 : ℝ) ^ (l + j) = 2 ^ l * 2 ^ j := zpow_add₀ two_ne_zero l j
    have h_loc_2890 : (2 : ℝ) ^ (l + j + 5) = 32 * (2 ^ l * 2 ^ j) := by
      rw [zpow_add₀ two_ne_zero, pj]; norm_num; ring
    have n746359 : ‖(σ - a) - (σ - b)‖ = ‖a - b‖ := by
      rw [show (σ - a) - (σ - b) = b - a by ring, norm_sub_rev]
    have h_loc_550 : ‖(σ - b) - (σ - a)‖ = ‖a - b‖ := by rw [show (σ - b) - (σ - a) = a - b by ring]
    have power_bounds_of_rank_le : ‖a * c - b * c‖ = ‖a - b‖ * ‖c‖ := by rw [← sub_mul, norm_mul]
    have h_loc_9824 : ‖b * c - a * c‖ = ‖a - b‖ * ‖c‖ := by rw [← sub_mul, norm_mul, norm_sub_rev]
    have r₁ : 2 * (2 : ℝ) ^ l < ‖a - b‖ := hei_109
    have r₂ : ‖a - b‖ + (2 : ℝ) ^ l ≤ 2 ^ (l + 5) := by rw [p₅]; linarith
    have r₃ : 2 * (2 : ℝ) ^ (l + j) < ‖a - b‖ * ‖c‖ := by
      rw [pj]; nlinarith [mul_le_mul_of_nonneg_left hcj hd.le]
    have r₄ : ‖a - b‖ * ‖c‖ + (2 : ℝ) ^ (l + j) ≤ 2 ^ (l + j + 5) := by
      rw [pj, h_loc_2890]
      have : ‖a - b‖ * ‖c‖ ≤ 4 * 2 ^ l * ‖c‖ := mul_le_mul_of_nonneg_right height_linear_forms_le hc0.le
      nlinarith
    have hA := sum_two_balls_le h_le_5456 (x := σ - a) (x' := σ - b) (n746359 ▸ r₁) (n746359 ▸ r₂)
    have hA' := sum_two_balls_le h_le_5456 (x := σ - b) (x' := σ - a) (h_loc_550 ▸ r₁) (h_loc_550 ▸ r₂)
    have hB := sum_two_balls_le h_le_2741 (x := a * c) (x' := b * c) (power_bounds_of_rank_le ▸ r₃) (power_bounds_of_rank_le ▸ r₄)
    have hB' := sum_two_balls_le h_le_2741 (x := b * c) (x' := a * c) (h_loc_9824 ▸ r₃) (h_loc_9824 ▸ r₄)
    have h_le_2381 : (1 - θ) * (∑ y ∈ X₁ with ‖y - (σ - a)‖ ≤ (2 : ℝ) ^ (l + 5), ν₁ y) <
          ∑ y ∈ X₁ with ‖y - (σ - a)‖ ≤ (2 : ℝ) ^ l, ν₁ y ∨
        (1 - θ) * (∑ y ∈ X₂ with ‖y - a * c‖ ≤ (2 : ℝ) ^ (l + j + 5), ν₂ y) <
          ∑ y ∈ X₂ with ‖y - a * c‖ ≤ (2 : ℝ) ^ (l + j), ν₂ y := by
      by_contra hcon
      push Not at hcon
      exact h_loc_9509 ⟨l + j, hcon.2, l, hcon.1, by simp⟩
    have typeB : (1 - θ) * (∑ y ∈ X₁ with ‖y - (σ - b)‖ ≤ (2 : ℝ) ^ (l + 5), ν₁ y) <
          ∑ y ∈ X₁ with ‖y - (σ - b)‖ ≤ (2 : ℝ) ^ l, ν₁ y ∨
        (1 - θ) * (∑ y ∈ X₂ with ‖y - b * c‖ ≤ (2 : ℝ) ^ (l + j + 5), ν₂ y) <
          ∑ y ∈ X₂ with ‖y - b * c‖ ≤ (2 : ℝ) ^ (l + j), ν₂ y := by
      by_contra hcon
      push Not at hcon
      exact h_arg_7495 ⟨l + j, hcon.2, l, hcon.1, by simp⟩
    have nn : ∀ (X : Finset ℂ) (ν : ℂ → ℝ) (p : ℂ → Prop) [DecidablePred p], (∀ y ∈ X, 0 ≤ ν y) →
        0 ≤ ∑ y ∈ X with p y, ν y := fun X ν p _ h =>
      Finset.sum_nonneg fun y hy => h y (Finset.mem_filter.1 hy).1
    rcases scale_parameter_bound_1 hθ h_loc_10794 (nn _ _ _ h_le_5456) (nn _ _ _ h_le_5456) (nn _ _ _ h_le_2741) (nn _ _ _ h_le_2741)
      hA (by linarith) hB (by linarith) h_le_2381 typeB with h | h
    · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hk, ?_⟩)
      simp only [m₁]
      rw [show k + 5 + -2 = l + 5 by omega]
      exact h
    · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hk, ?_⟩)
      simp only [m₂]
      rw [show k + 5 + (j + -2) = l + j + 5 by omega, show k + (j + -2) = l + j by omega]
      exact h
  have c₁ := card_log_growth_le mono₁ h_loc_492 lo₁ hi₁ (ρ := 2 * θ) (by linarith)
    (L.filter (fun k => m₁ k < 2 * θ * m₁ (k + 5))) (fun k hk => (Finset.mem_filter.1 hk).2.le)
  have c₂ := card_log_growth_le mono₂ h_loc_19705 lo₂ hi₂ (ρ := 2 * θ) (by linarith)
    (L.filter (fun k => m₂ k < 2 * θ * m₂ (k + 5))) (fun k hk => (Finset.mem_filter.1 hk).2.le)
  rw [h_loc_21928] at c₁
  rw [h_loc_15614] at c₂
  have hcard : (#L : ℝ) ≤ #(L.filter (fun k => m₁ k < 2 * θ * m₁ (k + 5))) +
      #(L.filter (fun k => m₂ k < 2 * θ * m₂ (k + 5))) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [le_div_iff₀ hL]
  nlinarith

end Corollaries_1.SumProduct_1
