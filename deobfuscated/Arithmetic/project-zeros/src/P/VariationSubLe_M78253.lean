module

public import P.TargetNonnegAndLe_M01200
public import P.LogAbsSubNegLe_M70207

@[expose] public section

namespace ExtendedRiemannHypothesis_1.IntegrableSums.FiniteMeasureBound

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

namespace FiniteDisjointUnion

theorem variation_sub_le_1 (g h : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun u => g u - h u) s ≤ eVariationOn g s + eVariationOn h s := by
  refine iSup_le fun p => ?_
  calc _ ≤ ∑ i ∈ Finset.range p.1, (edist (g (p.2.1 (i + 1))) (g (p.2.1 i)) +
        edist (h (p.2.1 (i + 1))) (h (p.2.1 i))) :=
        Finset.sum_le_sum fun i _ => by
          rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
          exact ENNReal.ofReal_le_ofReal (dist_sub_sub_le _ _ _ _)
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add (eVariationOn.sum_le p.2.2.1 p.2.2.2) (eVariationOn.sum_le p.2.2.1 p.2.2.2)

theorem variation_le_of_lipschitz {h : ℝ → ℝ} {a b K : ℝ} (hK : 0 ≤ K)
    (hl : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |h x - h y| ≤ K * |x - y|) :
    eVariationOn h (Set.Icc a b) ≤ ENNReal.ofReal (K * (b - a)) := by
  have hL : LipschitzOnWith (Real.toNNReal K) h (Set.Icc a b) :=
    LipschitzOnWith.of_dist_le' fun x hx y hy => by
      simpa only [Real.dist_eq] using hl x hx y hy
  have h1 := hL.comp_eVariationOn_le (g := id) (s := Set.Icc a b) (Set.mapsTo_id _)
  have h2 : eVariationOn id (Set.Icc a b) = ENNReal.ofReal (b - a) := by
    simpa only [Set.univ_inter] using eVariationOn_id (s := Set.univ) (Set.mem_univ a) (Set.mem_univ b)
  rw [h2, Function.comp_id] at h1
  refine h1.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hK]
  rfl

theorem variation_le_of_constant_except_endpoint {g : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hg : ∀ x, a ≤ x → x < b → g x = k) :
    eVariationOn g (Set.Icc a b) ≤ ENNReal.ofReal |g b - k| := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · rw [Set.Icc_self, eVariationOn.subsingleton _ Set.subsingleton_singleton]
    exact bot_le
  have ga : g a = k := hg a le_rfl hab'
  have key : ∀ x ∈ Set.Icc a b, x < b → g x = k := fun x hx hxb => hg x hx.1 hxb
  rcases le_total k (g b) with h | h
  · have hm : MonotoneOn g (Set.Icc a b) := by
      intro x hx y hy hxy
      rcases eq_or_lt_of_le hy.2 with rfl | hyb
      · rcases eq_or_lt_of_le hx.2 with rfl | hxb
        · exact le_rfl
        · rw [key x hx hxb]
          exact h
      · rw [key x hx (lt_of_le_of_lt hxy hyb), key y hy hyb]
    have h1 := hm.eVariationOn_eq (s := Set.Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    rw [Set.inter_self] at h1
    rw [h1, ga]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  · have hm : MonotoneOn (fun x => -g x) (Set.Icc a b) := by
      intro x hx y hy hxy
      rcases eq_or_lt_of_le hy.2 with rfl | hyb
      · rcases eq_or_lt_of_le hx.2 with rfl | hxb
        · exact le_rfl
        · simp only [key x hx hxb]
          exact neg_le_neg h
      · simp only [key x hx (lt_of_le_of_lt hxy hyb), key y hy hyb, le_refl]
    have h1 := hm.eVariationOn_eq (s := Set.Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    rw [Set.inter_self] at h1
    have h2 := variation_sub_le_1 (fun _ => (0 : ℝ)) (fun x => -g x) (Set.Icc a b)
    simp only [zero_sub, neg_neg] at h2
    rw [eVariationOn.constant_on (f := fun _ : ℝ => (0 : ℝ)) (s := Set.Icc a b)
      (Set.subsingleton_of_forall_eq 0 (by rintro _ ⟨x, -, rfl⟩; rfl)),
      zero_add, h1, ga] at h2
    refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_sub_comm]
    exact le_of_eq_of_le (by ring) (le_abs_self _)

theorem variation_le_sum_subintervals (g : ℝ → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (n : ℕ) :
    eVariationOn g (Set.Icc 0 ((n : ℝ) * Δ)) ≤
      ∑ r ∈ Finset.range n, eVariationOn g (Set.Icc ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, Set.Icc_self, eVariationOn.subsingleton _ Set.subsingleton_singleton]
    exact bot_le
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := eVariationOn.Icc_add_Icc g (s := Set.univ) (a := 0) (b := (n : ℝ) * Δ)
      (c := ((n : ℝ) + 1) * Δ) (by positivity) (by nlinarith) (Set.mem_univ _)
    simp only [Set.univ_inter] at h
    push_cast
    rw [← h]
    exact add_le_add ih le_rfl

end FiniteDisjointUnion

open FiniteDisjointUnion in
theorem weighted_group_profile_variation {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ : ℝ} {R : ℕ}
    (hu0 : 1 ≤ u0) (h_ne_zero_829 : 0 < Δ) (h_loc_7337 : Δ ≤ 1) (hRT : (R : ℝ) * Δ ≤ T)
    (hTR : T ≤ ((R : ℝ) + 2) * Δ) (τ : G) :
    eVariationOn (fun u => weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u) (Set.Icc 0 T) ≤
      ENNReal.ofReal (20 * (1 + |γ|) * (1 + integral_cutoff u0 T)) := by
  have h_lt_162 : 0 < u0 := by linarith
  have h_lt_325 : 0 ≤ 2 + |γ| := by positivity
  have hlo_118 : (0 : ℝ) ≤ R * Δ := by positivity
  have adj_101 : 0 ≤ T := le_trans hlo_118 hRT
  have first_period_eq : 0 ≤ integral_cutoff u0 T := by
    unfold integral_cutoff
    refine mul_nonneg h_lt_162.le (Real.log_nonneg ?_)
    have : 0 ≤ T / u0 := div_nonneg adj_101 h_lt_162.le
    linarith
  have hb1 : ∀ a : ℝ, 0 ≤ a → u0 / (u0 + a) ≤ 1 := fun a ha =>
    (div_le_one (by linarith)).2 (by linarith)
  have analytic_polynomial_condition_of_special_linear : ∀ a : ℝ, 0 ≤ a → 0 ≤ u0 / (u0 + a) := fun a ha => div_nonneg h_lt_162.le (by linarith)
  have h_loc_18029 : ∀ z : ℝ, (R : ℝ) * Δ ≤ z → weighted_group_profile_1 γ ψ u0 T Δ R τ z = 0 := by
    intro z hz
    refine FieldExtensionMeasures.weighted_profile_eq_zero γ ψ u0 T Δ R τ fun r hr h => ?_
    have : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
    nlinarith [h.2]
  have hlip : ∀ a c : ℝ, 0 ≤ a → c ≤ T → ∀ x ∈ Set.Icc a c, ∀ y ∈ Set.Icc a c,
      |target γ ψ u0 T τ x - target γ ψ u0 T τ y| ≤ (2 + |γ|) * (u0 / (u0 + a)) * |x - y| :=
    fun a c ha hc x hx y hy =>
      FieldExtensionMeasures.target_lipschitz_on_interval hψ hu0 ha hx.1 (hx.2.trans hc) hy.1 (hy.2.trans hc) τ
  have h_mem_588 : eVariationOn (fun u => weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
      (Set.Icc ((R : ℝ) * Δ) T) ≤ ENNReal.ofReal ((2 + |γ|) * 2) := by
    refine (variation_le_of_lipschitz h_lt_325 fun x hx y hy => ?_).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by nlinarith) h_lt_325))
    rw [h_loc_18029 x hx.1, h_loc_18029 y hy.1, show (0 : ℝ) - target γ ψ u0 T τ x - (0 - target γ ψ u0 T τ y) =
      -(target γ ψ u0 T τ x - target γ ψ u0 T τ y) by ring, abs_neg]
    refine (hlip _ _ hlo_118 le_rfl x hx y hy).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h_lt_325 (hb1 _ hlo_118)) (abs_nonneg _)
  have h_loc_18124 : ∀ r : ℕ, ((r : ℝ) + 1) * Δ ≤ T →
      eVariationOn (target γ ψ u0 T τ) (Set.Icc ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)) ≤
        ENNReal.ofReal ((2 + |γ|) * (Δ * (u0 / (u0 + r * Δ)))) := by
    intro r hr
    have h := variation_le_of_lipschitz
      (mul_nonneg h_lt_325 (analytic_polynomial_condition_of_special_linear ((r : ℝ) * Δ) (by positivity)))
      (hlip ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ) (by positivity) hr)
    refine h.trans (le_of_eq ?_)
    congr 1
    ring
  have hcell : ∀ r : ℕ, r + 1 < R →
      eVariationOn (fun u => weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)) ≤
        ENNReal.ofReal (3 * (2 + |γ|) * (Δ * (u0 / (u0 + r * Δ)))) := by
    intro r hr
    have rea_104 : (r : ℝ) + 1 + 1 ≤ R := by exact_mod_cast hr
    have hr1 : ((r : ℝ) + 1 + 1) * Δ ≤ T := le_trans (by nlinarith) hRT
    have hr0 : ((r : ℝ) + 1) * Δ ≤ T := le_trans (by nlinarith) hr1
    have hab : (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := by nlinarith
    have dedekind_bound_of_eliminant : u0 / (u0 + ((r : ℝ) + 1) * Δ) ≤ u0 / (u0 + r * Δ) :=
      div_le_div_of_nonneg_left h_lt_162.le (by positivity) (by nlinarith)
    have hS1 : eVariationOn (weighted_group_profile_1 γ ψ u0 T Δ R τ) (Set.Icc ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)) ≤
        ENNReal.ofReal (2 * (2 + |γ|) * (Δ * (u0 / (u0 + r * Δ)))) := by
      refine (variation_le_of_constant_except_endpoint hab fun x hx1 hx2 =>
        FieldExtensionMeasures.group_profile_eq_interval_integral γ ψ u0 T h_ne_zero_829 (by omega : r < R) τ hx1 hx2).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have h_loc_15499 := FieldExtensionMeasures.group_profile_eq_interval_integral γ ψ u0 T h_ne_zero_829 hr τ (u := ((r : ℝ) + 1) * Δ)
        (by push_cast; exact le_rfl) (by push_cast; nlinarith)
      have h1 := FieldExtensionMeasures.cell_integral_error_bound (γ := γ) hψ hu0 h_ne_zero_829 (r := r + 1) (by push_cast; exact hr1) τ
        (u := ((r : ℝ) + 1) * Δ) (by push_cast; exact le_rfl) (by push_cast; nlinarith)
      have h2 := FieldExtensionMeasures.cell_integral_error_bound (γ := γ) hψ hu0 h_ne_zero_829 (r := r) hr0 τ (u := ((r : ℝ) + 1) * Δ)
        hab le_rfl
      push_cast at h_loc_15499 h1
      rw [h_loc_15499]
      have h3 := abs_sub_le
        ((∫ v in ((r : ℝ) + 1) * Δ..((r : ℝ) + 1 + 1) * Δ, target γ ψ u0 T τ v) / Δ)
        (target γ ψ u0 T τ (((r : ℝ) + 1) * Δ))
        ((∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ)
      rw [abs_sub_comm (target γ ψ u0 T τ (((r : ℝ) + 1) * Δ))] at h3
      have h4 := mul_le_mul_of_nonneg_left dedekind_bound_of_eliminant (mul_nonneg h_lt_325 h_ne_zero_829.le)
      nlinarith
    refine (variation_sub_le_1 _ _ _).trans ?_
    refine (add_le_add hS1 (h_loc_18124 r hr0)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by have := analytic_polynomial_condition_of_special_linear (r * Δ) (by positivity); positivity)
      (by have := analytic_polynomial_condition_of_special_linear (r * Δ) (by positivity); positivity)]
    congr 1
    ring
  have hlast : ∀ n : ℕ, R = n + 1 →
      eVariationOn (fun u => weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc ((n : ℝ) * Δ) (((n : ℝ) + 1) * Δ)) ≤ ENNReal.ofReal (2 + (2 + |γ|)) := by
    intro n hn
    have h_loc_5131 : (R : ℝ) = n + 1 := by rw [hn]; push_cast; ring
    have form_nonneg_of_mem : ((n : ℝ) + 1) * Δ ≤ T := by rw [← h_loc_5131]; exact hRT
    have hab : (n : ℝ) * Δ ≤ ((n : ℝ) + 1) * Δ := by nlinarith
    have hS1 : eVariationOn (weighted_group_profile_1 γ ψ u0 T Δ R τ) (Set.Icc ((n : ℝ) * Δ) (((n : ℝ) + 1) * Δ)) ≤
        ENNReal.ofReal 2 := by
      refine (variation_le_of_constant_except_endpoint hab fun x hx1 hx2 =>
        FieldExtensionMeasures.group_profile_eq_interval_integral γ ψ u0 T h_ne_zero_829 (by omega : n < R) τ hx1 hx2).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [h_loc_18029 _ (by rw [h_loc_5131]), zero_sub, abs_neg]
      obtain ⟨hc0, nor_101⟩ := FieldExtensionMeasures.profile_interval_average (γ := γ) hψ h_lt_162 T h_ne_zero_829 n τ
      rw [abs_of_nonneg hc0]
      exact nor_101
    refine (variation_sub_le_1 _ _ _).trans ?_
    refine (add_le_add hS1 ((h_loc_18124 n form_nonneg_of_mem).trans (ENNReal.ofReal_le_ofReal ?_))).trans
      (le_of_eq (ENNReal.ofReal_add (by norm_num) h_lt_325).symm)
    have := hb1 (n * Δ) (by positivity)
    have := analytic_polynomial_condition_of_special_linear (n * Δ) (by positivity)
    have : Δ * (u0 / (u0 + n * Δ)) ≤ 1 := by nlinarith
    nlinarith
  have h_loc_3525 : ∑ r ∈ Finset.range R, Δ * (u0 / (u0 + r * Δ)) ≤ Δ + integral_cutoff u0 T :=
    prime_matrix_vanishing h_lt_162 h_ne_zero_829 adj_101 (by nlinarith)
  have h_loc_15793 : eVariationOn (fun u => weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
      (Set.Icc 0 ((R : ℝ) * Δ)) ≤
        ENNReal.ofReal (3 * (2 + |γ|) * (Δ + integral_cutoff u0 T) + (2 + (2 + |γ|))) := by
    rcases Nat.eq_zero_or_eq_succ_pred R with hR | hR
    · rw [hR, Nat.cast_zero, zero_mul, Set.Icc_self,
        eVariationOn.subsingleton _ Set.subsingleton_singleton]
      exact bot_le
    set n := R.pred with h_arg_14238
    have h_loc_5131 : (R : ℝ) = n + 1 := by rw [hR]; push_cast; ring
    have hsplit := eVariationOn.Icc_add_Icc
      (fun u => weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u) (s := Set.univ) (a := 0)
      (b := (n : ℝ) * Δ) (c := ((n : ℝ) + 1) * Δ) (by positivity) (by nlinarith) (Set.mem_univ _)
    simp only [Set.univ_inter] at hsplit
    rw [h_loc_5131, ← hsplit]
    have h_loc_13265 : eVariationOn (fun u => weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc 0 ((n : ℝ) * Δ)) ≤
          ENNReal.ofReal (∑ r ∈ Finset.range n, 3 * (2 + |γ|) * (Δ * (u0 / (u0 + r * Δ)))) := by
      refine (variation_le_sum_subintervals _ h_ne_zero_829.le n).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun r _ => by
        have := analytic_polynomial_condition_of_special_linear (r * Δ) (by positivity); positivity]
      exact Finset.sum_le_sum fun r hr => hcell r (by rw [Finset.mem_range] at hr; omega)
    have hsum' : ∑ r ∈ Finset.range n, 3 * (2 + |γ|) * (Δ * (u0 / (u0 + r * Δ))) ≤
        3 * (2 + |γ|) * (Δ + integral_cutoff u0 T) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ h_loc_3525) (by positivity)
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) ?_
      intro r _ _
      have := analytic_polynomial_condition_of_special_linear (r * Δ) (by positivity)
      positivity
    refine (add_le_add (h_loc_13265.trans (ENNReal.ofReal_le_ofReal hsum')) (hlast n hR)).trans
      (le_of_eq (ENNReal.ofReal_add (by positivity) (by positivity)).symm)
  have hsplit := eVariationOn.Icc_add_Icc
    (fun u => weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u) (s := Set.univ) (a := 0)
    (b := (R : ℝ) * Δ) (c := T) hlo_118 hRT (Set.mem_univ _)
  simp only [Set.univ_inter] at hsplit
  rw [← hsplit]
  refine (add_le_add h_loc_15793 h_mem_588).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hg0 := abs_nonneg γ
  nlinarith [mul_nonneg hg0 first_period_eq]

end ExtendedRiemannHypothesis_1.IntegrableSums.FiniteMeasureBound
