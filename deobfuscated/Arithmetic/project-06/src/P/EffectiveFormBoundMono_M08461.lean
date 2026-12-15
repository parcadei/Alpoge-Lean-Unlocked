module
public import P.NumberFieldPolynomialCondition_M04412
public import P.Jump_M35996
public import P.MemBinaryPadicWeightFiltrationOfLe_M20122
public import P.NumberFieldFiniteConditionHolds_M28399

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 NumberField Module AbcStatement_1 Height w_arith.V.SeparatingFormFamily w_arith.V.ArithmeticReduction w_arith.V.local_taylor_congruence
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)

namespace lift_polynomial_constraints

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) (hg : g ≤ g') :
    Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem height_polynomial_bound_mono {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : height_polynomial_bound g q)
    (hg : g ≤ g') : height_polynomial_bound g' q :=
  ⟨h.1.trans hg, fun k => effective_form_bound_mono (h.2 k) hg⟩

theorem arithmetic_polynomial_mono {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {𝓜 : ProjectiveImageCriterion γ s Φ B}
    {g g' : ℕ} (h : projective_coset_condition g 𝓜) (hg : g ≤ g') : projective_coset_condition g' 𝓜 :=
  ⟨h.1.trans hg, effective_form_bound_mono h.2.1 hg, height_polynomial_bound_mono h.2.2.1 hg, fun f => height_polynomial_bound_mono (h.2.2.2.1 f) hg,
    fun β => effective_form_bound_mono (h.2.2.2.2 β) hg⟩

theorem genus_condition_mono {γ ι ζ φ : Type} {𝒜 : SeparatingFormFamily γ ι ζ φ} {g g' : ℕ} (h : invariant_family_polynomial_bounds g 𝒜) (hg : g ≤ g') :
    invariant_family_polynomial_bounds g' 𝒜 :=
  ⟨effective_form_bound_mono h.1 hg, height_polynomial_bound_mono h.2.1 hg, fun f i => height_polynomial_bound_mono (h.2.2.1 f i) hg,
    fun f => height_polynomial_bound_mono (h.2.2.2 f) hg⟩

variable {G : ℕ → ℕ}

theorem joint_modular_model_le (hG : Num_100 G) {g n D' φ : ℕ} (hn : n ≤ g) (hD : D' ≤ G (g + n)) (hφ : φ ≤ g) :
    D' * φ * g + 1 ≤ G^[5] g := by
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : g + n ≤ G^[1] g := hG.lev_100 h0 (hn.trans h0)
  have h2 : D' ≤ G^[2] g := hD.trans (hG.apply_le_iterate_succ h1)
  have h3 : D' * φ ≤ G^[3] g := hG.mat_101 h2 (hG.up (hφ.trans h0) (by norm_num))
  have h4 : D' * φ * g ≤ G^[4] g := hG.mat_101 h3 (hG.up h0 (by norm_num))
  exact hG.lev_100 h4 (by have := hG.add_le_iterate_succ_of_le_iterate_2 4 g; omega)

theorem pole_degree_le_of_mem (hG : Num_100 G) {g n k a e : ℕ} (hnk : n + k ≤ g) (ha : a ≤ G^[5] g) (he : e ≤ G (g + n + k + a)) :
    e ≤ G^[7] g := by
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : g + n ≤ G^[1] g := hG.lev_100 h0 (by omega)
  have h2 : g + n + k ≤ G^[2] g := hG.lev_100 h1 (hG.up (show k ≤ G^[0] g by omega) (by norm_num))
  have abv_100 : g + n + k + a ≤ G^[6] g := hG.lev_100 (hG.up h2 (by norm_num)) ha
  exact he.trans (hG.apply_le_iterate_succ abv_100)

theorem affine_sum_le_eighth_iterate (hG : Num_100 G) {g' a D' : ℕ} (ha : a ≤ G^[5] g') (hD : D' ≤ G^[2] g') :
    a * g' + D' + G g' ≤ G^[8] g' := by
  have abv_100 : a * g' ≤ G^[6] g' := hG.mat_101 ha (hG.le_iterate_of_growth 5 g')
  have h7 : a * g' + D' ≤ G^[7] g' := hG.lev_100 (hG.up abv_100 (by norm_num)) (hG.up hD (by norm_num))
  exact hG.lev_100 h7 (hG.up (hG.apply_le_iterate_succ (show g' ≤ G^[0] g' from le_rfl)) (by norm_num))

theorem growth_sum_le_twelfth_iterate (hG : Num_100 G) {g' h e : ℕ} (hh : h ≤ G^[8] g') (he : e ≤ G^[7] g') :
    G h + 8 * (g' + e + G g' + 1) ≤ G^[12] g' := by
  have h_loc_9582 : g' + e ≤ G^[8] g' := hG.lev_100 (hG.le_iterate_of_growth 7 g') he
  have h_loc_102 : g' + e + G g' ≤ G^[9] g' :=
    hG.lev_100 h_loc_9582 (hG.up (hG.apply_le_iterate_succ (show g' ≤ G^[0] g' from le_rfl)) (by norm_num))
  have hlo_156 : g' + e + G g' + 1 ≤ G^[10] g' := hG.lev_100 h_loc_102 (by have := hG.add_le_iterate_succ_of_le_iterate_2 9 g'; omega)
  have h_loc_5274 : 8 * (g' + e + G g' + 1) ≤ G^[11] g' :=
    hG.mat_101 (by have := hG.add_le_iterate_succ_of_le_iterate_2 10 g'; omega) hlo_156
  exact hG.lev_100 (hG.up (hG.apply_le_iterate_succ hh) (by norm_num)) h_loc_5274

end lift_polynomial_constraints

open lift_polynomial_constraints in
theorem polynomial_constraints_lift : lift_polynomial_constraints := by
  intro G G' hL family cover count product γ Φ B _ _ _ s 𝓜 I n k g C valuation_transfer_of_weights hcomp adm_100 hn hnk h_mem_990
  have hG : Num_100 G := hL.1
  obtain ⟨D', h_le_8300, hD'⟩ := family γ Φ B s 𝓜 I g valuation_transfer_of_weights hcomp adm_100 n hn
  set exists_uniform_valuation_bound_of_is_algebraic : ℕ := D' * Fintype.card Φ * g + 1 with h_arg_12987
  have h_le_8153 : exists_uniform_valuation_bound_of_is_algebraic ≤ G^[5] g := joint_modular_model_le hG (by omega) h_le_8300 (by have := adm_100.1; omega)
  obtain ⟨e, h_le_6149, he⟩ := hD' k exists_uniform_valuation_bound_of_is_algebraic
  have heG : e ≤ G^[7] g := pole_degree_le_of_mem hG hnk h_le_8153 h_le_6149
  refine ⟨e, hL.le heG (by norm_num), fun 𝒞 l D p₀ d g' C' r hg' hC' hr log_height_le_of_size_bound h_loc_17562 => ?_⟩
  have hgg' : g ≤ g' := by omega
  have hcard := adm_100.1
  obtain ⟨hfin, h_loc_18314⟩ := count Φ B s g' (by omega)
  have h_subset_39 : 𝒞 ⊆ {κ : AdmissiblePolynomialFamily Φ B s | admissible_family_condition g' κ} := fun κ hκ => log_height_le_of_size_bound κ hκ
  have h𝒞 : 𝒞.Finite := hfin.subset h_subset_39
  have : Fintype 𝒞 := h𝒞.fintype
  have h_le_3855 : Fintype.card 𝒞 ≤ G g' := by
    rw [Set.fintypeCard_eq_ncard]
    exact (Set.ncard_le_ncard h_subset_39 hfin).trans h_loc_18314
  have h_le_5792 : 1 ≤ exists_uniform_valuation_bound_of_is_algebraic := by omega
  set g'' : ℕ := exists_uniform_valuation_bound_of_is_algebraic * g' + D' + G g' with h_arg_11985
  have h_le_5696 : g' ≤ g'' := (Nat.le_mul_of_pos_left g' h_le_5792).trans (by omega)
  have h_le_8343 : g'' ≤ G^[8] g' :=
    affine_sum_le_eighth_iterate hG (h_le_8153.trans (hG.iterate_le_size_add_mul le_rfl hgg')) (h_le_8300.trans ((hG.apply_le_iterate_succ
      (hG.lev_100 (show g ≤ G^[0] g from le_rfl) ((show n ≤ g by omega).trans le_rfl))).trans (hG.iterate_le_size_add_mul le_rfl hgg')))
  have h_le_8600 : exists_uniform_valuation_bound_of_is_algebraic * l + (exists_uniform_valuation_bound_of_is_algebraic * D + D') + Fintype.card 𝒞 ≤ g'' := by
    have : exists_uniform_valuation_bound_of_is_algebraic * l + exists_uniform_valuation_bound_of_is_algebraic * D ≤ exists_uniform_valuation_bound_of_is_algebraic * g' := by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hsize : ∀ f : 𝒞, admissible_family_condition g'' { f.1 with N := exists_uniform_valuation_bound_of_is_algebraic * f.1.N } := fun f =>
    ⟨fun i => ((log_height_le_of_size_bound f.1 f.2).1 i).trans h_le_5696, by
      have h1 := (log_height_le_of_size_bound f.1 f.2).2
      show f.1.ε + exists_uniform_valuation_bound_of_is_algebraic * f.1.N ≤ g''
      have h2 : f.1.ε + exists_uniform_valuation_bound_of_is_algebraic * f.1.N ≤ exists_uniform_valuation_bound_of_is_algebraic * g' := by nlinarith
      omega⟩
  obtain ⟨𝒜, h_arg_50, h_mem_1411, formHeight_1, h_loc_11712⟩ := cover γ Φ B s 𝓜 𝒞 (fun f => { f.1 with N := exists_uniform_valuation_bound_of_is_algebraic * f.1.N }) (exists_uniform_valuation_bound_of_is_algebraic * l)
    (exists_uniform_valuation_bound_of_is_algebraic * D + D') g'' (arithmetic_polynomial_mono adm_100 (hgg'.trans h_le_5696)) h_le_8600 hsize
  have h_mem_195 : 𝒜.lift_compatibility I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, h_monic_37, h_arg_8854, hR₀⟩ := h_loc_17562 p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, exists_weighted_homogeneous_monic_relation, h_loc_16210, hA⟩ := he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ h_monic_37 h_arg_8854
    have hR : ∀ (i : Fin m) (f : 𝒞), ∃ R, R ∈ weight_filtration_1 p _ _ 1 e ∧
        AdmissiblePolynomialFamily.CommonFormallyEtaleHypersurfaceChart 𝓜 { f.1 with N := exists_uniform_valuation_bound_of_is_algebraic * f.1.N } (exists_uniform_valuation_bound_of_is_algebraic * l) (exists_uniform_valuation_bound_of_is_algebraic * D + D') p n c (Q i) R := by
      intro i f
      obtain ⟨R₀, h_arg_5589, h_loc_18758⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ h_arg_5589 h_loc_18758
    choose R h_loc_23339 h_loc_22674 using hR
    refine ⟨m, Q, A, R, h, hh, exists_weighted_homogeneous_monic_relation, h_loc_16210, fun i => ⟨mem_binary_padic_weight_filtration_of_le (hA i).1 ?_, fun f => ⟨mem_binary_padic_weight_filtration_of_le (h_loc_23339 i f) ?_,
      formHeight_1 p n c f (Q i) (R i f) (h_loc_22674 i f)⟩⟩⟩ <;> exact Nat.cast_le.2 (le_max_left _ _)
  set stable_under_block_det : ℕ := G g'' + 8 * (g' + e + G g' + 1) with h_arg_12709
  have h_le_2230 : stable_under_block_det ≤ G^[12] g' := growth_sum_le_twelfth_iterate hG h_le_8343 (heG.trans (hG.iterate_le_size_add_mul le_rfl hgg'))
  have h_le_7466 : g' ≤ stable_under_block_det := by omega
  have hsum : n + max e p₀ + e + d + Fintype.card γ + Fintype.card (Fin s) + Fintype.card Bool +
      Fintype.card (Tow_100 Φ s) + Fintype.card 𝒞 ≤ stable_under_block_det := by
    have hmax : max e p₀ ≤ e + p₀ := max_le (by omega) (by omega)
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
    omega
  have hr0 : 0 < r := by
    by_contra h0
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.1 h0)
    linarith
  have h_le_822 : max (max C C') 0 ≤ (stable_under_block_det : ℝ) := by
    have h1 : (g : ℝ) ≤ stable_under_block_det := Nat.cast_le.2 (hgg'.trans h_le_7466)
    have h2 : (g' : ℝ) ≤ stable_under_block_det := Nat.cast_le.2 h_le_7466
    exact max_le (max_le (by linarith) (by linarith)) (Nat.cast_nonneg _)
  have h_loc_13194 : 1 ≤ (stable_under_block_det : ℝ) * r := hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_le_7466) hr0.le)
  obtain ⟨ρ, h_le_3600, h_loc_21646⟩ := product γ (Fin s) Bool (Tow_100 Φ s) 𝒞 𝒜 I n (max e p₀) e d stable_under_block_det 1 (max (max C C') 0) r
    trivial hn (h_mem_1411 I valuation_transfer_of_weights) h_mem_195 hsum (genus_condition_mono h_arg_50 (by omega)) (by rw [mul_one]; exact_mod_cast
      (show 1 ≤ stable_under_block_det by omega)) h_le_822 h_loc_13194
  have hρ : 0 < ρ := by
    by_contra h0
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (G stable_under_block_det) : (0 : ℝ) ≤ G stable_under_block_det) (not_lt.1 h0)
    linarith
  have hGG' : (G stable_under_block_det : ℝ) ≤ G' g' := Nat.cast_le.2 (hL.le (hG.apply_le_iterate_succ h_le_2230) (by norm_num))
  refine ⟨ρ, h_le_3600.trans (mul_le_mul_of_nonneg_right hGG' hρ.le), ?_⟩
  intro F _ _ hd J c t ϑ v u a b hdisc hc hcg theta_pos_1 wed_100 hu hdl hW h_le_2620 ha hb horder
  have blo_104 : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    have h3 : 0 < ρ * J := by linarith
    exact (pos_of_mul_pos_right h3 hρ.le).le
  have has_matrix_derivative_at_ratio : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  obtain ⟨-, hinv, scaled_root_bound, -, -⟩ := valuation_transfer_of_weights F c t ϑ v hc (isUnit_iff_ne_zero.2 hdl) hW h_le_2620
  have height_cons_one_le_sum : ∀ g, v g ≠ 0 := fun g h0 => by
    have h1 := hinv g
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have h_loc_4475 : ∀ (κ : AdmissiblePolynomialFamily Φ B s) (l₀ D₀ : ℕ), κ.local_exponent_sum_sub_correction 𝓜 l₀ D₀ v u ≠ 0 := fun κ l₀ D₀ =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (height_cons_one_le_sum _)) (pow_ne_zero _ (height_cons_one_le_sum _))) (Units.ne_zero _)
  obtain ⟨hD0, h_ne_zero_699, hz, hβ⟩ := h_loc_11712 F c t ϑ v u hdl hW h_le_2620
  have hle : ∀ x : ℝ, x ≤ max (max C C') 0 → x * J ≤ max (max C C') 0 * J := fun x hx =>
    mul_le_mul_of_nonneg_right hx blo_104
  let a' : InfinitePlace F → 𝒞 := fun w => ⟨a w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w => ⟨b w, (hb w).1⟩
  have h_loc_24996 : (fun f : 𝒞 => eval_polynomial_mv_polynomial c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      eval_nested_mv_polynomial c (Sum.elim t fun j => (u j : F)) 𝒜.D) =
      fun f : 𝒞 => f.1.local_exponent_sum_sub_correction 𝓜 l D v u ^ exists_uniform_valuation_bound_of_is_algebraic * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [AdmissiblePolynomialFamily.local_exponent_sum_sub_correction, Units.val_pow_eq_pow_val]
    ring
  have h_mem_1615 := place_height_pow_mul (fun f : 𝒞 => f.1.local_exponent_sum_sub_correction 𝓜 l D v u) (fun f : 𝒞 => v f.1.top)
    (fun f => h_loc_4475 _ _ _) (fun f => height_cons_one_le_sum _) exists_uniform_valuation_bound_of_is_algebraic D' a' b'
  have hS : place_selection_height (fun f : 𝒞 => f.1.local_exponent_sum_sub_correction 𝓜 l D v u) a' b' =
      place_selection_height (fun κ : AdmissiblePolynomialFamily Φ B s => κ.local_exponent_sum_sub_correction 𝓜 l D v u) a b := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ place_selection_height (fun f : 𝒞 => v f.1.top) a' b' := by
    have := sum_weighted_log_places number_field_finite_condition_holds v height_cons_one_le_sum (fun w => (a w).top) (fun w => (b w).top)
    show -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (a w).top)) +
      ∑ᶠ w : FinitePlace F, Real.log (w (v (b w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ Fintype.card Φ * (d * (max C 0 * J)) := by
    have hg : ∀ g, logHeight₁ (v g) ≤ d * (max C 0 * J) := fun g => by
      have h1 := wed_100 g
      rw [AbcStatement_1.ht, hd, div_le_iff₀ has_matrix_derivative_at_ratio] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) blo_104
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 has_matrix_derivative_at_ratio.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) := Finset.sum_le_sum fun g _ => hg g
      _ = Fintype.card Φ * (d * (max C 0 * J)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hlo_148 : (D' : ℝ) * Fintype.card Φ * max C 0 + 1 ≤ exists_uniform_valuation_bound_of_is_algebraic := by
    have h1 : max C 0 ≤ (g : ℝ) := max_le h_mem_990 (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * Fintype.card Φ * max C 0 ≤ D' * Fintype.card Φ * g :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [h_arg_12987]
    push_cast
    linarith
  have h_loc_11950 : 1 * J ≤ place_selection_height (fun f : 𝒞 => eval_polynomial_mv_polynomial c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      eval_nested_mv_polynomial c (Sum.elim t fun j => (u j : F)) 𝒜.D) a' b' := by
    rw [h_loc_24996, h_mem_1615, hS]
    have h_loc_5449 : 0 ≤ (d : ℝ) * J := mul_nonneg has_matrix_derivative_at_ratio.le blo_104
    have h1 : (exists_uniform_valuation_bound_of_is_algebraic : ℝ) * (d * J) ≤ exists_uniform_valuation_bound_of_is_algebraic * place_selection_height (fun κ : AdmissiblePolynomialFamily Φ B s => κ.local_exponent_sum_sub_correction 𝓜 l D v u) a b :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * place_selection_height (fun f : 𝒞 => v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (Fintype.card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * Fintype.card Φ * max C 0 + 1) * (d * J) ≤ exists_uniform_valuation_bound_of_is_algebraic * (d * J) :=
      mul_le_mul_of_nonneg_right hlo_148 h_loc_5449
    have hdn : 0 < d := by exact_mod_cast has_matrix_derivative_at_ratio
    have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast hdn
    have h5 : J ≤ d * J := le_mul_of_one_le_left blo_104 exists_normalized_moment_derivative
    linarith
  exact h_loc_21646 F hd J c (Sum.elim t fun j => (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i => match i with
      | .inl i => by
        show ht (t i) ≤ _
        rw [← scaled_root_bound i]
        exact (wed_100 _).trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (theta_pos_1.trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))) hD0 h_ne_zero_699
    (fun f h0 => h_loc_4475 _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i => by rw [hz (b' w) i]; exact (hb w).2 i) (fun w i => by rw [hz (a' w) i]; exact (ha w).2 i) h_loc_11950

end w_arith.V.EffectiveForm_1.FiniteIndexData
