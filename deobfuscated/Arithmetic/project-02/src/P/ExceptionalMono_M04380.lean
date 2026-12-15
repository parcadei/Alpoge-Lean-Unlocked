module
public import P.EtaleEvalMemMinimalPrime_M23025
public import P.ExistsPolynomialOfIndependentRatios_M02259
public import P.LeExpSumPosLog_M33892
public import P.EffectiveFormBoundMono_M94007
public import P.BombieriLangHeightConjectureHolds_M88644
public import P.Jump_M35996
public import P.LogHeightLeSumLogHeight_M61191

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.projective_height_bound_of_valuation_data.witt_homogeneous_certificate
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.AffineRatioCover.MultiplicativeMajorantFamily

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : witt_homogeneous_certificate r p γ K)

theorem coordinate_at_index (hX : X.CubicSplittingHeightData g) (a : X.U ⊕ X.T) : X.exists_embedding_tensor_retraction (X.index a) = X.v a := by
  have wed_100 : X.v a ≠ 0 := hX.indep.ne_zero a
  rcases a with j | t
  · have hv' : X.W (.inl j) ≠ 0 := wed_100
    simp [exists_embedding_tensor_retraction, index, number_field_valuation_condition_17.extend_finite_family, number_field_valuation_condition_17.indexed_coordinate, v, hv']
  · have hv' : X.W (.inr t) ≠ 0 := wed_100
    simp [exists_embedding_tensor_retraction, index, number_field_valuation_condition_17.extend_finite_family, number_field_valuation_condition_17.indexed_coordinate, v, hv']

private theorem alg_of_size_mono_2 {τ C : Type} [CommRing C] {e e' : ℕ} {u : τ → C} {t : C} (he : e ≤ e')
    (ht : Alg_102 e u t) : Alg_102 e' u t := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_19150⟩ := ht
  exact ⟨H, h_ne_zero_173, (w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 _ τ e e' H H).1 he h_loc_24104, h_loc_19150⟩

private theorem exceptional_mono_1 {σ C : Type} [CommRing C] {e e' : ℕ} {t : σ → C} (he : e ≤ e')
    (ht : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_19150⟩ := ht
  exact ⟨H, h_ne_zero_173, (w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 _ σ e e' H H).1 he h_loc_24104, h_loc_19150⟩

private theorem quot_of_size_mono {τ C : Type} [CommRing C] {e e' : ℕ} {w : τ → C} {t : C} (he : e ≤ e')
    (ht : Quo_100 e w t) : Quo_100 e' w t := by
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hab⟩ := ht
  exact ⟨a, b, (w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 _ τ e e' a a).1 he ha, (w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 _ τ e e' b b).1 he hb, analytic_polynomial_condition_of_special_linear, hab⟩

private theorem pair_bound_mono {P : AbcStatement_1.Pair} {T : Fin P.n → Fin (P.M + 1)} {e e' : ℕ} (he : e ≤ e')
    (h : height_index_condition e P T) : height_index_condition e' P T :=
  ⟨h.1.trans he, h.2.1, fun b => alg_of_size_mono_2 he (h.2.2.1 b),
    fun j => (w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 _ ℤ e e' (P.g j) (P.g j)).1 he (h.2.2.2 j)⟩

private theorem algebraic_size_of_reindex {τ τ' C : Type} [CommRing C] {e : ℕ} (y : τ → C) (σ : τ' ≃ τ) {t : C}
    (ht : Alg_102 e (y ∘ σ) t) : Alg_102 e y t := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_19150⟩ := ht
  refine ⟨rename (Option.map σ) H, fun h0 => h_ne_zero_173 ?_, (w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 _ (Option τ) e e H H).2.2.2.2.2.2.2.2.2.1 h_loc_24104 _, ?_⟩
  · exact rename_injective _ (Option.map_injective σ.injective) (h0.trans (map_zero _).symm)
  · have he : ((fun o : Option τ => o.elim t y) ∘ Option.map σ) = fun o => o.elim t (y ∘ σ) := by
      funext o
      rcases o with _ | i <;> rfl
    rw [aeval_rename, he, h_loc_19150]

private theorem log_height_le_of_reindex {F : Type} [Field F] [NumberField F] {ι ι' : Type} [Finite ι] [Finite ι']
    (x : ι → F) (y : ι' → F) (σ : ι → ι') (h : ∀ i, x i ≠ 0 → x i = y (σ i)) : logHeight x ≤ logHeight y := by
  rw [logHeight_eq_logHeight_restrict_support x]
  have hx : (fun i : Function.support x => x i.val) = y ∘ (σ ∘ Subtype.val) := funext fun i => h i.1 i.2
  rw [hx]
  exact logHeight_comp_le _ _

private theorem height_parameter_estimate_1 {Y Φ x₀ A t a₁ S₁ S₂ d Hc sub_mem_iff_valuation_lt L : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t) (h_loc_18716 : A * t * a₁ ≤ 1 / 2)
    (h_mem_1528 : 0 ≤ Y) (hY : Y ≤ A * (d + Hc + t * Φ)) (hΦ : Φ ≤ a₁ * Y + S₁ * L + S₂ * d + S₂ * Hc + sub_mem_iff_valuation_lt)
    (hx : x₀ ≤ Y) : x₀ ≤ 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + sub_mem_iff_valuation_lt)) := by
  have e1 := mul_le_mul_of_nonneg_left hΦ (mul_nonneg hA ht)
  have e2 : A * (d + Hc + t * Φ) = A * (d + Hc) + A * t * Φ := by ring
  have spe_100 : A * t * (a₁ * Y + S₁ * L + S₂ * d + S₂ * Hc + sub_mem_iff_valuation_lt) =
      A * t * a₁ * Y + A * t * (S₁ * L + S₂ * d + S₂ * Hc + sub_mem_iff_valuation_lt) := by ring
  have key : A * t * a₁ * Y ≤ 1 / 2 * Y := mul_le_mul_of_nonneg_right h_loc_18716 h_mem_1528
  have finite_prime_condition_of_max_valuation_diff : 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + sub_mem_iff_valuation_lt)) =
      2 * (A * (d + Hc) + A * t * (S₁ * L + S₂ * d + S₂ * Hc + sub_mem_iff_valuation_lt)) := by ring
  rw [finite_prime_condition_of_max_valuation_diff]
  linarith


private theorem constants_1 {G : ℕ → ℕ} (hG : Num_100 G) (g d t : ℕ) (ht : t ≤ g) :
    2 * G (G^[40] g) + 2 * G (G^[40] g) * t * (g + 3) ^ 3 ≤ G^[60] g ∧
      2 * G (G^[40] g) * d + 2 * G (G^[40] g) * t * G (G^[3] (G^[40] g) + d) +
        2 * G (G^[40] g) * t * (g + 3) ^ 3 * d ≤ G^[60] (g + d) := by
  obtain ⟨-, -, -, hmono, h_arg_3746, h_loc_15676, -⟩ := w_arith.V.EffectiveForm_1.polynomial_presentation_property G hG
  have log_height_add_le_of_finrank_le := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (h_arg_3746 i b x y hx hy).1
  have hmul := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (h_arg_3746 i b x y hx hy).2.1
  have ten_101 := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (h_arg_3746 i b x y hx hy).2.2.1
  have h_ne_zero_1114 := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (h_arg_3746 i b x y hx hy).2.2.2.2.2
  have up : ∀ {x b : ℕ} (i j : ℕ), i ≤ j → x ≤ G^[i] b → x ≤ G^[j] b := fun i j hij hx =>
    hx.trans (hmono i j _ _ hij le_rfl)
  have hA : G (G^[40] g) = G^[41] g := (Function.iterate_succ_apply' G 40 g).symm
  have h3 : G^[3] (G^[40] g) = G^[43] g := (Function.iterate_add_apply G 3 40 g).symm
  rw [hA, h3]
  have small : ∀ (b : ℕ) (k : ℕ), k ≤ 3 → k ≤ G^[41] b := fun b k hk =>
    le_trans (by omega : k ≤ 10 ^ 9) ((h_loc_15676 b).trans (hmono 3 41 b b (by norm_num) le_rfl))
  constructor
  · have hb : g ≤ G^[41] g := hmono 0 41 g g (by norm_num) le_rfl
    have h_loc_10225 : 2 * G^[41] g ≤ G^[42] g := hmul 41 g _ _ (small g 2 (by norm_num)) le_rfl
    have hg3 : g + 3 ≤ G^[42] g := log_height_add_le_of_finrank_le 41 g _ _ hb (small g 3 le_rfl)
    have h_le_7269 : (g + 3) ^ 3 ≤ G^[43] g := ten_101 42 g _ _ hg3 (up 41 42 (by norm_num) (small g 3 le_rfl))
    have h_le_1521 : 2 * G^[41] g * t ≤ G^[44] g :=
      hmul 43 g _ _ (up 42 43 (by norm_num) h_loc_10225) (up 41 43 (by norm_num) (ht.trans hb))
    have h4 : 2 * G^[41] g * t * (g + 3) ^ 3 ≤ G^[45] g := hmul 44 g _ _ h_le_1521 (up 43 44 (by norm_num) h_le_7269)
    have h5 : 2 * G^[41] g + 2 * G^[41] g * t * (g + 3) ^ 3 ≤ G^[46] g :=
      log_height_add_le_of_finrank_le 45 g _ _ (up 42 45 (by norm_num) h_loc_10225) h4
    exact up 46 60 (by norm_num) h5
  · set b := g + d
    have hgb : g ≤ b := Nat.le_add_right g d
    have hdb : d ≤ b := Nat.le_add_left d g
    have hb : b ≤ G^[41] b := hmono 0 41 b b (by norm_num) le_rfl
    have h_loc_23078 : G^[41] g ≤ G^[41] b := hmono 41 41 g b le_rfl hgb
    have h_loc_10225 : 2 * G^[41] g ≤ G^[42] b := hmul 41 b _ _ (small b 2 (by norm_num)) h_loc_23078
    have h_le_262 : 2 * G^[41] g * d ≤ G^[43] b := hmul 42 b _ _ h_loc_10225 (up 41 42 (by norm_num) (hdb.trans hb))
    have h_le_1521 : 2 * G^[41] g * t ≤ G^[43] b := hmul 42 b _ _ h_loc_10225 (up 41 42 (by norm_num) ((ht.trans hgb).trans hb))
    have h_loc_24111 : G^[43] g + d ≤ G^[44] b :=
      log_height_add_le_of_finrank_le 43 b _ _ (hmono 43 43 g b le_rfl hgb) (up 41 43 (by norm_num) (hdb.trans hb))
    have h_le_1388 : G (G^[43] g + d) ≤ G^[45] b := h_ne_zero_1114 44 b _ _ h_loc_24111 h_loc_24111
    have polynomial_relation_iff : 2 * G^[41] g * t * G (G^[43] g + d) ≤ G^[46] b := hmul 45 b _ _ (up 43 45 (by norm_num) h_le_1521) h_le_1388
    have hg3 : g + 3 ≤ G^[42] b := log_height_add_le_of_finrank_le 41 b _ _ (hgb.trans hb) (small b 3 le_rfl)
    have h_le_7269 : (g + 3) ^ 3 ≤ G^[43] b := ten_101 42 b _ _ hg3 (up 41 42 (by norm_num) (small b 3 le_rfl))
    have finite_family_condition_37 : 2 * G^[41] g * t * (g + 3) ^ 3 ≤ G^[44] b := hmul 43 b _ _ h_le_1521 h_le_7269
    have combined_bound_eq : 2 * G^[41] g * t * (g + 3) ^ 3 * d ≤ G^[45] b :=
      hmul 44 b _ _ finite_family_condition_37 (up 41 44 (by norm_num) (hdb.trans hb))
    have h_le_3474 : 2 * G^[41] g * d + 2 * G^[41] g * t * G (G^[43] g + d) ≤ G^[47] b :=
      log_height_add_le_of_finrank_le 46 b _ _ (up 43 46 (by norm_num) h_le_262) polynomial_relation_iff
    have hS : 2 * G^[41] g * d + 2 * G^[41] g * t * G (G^[43] g + d) + 2 * G^[41] g * t * (g + 3) ^ 3 * d ≤
        G^[48] b := log_height_add_le_of_finrank_le 47 b _ _ h_le_3474 (up 45 47 (by norm_num) combined_bound_eq)
    exact up 48 60 (by norm_num) hS

private theorem iterated_growth_sum_bound {G : ℕ → ℕ} (hG : Num_100 G) (g n c : ℕ) (hn : n ≤ g) (hc : c ≤ g) :
    G (G^[2] (G (G^[3] (G^[40] g)))) + G^[3] (G (G^[3] (G^[40] g)) + n) + c * 1 ≤ G^[60] g := by
  obtain ⟨-, -, -, hmono, h_arg_3746, -⟩ := w_arith.V.EffectiveForm_1.polynomial_presentation_property G hG
  have h_loc_24111 : G^[3] (G^[40] g) = G^[43] g := (Function.iterate_add_apply G 3 40 g).symm
  have h_le_3210 : G (G^[43] g) = G^[44] g := (Function.iterate_succ_apply' G 43 g).symm
  have large_degree : G^[2] (G^[44] g) = G^[46] g := (Function.iterate_add_apply G 2 44 g).symm
  have h_loc_5405 : G (G^[46] g) = G^[47] g := (Function.iterate_succ_apply' G 46 g).symm
  rw [h_loc_24111, h_le_3210, large_degree, h_loc_5405]
  have hn' : G^[44] g + n ≤ G^[45] g :=
    (h_arg_3746 44 g _ _ le_rfl (hn.trans (hmono 0 44 g g (by norm_num) le_rfl))).1
  have h_loc_7837 : G^[3] (G^[45] g) = G^[48] g := (Function.iterate_add_apply G 3 45 g).symm
  have polynomial_relation_iff : G^[3] (G^[44] g + n) ≤ G^[48] g := h_loc_7837 ▸ hmono 3 3 _ _ le_rfl hn'
  have pol_110 : G^[47] g ≤ G^[48] g := hmono 47 48 g g (by norm_num) le_rfl
  have h_le_1936 : G^[47] g + G^[3] (G^[44] g + n) ≤ G^[49] g := (h_arg_3746 48 g _ _ pol_110 polynomial_relation_iff).1
  have combined_bound_eq : c * 1 ≤ G^[49] g := by rw [mul_one]; exact hc.trans (hmono 0 49 g g (by norm_num) le_rfl)
  exact ((h_arg_3746 49 g _ _ h_le_1936 combined_bound_eq).1).trans (hmono 50 60 g g (by norm_num) le_rfl)

set_option maxHeartbeats 800000 in
theorem exists_prime_power_window_data {G : ℕ → ℕ} (hG : Num_100 G) (hT : GrowthDualityHypotheses G) (hX : X.CubicSplittingHeightData g) :
    ∃ h : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, Bounded_1 (G^[60] g) h ∧ aeval X.W h ≠ 0 ∧
      ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : Fin (r + 1) → F), Specialises_1 X.W (Sum.elim c x) →
        aeval (Sum.elim c x) h ≠ 0 → ∀ V : Finset (FinitePlace F), (∀ u ∉ V, finite_place_coordinate_condition_1 X.Λ u x) →
          logHeight x ≤ G^[60] g * (∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) +
            ∑ j, logHeight₁ (c j)) + G^[60] (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  obtain ⟨hL, -, h_loc_19122, -, -, -, -, h_mem_412, h_mem_1663⟩ := hT
  obtain ⟨-, -, -, hmono, h_arg_3746, -⟩ := w_arith.V.EffectiveForm_1.polynomial_presentation_property G hG
  obtain ⟨aev_100, has_deriv_at_radial_eval⟩ := X.exists_dual_derivation_basis_2 hX
  set e := Fintype.equivFin (X.U ⊕ X.T) with he
  set P := X.exi_114 hX aev_100 with hP
  set fin_110 := X.height_index_map hX aev_100 with h_loc_20356
  set m := theta_table_size G g with hm
  set g₁ := G^[3] m with hg₁
  have h_le_2413 : m ≤ g₁ := hmono 0 3 m m (by norm_num) le_rfl
  have hPx : ∀ i, P.x (fin_110 i) = X.v (e.symm i) := fun i => X.coordinate_at_index hX _
  let B := {β : X.number_field_extension_type // w_arith.V.der_108 (fun a => aev_100 a) (X.valuation_comparison_of_linear_forms β.1 β.2.1 β.2.2) ≠ 0}
  let u : B → Fin P.n → P.K := fun β => X.splitting_coordinates hX aev_100 β.1.1 β.1.2.1 β.1.2.2
  have h_loc_9729 : Fintype.card B ≤ g₁ :=
    (Fintype.card_subtype_le _).trans ((X.card_le_theta_table_size hG hL hX has_deriv_at_radial_eval).trans h_le_2413)
  obtain ⟨h_loc_2025, h_arg_10186, hframes⟩ := h_mem_1663 g₁ P fin_110 B u (pair_bound_mono h_le_2413 (X.height_index_of_bounded hG hL hX has_deriv_at_radial_eval))
    (X.admissible_height_index_of_adapted_basis hX has_deriv_at_radial_eval) h_loc_9729 (fun β i => quot_of_size_mono h_le_2413 (X.splitting_coordinate_alg_of_size hG hL hX has_deriv_at_radial_eval _ _ _ i))
    (fun β => by simp only [u, P]; rw [X.derivation_jacobian_splitting_coordinates]; exact β.2)
  have h_loc_25194 : X.exists_polynomial_of_independent_ratios hX aev_100 0 = 1 := rfl
  have h_loc_13589 : ∀ i : Fin P.n, X.exists_polynomial_of_independent_ratios hX aev_100 i.succ =
      Sum.elim (fun j : X.U => X.W (.inl j)) (fun s : X.T => X.f (some s) / X.f none) (e.symm i) := fun i => rfl
  have hind : AlgebraicIndependent ℚ fun i : Fin P.n => X.exists_polynomial_of_independent_ratios hX aev_100 i.succ / X.exists_polynomial_of_independent_ratios hX aev_100 0 := by
    have h := (X.algebraic_independent_coordinate_ratios_2 hX).comp e.symm e.symm.injective
    have h_loc_24996 : (fun i : Fin P.n => X.exists_polynomial_of_independent_ratios hX aev_100 i.succ / X.exists_polynomial_of_independent_ratios hX aev_100 0) =
        Sum.elim (fun j : X.U => X.W (.inl j)) (fun s : X.T => X.f (some s) / X.f none) ∘ e.symm := by
      funext i
      rw [h_loc_25194, div_one, h_loc_13589]
      rfl
    rw [h_loc_24996]
    exact h
  obtain ⟨zero_free_polydisc_iff_ring_bifiltration, qs, hps, h_loc_2874⟩ := h_mem_412 m P fin_110 (X.exists_polynomial_of_independent_ratios hX aev_100) (X.height_index_of_bounded hG hL hX has_deriv_at_radial_eval) hind
    (X.coordinate_ratio_alg_of_size hG hL hX has_deriv_at_radial_eval)
  obtain ⟨Q, hQb, h_arg_6886, h_loc_19724⟩ := number_field_valuation_condition_17.exists_bounded_exceptional_polynomial hG (G g₁) (Fin P.n)
  let ι : Fin P.n → γ ⊕ Fin (r + 1) := fun i => Sum.map Subtype.val Subtype.val (e.symm i)
  have h_loc_15977 : X.W ∘ ι = X.v ∘ e.symm := by
    funext i
    show X.W (Sum.map Subtype.val Subtype.val (e.symm i)) = X.v (e.symm i)
    generalize e.symm i = a
    rcases a with j | t <;> rfl
  let E : FinitelyIndexedField := ⟨K, X.U ⊕ X.T, X.v, hX.indep⟩
  set g₂ := G^[2] (G g₁) with hg₂
  have hgm : g ≤ m := hmono 0 40 g g (by norm_num) le_rfl
  have h_le_5052 : g₁ ≤ G g₁ := hmono 0 1 g₁ g₁ (by norm_num) le_rfl
  have h_le_6096 : G g₁ ≤ g₂ := hmono 0 2 (G g₁) (G g₁) (by norm_num) le_rfl
  have h_le_4981 : g ≤ g₂ := hgm.trans (h_le_2413.trans (h_le_5052.trans h_le_6096))
  have h_le_1562 : Fintype.card (γ ⊕ Fin (r + 1)) ≤ g := by
    have := hX.card_le; simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have h_le_3387 : Fintype.card (X.U ⊕ X.T) ≤ g := by
    have h1 : X.U.card ≤ Fintype.card γ := Finset.card_le_univ _
    have h2 : X.T.card ≤ r + 1 := (Finset.card_le_univ _).trans (by simp)
    have := hX.card_le
    simp only [Fintype.card_sum, Fintype.card_coe]; omega
  have extended_function_family : E.Inv_100 g₂ X.W :=
    ⟨h_le_3387.trans h_le_4981, h_le_1562.trans h_le_4981, fun l => alg_of_size_mono_2 h_le_4981 (hX.size l)⟩
  have h_loc_20058 : Field.subgroup_growth_condition g₂ E.y (X.pointed_extension_substitution aev_100 ∪ h_loc_2025) := by
    obtain ⟨h_arg_2626, h_arg_13603⟩ := X.substitution_alg_of_size hG hL hX has_deriv_at_radial_eval
    refine ⟨(Finset.card_union_le _ _).trans ?_, fun f hf => ?_⟩
    · have h1 : m + G g₁ ≤ G^[0 + 1] (G g₁) :=
        (h_arg_3746 0 (G g₁) _ _ (h_le_2413.trans h_le_5052) le_rfl).1
      exact (Nat.add_le_add h_arg_2626 h_arg_10186.1).trans (h1.trans (hmono 1 2 _ _ (by norm_num) le_rfl))
    · rcases Finset.mem_union.1 hf with hf | hf
      · exact alg_of_size_mono_2 ((h_le_2413.trans h_le_5052).trans h_le_6096) (h_arg_13603 f hf)
      · have h1 := h_arg_10186.2 f hf
        have hx : P.x ∘ fin_110 = X.v ∘ e.symm := funext hPx
        rw [hx] at h1
        exact alg_of_size_mono_2 h_le_6096 (algebraic_size_of_reindex X.v e.symm h1)
  obtain ⟨h₀, h_arg_9338, h_arg_10883, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := h_loc_19122 E g₂ (γ ⊕ Fin (r + 1)) X.W (X.pointed_extension_substitution aev_100 ∪ h_loc_2025) extended_function_family hX.gen_eq_adjoin_of_range_eq h_loc_20058
  let N : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ := ∏ i ∈ Finset.univ.filter (fun i => X.W i ≠ 0), MvPolynomial.X i
  refine ⟨h₀ * rename ι Q * N, ?_, ?_, ?_⟩
  · have h_loc_16921 := (w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 _ (γ ⊕ Fin (r + 1)) _ 0 Q Q).2.2.2.2.2.2.2.2.2.1 hQb ι
    have h_le_2509 := ((w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 (γ ⊕ Fin (r + 1)) (γ ⊕ Fin (r + 1)) 1 0 N N).2.2.2.2.2.2.2.2.2.2.2.2.1
      (Finset.univ.filter fun i => X.W i ≠ 0) (fun i => MvPolynomial.X i)
      fun i _ => (w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 (γ ⊕ Fin (r + 1)) ℤ 1 0 N N).2.2.1 i).2
    have h1 := (w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 (γ ⊕ Fin (r + 1)) ℤ _ _ h₀ (rename ι Q)).2.2.2.2.2.2.1 h_arg_9338 h_loc_16921
    have h2 := (w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 (γ ⊕ Fin (r + 1)) ℤ _ _ (h₀ * rename ι Q) N).2.2.2.2.2.2.1 h1 h_le_2509
    refine (w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 (γ ⊕ Fin (r + 1)) ℤ _ _ _ N).1 ?_ h2
    have hc : (Finset.univ.filter fun i => X.W i ≠ 0).card ≤ g :=
      (Finset.card_le_univ _).trans h_le_1562
    have hn : Fintype.card (Fin P.n) ≤ g := by rw [Fintype.card_fin]; exact h_le_3387
    exact iterated_growth_sum_bound hG g _ _ hn hc
  · rw [map_mul, map_mul]
    refine mul_ne_zero (mul_ne_zero h_arg_10883 ?_) ?_
    · rw [aeval_rename, h_loc_15977]
      exact h_loc_19724 _ (hX.indep.comp e.symm e.symm.injective)
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun i hi => by simpa using (Finset.mem_filter.1 hi).2
  intro F _ _ c x hspec hh V hV
  rw [map_mul, map_mul] at hh
  have hh₀ : aeval (Sum.elim c x) h₀ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hh)
  have hQ : aeval (Sum.elim c x) (rename ι Q) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hh)
  have hN : aeval (Sum.elim c x) N ≠ 0 := right_ne_zero_of_mul hh
  have hnz : ∀ i, X.W i ≠ 0 → Sum.elim c x i ≠ 0 := fun i hi => by
    rw [map_prod] at hN
    simpa using Finset.prod_ne_zero_iff.1 hN i (by simp [hi])
  obtain ⟨z, h_loc_22566, h_mem_2367⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings F (Sum.elim c x) hspec hh₀
  have hA : ∀ i, X.W i ∈ z.A := fun i => (h_mem_2367 i).1
  have com_102 : ∀ i, z.val (X.W i) = Sum.elim c x i := fun i => (h_mem_2367 i).2
  have h_loc_4065 : ∀ f ∈ X.pointed_extension_substitution aev_100, f ∈ z.A := fun f hf => h_loc_22566 f (Finset.mem_union_left _ hf)
  have h_le_8091 : ∀ i, (X.W i)⁻¹ ∈ z.A := fun i => h_loc_4065 _ (by simp [pointed_extension_substitution])
  have hme_112 : ∀ β : X.number_field_extension_type, w_arith.V.der_108 (fun a => aev_100 a) (X.valuation_comparison_of_linear_forms β.1 β.2.1 β.2.2) ∈ z.A :=
    fun β => h_loc_4065 _ (by simp only [pointed_extension_substitution, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]; tauto)
  have hfA : ∀ s, X.f s ∈ z.A := fun s => h_loc_4065 _ (by simp [pointed_extension_substitution])
  have h_mem_2019 : (X.f none)⁻¹ ∈ z.A := h_loc_4065 _ (by simp [pointed_extension_substitution])
  set fs : Option X.T → F := fun s => z.val (X.f s) with h_arg_5440
  set transform_germ_unique : X.number_field_extension_type → F := fun β => z.val (w_arith.V.der_108 (fun a => aev_100 a) (X.valuation_comparison_of_linear_forms β.1 β.2.1 β.2.2))
    with h_arg_11425
  have hxo : x X.o = 1 := by rw [← X.val_coordinate_derivation z hA h_le_8091 com_102, hX.value_at_origin_eq_one, val_100]
  have h_loc_2015 : ∀ l, x l ≠ 0 → X.coordinate_derivation l ≠ 0 := fun l hl h => hl (by rw [← X.val_coordinate_derivation z hA h_le_8091 com_102, h, place_val_zero])
  have hΛ : ∀ b, x b ≠ 0 → ∀ l ∈ X.Λ b, x l ≠ 0 := fun b hb l hl => by
    simpa using hnz (.inr l) ((hX.exists_chart_for_parameter_fiber b (h_loc_2015 b hb)).1 l hl)
  have hc : ∀ j : X.U, c j ≠ 0 := fun j => by simpa using hnz (.inl j) (hX.indep.ne_zero (.inl j))
  have pairing_sub_left : fs none ≠ 0 := (map_inv_of_mem z (hfA none) h_mem_2019 hX.coeff_none_ne_zero).2
  obtain ⟨a, exists_approximation_of_norm_lt, h_ne_28, h_loc_6251, h_loc_5752⟩ := X.projective_coordinate_height_bound hX.card_le hX.bounded c x hxo hΛ hc fs pairing_sub_left transform_germ_unique
    (fun b hb ε s => X.jacobian_of_adapted_derivations z hA h_le_8091 com_102 hX has_deriv_at_radial_eval hme_112 b hb ε s) V hV
  have hxA : ∀ i, P.x i ∈ z.A := fun i => by
    induction i using Fin.cases with
    | zero => exact one_mem _
    | succ k =>
      show number_field_valuation_condition_17.indexed_coordinate X.W _ ∈ z.A
      unfold number_field_valuation_condition_17.indexed_coordinate
      split_ifs
      · exact one_mem _
      · exact hA _
  have h_loc_8759 : (fun i => z.val (P.x (fin_110 i))) = fun i => Sum.elim c x (ι i) := by
    funext i
    rw [hPx i, ← com_102]
    congr 1
    exact (congrFun h_loc_15977 i).symm
  have h_loc_7625 : ¬ Exceptional_1 (G g₁) (fun i => z.val (P.x (fin_110 i))) := by
    rw [h_loc_8759]
    exact h_arg_6886 _ (by rwa [aeval_rename] at hQ)
  have hframe := ((hframes F z fun f hf => h_loc_22566 f (Finset.mem_union_right _ hf)).resolve_left h_loc_7625)
  let a' : InfinitePlace F → B := fun v => ⟨a v, fun h0 => h_ne_28 v (by simp only [transform_germ_unique, h0, place_val_zero])⟩
  let b' : FinitePlace F → B := fun w => ⟨exists_approximation_of_norm_lt w, fun h0 => h_loc_6251 w (by simp only [transform_germ_unique, h0, place_val_zero])⟩
  have h_loc_16559 : w_arith.V.adelic_height (fun β => z.val (P.der_117 (u β))) (fun β i => z.val (u β i)) a' b' =
      w_arith.V.adelic_height transform_germ_unique (fun β => X.local_coordinate_choice c x β.1 β.2.1 β.2.2) a exists_approximation_of_norm_lt := by
    have hj : ∀ β : B, z.val (P.der_117 (u β)) = transform_germ_unique β.1 := fun β => by
      simp only [u, P, transform_germ_unique]
      rw [X.derivation_jacobian_splitting_coordinates]
    have hex : ∀ (w : FinitePlace F) (β : B), (∃ i, w (z.val (u β i)) ≠ 1) ↔
        ∃ a, w (X.local_coordinate_choice c x β.1.1 β.1.2.1 β.1.2.2 a) ≠ 1 := fun w β => by
      have hu : ∀ i, z.val (u β i) = X.local_coordinate_choice c x β.1.1 β.1.2.1 β.1.2.2 (e.symm i) := fun i =>
        X.valuation_comparison_eq_local_coordinate z hA h_le_8091 com_102 _ _ _ _
      simp only [hu]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨e.symm i, hi⟩
      · rintro ⟨a, ha⟩
        exact ⟨e a, by rw [Equiv.symm_apply_apply]; exact ha⟩
    unfold w_arith.V.adelic_height
    congr 1
    · exact Finset.sum_congr rfl fun v _ => by beta_reduce; rw [hj]
    · refine finsum_congr fun w => ?_
      beta_reduce
      rw [hj]
      by_cases hw : ∃ i, w (z.val (u (b' w) i)) ≠ 1
      · rw [if_pos hw, if_pos ((hex w (b' w)).1 hw)]
      · rw [if_neg hw, if_neg fun h => hw ((hex w (b' w)).2 h)]
  have h1 : w_arith.V.adelic_height transform_germ_unique (fun β => X.local_coordinate_choice c x β.1 β.2.1 β.2.2) a exists_approximation_of_norm_lt ≤
      1 / ((g₁ : ℝ) + 1) * logHeight (fun i => z.val (P.x i)) +
        G (g₁ + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) :=
    h_loc_16559.symm.trans_le (hframe a' b')
  have h_loc_239 : Specialises_1 P.x (fun i => z.val (P.x i)) := fun f hf => by
    exact (place_aeval z P.x hxA f).2.symm.trans ((congrArg z.val hf).trans (place_val_zero z))
  have h_loc_3233 : ¬ Exceptional_1 (G m) ((fun i => z.val (P.x i)) ∘ fin_110) := fun hex =>
    h_loc_7625 (exceptional_mono_1 (hG.1 h_le_2413) hex)
  have h2 := (h_loc_2874 F (fun i => z.val (P.x i)) h_loc_239).resolve_left h_loc_3233
  have h_mem_712 : ∀ i, X.exists_polynomial_of_independent_ratios hX aev_100 i ∈ z.A := fun i => by
    induction i using Fin.cases with
    | zero => exact one_mem _
    | succ k =>
      rw [h_loc_13589]
      generalize e.symm k = a
      rcases a with j | t
      · exact hA _
      · show X.f (some t) / X.f none ∈ z.A
        rw [div_eq_mul_inv]
        exact mul_mem (hfA _) h_mem_2019
  have hqs : qs ∈ z.A := by
    have h : qs = aeval P.x (zero_free_polydisc_iff_ring_bifiltration 0) := (mul_one qs).symm.trans (hps 0).2
    rw [h]
    exact (place_aeval z P.x hxA _).1
  have h_loc_22026 : (fun i => aeval (fun i => z.val (P.x i)) (zero_free_polydisc_iff_ring_bifiltration i)) = z.val qs • fun i => z.val (X.exists_polynomial_of_independent_ratios hX aev_100 i) := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, ← residue_congr_mul z hqs (h_mem_712 i)]
    exact (place_aeval z P.x hxA _).2.symm.trans (congrArg z.val (hps i).2.symm)
  have h_loc_24090 : logHeight (fun i => aeval (fun i => z.val (P.x i)) (zero_free_polydisc_iff_ring_bifiltration i)) ≤
      logHeight fun i => z.val (X.exists_polynomial_of_independent_ratios hX aev_100 i) := by
    rw [h_loc_22026]
    by_cases tan_101 : z.val qs = 0
    · rw [tan_101, zero_smul, logHeight_zero]
      exact logHeight_nonneg _
    · rw [logHeight_smul_eq_logHeight _ tan_101]
  have hk : ∀ k : Fin P.n, logHeight₁ (z.val (X.exists_polynomial_of_independent_ratios hX aev_100 k.succ)) =
      Sum.elim (fun j : X.U => logHeight₁ (c j)) (fun t : X.T => logHeight₁ (fs (some t) / fs none)) (e.symm k) := by
    intro k
    rw [h_loc_13589]
    generalize e.symm k = a
    rcases a with j | t
    · exact congrArg logHeight₁ (com_102 (.inl j))
    · show logHeight₁ (z.val (X.f (some t) / X.f none)) = logHeight₁ (fs (some t) / fs none)
      rw [div_eq_mul_inv, residue_congr_mul z (hfA _) h_mem_2019, (map_inv_of_mem z (hfA none) h_mem_2019 hX.coeff_none_ne_zero).1, ← div_eq_mul_inv]
  have hsum : logHeight (fun i => z.val (X.exists_polynomial_of_independent_ratios hX aev_100 i)) ≤
      ∑ j, logHeight₁ (c j) + (X.T.card : ℝ) * logHeight fs := by
    refine (w_arith.V.PolynomialFieldExtensions.log_height_le_sum_log_height _).trans ?_
    have aev_102 : ∑ k : Fin P.n, Sum.elim (fun j : X.U => logHeight₁ (c j))
        (fun t : X.T => logHeight₁ (fs (some t) / fs none)) (e.symm k) =
        ∑ a : X.U ⊕ X.T, Sum.elim (fun j : X.U => logHeight₁ (c j))
          (fun t : X.T => logHeight₁ (fs (some t) / fs none)) a := e.symm.sum_comp _
    rw [Fin.sum_univ_succ, Finset.sum_congr rfl fun k _ => hk k, aev_102, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h0 : logHeight₁ (z.val (X.exists_polynomial_of_independent_ratios hX aev_100 0)) = 0 :=
      (congrArg logHeight₁ (val_100 z)).trans logHeight₁_one
    rw [h0, zero_add]
    gcongr
    · rw [Finset.sum_coe_sort X.U fun j => logHeight₁ (c j)]
      exact Finset.sum_le_univ_sum_of_nonneg fun j => zero_le_logHeight₁ _
    · have hle : ∀ t : X.T, logHeight₁ (fs (some t) / fs none) ≤ logHeight fs := fun t => by
        rw [logHeight₁_div_eq_logHeight]
        have nor_101 : (![fs (some t), fs none] : Fin 2 → F) = fs ∘ ![some t, none] := by
          funext i
          fin_cases i <;> rfl
        rw [nor_101]
        exact logHeight_comp_le _ _
      refine (Finset.sum_le_sum fun t _ => hle t).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hxy : logHeight x ≤ logHeight fun i => z.val (P.x i) := by
    refine log_height_le_of_reindex x _ (fun l => (Fintype.equivFin (γ ⊕ Fin (r + 1)) (.inr l)).succ) fun l hl => ?_
    have hW : X.W (.inr l) ≠ 0 := h_loc_2015 l hl
    show x l = z.val (X.exists_embedding_tensor_retraction ((Fintype.equivFin (γ ⊕ Fin (r + 1))) (Sum.inr l)).succ)
    simp only [exists_embedding_tensor_retraction, number_field_valuation_condition_17.extend_finite_family, Fin.cons_succ, Equiv.symm_apply_apply,
      number_field_valuation_condition_17.indexed_coordinate, if_neg hW]
    rw [com_102]
    rfl
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  set L : ℝ := 1 + Real.log |(discr F : ℝ)| with h_loc_21268
  set Hc : ℝ := ∑ j, logHeight₁ (c j) with h_loc_1738
  set sub_mem_iff_valuation_lt : ℝ := ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) with hVs
  set Y : ℝ := logHeight fun i => z.val (P.x i) with h_loc_21456
  set Φ : ℝ := logHeight fs with h_arg_2180
  set A : ℝ := (G m : ℝ) with h_arg_14139
  set t : ℝ := (X.T.card : ℝ) with h_arg_10601
  set S₁ : ℝ := (G (g₁ + finrank ℚ F) : ℝ) with hS₁
  set S₂ : ℝ := ((g : ℝ) + 3) ^ 3 with hS₂
  have has_matrix_derivative_at_ratio : 0 ≤ d := Nat.cast_nonneg _
  have coefficient_norm_4 : 1 ≤ L := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have h_le_4751 : 0 ≤ Hc := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have h_le_2851 : 0 ≤ sub_mem_iff_valuation_lt := Finset.sum_nonneg fun u _ => Real.log_natCast_nonneg _
  have h_ne_zero_861 : 0 ≤ A := Nat.cast_nonneg _
  have exc_101 : 0 ≤ t := Nat.cast_nonneg _
  have h_le_3434 : 1 ≤ S₂ := one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have hY : Y ≤ A * (d + Hc + t * Φ) := by
    have h3 := h_loc_24090.trans hsum
    calc Y ≤ A * (d + logHeight (fun i => aeval (fun i => z.val (P.x i)) (zero_free_polydisc_iff_ring_bifiltration i))) := h2
      _ ≤ A * (d + (Hc + t * Φ)) := by gcongr
      _ = A * (d + Hc + t * Φ) := by ring
  have hΦ : Φ ≤ 1 / ((g₁ : ℝ) + 1) * Y + S₁ * L + S₂ * d + S₂ * Hc + sub_mem_iff_valuation_lt := by
    have hsq : ((g : ℝ) + 3) ^ 2 * Hc ≤ S₂ * Hc :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
        (by norm_num)) h_le_4751
    linarith [h_loc_5752, h1]
  have h_le_1198 : X.T.card ≤ G m := by
    have h1 : X.T.card ≤ r + 1 := (Finset.card_le_univ _).trans (by simp)
    have h2' : r + 1 ≤ g := by have := hX.card_le; omega
    have h3 : g ≤ m := hmono 0 40 g g (by norm_num) le_rfl
    have h4 : m ≤ G m := hmono 0 1 m m (by norm_num) le_rfl
    omega
  have log_height_nat_cast_le_finrank_mul : 2 * G m * X.T.card ≤ g₁ := by
    have h_measurable_43 : G m ≤ G^[1] m := le_rfl
    have h_loc_6888 := (h_arg_3746 1 m _ _ h_measurable_43 h_measurable_43).1
    have h_loc_5346 : G m ≤ G^[2] m := hmono 1 2 m m (by norm_num) le_rfl
    have h3 := (h_arg_3746 2 m _ _ h_loc_6888 h_loc_5346).2.1
    calc 2 * G m * X.T.card ≤ (G m + G m) * G m := by rw [two_mul]; exact Nat.mul_le_mul_left _ h_le_1198
      _ ≤ G^[2 + 1] m := h3
  have h_loc_18716 : A * t * (1 / ((g₁ : ℝ) + 1)) ≤ 1 / 2 := by
    have hc : (2 : ℝ) * A * t ≤ (g₁ : ℝ) + 1 := by
      have : ((2 * G m * X.T.card : ℕ) : ℝ) ≤ g₁ := by exact_mod_cast log_height_nat_cast_le_finrank_mul
      push_cast at this
      linarith
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hab := height_parameter_estimate_1 h_ne_zero_861 exc_101 h_loc_18716 (logHeight_nonneg _) hY hΦ hxy
  obtain ⟨integral_finset, finite_group_eq⟩ := constants_1 hG g (finrank ℚ F) X.T.card (by
    have h1 : X.T.card ≤ r + 1 := (Finset.card_le_univ _).trans (by simp)
    have := hX.card_le; omega)
  have h_le_2455 : 2 * A + 2 * A * t * S₂ ≤ (G^[60] g : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 integral_finset
    push_cast at this
    simpa [h_arg_14139, h_arg_10601, hS₂, hm, theta_table_size] using this
  have h_le_5749 : 2 * A * d + 2 * A * t * S₁ + 2 * A * t * S₂ * d ≤ (G^[60] (g + finrank ℚ F) : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 finite_group_eq
    push_cast at this
    simpa [h_arg_14139, h_arg_10601, hS₂, hS₁, hd, hm, hg₁, theta_table_size] using this
  have e1 : 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + sub_mem_iff_valuation_lt)) =
      (2 * A + 2 * A * t * S₂) * Hc + 2 * A * t * sub_mem_iff_valuation_lt + (2 * A * d + 2 * A * t * S₂ * d) + 2 * A * t * S₁ * L := by
    ring
  have shifted_commutator_sandwich_eq_zero : 2 * A * t * sub_mem_iff_valuation_lt ≤ (2 * A + 2 * A * t * S₂) * sub_mem_iff_valuation_lt := by
    have h_le_1521 : 0 ≤ 2 * A * t := mul_nonneg (mul_nonneg (by norm_num) h_ne_zero_861) exc_101
    have hle : 2 * A * t * 1 ≤ 2 * A * t * S₂ := mul_le_mul_of_nonneg_left h_le_3434 h_le_1521
    have : 2 * A * t ≤ 2 * A + 2 * A * t * S₂ := by linarith
    exact mul_le_mul_of_nonneg_right this h_le_2851
  have mul_106 : 2 * A * d + 2 * A * t * S₂ * d ≤ (2 * A * d + 2 * A * t * S₂ * d) * L :=
    le_mul_of_one_le_right (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) h_ne_zero_861) has_matrix_derivative_at_ratio)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h_ne_zero_861) exc_101) (by linarith)) has_matrix_derivative_at_ratio)) coefficient_norm_4
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (2 * A + 2 * A * t * S₂) * (sub_mem_iff_valuation_lt + Hc) ≤ (G^[60] g : ℝ) * (sub_mem_iff_valuation_lt + Hc) :=
    mul_le_mul_of_nonneg_right h_le_2455 (add_nonneg h_le_2851 h_le_4751)
  have scaled_product_le_scaled_sq : (2 * A * d + 2 * A * t * S₁ + 2 * A * t * S₂ * d) * L ≤ (G^[60] (g + finrank ℚ F) : ℝ) * L :=
    mul_le_mul_of_nonneg_right h_le_5749 (by linarith)
  calc logHeight x ≤ 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + sub_mem_iff_valuation_lt)) := hab
    _ ≤ (G^[60] g : ℝ) * (sub_mem_iff_valuation_lt + Hc) + (G^[60] (g + finrank ℚ F) : ℝ) * L := by
      have e2 : (2 * A + 2 * A * t * S₂) * (sub_mem_iff_valuation_lt + Hc) = (2 * A + 2 * A * t * S₂) * Hc + (2 * A + 2 * A * t * S₂) * sub_mem_iff_valuation_lt := by
        ring
      have spe_100 : (2 * A * d + 2 * A * t * S₁ + 2 * A * t * S₂ * d) * L =
          (2 * A * d + 2 * A * t * S₂ * d) * L + 2 * A * t * S₁ * L := by
        ring
      rw [e1]
      linarith [shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, e2, spe_100]

end Corollaries_1.LogCotangent_1.projective_height_bound_of_valuation_data.witt_homogeneous_certificate
