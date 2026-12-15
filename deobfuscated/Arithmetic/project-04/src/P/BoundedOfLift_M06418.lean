module
public import P.NumberFieldPolynomialCondition_M04412
public import P.MemBinaryPadicWeightFiltrationOfLe_M20122
public import P.NumberFieldFiniteConditionHolds_M28399

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 NumberField Module AbcStatement_1 Height w_arith.V.ArithmeticReduction
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open Fintype (card)

private theorem succ_cube_le_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : (b + 1) ^ 3 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · norm_num
  · calc (b + 1) ^ 3 ≤ (b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem self_le_of_prime_power_window_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_succ b).trans ((Nat.le_self_pow (by norm_num) _).trans (succ_cube_le_window hG b))

private theorem four_le_prime_power_window_2 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : 4 ≤ G b :=
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem iterate_le_lift_1 {G G' : ℕ → ℕ} (h : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) :
    G^[i] b ≤ G' b :=
  (Function.monotone_iterate_of_id_le (fun x => self_le_of_prime_power_window_1 h.1 x) hi b).trans (h.2 b)

private theorem bounded_of_lift {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ}
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem height_polynomial_bound_mono_1 {σ : Type} {g g' : ℕ} (h : g ≤ g')
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : height_polynomial_bound g q) : height_polynomial_bound g' q :=
  ⟨hq.1.trans h, fun k => bounded_of_lift h (hq.2 k)⟩

private theorem projective_coset_condition_mono {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    {𝓜 : ProjectiveImageCriterion γ s Φ B} {g g' : ℕ} (h : g ≤ g') (hM : projective_coset_condition g 𝓜) : projective_coset_condition g' 𝓜 :=
  ⟨hM.1.trans h, bounded_of_lift h hM.2.1, height_polynomial_bound_mono_1 h hM.2.2.1,
    fun f => height_polynomial_bound_mono_1 h (hM.2.2.2.1 f), fun β => bounded_of_lift h (hM.2.2.2.2 β)⟩

private theorem invariant_family_condition_mono {γ ι ζ φ : Type} {𝒜 : SeparatingFormFamily γ ι ζ φ} {g g' : ℕ} (h : g ≤ g')
    (hA : invariant_family_polynomial_bounds g 𝒜) : invariant_family_polynomial_bounds g' 𝒜 :=
  ⟨bounded_of_lift h hA.1, height_polynomial_bound_mono_1 h hA.2.1, fun f i => height_polynomial_bound_mono_1 h (hA.2.2.1 f i),
    fun f => height_polynomial_bound_mono_1 h (hA.2.2.2 f)⟩

private theorem quadratic_le_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : 2 * (b * b) + 3 * b + 1 ≤ G b := by
  refine le_trans ?_ (succ_cube_le_window hG b)
  have : 0 ≤ b * b * b := Nat.zero_le _
  nlinarith

theorem polynomial_constraints_lift : lift_polynomial_constraints := by
  intro G G' hG family cover count product γ Φ B _ _ _ s 𝓜 I n k g C valuation_transfer_of_weights hcomp noe_100 hn hnk h_mem_990
  have polynomial_coordinate_error := hG.1
  have mono := polynomial_coordinate_error.1
  have homogeneous_component_eq_self_1 := self_le_of_prime_power_window_1 polynomial_coordinate_error
  have h_loc_14487 := succ_cube_le_window polynomial_coordinate_error
  have log_height_le_of_size_bound := noe_100.1
  obtain ⟨D', h_le_8300, hD'⟩ := family γ Φ B s 𝓜 I g valuation_transfer_of_weights hcomp noe_100 n hn
  set exists_uniform_valuation_bound_of_is_algebraic : ℕ := D' * card Φ * g + 1 with h_arg_12987
  obtain ⟨e, h_le_6149, he⟩ := hD' k exists_uniform_valuation_bound_of_is_algebraic
  have hgm : g ≤ G (G g) := (homogeneous_component_eq_self_1 g).trans (homogeneous_component_eq_self_1 _)
  have h_le_5994 : D' ≤ G (G g) := by
    refine h_le_8300.trans (mono ?_)
    have := quadratic_le_window polynomial_coordinate_error g
    have : 0 ≤ g * g := Nat.zero_le _
    omega
  have h_le_4900 : exists_uniform_valuation_bound_of_is_algebraic ≤ G (G (G g)) := by
    have h1 : card Φ ≤ G (G g) := by omega
    have h2 := h_loc_14487 (G (G g))
    have h3 : D' * card Φ * g ≤ G (G g) * G (G g) * G (G g) := by gcongr
    nlinarith
  have h_le_2983 : e ≤ G (G (G (G (G g)))) := by
    refine h_le_6149.trans (mono ?_)
    have h1 := quadratic_le_window polynomial_coordinate_error (G (G (G g)))
    have h2 : g ≤ G (G (G g)) := hgm.trans (homogeneous_component_eq_self_1 _)
    have : 0 ≤ G (G (G g)) * G (G (G g)) := Nat.zero_le _
    omega
  refine ⟨e, h_le_2983.trans (iterate_le_lift_1 hG (by norm_num : 5 ≤ 99) g), ?_⟩
  intro 𝒞 l D p₀ d g' C' r hg' hC' hr hsize h_loc_17562
  have hgg' : g ≤ g' := by omega
  obtain ⟨hfin, hcard⟩ := count Φ B s g' (by omega)
  have : Fintype 𝒞 := (hfin.subset fun κ hκ => hsize κ hκ).fintype
  have h_le_5950 : card 𝒞 ≤ G g' := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard (fun κ hκ => hsize κ hκ) hfin).trans hcard
  set b := G (G (G g')) with h_arg_11181
  have h_le_7494 : g' ≤ b := (homogeneous_component_eq_self_1 g').trans ((homogeneous_component_eq_self_1 _).trans (homogeneous_component_eq_self_1 _))
  have h_le_5463 : exists_uniform_valuation_bound_of_is_algebraic ≤ b := h_le_4900.trans (mono (mono (mono hgg')))
  have h_le_4392 : D' ≤ b := h_le_5994.trans ((mono (mono hgg')).trans (homogeneous_component_eq_self_1 _))
  have hcb : card 𝒞 ≤ b := h_le_5950.trans (mono ((homogeneous_component_eq_self_1 g').trans (homogeneous_component_eq_self_1 _)))
  have hb1 := h_loc_14487 b
  have h_le_1926 : exists_uniform_valuation_bound_of_is_algebraic * l + (exists_uniform_valuation_bound_of_is_algebraic * D + D') + card 𝒞 ≤ G b := by
    have h1 : exists_uniform_valuation_bound_of_is_algebraic * l ≤ b * b := Nat.mul_le_mul h_le_5463 (by omega)
    have h2 : exists_uniform_valuation_bound_of_is_algebraic * D ≤ b * b := Nat.mul_le_mul h_le_5463 (by omega)
    nlinarith
  have h_mem_1036 : ∀ f : 𝒞, admissible_family_condition (G b) { f.1 with N := exists_uniform_valuation_bound_of_is_algebraic * f.1.N } := by
    intro f
    obtain ⟨h1, h2⟩ := hsize f.1 f.2
    refine ⟨fun i => (h1 i).trans (h_le_7494.trans (homogeneous_component_eq_self_1 b)), ?_⟩
    have h3 : exists_uniform_valuation_bound_of_is_algebraic * f.1.N ≤ b * b := Nat.mul_le_mul h_le_5463 (by omega)
    change f.1.ε + exists_uniform_valuation_bound_of_is_algebraic * f.1.N ≤ G b
    nlinarith
  obtain ⟨𝒜, h_arg_1236, h_mem_1411, formHeight_1, h_loc_11712⟩ := cover γ Φ B s 𝓜 𝒞 (fun f => { f.1 with N := exists_uniform_valuation_bound_of_is_algebraic * f.1.N })
    (exists_uniform_valuation_bound_of_is_algebraic * l) (exists_uniform_valuation_bound_of_is_algebraic * D + D') (G b) (projective_coset_condition_mono (hgg'.trans (h_le_7494.trans (homogeneous_component_eq_self_1 b))) noe_100) h_le_1926
    h_mem_1036
  have h_mem_195 : 𝒜.lift_compatibility I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, h_monic_37, h_arg_8854, hR₀⟩ := h_loc_17562 p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, exists_weighted_homogeneous_monic_relation, h_loc_16210, hA⟩ :=
      he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ h_monic_37 h_arg_8854
    have hR : ∀ (i : Fin m) (f : 𝒞), ∃ R, R ∈ weight_filtration_1 p _ _ 1 e ∧
        AdmissiblePolynomialFamily.CommonFormallyEtaleHypersurfaceChart 𝓜 { f.1 with N := exists_uniform_valuation_bound_of_is_algebraic * f.1.N } (exists_uniform_valuation_bound_of_is_algebraic * l) (exists_uniform_valuation_bound_of_is_algebraic * D + D') p n c (Q i) R := by
      intro i f
      obtain ⟨R₀, h_arg_5589, h_loc_18758⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ h_arg_5589 h_loc_18758
    choose R h_loc_23339 h_loc_22674 using hR
    refine ⟨m, Q, A, R, h, hh, exists_weighted_homogeneous_monic_relation, h_loc_16210, fun i => ⟨mem_binary_padic_weight_filtration_of_le (hA i).1 ?_,
      fun f => ⟨mem_binary_padic_weight_filtration_of_le (h_loc_23339 i f) ?_, formHeight_1 p n c f (Q i) (R i f) (h_loc_22674 i f)⟩⟩⟩ <;>
      exact Nat.cast_le.2 (le_max_left _ _)
  set g₂ := G (G b) with h_arg_5376
  have h_le_2892 : b ≤ g₂ := (homogeneous_component_eq_self_1 b).trans (homogeneous_component_eq_self_1 _)
  have h_le_7663 : e ≤ g₂ := h_le_2983.trans (mono (mono (mono (mono (mono hgg')))))
  have h_le_254 : 4 ≤ g₂ := four_le_prime_power_window_2 polynomial_coordinate_error _
  have h_lt_1127 : g₂ ≤ G g₂ := homogeneous_component_eq_self_1 g₂
  have h_le_1830 : n + max e p₀ + e + d + card γ + card (Fin s) + card Bool + card (Tow_100 Φ s) +
      card 𝒞 ≤ G g₂ := by
    simp only [Tow_100, Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
    have h1 := quadratic_le_window polynomial_coordinate_error g₂
    have h2 : max e p₀ ≤ e + p₀ := max_le (by omega) (by omega)
    have h3 : 4 * g₂ ≤ g₂ * g₂ := Nat.mul_le_mul_right g₂ h_le_254
    omega
  have h_loc_23712 : (g : ℝ) ≤ G g₂ := by exact_mod_cast hgg'.trans (h_le_7494.trans (h_le_2892.trans h_lt_1127))
  have h_loc_10634 : (g' : ℝ) ≤ G g₂ := by exact_mod_cast h_le_7494.trans (h_le_2892.trans h_lt_1127)
  have hr0 : 0 < r := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg g')
  obtain ⟨ρ, hρ, h_loc_21646⟩ := product γ (Fin s) Bool (Tow_100 Φ s) 𝒞 𝒜 I n (max e p₀) e d (G g₂) 1
    (max (max C C') 0) r trivial hn (h_mem_1411 I valuation_transfer_of_weights) h_mem_195 h_le_1830 (invariant_family_condition_mono h_lt_1127 h_arg_1236)
    (by rw [mul_one]; exact_mod_cast (h_le_254.trans h_lt_1127).trans' (by norm_num))
    (max_le (max_le (h_mem_990.trans h_loc_23712) (hC'.trans h_loc_10634)) (Nat.cast_nonneg _))
    (hr.trans (mul_le_mul_of_nonneg_right h_loc_10634 hr0.le))
  have h_lt_112 : 0 < ρ :=
    pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg (G (G g₂)))
  have polynomial_matrix_identity_2 : (G (G g₂) : ℝ) ≤ G' g' := by
    exact_mod_cast iterate_le_lift_1 hG (by norm_num : 7 ≤ 99) g'
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right polynomial_matrix_identity_2 h_lt_112.le), ?_⟩
  intro F _ _ hd J c t ϑ v u a₀ b₀ hdisc hc hcg theta_pos_1 wed_100 hu hdl hW h_le_2620 ha hb horder
  have blo_104 : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    exact (pos_of_mul_pos_right (by linarith : 0 < ρ * J) h_lt_112.le).le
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
  let a' : InfinitePlace F → 𝒞 := fun w => ⟨a₀ w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w => ⟨b₀ w, (hb w).1⟩
  have h_loc_24996 : (fun f : 𝒞 => eval_polynomial_mv_polynomial c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      eval_nested_mv_polynomial c (Sum.elim t fun j => (u j : F)) 𝒜.D) =
      fun f : 𝒞 => f.1.local_exponent_sum_sub_correction 𝓜 l D v u ^ exists_uniform_valuation_bound_of_is_algebraic * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [AdmissiblePolynomialFamily.local_exponent_sum_sub_correction, Units.val_pow_eq_pow_val]
    ring
  have hsum := place_height_pow_mul (fun f : 𝒞 => f.1.local_exponent_sum_sub_correction 𝓜 l D v u) (fun f : 𝒞 => v f.1.top)
    (fun f => h_loc_4475 _ _ _) (fun f => height_cons_one_le_sum _) exists_uniform_valuation_bound_of_is_algebraic D' a' b'
  have hS : place_selection_height (fun f : 𝒞 => f.1.local_exponent_sum_sub_correction 𝓜 l D v u) a' b' =
      place_selection_height (fun κ : AdmissiblePolynomialFamily Φ B s => κ.local_exponent_sum_sub_correction 𝓜 l D v u) a₀ b₀ := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ place_selection_height (fun f : 𝒞 => v f.1.top) a' b' := by
    have := sum_weighted_log_places number_field_finite_condition_holds v height_cons_one_le_sum (fun w => (a₀ w).top) (fun w => (b₀ w).top)
    change -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) *
      Real.log (w (v (a₀ w).top)) + ∑ᶠ w : FinitePlace F, Real.log (w (v (b₀ w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ card Φ * (d * (max C 0 * J)) := by
    have hg : ∀ g, logHeight₁ (v g) ≤ d * (max C 0 * J) := fun g => by
      have h1 := wed_100 g
      rw [AbcStatement_1.ht, hd, div_le_iff₀ has_matrix_derivative_at_ratio] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) blo_104
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 has_matrix_derivative_at_ratio.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) :=
          Finset.sum_le_sum fun g _ => hg g
      _ = card Φ * (d * (max C 0 * J)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hlo_148 : (D' : ℝ) * card Φ * max C 0 + 1 ≤ exists_uniform_valuation_bound_of_is_algebraic := by
    have mem_of_coeff_mem : max C 0 ≤ (g : ℝ) := max_le h_mem_990 (Nat.cast_nonneg g)
    rw [h_arg_12987]
    push_cast
    gcongr
  have h_loc_11950 : 1 * J ≤ place_selection_height (fun f : 𝒞 => eval_polynomial_mv_polynomial c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      eval_nested_mv_polynomial c (Sum.elim t fun j => (u j : F)) 𝒜.D) a' b' := by
    rw [h_loc_24996, hsum, hS]
    have h_loc_5449 : 0 ≤ (d : ℝ) * J := mul_nonneg has_matrix_derivative_at_ratio.le blo_104
    have h1 : (exists_uniform_valuation_bound_of_is_algebraic : ℝ) * (d * J) ≤ exists_uniform_valuation_bound_of_is_algebraic * place_selection_height (fun κ : AdmissiblePolynomialFamily Φ B s => κ.local_exponent_sum_sub_correction 𝓜 l D v u) a₀ b₀ :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * place_selection_height (fun f : 𝒞 => v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * card Φ * max C 0 + 1) * (d * J) ≤ exists_uniform_valuation_bound_of_is_algebraic * (d * J) :=
      mul_le_mul_of_nonneg_right hlo_148 h_loc_5449
    have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by
      have : 0 < d := by exact_mod_cast has_matrix_derivative_at_ratio
      exact_mod_cast this
    have h5 : J ≤ d * J := le_mul_of_one_le_left blo_104 exists_normalized_moment_derivative
    linarith
  have h_le_3171 : C ≤ max (max C C') 0 := (le_max_left C C').trans (le_max_left _ 0)
  exact h_loc_21646 F hd J c (Sum.elim t fun j => (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i => match i with
      | .inl i => by
        change ht (t i) ≤ _
        rw [← scaled_root_bound i]
        exact (wed_100 _).trans (hle _ h_le_3171)
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (theta_pos_1.trans (hle _ h_le_3171)) hD0 h_ne_zero_699
    (fun f h0 => h_loc_4475 _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i => by rw [hz (b' w) i]; exact (hb w).2 i)
    (fun w i => by rw [hz (a' w) i]; exact (ha w).2 i) h_loc_11950

end w_arith.V.EffectiveForm_1.FiniteIndexData
