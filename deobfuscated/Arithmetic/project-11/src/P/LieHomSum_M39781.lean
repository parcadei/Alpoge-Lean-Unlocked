import P.LogHeightLeLogBound_M26910
import P.Kappa26_M04381

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField w_arith

def finite_place_weight_ideal {F : Type} [Field F] [NumberField F] {N q : ℕ} (r : ℕ) (T : Finset (FinitePlace F))
    (arithmetic_parameter_bound_3 : FinitePlace F → Fin q) (a : FinitePlace F → Fin N → ℕ) (g : Fin q × Fin N) :
             Ideal (𝓞 F) :=
  ∏ v ∈ T.filter (fun v => arithmetic_parameter_bound_3 v = g.1), v.maximalIdeal.asIdeal ^ (a v g.2 / r)

theorem floor_division_lower_bound {c m r : ℕ} (a : ℕ) (hc : 0 < c) (hr : r = c * (m + 1)) :
    (1 - 1 / (c : ℝ)) * a - r ≤ ((r - m : ℕ) : ℝ) * (a / r : ℕ) := by
  have hm : m + 1 ≤ r := hr ▸ Nat.le_mul_of_pos_left _ hc
  have h₁ : (a : ℝ) ≤ r * (a / r : ℕ) + r := by
    exact_mod_cast (Nat.div_add_mod a r).symm.trans_le
        (Nat.add_le_add_left (Nat.mod_lt a (by omega)).le _)
  have h₂ : (m : ℝ) * (a / r : ℕ) ≤ 1 / c * a := by
    rw [one_div_mul_eq_div, le_div_iff₀' (by exact_mod_cast hc), ← mul_assoc]
    exact_mod_cast (Nat.mul_le_mul_right _ (hr ▸ Nat.mul_le_mul_left c m.le_succ)).trans
        (Nat.mul_div_le a r)
  rw [Nat.cast_sub (by omega)]
  linarith

theorem lie_hom_sum {F ι : Type} [Field F] [NumberField F] (s : Finset ι) (x : ι → 𝓞 F) :
    translated_modular_norm.lie_hom_of_commutator (∏ i ∈ s, x i) ≤ ∑ i ∈ s, translated_modular_norm.lie_hom_of_commutator (x i) := by
  refine (log_height_le_log_bound _ (∏ i ∈ s, max 1 (house (x i : F)))
    (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ =>
        le_max_left _ _)
    fun φ => ?_).trans_eq (Real.log_prod fun _ _ => by positivity)
  simp only [RingOfIntegers.coe_eq_algebraMap, map_prod, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
    (norm_embedding_le_house _ φ).trans (le_max_right _ _)

theorem le_initial_kappa (N q d t : ℕ) (hN : 2 ≤ N) (hq : 1 ≤ q) (hd : 1 ≤ d) :
    6 * N * (d + 2) * fueter_polya_count N q t + 1 ≤ initial_kappa_bound N q d t ∧ 3 + 6 * N * lie_representation_prod N q t * d ≤ initial_kappa_bound N q d t := by
  have hr : 0 < lie_representation_prod N q t := by unfold lie_representation_prod; positivity
  have hl : 1 ≤ kappa9_1 N q t := by
    show 0 < _
    unfold kappa9_1
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by unfold kappa8_1; omega))
        (by omega)
  have h4 : 2 ≤ packing_scale N q t := hN.trans (Nat.le_mul_of_pos_left N hq)
  have hgs : pairing_count N q t = kappa9_1 N q t * N * lie_representation_prod N q t := rfl
  have hw : pairing_count N q t * packing_scale N q t * (8 * d * N + 8) + 4 * N + 4 ≤ initial_kappa_bound N q d t := by
    unfold initial_kappa_bound; omega
  constructor
  · have hG : 2 * fueter_polya_count N q t ≤ pairing_count N q t :=
      calc _ ≤ N * (lie_representation_prod N q t * kappa9_1 N q t) := Nat.mul_le_mul hN
            (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
        _ = _ := by rw [hgs]; ring
    have : 6 * N * (d + 2) * fueter_polya_count N q t ≤ pairing_count N q t * packing_scale N q t * (8 * d * N + 8) :=
      calc _ = 2 * fueter_polya_count N q t * (3 * N * (d + 2)) := by ring
        _ ≤ pairing_count N q t * (2 * (8 * d * N + 8)) := Nat.mul_le_mul hG (by nlinarith)
        _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4)).trans_eq (mul_assoc _ _ _).symm
    omega
  · have hA : 6 * N * lie_representation_prod N q t * d ≤ N * lie_representation_prod N q t * (8 * d * N) := by
      have h0 : 6 * (N * lie_representation_prod N q t * d) ≤ (8 * N) * (N * lie_representation_prod N q t * d) :=
          Nat.mul_le_mul_right _ (by omega)
      calc 6 * N * lie_representation_prod N q t * d = 6 * (N * lie_representation_prod N q t * d) := by ring
        _ ≤ (8 * N) * (N * lie_representation_prod N q t * d) := h0
        _ = N * lie_representation_prod N q t * (8 * d * N) := by ring
    have hB : 1 ≤ N * lie_representation_prod N q t := Nat.mul_pos (by omega) hr
    have hln : 1 ≤ kappa9_1 N q t * packing_scale N q t := Nat.mul_pos hl (by omega)
    have : 3 + 6 * N * lie_representation_prod N q t * d ≤ pairing_count N q t * packing_scale N q t * (8 * d * N + 8) := by
      calc 3 + 6 * N * lie_representation_prod N q t * d ≤ N * lie_representation_prod N q t * (8 * d * N) + N * lie_representation_prod N q t * 8 := by omega
        _ = N * lie_representation_prod N q t * (8 * d * N + 8) := by ring
        _ ≤ (kappa9_1 N q t * packing_scale N q t) * (N * lie_representation_prod N q t * (8 * d * N + 8)) :=
            Nat.le_mul_of_pos_left _ hln
        _ = pairing_count N q t * packing_scale N q t * (8 * d * N + 8) := by rw [hgs]; ring
    omega

theorem independence_of_finite_set_bound (h_loc_17076 : packing_density_condition) : fueter_polya_bound_condition_1 kappa26_1 := by
  classical
  intro N q d t u hN F _ _ hd B _hB T arithmetic_parameter_bound_3 y _hy a J h_arg_6537 h_arg_933 h_arg_10020 h_loc_11950 com_102 h_arg_8288 blo_104 h_loc_6340
  replace h_loc_6340 := PLift.up h_loc_6340
  have hN1 : 1 ≤ N := by omega
  have exists_normalized_moment_derivative : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast exists_normalized_moment_derivative
  have h_loc_19003 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have card : Fintype.card (Fin q × Fin N) = packing_scale N q t := by simp [packing_scale]
  obtain ⟨v₀⟩ := finite_place_nonempty (F := F)
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact (arithmetic_parameter_bound_3 v₀).elim0)
  have h_loc_86 : ∀ v : FinitePlace F, (1 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hlg : ∀ v : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := fun v =>
    Real.log_nonneg (h_loc_86 v).le
  have h_loc_17169 : ∀ g, (Ideal.absNorm (finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g) : ℝ) =
      ∏ v ∈ T.filter (fun v => arithmetic_parameter_bound_3 v = g.1), (Ideal.absNorm v.maximalIdeal.asIdeal :
          ℝ) ^ (a v g.2 / lie_representation_prod N q t) := by
    intro g
    simp only [finite_place_weight_ideal, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  have h_loc_15983 : ∀ g, (0 : ℝ) < Ideal.absNorm (finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g) := by
    intro g
    rw [h_loc_17169]
    exact Finset.prod_pos fun v _ => pow_pos (by linarith [h_loc_86 v]) _
  have h_loc_7686 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g) := by
    intro g
    have h : 0 < Ideal.absNorm (finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g) := by exact_mod_cast h_loc_15983 g
    exact_mod_cast h
  have h_ne_zero_747 : ∀ g, finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g ≠ ⊥ := by
    intro g h
    have h1 := h_loc_15983 g
    rw [h, Ideal.absNorm_bot] at h1
    simp at h1
  have h_le_8668 : ∀ g, Real.log (Ideal.absNorm (finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g)) =
      ∑ v ∈ T.filter (fun v => arithmetic_parameter_bound_3 v = g.1),
      ((a v g.2 / lie_representation_prod N q t : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro g
    rw [h_loc_17169, Real.log_prod (fun v _ => (pow_pos (by linarith [h_loc_86 v]) _).ne')]
    exact Finset.sum_congr rfl fun v _ => Real.log_pow _ _
  have h_mem_2128 : ∑ g, Real.log (Ideal.absNorm (finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g)) = ∑ v ∈ T,
      ((∑ i, a v i / lie_representation_prod N q t : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    simp_rw [h_le_8668, Nat.cast_sum, Finset.sum_mul]
    rw [Fintype.sum_prod_type_right, Finset.sum_comm (s := T)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_fiberwise T arithmetic_parameter_bound_3 fun v =>
      ((a v i / lie_representation_prod N q t : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)
  have h_loc_1684 : ∑ g, Real.log (Ideal.absNorm (finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g)) ≤ 6 * (d : ℝ) * N * J :=
    h_mem_2128.trans_le (le_trans (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (Finset.sum_le_sum fun i _ => Nat.div_le_self _ _)) (hlg v)) h_loc_11950)
  have h_le_6076 : ∀ g, Real.log (Ideal.absNorm (finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g)) ≤
      6 * (d : ℝ) * N * J := fun g =>
    (Finset.single_le_sum (fun g' _ => Real.log_nonneg (h_loc_7686 g')) (Finset.mem_univ g)).trans h_loc_1684
  have hdisc : (0 : ℝ) ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have h_le_483 : 1 ≤ integral_matrix_family_height B := le_max_left _ _
  have h_le_2099 : 0 ≤ Real.log (integral_matrix_family_height B) := Real.log_nonneg h_le_483
  have hH : packing_matrix_height B = 1 + Real.log |(discr F : ℝ)| + Real.log (integral_matrix_family_height B) := rfl
  have hle_101 : 1 ≤ packing_matrix_height B := by rw [hH]; linarith
  have hS0 : 0 ≤ number_field_degree_constant F d := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_loc_3168 : number_field_degree_constant F d ≤ kappa3_1 d * packing_matrix_height B :=
    mul_le_mul_of_nonneg_left (by rw [hH]; linarith) (Nat.cast_nonneg _)
  have h_loc_16021 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (by linarith)) blo_104
  have hle_103 : ∀ X Y : ℕ, X ≤ 2 + packing_scale N q t * d + (d + 2) * pairing_count N q t * packing_scale N q t +
      pairing_count N q t * packing_scale N q t * d + packing_scale N q t + lie_representation_prod N q t * packing_scale N q t * d + lie_representation_prod N q t * d →
      Y ≤ N + 1 → kappa3_1 d * X + Y ≤ kappa26_1 N q d t u := by
    intro X Y hX hY
    unfold kappa26_1
    have := Nat.mul_le_mul_left (kappa3_1 d) hX
    omega
  have h_loc_11949 : ∀ X Y : ℕ, kappa3_1 d * X + Y ≤ kappa26_1 N q d t u →
      (X : ℝ) * number_field_degree_constant F d + Y * packing_matrix_height B ≤ (kappa26_1 N q d t u : ℝ) * packing_matrix_height B := by
    intro X Y h
    have h1 : ((kappa3_1 d * X + Y : ℕ) : ℝ) * packing_matrix_height B ≤ (kappa26_1 N q d t u : ℝ) * packing_matrix_height B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
    have h2 : (X : ℝ) * number_field_degree_constant F d ≤ X * (kappa3_1 d * packing_matrix_height B) :=
        mul_le_mul_of_nonneg_left h_loc_3168 (Nat.cast_nonneg _)
    push_cast at h1
    linarith
  have h_loc_4021 : number_field_degree_constant F d ≤ J := by
    have h := h_loc_11949 1 0 (hle_103 1 0 (by omega) (by omega))
    push_cast at h
    linarith

  have hsg : ∀ g, ∃ x ∈ finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g, x ≠ 0 ∧ ∀ w : InfinitePlace F,
      w (x : F) ≤ Real.exp (number_field_degree_constant F d) * (Ideal.absNorm (finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g) :
          ℝ) ^ ((1 : ℝ) / d) :=
    fun g => ideal_measure_property d F hd (finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g) (h_ne_zero_747 g)
  choose eva_110 h_loc_11646 h_ne_zero_268 h_arg_13100 using hsg
  have h_exists_199 : ∀ g, ∃ m : Ideal (𝓞 F), Ideal.span {eva_110 g} = finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g * m :=
      fun g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g)).mpr
        (h_loc_11646 g))
  choose m hm using h_exists_199
  have rational_matrix_bound_base_ne_zero : ∀ g, m g ≠ ⊥ := by
    intro g h
    have h1 := hm g
    rw [h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at h1
    exact h_ne_zero_268 g h1
  have h_loc_4948 : ∀ g, 0 < Ideal.absNorm (m g) := fun g =>
    Nat.pos_of_ne_zero fun h => rational_matrix_bound_base_ne_zero g (Ideal.absNorm_eq_zero_iff.mp h)
  have h_loc_22901 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (m g) := fun g => by exact_mod_cast h_loc_4948 g
  obtain ⟨M, h_arg_5284⟩ : ∃ M : ℤ, M = ∏ g, (Ideal.absNorm (m g) : ℤ) := ⟨_, rfl⟩
  have h_lt_529 : 0 < M := by
    rw [h_arg_5284]
    exact Finset.prod_pos fun g _ => by exact_mod_cast h_loc_4948 g
  have h_loc_9594 : ∀ g, m g ∣ Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} := fun g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (m g)).mpr
        (by simpa using Ideal.absNorm_mem (m g)))
  have hmM : ∀ g, m g ∣ Ideal.span {(M : 𝓞 F)} := fun g =>
    (h_loc_9594 g).trans (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr
      (Int.cast_dvd_cast _ _ (by rw [h_arg_5284]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ g))))
  have hnorm : ∀ g, |(Algebra.norm ℤ (eva_110 g) : ℝ)| =
      (Ideal.absNorm (finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g) : ℝ) * Ideal.absNorm (m g) := by
    intro g
    have h1 := congrArg Ideal.absNorm (hm g)
    rw [Ideal.absNorm_span_singleton, map_mul] at h1
    have h2 : ((Algebra.norm ℤ (eva_110 g)).natAbs : ℝ) = |(Algebra.norm ℤ (eva_110 g) : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← h2]
    exact_mod_cast h1
  have h_loc_8896 : ∀ g, translated_modular_norm.lie_hom_of_commutator (eva_110 g) ≤ number_field_degree_constant F d + Real.log
      (Ideal.absNorm (finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g)) / d := by
    intro g
    have hR1 : 1 ≤ Real.exp (number_field_degree_constant F d) * (Ideal.absNorm (finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g) :
        ℝ) ^ ((1 : ℝ) / d) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp hS0)
          (Real.one_le_rpow (h_loc_7686 g) (by positivity))
    refine (log_height_le_log_bound (eva_110 g) _ hR1 fun φ => ?_).trans (le_of_eq ?_)
    · rw [← InfinitePlace.apply]
      exact h_arg_13100 g (InfinitePlace.mk φ)
    · rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (h_loc_15983 g) _).ne', Real.log_exp,
        Real.log_rpow (h_loc_15983 g)]
      ring
  have h_le_1292 : ∀ g, translated_modular_norm.lie_hom_of_commutator (eva_110 g) ≤ number_field_degree_constant F d + 6 * N * J := by
    intro g
    have h1 := h_loc_8896 g
    have h2 : Real.log (Ideal.absNorm (finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g)) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [h_le_6076 g]
    linarith
  have h_le_3788 : ∑ g, translated_modular_norm.lie_hom_of_commutator (eva_110 g) ≤ packing_scale N q t * number_field_degree_constant F d + 6 * N * J := by
    have h1 : (∑ g, Real.log (Ideal.absNorm (finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g))) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [h_loc_1684]
    calc ∑ g, translated_modular_norm.lie_hom_of_commutator (eva_110 g) ≤ ∑ g, (number_field_degree_constant F d + Real.log
          (Ideal.absNorm (finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g)) / d) :=
          Finset.sum_le_sum fun g _ => h_loc_8896 g
      _ = packing_scale N q t * number_field_degree_constant F d + (∑ g, Real.log
          (Ideal.absNorm (finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g))) / d := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card, Finset.sum_div,
            nsmul_eq_mul]
      _ ≤ _ := by linarith
  have h_le_4430 : ∀ g, Real.log (Ideal.absNorm (m g)) ≤ d * number_field_degree_constant F d := by
    intro g
    have h1 := (fueter_polya_integrality_condition_holds d F hd (eva_110 g)).1
    have hpos : 0 < |(Algebra.norm ℤ (eva_110 g) : ℝ)| := by
      rw [hnorm]
      exact mul_pos (h_loc_15983 g) (by linarith [h_loc_22901 g])
    have h2 : Real.log |(Algebra.norm ℤ (eva_110 g) : ℝ)| ≤ w_arith.derivation_finset_prod (Algebra.norm ℤ (eva_110 g)) :=
      Real.log_le_log hpos (le_max_right _ _)
    rw [hnorm, Real.log_mul (h_loc_15983 g).ne' (by linarith [h_loc_22901 g])] at h2
    have h3 := mul_le_mul_of_nonneg_left (h_loc_8896 g) (by positivity : (0 : ℝ) ≤ d)
    have h4 : (d : ℝ) * (number_field_degree_constant F d + Real.log (Ideal.absNorm (finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g)) / d) =
        d * number_field_degree_constant F d + Real.log (Ideal.absNorm (finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g)) := by
      field_simp
    linarith
  have h_le_2254 : Real.log (M : ℝ) ≤ packing_scale N q t * d * number_field_degree_constant F d := by
    have e : Real.log (M : ℝ) = ∑ g, Real.log (Ideal.absNorm (m g)) := by
      rw [h_arg_5284, Int.cast_prod, Real.log_prod]
      · simp
      · intro g _
        exact_mod_cast (h_loc_4948 g).ne'
    rw [e]
    calc ∑ g, Real.log (Ideal.absNorm (m g)) ≤ ∑ _g : Fin q × Fin N, (d : ℝ) * number_field_degree_constant F d :=
          Finset.sum_le_sum fun g _ => h_le_4430 g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]; ring
  have hM1 : (1 : ℝ) ≤ M := by
    have : (1 : ℤ) ≤ M := by omega
    exact_mod_cast this
  have h_loc_21204 : w_arith.derivation_finset_prod M = Real.log M := by
    unfold w_arith.derivation_finset_prod
    rw [abs_of_pos (by linarith), max_eq_right hM1]

  have hrel : ∀ (g : Fin q) (i : Fin N) (b : Fin (N - 1)), ∃ z : 𝓞 F,
      (M : 𝓞 F) ^ lie_representation_prod N q t * ∑ j, B g i j * y b j = eva_110 (g, i) ^ lie_representation_prod N q t * z := by
    intro g i b
    have h_loc_21316 : finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a (g, i) ^ lie_representation_prod N q t ∣ Ideal.span
        {∑ j, B g i j * y b j} := by
      unfold finite_place_weight_ideal
      rw [← Finset.prod_pow]
      simp_rw [← pow_mul]
      apply Finset.prod_dvd_of_coprime
      · intro v _ v' _ h_loc_23247
        exact (Ideal.isCoprime_of_isMaximal fun h =>
          h_loc_23247 ((FinitePlace.maximalIdeal_inj v v').mp
                  (IsDedekindDomain.HeightOneSpectrum.ext h))).pow
      · intro v wed_100
        obtain ⟨h_loc_17048, h_loc_4404⟩ := Finset.mem_filter.mp wed_100
        apply ideal_pow_dvd_span_of_place_le
        have hf : arithmetic_parameter_bound_3 v = g := h_loc_4404
        have h1 := com_102 v h_loc_17048 i b
        rw [hf] at h1
        have h_loc_16350 : matrix_row_evaluation B g i (fun j => ((y b j : 𝓞 F) : F)) =
            ((∑ j, B g i j * y b j : 𝓞 F) : F) := by
          simp only [matrix_row_evaluation, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
        rw [h_loc_16350] at h1
        have pullback_vector_eq : a v i / lie_representation_prod N q t * lie_representation_prod N q t ≤ a v i := Nat.div_mul_le_self _ _
        exact h1.trans (inv_anti₀ (pow_pos (by linarith [h_loc_86 v]) _)
            (pow_le_pow_right₀ (h_loc_86 v).le pullback_vector_eq))
    have h_loc_16235 : m (g, i) ^ lie_representation_prod N q t ∣ Ideal.span {(M : 𝓞 F) ^ lie_representation_prod N q t} := by
      rw [← Ideal.span_singleton_pow]
      exact pow_dvd_pow_of_dvd (hmM (g, i)) _
    have height_ratio_le : Ideal.span {eva_110 (g, i) ^ lie_representation_prod N q t} ∣
        Ideal.span {(M : 𝓞 F) ^ lie_representation_prod N q t * ∑ j, B g i j * y b j} := by
      rw [← Ideal.span_singleton_pow, hm (g, i), mul_pow, ← Ideal.span_singleton_mul_span_singleton,
        mul_comm (finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a (g, i) ^ _)]
      exact mul_dvd_mul h_loc_16235 h_loc_21316
    exact Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp height_ratio_le
  choose analytic_jet_coordinates h_loc_7969 using hrel
  have hW : ∀ v : FinitePlace F, ∃ f, v (((M ^ pairing_count N q t : ℤ) : 𝓞 F) : F) ≤
      v ((∏ f' ∈ Finset.univ.erase f, ∏ i, eva_110 (f', i) ^ fueter_polya_count N q t : 𝓞 F) : F) := by
    intro v
    refine ⟨arithmetic_parameter_bound_3 v, ?_⟩
    rw [← Finset.prod_product' (f := fun f' i => eva_110 (f', i) ^ fueter_polya_count N q t)]
    generalize hs : Finset.univ.erase (arithmetic_parameter_bound_3 v) ×ˢ (Finset.univ : Finset (Fin N)) = s
    have hnot : ¬ (∏ g ∈ s, finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g ^ fueter_polya_count N q t) ≤ v.maximalIdeal.asIdeal := by
      intro hle
      obtain ⟨g, hg, hle'⟩ := (Ideal.IsPrime.prod_le v.maximalIdeal.isPrime).mp hle
      have wed_100 := mem_of_prod_ideal_le v _ _ (Ideal.IsPrime.le_of_pow_le hle')
      exact (Finset.mem_erase.mp (Finset.mem_product.mp (hs ▸ hg)).1).1
          (Finset.mem_filter.mp wed_100).2.symm
    obtain ⟨z, h_loc_11508, h_loc_3506⟩ := SetLike.not_le_iff_exists.mp hnot
    apply place_le_of_mul_mem_span v z _ _ h_loc_3506
    have e1 : ∀ g, Ideal.span {eva_110 g ^ fueter_polya_count N q t} =
        finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g ^ fueter_polya_count N q t * m g ^ fueter_polya_count N q t := by
      intro g
      rw [← Ideal.span_singleton_pow, hm g, mul_pow]
    have height_ratio_le : Ideal.span {∏ g ∈ s, eva_110 g ^ fueter_polya_count N q t} ∣
        (∏ g ∈ s, finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g ^ fueter_polya_count N q t) * Ideal.span
            {((M ^ pairing_count N q t : ℤ) : 𝓞 F)} := by
      rw [← Ideal.prod_span_singleton]
      simp_rw [e1]
      rw [Finset.prod_mul_distrib]
      apply mul_dvd_mul_left
      calc ∏ g ∈ s, m g ^ fueter_polya_count N q t ∣ ∏ g ∈ s,
            Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} ^ pairing_count N q t :=
            Finset.prod_dvd_prod_of_dvd _ _ fun g _ =>
              (pow_dvd_pow_of_dvd (h_loc_9594 g) _).trans (pow_dvd_pow _ (fueter_polya_count_le_pairing_count q t hN1))
        _ ∣ ∏ g, Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} ^ pairing_count N q t :=
            Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
        _ = Ideal.span {((M ^ pairing_count N q t : ℤ) : 𝓞 F)} := by
            rw [Finset.prod_pow, Ideal.prod_span_singleton, Ideal.span_singleton_pow, h_arg_5284]
            push_cast
            rfl
    exact Ideal.dvd_iff_le.mp height_ratio_le (Ideal.mul_mem_mul h_loc_11508 (Ideal.mem_span_singleton_self _))
  obtain ⟨A, h_loc_16862, h_loc_14908⟩ := h_loc_17076 d F hd (Fin q) (fun f => ∏ i, eva_110 (f, i) ^ fueter_polya_count N q t)
      (M ^ pairing_count N q t)
    (fun f => Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h_ne_zero_268 _))
        (pow_ne_zero _ h_lt_529.ne') hW
  have h_le_5895 : ∀ g, 0 ≤ translated_modular_norm.lie_hom_of_commutator (eva_110 g) := fun g => modular_size_nonneg (eva_110 g)
  have hwb := le_initial_kappa N q d t hN hq exists_normalized_moment_derivative
  have h_le_2404 : w_arith.derivation_finset_prod M ≤ (kappa26_1 N q d t u : ℝ) * packing_matrix_height B := by
    have h := h_loc_11949 (packing_scale N q t * d) 0 (hle_103 _ 0 (by omega) (by omega))
    push_cast at h
    rw [h_loc_21204]
    linarith
  have h_le_5318 : ∀ g, translated_modular_norm.lie_hom_of_commutator (eva_110 g) ≤ (8 * (d : ℝ) * N + 8) * J := by
    intro g
    have h1 := h_le_1292 g
    have h2 : (N : ℝ) * J ≤ d * (N * J) := le_mul_of_one_le_left
        (mul_nonneg (by positivity) h_loc_16021) hdR
    have h3 : 0 ≤ (N : ℝ) * J := mul_nonneg (by positivity) h_loc_16021
    linarith
  have h_loc_3475 : ∀ g, translated_modular_norm.lie_hom_of_commutator (A g) ≤ initial_kappa_bound N q d t * J := by
    intro g
    have h1 := h_loc_14908 g
    have hV : ∑ f, translated_modular_norm.lie_hom_of_commutator (∏ i, eva_110 (f, i) ^ fueter_polya_count N q t) ≤
        pairing_count N q t * (packing_scale N q t * number_field_degree_constant F d) + fueter_polya_count N q t * (6 * N * J) :=
      calc _ ≤ ∑ f, ∑ i, (fueter_polya_count N q t : ℝ) * translated_modular_norm.lie_hom_of_commutator (eva_110 (f, i)) := Finset.sum_le_sum fun f _ =>
            (lie_hom_sum _ _).trans (Finset.sum_le_sum fun i _ => modular_size_pow_le _ _)
        _ = fueter_polya_count N q t * ∑ g', translated_modular_norm.lie_hom_of_commutator (eva_110 g') := by rw [Finset.mul_sum, Fintype.sum_prod_type]
        _ ≤ fueter_polya_count N q t * (packing_scale N q t * number_field_degree_constant F d) + fueter_polya_count N q t * (6 * N * J) :=
            (mul_le_mul_of_nonneg_left h_le_3788 (Nat.cast_nonneg _)).trans_eq (mul_add _ _ _)
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (fueter_polya_count_le_pairing_count q t hN1))
            (by positivity)) le_rfl
    have h_loc_17165 := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ).2 (show q ≤ packing_scale N q t from Nat.le_mul_of_pos_right q hN1)) hS0
    have hx : w_arith.derivation_finset_prod (M ^ pairing_count N q t) ≤ pairing_count N q t * (packing_scale N q t * d * number_field_degree_constant F d) := by
      have h_loc_21332 : (1 : ℝ) ≤ ((M ^ pairing_count N q t : ℤ) : ℝ) := by push_cast; exact one_le_pow₀ hM1
      unfold w_arith.derivation_finset_prod
      rw [abs_of_pos (by linarith), max_eq_right h_loc_21332]
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left h_le_2254 (Nat.cast_nonneg _)
    simp only [Fintype.card_fin] at h1
    have h3 := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ (d : ℝ) + 2)
    have h4 := h_loc_11949 ((d + 2) * pairing_count N q t * packing_scale N q t + pairing_count N q t * packing_scale N q t * d + packing_scale N q
        t + 1) 0
      (hle_103 _ 0 (by omega) (by omega))
    push_cast at h4
    have h5 : ((6 * N * (d + 2) * fueter_polya_count N q t + 1 : ℕ) : ℝ) * J ≤ initial_kappa_bound N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.1) h_loc_16021
    push_cast at h5
    linarith
  have h_le_5592 : ∀ g i b, translated_modular_norm.lie_hom_of_commutator (analytic_jet_coordinates g i b) ≤ initial_kappa_bound N q d t * J := by
    intro g i b
    have hhy : ∀ b' j, house ((y b' j : 𝓞 F) : F) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
        fun b' j =>
      (le_max_right _ _).trans ((Real.log_le_iff_le_exp
          (lt_of_lt_of_le one_pos (le_max_left _ _))).mp (h_arg_8288 b' j))
    have h_loc_16671 : ∀ j, house ((B g i j : 𝓞 F) : F) ≤ integral_matrix_family_height B := fun j => by
      unfold integral_matrix_family_height
      refine le_max_of_le_right ?_
      refine le_ciSup_of_le (Set.finite_range fun f' : Fin q => ⨆ i' : Fin N, ⨆ j' : Fin N,
        house ((B f' i' j' : 𝓞 F) : F)).bddAbove g ?_
      refine le_ciSup_of_le (Set.finite_range fun i' : Fin N => ⨆ j' : Fin N,
        house ((B g i' j' : 𝓞 F) : F)).bddAbove i ?_
      exact le_ciSup (Set.finite_range fun j' : Fin N => house ((B g i j' : 𝓞 F) : F)).bddAbove j
    have h_loc_425 : house (((∑ j, B g i j * y b j : 𝓞 F)) : F) ≤
        N * (integral_matrix_family_height B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) := by
      simp only [map_sum, map_mul]
      refine (house_sum_le_sum_house _ _).trans ?_
      calc ∑ j, house (algebraMap (𝓞 F) F (B g i j) * algebraMap (𝓞 F) F (y b j)) ≤
            ∑ _j : Fin N, integral_matrix_family_height B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
            Finset.sum_le_sum fun j _ => (house_mul_le _ _).trans
              (mul_le_mul (h_loc_16671 j) (hhy b j) (house_nonneg _) (by linarith))
        _ = _ := by simp
    set c0 := Real.exp (-(((d : ℝ) - 1) * translated_modular_norm.lie_hom_of_commutator (eva_110 (g, i)))) with hc0
    have h_lt_1126 : 0 < c0 := Real.exp_pos _
    have h_loc_1383 := (fueter_polya_integrality_condition_holds d F hd (eva_110 (g, i))).2 (h_ne_zero_268 (g, i))
    set Q := (M : ℝ) ^ lie_representation_prod N q t * (N * (integral_matrix_family_height B * Real.exp
        ((1 + 1 / (8 * (N : ℝ))) * J))) with hQ
    set E := Real.exp (lie_representation_prod N q t * (((d : ℝ) - 1) * translated_modular_norm.lie_hom_of_commutator (eva_110 (g, i)))) with hE
    have h_loc_15537 : c0 ^ lie_representation_prod N q t * E = 1 := by
      rw [hc0, hE, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]
      ring
    have h_loc_3705 : 1 ≤ Q := by
      rw [hQ]
      have e1 : (1 : ℝ) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := Real.one_le_exp (by positivity)
      have e2 : (1 : ℝ) ≤ integral_matrix_family_height B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
          one_le_mul_of_one_le_of_one_le h_le_483 e1
      have spe_100 : (1 : ℝ) ≤ N * (integral_matrix_family_height B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) :=
        one_le_mul_of_one_le_of_one_le (by linarith) e2
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) spe_100
    have number_field_polynomial_4 : 1 ≤ E := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (by linarith) (h_le_5895 (g, i))))
    have h_loc_10227 : ∀ φ : F →+* ℂ, ‖φ ((analytic_jet_coordinates g i b : 𝓞 F) : F)‖ ≤ Q * E := by
      intro φ
      have hw : c0 ≤ ‖φ ((eva_110 (g, i) : 𝓞 F) : F)‖ := by
        have h := h_loc_1383 (InfinitePlace.mk φ)
        rw [InfinitePlace.apply] at h
        have hpos : 0 < ‖φ ((eva_110 (g, i) : 𝓞 F) : F)‖ :=
          norm_pos_iff.mpr ((map_ne_zero φ).mpr
              ((RingOfIntegers.coe_ne_zero_iff).mpr (h_ne_zero_268 (g, i))))
        calc c0 ≤ Real.exp (Real.log ‖φ ((eva_110 (g, i) : 𝓞 F) : F)‖) := Real.exp_le_exp.mpr h
          _ = _ := Real.exp_log hpos
      have h_loc_20454 : ((M : ℤ) : F) ^ lie_representation_prod N q t * ((∑ j, B g i j * y b j : 𝓞 F) : F) =
          ((eva_110 (g, i) : 𝓞 F) : F) ^ lie_representation_prod N q t * ((analytic_jet_coordinates g i b : 𝓞 F) : F) := by
        have := congrArg (algebraMap (𝓞 F) F) (h_loc_7969 g i b)
        simpa only [map_mul, map_pow, map_intCast] using this
      have hn := congrArg (fun z : F => ‖φ z‖) h_loc_20454
      simp only [map_mul, map_pow, map_intCast, norm_mul, norm_pow, Complex.norm_intCast] at hn
      have hL := norm_embedding_le_house (((∑ j, B g i j * y b j : 𝓞 F)) : F) φ
      have hce : c0 ^ lie_representation_prod N q t ≤ ‖φ ((eva_110 (g, i) : 𝓞 F) : F)‖ ^ lie_representation_prod N q t :=
        pow_le_pow_left₀ h_lt_1126.le hw _
      have h_loc_17187 : |(M : ℝ)| = M := abs_of_pos (by linarith)
      rw [h_loc_17187] at hn
      have h_loc_7254 := norm_nonneg (φ ((analytic_jet_coordinates g i b : 𝓞 F) : F))
      have hQ' : ‖φ ((analytic_jet_coordinates g i b : 𝓞 F) : F)‖ * c0 ^ lie_representation_prod N q t ≤ Q := by
        rw [hQ]
        calc ‖φ ((analytic_jet_coordinates g i b : 𝓞 F) : F)‖ * c0 ^ lie_representation_prod N q t ≤
              ‖φ ((analytic_jet_coordinates g i b : 𝓞 F) : F)‖ * ‖φ ((eva_110 (g, i) : 𝓞 F) : F)‖ ^ lie_representation_prod N q t :=
              mul_le_mul_of_nonneg_left hce h_loc_7254
          _ = (M : ℝ) ^ lie_representation_prod N q t * ‖φ (((∑ j, B g i j * y b j : 𝓞 F)) : F)‖ := by rw [hn]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hL.trans h_loc_425) (pow_nonneg (by linarith) _)
      calc ‖φ ((analytic_jet_coordinates g i b : 𝓞 F) : F)‖ = ‖φ ((analytic_jet_coordinates g i b : 𝓞 F) : F)‖ * (c0 ^ lie_representation_prod N q t * E) := by
            rw [h_loc_15537, mul_one]
        _ = (‖φ ((analytic_jet_coordinates g i b : 𝓞 F) : F)‖ * c0 ^ lie_representation_prod N q t) * E := by ring
        _ ≤ Q * E := mul_le_mul_of_nonneg_right hQ' (by linarith)
    have exh_100 := log_height_le_log_bound (analytic_jet_coordinates g i b) (Q * E)
        (one_le_mul_of_one_le_of_one_le h_loc_3705 number_field_polynomial_4) h_loc_10227
    have h_loc_282 : Real.log (Q * E) = lie_representation_prod N q t * Real.log M + (Real.log N + (Real.log (integral_matrix_family_height B) +
        (1 + 1 / (8 * (N : ℝ))) * J)) + lie_representation_prod N q t * (((d : ℝ) - 1) * translated_modular_norm.lie_hom_of_commutator (eva_110 (g, i))) := by
      have hMr : (0 : ℝ) < (M : ℝ) ^ lie_representation_prod N q t := pow_pos (by linarith) _
      have hBe : (0 : ℝ) < integral_matrix_family_height B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
          mul_pos (by linarith) (Real.exp_pos _)
      have h_loc_328 : (0 : ℝ) < N * (integral_matrix_family_height B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) :=
          mul_pos (by linarith) hBe
      rw [hQ, hE, Real.log_mul (mul_pos hMr h_loc_328).ne' (Real.exp_pos _).ne',
          Real.log_mul hMr.ne' h_loc_328.ne',
        Real.log_pow, Real.log_mul (ne_of_gt (by linarith)) hBe.ne',
            Real.log_mul (ne_of_gt (by linarith)) (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp]
    rw [h_loc_282] at exh_100
    have shifted_commutator_sandwich_eq_zero : (lie_representation_prod N q t : ℝ) * Real.log M ≤ lie_representation_prod N q t * (packing_scale N q t * d * number_field_degree_constant F d) :=
      mul_le_mul_of_nonneg_left h_le_2254 (Nat.cast_nonneg _)
    have mul_106 : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : Real.log (integral_matrix_family_height B) ≤ packing_matrix_height B := by rw [hH]; linarith
    have scaled_product_le_scaled_sq : (1 / (8 * (N : ℝ))) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h_loc_677 := mul_le_mul_of_nonneg_right scaled_product_le_scaled_sq h_loc_16021
    have connected_invariant_open_comparison : (1 + 1 / (8 * (N : ℝ))) * J ≤ 2 * J := by linarith
    have card_orthogonal_set_le : ((d : ℝ) - 1) * translated_modular_norm.lie_hom_of_commutator (eva_110 (g, i)) ≤ d * (number_field_degree_constant F d + 6 * N * J) :=
      mul_le_mul (by linarith) (h_le_1292 (g, i)) (h_le_5895 (g, i)) (by positivity)
    have differential_generating_system_seven := mul_le_mul_of_nonneg_left card_orthogonal_set_le (Nat.cast_nonneg (lie_representation_prod N q t))
    have differential_generating_system_2 : (N : ℝ) ≤ N * packing_matrix_height B := le_mul_of_one_le_right (by positivity) hle_101
    have h4 := h_loc_11949 (lie_representation_prod N q t * packing_scale N q t * d + lie_representation_prod N q t * d) (N + 1)
        (hle_103 _ _ (by omega) (by omega))
    push_cast at h4
    have h5 : ((3 + 6 * N * lie_representation_prod N q t * d : ℕ) : ℝ) * J ≤ initial_kappa_bound N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.2) h_loc_16021
    push_cast at h5
    linarith

  have h_loc_4271 : (kappa9_1 N q t : ℝ) * finite_place_weight_sum T a - kappa9_1 N q t * d * J / (4 * ((t : ℝ) + 1)) -
      6 * d * N * kappa8_1 N q * J ≤ ∑ g, (fueter_polya_count N q t : ℝ) * Real.log |(Algebra.norm ℤ (eva_110 g) : ℝ)| := by
    have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hl : (0 : ℝ) ≤ kappa9_1 N q t := Nat.cast_nonneg _
    have hT : Real.log (finite_place_finset_weight T) = ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      Real.log_prod fun v _ => (one_pos.trans (h_loc_86 v)).ne'
    have h1 : (1 - 1 / (48 * N * (t + 1))) * finite_place_family_weight T a - N * lie_representation_prod N q t * Real.log (finite_place_finset_weight T) ≤
        ((lie_representation_prod N q t - packing_count N q t : ℕ) : ℝ) * ∑ g,
            Real.log (Ideal.absNorm (finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g)) := by
      rw [h_mem_2128, hT, finite_place_family_weight, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← sub_mul, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum,
          Finset.mul_sum]
      refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ =>
        floor_division_lower_bound (c := 48 * N * (t + 1)) (a v i) (by positivity)
            (by unfold lie_representation_prod; ring))) (hlg v)
      simp [Finset.sum_sub_distrib]
    have h2 : finite_place_weight_sum T a ≤ finite_place_family_weight T a := Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) (hlg v)
    have h3 : 1 / (48 * N * (t + 1)) * finite_place_family_weight T a ≤ d * J / (8 * (t + 1)) :=
      (mul_le_mul_of_nonneg_left h_loc_11950 (by positivity)).trans_eq (by field_simp; ring)
    have h4 : N * lie_representation_prod N q t * Real.log (finite_place_finset_weight T) ≤ d * J / (8 * (t + 1)) := by
      have h := h_loc_6340.down
      simp only [packing_count_1, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h
      rw [le_div_iff₀ (by positivity)]
      linarith only [h, le_mul_of_one_le_left h_loc_16021 hdR]
    have h5 : ∑ g, Real.log (Ideal.absNorm (finite_place_weight_ideal (lie_representation_prod N q t) T arithmetic_parameter_bound_3 a g)) ≤
        ∑ g, Real.log |(Algebra.norm ℤ (eva_110 g) : ℝ)| := Finset.sum_le_sum fun g _ => by
      rw [hnorm]
      exact Real.log_le_log (h_loc_15983 g) (le_mul_of_one_le_right (h_loc_15983 g).le (h_loc_22901 g))
    calc _ ≤ kappa9_1 N q t * (finite_place_weight_sum T a - 2 * (d * J / (8 * (t + 1)))) :=
          (sub_le_self _ (by positivity)).trans_eq (by field_simp; ring)
      _ ≤ kappa9_1 N q t * (((lie_representation_prod N q t - packing_count N q t : ℕ) : ℝ) * ∑ g,
          Real.log |(Algebra.norm ℤ (eva_110 g) : ℝ)|) :=
          mul_le_mul_of_nonneg_left (le_trans (by linarith only [h2, h3, h4])
            (h1.trans (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)))) hl
      _ = _ := by rw [← Finset.mul_sum, fueter_polya_count, Nat.cast_mul]; ring
  refine ⟨eva_110, fun x => analytic_jet_coordinates x.1 x.2.1 x.2.2, A, M, ?_⟩
  exact
    { modulus_ne_zero_1 := h_lt_529.ne'
      lower_bound_eq_1 := h_le_2404
      window_unit_ne_zero := h_ne_zero_268
      local_family_eq := fun g i b => h_loc_7969 g i b
      dedekind_identity := by
        have h := h_loc_16862
        push_cast at h
        exact h
      upper_bound_eq := h_le_5318
      restricted_bound_eq := fun x => h_le_5592 x.1 x.2.1 x.2.2
      local_data_eq := h_loc_3475
      local_exponent_sum_sub_correction := h_loc_4271 }

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
