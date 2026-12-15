import P.LogHeightLeLogBound_M26910
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField w_arith

theorem independence_bound_of_finite_sets (h_loc_17076 : packing_density_condition) (hTS : packing_injectivity_condition) : packing_constant_bound kappa26_1 := by
  classical
  intro N q d t u hN F _ _ hd B _hB T arithmetic_parameter_bound_3 y _hy a J h_arg_6537 polynomial_differentiation h_arg_10020 h_loc_11950 com_102 h_arg_8288 blo_104
  have hN1 : 1 ≤ N := by omega
  have exists_normalized_moment_derivative : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast exists_normalized_moment_derivative
  have h_loc_19003 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have rea_104 : 2 ≤ kappa4_1 N t := two_le_kappa_four hN1
  obtain ⟨v₀⟩ := finite_place_nonempty (F := F)
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact (arithmetic_parameter_bound_3 v₀).elim0)
  have h_loc_86 : ∀ v : FinitePlace F, (1 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hlg : ∀ v : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := fun v =>
    Real.log_nonneg (h_loc_86 v).le
  have h_loc_17169 : ∀ g, (Ideal.absNorm (finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a g) : ℝ) =
      ∏ v ∈ T.filter (fun v => finite_place_label N q t hN1 arithmetic_parameter_bound_3 a v = g), (Ideal.absNorm
          v.maximalIdeal.asIdeal : ℝ) ^ packing_index (kappa4_1 N t) (a v) := by
    intro g
    simp only [finite_place_ideal_1, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  have h_loc_15983 : ∀ g, (0 : ℝ) < Ideal.absNorm (finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a g) := by
    intro g
    rw [h_loc_17169]
    exact Finset.prod_pos fun v _ => pow_pos (by linarith [h_loc_86 v]) _
  have h_loc_7686 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a g) := by
    intro g
    have h : 0 < Ideal.absNorm (finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a g) := by exact_mod_cast h_loc_15983 g
    exact_mod_cast h
  have h_ne_zero_747 : ∀ g, finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a g ≠ ⊥ := by
    intro g h
    have h1 := h_loc_15983 g
    rw [h, Ideal.absNorm_bot] at h1
    simp at h1
  have h_le_8668 : ∀ g, Real.log (Ideal.absNorm (finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a g)) = ∑ v ∈ T.filter (fun
      v => finite_place_label N q t hN1 arithmetic_parameter_bound_3 a v = g),
      (packing_index (kappa4_1 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro g
    rw [h_loc_17169, Real.log_prod (fun v _ => (pow_pos (by linarith [h_loc_86 v]) _).ne')]
    exact Finset.sum_congr rfl fun v _ => Real.log_pow _ _
  have h_mem_1543 : ∀ v ∈ T, (packing_index (kappa4_1 N t) (a v) : ℝ) ≤ ((∑ i, a v i : ℕ) : ℝ) := fun v wed_100 => by
    have h2 := polynomial_differentiation v wed_100
    exact_mod_cast (packing_coordinate_and_index_bounds N (kappa4_1 N t) (a v) rea_104).2.2.2 (by omega)
  have h_loc_1684 : ∑ g, Real.log (Ideal.absNorm (finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a g)) ≤ 6 * (d :
      ℝ) * N * J := by
    calc ∑ g, Real.log (Ideal.absNorm (finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a g)) = ∑ v ∈ T,
          (packing_index (kappa4_1 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
          simp_rw [h_le_8668]
          exact Finset.sum_fiberwise T (finite_place_label N q t hN1 arithmetic_parameter_bound_3 a) _
      _ ≤ finite_place_family_weight T a := Finset.sum_le_sum fun v wed_100 => mul_le_mul_of_nonneg_right (h_mem_1543 v wed_100) (hlg
          v)
      _ ≤ _ := h_loc_11950
  have h_le_6076 : ∀ g, Real.log (Ideal.absNorm (finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a g)) ≤ 6 * (d :
      ℝ) * N * J := fun g =>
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
  have hle_103 : ∀ X Y : ℕ, X ≤ 2 + kappa20_1 N q t * d + (d + 2) * kappa15_1 N q t * kappa20_1 N q t +
      kappa15_1 N q t * kappa20_1 N q t * d + kappa20_1 N q t + kappa5_1 N t * kappa20_1 N q t * d + kappa5_1 N t * d →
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
    have h2 : (X : ℝ) * number_field_degree_constant F d ≤ X * (kappa3_1 d * packing_matrix_height B) := mul_le_mul_of_nonneg_left h_loc_3168
        (Nat.cast_nonneg _)
    push_cast at h1
    linarith
  have h_loc_4021 : number_field_degree_constant F d ≤ J := by
    have h := h_loc_11949 1 0 (hle_103 1 0 (by omega) (by omega))
    push_cast at h
    linarith

  have hsg : ∀ g, ∃ x ∈ finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a g, x ≠ 0 ∧ ∀ w : InfinitePlace F,
      w (x : F) ≤ Real.exp (number_field_degree_constant F d) * (Ideal.absNorm (finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a g) : ℝ) ^ ((1
          : ℝ) / d) :=
    fun g => ideal_measure_property d F hd (finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a g) (h_ne_zero_747 g)
  choose eva_110 h_loc_11646 h_ne_zero_268 h_arg_13100 using hsg
  have h_exists_199 : ∀ g, ∃ m : Ideal (𝓞 F), Ideal.span {eva_110 g} = finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a g * m := fun
      g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a g)).mpr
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
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (m g)).mpr (by
        simpa using Ideal.absNorm_mem (m g)))
  have hmM : ∀ g, m g ∣ Ideal.span {(M : 𝓞 F)} := fun g =>
    (h_loc_9594 g).trans (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr
      (Int.cast_dvd_cast _ _ (by rw [h_arg_5284]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ g))))
  have hnorm : ∀ g, |(Algebra.norm ℤ (eva_110 g) : ℝ)| = (Ideal.absNorm (finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a g)
      : ℝ) * Ideal.absNorm (m g) := by
    intro g
    have h1 := congrArg Ideal.absNorm (hm g)
    rw [Ideal.absNorm_span_singleton, map_mul] at h1
    have h2 : ((Algebra.norm ℤ (eva_110 g)).natAbs : ℝ) = |(Algebra.norm ℤ (eva_110 g) : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← h2]
    exact_mod_cast h1
  have h_loc_8896 : ∀ g, translated_modular_norm.lie_hom_of_commutator (eva_110 g) ≤ number_field_degree_constant F d + Real.log (Ideal.absNorm (finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a
      g)) / d := by
    intro g
    have hR1 : 1 ≤ Real.exp (number_field_degree_constant F d) * (Ideal.absNorm (finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a g) : ℝ) ^ ((1
        : ℝ) / d) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp hS0) (Real.one_le_rpow (h_loc_7686 g) (by
          positivity))
    refine (log_height_le_log_bound (eva_110 g) _ hR1 fun φ => ?_).trans (le_of_eq ?_)
    · rw [← InfinitePlace.apply]
      exact h_arg_13100 g (InfinitePlace.mk φ)
    · rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (h_loc_15983 g) _).ne', Real.log_exp,
        Real.log_rpow (h_loc_15983 g)]
      ring
  have h_le_1292 : ∀ g, translated_modular_norm.lie_hom_of_commutator (eva_110 g) ≤ number_field_degree_constant F d + 6 * N * J := by
    intro g
    have h1 := h_loc_8896 g
    have h2 : Real.log (Ideal.absNorm (finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a g)) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [h_le_6076 g]
    linarith
  have h_le_3788 : ∑ g, translated_modular_norm.lie_hom_of_commutator (eva_110 g) ≤ kappa20_1 N q t * number_field_degree_constant F d + 6 * N * J := by
    have h1 : (∑ g, Real.log (Ideal.absNorm (finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a g))) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [h_loc_1684]
    calc ∑ g, translated_modular_norm.lie_hom_of_commutator (eva_110 g) ≤ ∑ g, (number_field_degree_constant F d + Real.log (Ideal.absNorm (finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a
           g)) / d) :=
          Finset.sum_le_sum fun g _ => h_loc_8896 g
      _ = kappa20_1 N q t * number_field_degree_constant F d + (∑ g, Real.log (Ideal.absNorm (finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a
          g))) / d := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_polynomial_index_type,
              Finset.sum_div,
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
    have h4 : (d : ℝ) * (number_field_degree_constant F d + Real.log (Ideal.absNorm (finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a g)) / d) =
        d * number_field_degree_constant F d + Real.log (Ideal.absNorm (finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a g)) := by
      field_simp
    linarith
  have h_le_2254 : Real.log (M : ℝ) ≤ kappa20_1 N q t * d * number_field_degree_constant F d := by
    have e : Real.log (M : ℝ) = ∑ g, Real.log (Ideal.absNorm (m g)) := by
      rw [h_arg_5284, Int.cast_prod, Real.log_prod]
      · simp
      · intro g _
        exact_mod_cast (h_loc_4948 g).ne'
    rw [e]
    calc ∑ g, Real.log (Ideal.absNorm (m g)) ≤ ∑ _g : fin_prod_bounded_multiindex N q (kappa5_1 N t), (d : ℝ) * number_field_degree_constant F d :=
          Finset.sum_le_sum fun g _ => h_le_4430 g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_polynomial_index_type, nsmul_eq_mul]; ring
  have hM1 : (1 : ℝ) ≤ M := by
    have : (1 : ℤ) ≤ M := by omega
    exact_mod_cast this
  have h_loc_21204 : w_arith.derivation_finset_prod M = Real.log M := by
    unfold w_arith.derivation_finset_prod
    rw [abs_of_pos (by linarith), max_eq_right hM1]

  have hrel : ∀ (g : fin_prod_bounded_multiindex N q (kappa5_1 N t)) (i : Fin N) (b : Fin (N - 1)), ∃ z : 𝓞 F,
      (M : 𝓞 F) ^ kappa5_1 N t * ∑ j, B g.1 i j * y b j = eva_110 g ^ (g.2 i : ℕ) * z := by
    intro g i b
    have h_loc_21316 : finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a g ^ (g.2 i : ℕ) ∣ Ideal.span {∑ j, B g.1 i j * y b
        j} := by
      unfold finite_place_ideal_1
      rw [← Finset.prod_pow]
      simp_rw [← pow_mul]
      apply Finset.prod_dvd_of_coprime
      · intro v _ v' _ h_loc_23247
        exact (Ideal.isCoprime_of_isMaximal fun h =>
          h_loc_23247 ((FinitePlace.maximalIdeal_inj v v').mp (IsDedekindDomain.HeightOneSpectrum.ext
                  h))).pow
      · intro v wed_100
        obtain ⟨h_loc_17048, h_loc_4404⟩ := Finset.mem_filter.mp wed_100
        apply ideal_pow_dvd_span_of_place_le
        have hf : arithmetic_parameter_bound_3 v = g.1 := by rw [← h_loc_4404]; rfl
        have he : (g.2 i : ℕ) = packing_coordinate (kappa4_1 N t) (a v) i := by rw [← h_loc_4404]; rfl
        have h1 := com_102 v h_loc_17048 i b
        rw [hf] at h1
        have h_loc_16350 : matrix_row_evaluation B g.1 i (fun j => ((y b j : 𝓞 F) : F)) = ((∑ j, B g.1 i j * y b j : 𝓞
            F) : F) := by
          simp only [matrix_row_evaluation, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
        rw [h_loc_16350] at h1
        have pullback_vector_eq : packing_index (kappa4_1 N t) (a v) * (g.2 i : ℕ) ≤ a v i := by
          rw [he]
          exact Nat.mul_div_le (a v i) _
        exact h1.trans (inv_anti₀ (pow_pos (by linarith [h_loc_86 v]) _) (pow_le_pow_right₀ (h_loc_86 v).le
            pullback_vector_eq))
    have h_loc_16235 : m g ^ (g.2 i : ℕ) ∣ Ideal.span {(M : 𝓞 F) ^ kappa5_1 N t} := by
      rw [← Ideal.span_singleton_pow]
      exact (pow_dvd_pow _ (Fin.is_le (g.2 i))).trans (pow_dvd_pow_of_dvd (hmM g) _)
    have height_ratio_le : Ideal.span {eva_110 g ^ (g.2 i : ℕ)} ∣
        Ideal.span {(M : 𝓞 F) ^ kappa5_1 N t * ∑ j, B g.1 i j * y b j} := by
      rw [← Ideal.span_singleton_pow, hm g, mul_pow, ← Ideal.span_singleton_mul_span_singleton,
        mul_comm (finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a g ^ _)]
      exact mul_dvd_mul h_loc_16235 h_loc_21316
    exact Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp height_ratio_le
  choose analytic_jet_coordinates h_loc_7969 using hrel
  have hW : ∀ v : FinitePlace F, ∃ g, v (((M ^ kappa15_1 N q t : ℤ) : 𝓞 F) : F) ≤
      v ((∏ g' ∈ Finset.univ.erase g, eva_110 g' ^ packing_index_count N q t g' : 𝓞 F) : F) := by
    intro v
    refine ⟨finite_place_label N q t hN1 arithmetic_parameter_bound_3 a v, ?_⟩
    have hnot : ¬ (∏ g' ∈ Finset.univ.erase (finite_place_label N q t hN1 arithmetic_parameter_bound_3 a v), finite_place_ideal_1 N q t hN1 T
        arithmetic_parameter_bound_3 a g' ^ packing_index_count N q t g') ≤
        v.maximalIdeal.asIdeal := by
      intro hle
      obtain ⟨g', hg', hle'⟩ := (Ideal.IsPrime.prod_le v.maximalIdeal.isPrime).mp hle
      have wed_100 := mem_of_prod_ideal_le v (T.filter (fun v' => finite_place_label N q t hN1 arithmetic_parameter_bound_3 a v' =
          g')) (fun v' => packing_index (kappa4_1 N t) (a v'))
        (Ideal.IsPrime.le_of_pow_le hle')
      exact (Finset.mem_erase.mp hg').1 (Finset.mem_filter.mp wed_100).2.symm
    obtain ⟨z, h_loc_11508, h_loc_3506⟩ := SetLike.not_le_iff_exists.mp hnot
    apply place_le_of_mul_mem_span v z _ _ h_loc_3506
    have e1 : ∀ g', Ideal.span {eva_110 g' ^ packing_index_count N q t g'} =
        finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a g' ^ packing_index_count N q t g' * m g' ^ packing_index_count N q t g' := by
      intro g'
      rw [← Ideal.span_singleton_pow, hm g', mul_pow]
    have height_ratio_le : Ideal.span {∏ g' ∈ Finset.univ.erase (finite_place_label N q t hN1 arithmetic_parameter_bound_3 a v), eva_110 g' ^
        packing_index_count N q t g'} ∣
        (∏ g' ∈ Finset.univ.erase (finite_place_label N q t hN1 arithmetic_parameter_bound_3 a v), finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a g' ^
            packing_index_count N q t g') *
          Ideal.span {((M ^ kappa15_1 N q t : ℤ) : 𝓞 F)} := by
      rw [← Ideal.prod_span_singleton]
      simp_rw [e1]
      rw [Finset.prod_mul_distrib]
      apply mul_dvd_mul_left
      calc ∏ g' ∈ Finset.univ.erase (finite_place_label N q t hN1 arithmetic_parameter_bound_3 a v), m g' ^ packing_index_count N q t g'
          ∣ ∏ g' ∈ Finset.univ.erase (finite_place_label N q t hN1 arithmetic_parameter_bound_3 a v), Ideal.span {((Ideal.absNorm
              (m g') : ℤ) : 𝓞 F)} ^ kappa15_1 N q t :=
            Finset.prod_dvd_prod_of_dvd _ _ fun g' _ =>
              (pow_dvd_pow_of_dvd (h_loc_9594 g') _).trans (pow_dvd_pow _ (packing_index_count_le_1 N q t g'))
        _ ∣ ∏ g', Ideal.span {((Ideal.absNorm (m g') : ℤ) : 𝓞 F)} ^ kappa15_1 N q t :=
            Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
        _ = Ideal.span {((M ^ kappa15_1 N q t : ℤ) : 𝓞 F)} := by
            rw [Finset.prod_pow, Ideal.prod_span_singleton, Ideal.span_singleton_pow, h_arg_5284]
            push_cast
            rfl
    exact Ideal.dvd_iff_le.mp height_ratio_le (Ideal.mul_mem_mul h_loc_11508 (Ideal.mem_span_singleton_self _))
  obtain ⟨A, h_loc_16862, h_loc_14908⟩ := h_loc_17076 d F hd (fin_prod_bounded_multiindex N q (kappa5_1 N t)) (fun g => eva_110 g ^ packing_index_count N q t g)
    (M ^ kappa15_1 N q t) (fun g => pow_ne_zero _ (h_ne_zero_268 g)) (pow_ne_zero _ h_lt_529.ne') hW

  have h_le_5895 : ∀ g, 0 ≤ translated_modular_norm.lie_hom_of_commutator (eva_110 g) := fun g => modular_size_nonneg (eva_110 g)
  have hwb := combined_kappa_bounds N q d t hN hq exists_normalized_moment_derivative
  have h_le_2404 : w_arith.derivation_finset_prod M ≤ (kappa26_1 N q d t u : ℝ) * packing_matrix_height B := by
    have h := h_loc_11949 (kappa20_1 N q t * d) 0 (hle_103 _ 0 (by omega) (by omega))
    push_cast at h
    rw [h_loc_21204]
    linarith
  have h_le_5318 : ∀ g, translated_modular_norm.lie_hom_of_commutator (eva_110 g) ≤ (8 * (d : ℝ) * N + 8) * J := by
    intro g
    have h1 := h_le_1292 g
    have h2 : (N : ℝ) * J ≤ d * (N * J) := le_mul_of_one_le_left (mul_nonneg (by positivity)
        h_loc_16021) hdR
    have h3 : 0 ≤ (N : ℝ) * J := mul_nonneg (by positivity) h_loc_16021
    linarith
  have h_loc_3475 : ∀ g, translated_modular_norm.lie_hom_of_commutator (A g) ≤ kappa21_1 N q d t * J := by
    intro g
    have h1 := h_loc_14908 g
    have hV : ∑ g', translated_modular_norm.lie_hom_of_commutator (eva_110 g' ^ packing_index_count N q t g') ≤ kappa15_1 N q t * (kappa20_1 N q t * number_field_degree_constant F d + 6
        * N * J) := by
      calc ∑ g', translated_modular_norm.lie_hom_of_commutator (eva_110 g' ^ packing_index_count N q t g') ≤ ∑ g', (kappa15_1 N q t : ℝ) * translated_modular_norm.lie_hom_of_commutator (eva_110 g') :=
            Finset.sum_le_sum fun g' _ => (modular_size_pow_le _ _).trans
              (mul_le_mul_of_nonneg_right (by exact_mod_cast packing_index_count_le_1 N q t g') (h_le_5895 g'))
        _ = kappa15_1 N q t * ∑ g', translated_modular_norm.lie_hom_of_commutator (eva_110 g') := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left h_le_3788 (Nat.cast_nonneg _)
    have hx : w_arith.derivation_finset_prod (M ^ kappa15_1 N q t) ≤ kappa15_1 N q t * (kappa20_1 N q t * d * number_field_degree_constant F d) := by
      have h_loc_21332 : (1 : ℝ) ≤ ((M ^ kappa15_1 N q t : ℤ) : ℝ) := by push_cast; exact one_le_pow₀ hM1
      unfold w_arith.derivation_finset_prod
      rw [abs_of_pos (by linarith), max_eq_right h_loc_21332]
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left h_le_2254 (Nat.cast_nonneg _)
    simp only [card_polynomial_index_type] at h1
    have h3 := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ (d : ℝ) + 2)
    have h4 := h_loc_11949 ((d + 2) * kappa15_1 N q t * kappa20_1 N q t + kappa15_1 N q t * kappa20_1 N q t * d +
        kappa20_1 N q t + 1) 0
      (hle_103 _ 0 (by omega) (by omega))
    push_cast at h4
    have h5 : ((6 * N * (d + 2) * kappa15_1 N q t + 1 : ℕ) : ℝ) * J ≤ kappa21_1 N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.1) h_loc_16021
    push_cast at h5
    linarith
  have h_le_5592 : ∀ g i b, translated_modular_norm.lie_hom_of_commutator (analytic_jet_coordinates g i b) ≤ kappa21_1 N q d t * J := by
    intro g i b
    have hhy : ∀ b' j, house ((y b' j : 𝓞 F) : F) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) *
        J) := fun b' j =>
      (le_max_right _ _).trans ((Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos
          (le_max_left _ _))).mp (h_arg_8288 b' j))
    have h_loc_16671 : ∀ j, house ((B g.1 i j : 𝓞 F) : F) ≤ integral_matrix_family_height B := fun j => by
      unfold integral_matrix_family_height
      refine le_max_of_le_right ?_
      refine le_ciSup_of_le (Set.finite_range fun f' : Fin q => ⨆ i' : Fin N, ⨆ j' : Fin N,
        house ((B f' i' j' : 𝓞 F) : F)).bddAbove g.1 ?_
      refine le_ciSup_of_le (Set.finite_range fun i' : Fin N => ⨆ j' : Fin N,
        house ((B g.1 i' j' : 𝓞 F) : F)).bddAbove i ?_
      exact le_ciSup (Set.finite_range fun j' : Fin N => house ((B g.1 i j' : 𝓞 F) : F)).bddAbove j
    have h_loc_425 : house (((∑ j, B g.1 i j * y b j : 𝓞 F)) : F) ≤
        N * (integral_matrix_family_height B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) := by
      simp only [map_sum, map_mul]
      refine (house_sum_le_sum_house _ _).trans ?_
      calc ∑ j, house (algebraMap (𝓞 F) F (B g.1 i j) * algebraMap (𝓞 F) F (y b j)) ≤
            ∑ _j : Fin N, integral_matrix_family_height B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
            Finset.sum_le_sum fun j _ => (house_mul_le _ _).trans
              (mul_le_mul (h_loc_16671 j) (hhy b j) (house_nonneg _) (by linarith))
        _ = _ := by simp
    set c0 := Real.exp (-(((d : ℝ) - 1) * translated_modular_norm.lie_hom_of_commutator (eva_110 g))) with hc0
    have h_lt_1126 : 0 < c0 := Real.exp_pos _
    have h_le_3672 : c0 ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [h_le_5895 g])
    have h_loc_1383 := (fueter_polya_integrality_condition_holds d F hd (eva_110 g)).2 (h_ne_zero_268 g)
    set Q := (M : ℝ) ^ kappa5_1 N t * (N * (integral_matrix_family_height B * Real.exp ((1 + 1 / (8 * (N : ℝ))) *
        J))) with hQ
    set E := Real.exp (kappa5_1 N t * (((d : ℝ) - 1) * translated_modular_norm.lie_hom_of_commutator (eva_110 g))) with hE
    have h_loc_15537 : c0 ^ kappa5_1 N t * E = 1 := by
      rw [hc0, hE, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]
      ring
    have h_loc_3705 : 1 ≤ Q := by
      rw [hQ]
      have e1 : (1 : ℝ) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := Real.one_le_exp (by positivity)
      have e2 : (1 : ℝ) ≤ integral_matrix_family_height B * Real.exp ((1 + 1 / (8 * (N : ℝ))) *
          J) := one_le_mul_of_one_le_of_one_le h_le_483 e1
      have spe_100 : (1 : ℝ) ≤ N * (integral_matrix_family_height B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) :=
        one_le_mul_of_one_le_of_one_le (by linarith) e2
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) spe_100
    have number_field_polynomial_4 : 1 ≤ E := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith)
        (h_le_5895 g)))
    have h_loc_10227 : ∀ φ : F →+* ℂ, ‖φ ((analytic_jet_coordinates g i b : 𝓞 F) : F)‖ ≤ Q * E := by
      intro φ
      have hw : c0 ≤ ‖φ ((eva_110 g : 𝓞 F) : F)‖ := by
        have h := h_loc_1383 (InfinitePlace.mk φ)
        rw [InfinitePlace.apply] at h
        have hpos : 0 < ‖φ ((eva_110 g : 𝓞 F) : F)‖ :=
          norm_pos_iff.mpr ((map_ne_zero φ).mpr ((RingOfIntegers.coe_ne_zero_iff).mpr (h_ne_zero_268 g)))
        calc c0 ≤ Real.exp (Real.log ‖φ ((eva_110 g : 𝓞 F) : F)‖) := Real.exp_le_exp.mpr h
          _ = _ := Real.exp_log hpos
      have h_loc_20454 : ((M : ℤ) : F) ^ kappa5_1 N t * ((∑ j, B g.1 i j * y b j : 𝓞 F) : F) =
          ((eva_110 g : 𝓞 F) : F) ^ (g.2 i : ℕ) * ((analytic_jet_coordinates g i b : 𝓞 F) : F) := by
        have := congrArg (algebraMap (𝓞 F) F) (h_loc_7969 g i b)
        simpa only [map_mul, map_pow, map_intCast] using this
      have hn := congrArg (fun z : F => ‖φ z‖) h_loc_20454
      simp only [map_mul, map_pow, map_intCast, norm_mul, norm_pow, Complex.norm_intCast] at hn
      have hL := norm_embedding_le_house (((∑ j, B g.1 i j * y b j : 𝓞 F)) : F) φ
      have hce : c0 ^ kappa5_1 N t ≤ ‖φ ((eva_110 g : 𝓞 F) : F)‖ ^ (g.2 i : ℕ) :=
        (pow_le_pow_of_le_one h_lt_1126.le h_le_3672 (Fin.is_le (g.2 i))).trans (pow_le_pow_left₀ h_lt_1126.le
            hw _)
      have h_loc_17187 : |(M : ℝ)| = M := abs_of_pos (by linarith)
      rw [h_loc_17187] at hn
      have h_loc_7254 := norm_nonneg (φ ((analytic_jet_coordinates g i b : 𝓞 F) : F))
      have hQ' : ‖φ ((analytic_jet_coordinates g i b : 𝓞 F) : F)‖ * c0 ^ kappa5_1 N t ≤ Q := by
        rw [hQ]
        calc ‖φ ((analytic_jet_coordinates g i b : 𝓞 F) : F)‖ * c0 ^ kappa5_1 N t ≤
              ‖φ ((analytic_jet_coordinates g i b : 𝓞 F) : F)‖ * ‖φ ((eva_110 g : 𝓞 F) : F)‖ ^ (g.2 i : ℕ) :=
              mul_le_mul_of_nonneg_left hce h_loc_7254
          _ = (M : ℝ) ^ kappa5_1 N t * ‖φ (((∑ j, B g.1 i j * y b j : 𝓞 F)) : F)‖ := by rw [hn]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hL.trans h_loc_425) (pow_nonneg (by linarith) _)
      calc ‖φ ((analytic_jet_coordinates g i b : 𝓞 F) : F)‖ = ‖φ ((analytic_jet_coordinates g i b : 𝓞 F) : F)‖ * (c0 ^ kappa5_1 N t * E) := by
             rw [h_loc_15537, mul_one]
        _ = (‖φ ((analytic_jet_coordinates g i b : 𝓞 F) : F)‖ * c0 ^ kappa5_1 N t) * E := by ring
        _ ≤ Q * E := mul_le_mul_of_nonneg_right hQ' (by linarith)
    have exh_100 := log_height_le_log_bound (analytic_jet_coordinates g i b) (Q * E) (one_le_mul_of_one_le_of_one_le h_loc_3705
        number_field_polynomial_4) h_loc_10227
    have h_loc_282 : Real.log (Q * E) = kappa5_1 N t * Real.log M + (Real.log N + (Real.log (integral_matrix_family_height B) +
        (1 + 1 / (8 * (N : ℝ))) * J)) + kappa5_1 N t * (((d : ℝ) - 1) * translated_modular_norm.lie_hom_of_commutator (eva_110 g)) := by
      have hMr : (0 : ℝ) < (M : ℝ) ^ kappa5_1 N t := pow_pos (by linarith) _
      have hBe : (0 : ℝ) < integral_matrix_family_height B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := mul_pos (by
          linarith) (Real.exp_pos _)
      have h_loc_328 : (0 : ℝ) < N * (integral_matrix_family_height B * Real.exp ((1 + 1 / (8 * (N : ℝ))) *
          J)) := mul_pos (by linarith) hBe
      rw [hQ, hE, Real.log_mul (mul_pos hMr h_loc_328).ne' (Real.exp_pos _).ne', Real.log_mul hMr.ne'
          h_loc_328.ne',
        Real.log_pow, Real.log_mul (ne_of_gt (by linarith)) hBe.ne', Real.log_mul (ne_of_gt (by
            linarith)) (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp]
    rw [h_loc_282] at exh_100
    have shifted_commutator_sandwich_eq_zero : (kappa5_1 N t : ℝ) * Real.log M ≤ kappa5_1 N t * (kappa20_1 N q t * d * number_field_degree_constant F d) :=
      mul_le_mul_of_nonneg_left h_le_2254 (Nat.cast_nonneg _)
    have mul_106 : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : Real.log (integral_matrix_family_height B) ≤ packing_matrix_height B := by rw [hH]; linarith
    have scaled_product_le_scaled_sq : (1 / (8 * (N : ℝ))) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h_loc_677 := mul_le_mul_of_nonneg_right scaled_product_le_scaled_sq h_loc_16021
    have connected_invariant_open_comparison : (1 + 1 / (8 * (N : ℝ))) * J ≤ 2 * J := by linarith
    have card_orthogonal_set_le : ((d : ℝ) - 1) * translated_modular_norm.lie_hom_of_commutator (eva_110 g) ≤ d * (number_field_degree_constant F d + 6 * N * J) :=
      mul_le_mul (by linarith) (h_le_1292 g) (h_le_5895 g) (by positivity)
    have differential_generating_system_seven := mul_le_mul_of_nonneg_left card_orthogonal_set_le (Nat.cast_nonneg (kappa5_1 N t))
    have differential_generating_system_2 : (N : ℝ) ≤ N * packing_matrix_height B := le_mul_of_one_le_right (by positivity) hle_101
    have h4 := h_loc_11949 (kappa5_1 N t * kappa20_1 N q t * d + kappa5_1 N t * d) (N + 1) (hle_103 _ _ (by omega) (by
        omega))
    push_cast at h4
    have h5 : ((3 + 6 * N * kappa5_1 N t * d : ℕ) : ℝ) * J ≤ kappa21_1 N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.2) h_loc_16021
    push_cast at h5
    linarith

  have h_loc_4271 : (kappa9_1 N q t : ℝ) * finite_place_weight_sum T a - kappa9_1 N q t * d * J / (4 * ((t : ℝ) + 1)) -
      6 * d * N * kappa8_1 N q * J ≤ ∑ g, (packing_index_count N q t g : ℝ) * Real.log |(Algebra.norm ℤ (eva_110 g) :
          ℝ)| := by
    have hΔ : 24 * (N : ℝ) * (N + 1) ≤ 1 / ((t : ℝ) + 1) * (kappa4_1 N t : ℝ) := by
      have e : 1 / ((t : ℝ) + 1) * (kappa4_1 N t : ℝ) = 24 * N * (N + 1) := by
        rw [div_mul_eq_mul_div, one_mul, div_eq_iff (by positivity)]
        unfold kappa4_1
        push_cast
        ring
      rw [e]
    have h_loc_24133 : ∑ P : T, ((∑ i, a P.1 i : ℕ) : ℝ) * Real.log (Ideal.absNorm
        P.1.maximalIdeal.asIdeal) ≤
        6 * (d : ℝ) * N * J := by
      exact (Finset.sum_coe_sort T (fun v => ((∑ i, a v i : ℕ) : ℝ) *
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal))).trans_le h_loc_11950
    have h1 := hTS N d (kappa4_1 N t) (kappa9_1 N q t) (kappa8_1 N q) (1 / ((t : ℝ) + 1)) J (↥T) (fun P => a P.1)
      (fun P => Real.log (Ideal.absNorm P.1.maximalIdeal.asIdeal)) rea_104 (Nat.cast_nonneg _)
          (Nat.cast_nonneg _)
      (by positivity) h_loc_16021 (fun P => hlg P.1) hΔ h_loc_24133
    have c1 : ∑ P : ↥T, (((∑ i, a P.1 i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm
        P.1.maximalIdeal.asIdeal) =
        ∑ v ∈ T, (((∑ i, a v i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      Finset.sum_coe_sort T (fun v => (((∑ i, a v i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm
          v.maximalIdeal.asIdeal))
    have c2 : ∑ P : ↥T, max 0 ((kappa9_1 N q t : ℝ) * (((∑ i, packing_coordinate (kappa4_1 N t) (a P.1) i : ℕ) : ℝ) -
        1) - kappa8_1 N q) *
          (packing_index (kappa4_1 N t) (a P.1) : ℝ) * Real.log (Ideal.absNorm P.1.maximalIdeal.asIdeal) =
        ∑ v ∈ T, max 0 ((kappa9_1 N q t : ℝ) * (((∑ i, packing_coordinate (kappa4_1 N t) (a v) i : ℕ) : ℝ) - 1) - kappa8_1
            N q) *
          (packing_index (kappa4_1 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      Finset.sum_coe_sort T (fun v => max 0 ((kappa9_1 N q t : ℝ) * (((∑ i, packing_coordinate (kappa4_1 N t) (a v) i :
          ℕ) : ℝ) - 1) -
        kappa8_1 N q) * (packing_index (kappa4_1 N t) (a v) : ℝ) * Real.log (Ideal.absNorm
            v.maximalIdeal.asIdeal))
    rw [c1, c2] at h1
    have hex : finite_place_weight_sum T a = ∑ v ∈ T, (((∑ i, a v i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm
        v.maximalIdeal.asIdeal) := by
      unfold finite_place_weight_sum
      refine Finset.sum_congr rfl fun v wed_100 => ?_
      have h2 := polynomial_differentiation v wed_100
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h_loc_2815 : ∀ v, (packing_index_count N q t (finite_place_label N q t hN1 arithmetic_parameter_bound_3 a v) : ℝ) = max 0 ((kappa9_1 N q t : ℝ) *
        (((∑ i, packing_coordinate (kappa4_1 N t) (a v) i : ℕ) : ℝ) - 1) - kappa8_1 N q) := fun v =>
      cast_mul_pred_sub_eq_max (kappa9_1 N q t) (∑ i, packing_coordinate (kappa4_1 N t) (a v) i) (kappa8_1 N q)
    have h_loc_14233 : ∑ g, (packing_index_count N q t g : ℝ) * Real.log (Ideal.absNorm (finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a
        g)) = ∑ v ∈ T,
        max 0 ((kappa9_1 N q t : ℝ) * (((∑ i, packing_coordinate (kappa4_1 N t) (a v) i : ℕ) : ℝ) - 1) - kappa8_1 N q) *
          (packing_index (kappa4_1 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
      calc ∑ g, (packing_index_count N q t g : ℝ) * Real.log (Ideal.absNorm (finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a
             g)) = ∑ g, ∑ v ∈ T.filter (fun v => finite_place_label N q t hN1 arithmetic_parameter_bound_3 a v = g),
            (packing_index_count N q t (finite_place_label N q t hN1 arithmetic_parameter_bound_3 a v) : ℝ) * (packing_index (kappa4_1 N t) (a v) : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [h_le_8668 g, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v wed_100 => ?_
            rw [(Finset.mem_filter.mp wed_100).2]
            ring
        _ = ∑ v ∈ T, (packing_index_count N q t (finite_place_label N q t hN1 arithmetic_parameter_bound_3 a v) : ℝ) * (packing_index (kappa4_1 N t) (a
            v) : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := Finset.sum_fiberwise T
                  (finite_place_label N q t hN1 arithmetic_parameter_bound_3 a) _
        _ = _ := Finset.sum_congr rfl fun v _ => by rw [h_loc_2815 v]
    have hlo_105 : ∑ g, (packing_index_count N q t g : ℝ) * Real.log (Ideal.absNorm (finite_place_ideal_1 N q t hN1 T arithmetic_parameter_bound_3 a
        g)) ≤
        ∑ g, (packing_index_count N q t g : ℝ) * Real.log |(Algebra.norm ℤ (eva_110 g) : ℝ)| := by
      refine Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [hnorm]
      exact Real.log_le_log (h_loc_15983 g) (le_mul_of_one_le_right (h_loc_15983 g).le (h_loc_22901 g))
    have spe_100 : (kappa9_1 N q t : ℝ) * d * (1 / ((t : ℝ) + 1)) * J / 4 = kappa9_1 N q t * d * J / (4 * ((t :
        ℝ) + 1)) := by
      field_simp
    rw [hex]
    linarith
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

end ExplicitBounds_1.EffectiveSubspace_1
