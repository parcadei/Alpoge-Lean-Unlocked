import P.Kappa3_M54084
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith
open _root_.NumberField w_arith

theorem mem_span_of_finite_place_bounds {F : Type} [Field F] [NumberField F] {ι : Type}
    (W : ι → 𝓞 F) (hW : ∀ g, W g ≠ 0) (x : 𝓞 F)
    (h : ∀ v : FinitePlace F, ∃ g, v (x : F) ≤ v (W g : F)) :
    x ∈ Ideal.span (Set.range W) := by
  by_contra hx
  have blo_104 : (Ideal.span (Set.range W)).colon {x} ≠ ⊤ := by
    intro blo_104
    apply hx
    have h1 : (1 : 𝓞 F) ∈ (Ideal.span (Set.range W)).colon {x} := blo_104 ▸ Submodule.mem_top
    simpa using Submodule.mem_colon_singleton.mp h1
  obtain ⟨P, h_loc_1119, hJP⟩ := Ideal.exists_le_maximal _ blo_104
  have hP0 : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField h_loc_1119 (RingOfIntegers.not_isField F)
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨P, h_loc_1119.isPrime, hP0⟩
  obtain ⟨g, hg⟩ := h (FinitePlace.mk v)
  have hle : v.intValuation x ≤ v.intValuation (W g) := by
    rw [FinitePlace.mk_apply, FinitePlace.mk_apply, RingOfIntegers.coe_eq_algebraMap,
      RingOfIntegers.coe_eq_algebraMap, FinitePlace.norm_embedding_int,
          FinitePlace.norm_embedding_int,
      NNReal.coe_le_coe] at hg
    exact (WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le.mp hg
  obtain ⟨n, hn⟩ : ∃ n : ℕ, v.intValuation (W g) = WithZero.exp (-(n : ℤ)) :=
    ⟨_, v.intValuation_if_neg (hW g)⟩
  have hdx : v.asIdeal ^ n ∣ Ideal.span {x} :=
    (v.intValuation_le_pow_iff_dvd x n).mp (hle.trans hn.le)
  have h_loc_4118 : v.asIdeal ^ n ∣ Ideal.span {W g} :=
    (v.intValuation_le_pow_iff_dvd (W g) n).mp hn.le
  have h_loc_24239 : ¬ v.asIdeal ^ (n + 1) ∣ Ideal.span {W g} := by
    intro h'
    have h2 := (v.intValuation_le_pow_iff_dvd (W g) (n + 1)).mpr h'
    rw [hn, WithZero.exp_le_exp] at h2
    push_cast at h2
    omega
  obtain ⟨Q, hQ⟩ := h_loc_4118
  have hQP : ¬ Q ≤ P := by
    intro hQP
    apply h_loc_24239
    rw [hQ, pow_succ]
    exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr hQP)
  obtain ⟨r, h_ne_zero_839, h_loc_13194⟩ := SetLike.not_le_iff_exists.mp hQP
  apply h_loc_13194
  apply hJP
  rw [Submodule.mem_colon_singleton, smul_eq_mul]
  have hdvd : Ideal.span {W g} ∣ Ideal.span {r * x} := by
    rw [hQ, ← Ideal.span_singleton_mul_span_singleton, mul_comm (Ideal.span {r})]
    exact mul_dvd_mul hdx (Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        h_ne_zero_839)))
  obtain ⟨c, hc⟩ := Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp hdvd
  rw [hc]
  exact Ideal.mul_mem_right c _ (Ideal.subset_span ⟨g, rfl⟩)

private theorem infinite_place_nonneg {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) (y : F) :
    0 ≤ w y := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_nonneg _

private theorem infinite_place_le_exp_bound {F : Type} [Field F] [NumberField F] (a : 𝓞 F) (w : InfinitePlace
    F) :
    w (a : F) ≤ Real.exp (translated_modular_norm.lie_hom_of_commutator a) := by
  unfold translated_modular_norm.lie_hom_of_commutator
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  refine le_trans ?_ (le_max_right _ _)
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house _ _

private theorem height_le_of_infinite_place_le_exp {F : Type} [Field F] [NumberField F] (a : 𝓞 F) {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ w : InfinitePlace F, w (a : F) ≤ Real.exp t) : translated_modular_norm.lie_hom_of_commutator a ≤ t := by
  have hh : house (a : F) ≤ Real.exp t := by
    unfold house
    rw [canonicalEmbedding.norm_le_iff]
    intro φ
    rw [← InfinitePlace.apply]
    exact h _
  have h1 : (1 : ℝ) ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  unfold translated_modular_norm.lie_hom_of_commutator
  rw [← Real.log_exp t]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le h1 hh)

theorem finite_bound_of_exp_and_log_bounds (hR : fueter_polya_conjecture) (hN :
    norm_and_infinite_place_log_bounds) : packing_density_condition := by
  intro d F _ _ hd ι _ _ V x hV hx hloc
  have exists_normalized_moment_derivative : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdm : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast exists_normalized_moment_derivative
    linarith
  have hS1 : 1 ≤ number_field_degree_constant F d := by
    unfold number_field_degree_constant kappa3_1
    have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have exh_100 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
    have h_lt_382 : (1 : ℝ) ≤ ((16 * (d + 1) ^ 2 : ℕ) : ℝ) := by
      have : 1 ≤ 16 * (d + 1) ^ 2 := by nlinarith
      exact_mod_cast this
    have := mul_le_mul h_lt_382 (show (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| by linarith) zero_le_one
      (by positivity)
    linarith
  have h_loc_1131 : ∀ a : 𝓞 F, 0 ≤ translated_modular_norm.lie_hom_of_commutator a := fun a => Real.log_nonneg (le_max_left _ _)
  have h_lt_652 : 0 ≤ w_arith.derivation_finset_prod x := Real.log_nonneg (le_max_left _ _)
  obtain ⟨L, h_loc_21268⟩ : ∃ L : ℝ, L = ∑ g, translated_modular_norm.lie_hom_of_commutator (V g) := ⟨_, rfl⟩
  have h_lt_325 : 0 ≤ L := h_loc_21268 ▸ Finset.sum_nonneg fun g _ => h_loc_1131 _
  obtain ⟨W, h_loc_14994⟩ : ∃ W : ι → 𝓞 F, ∀ g, W g = ∏ g' ∈ Finset.univ.erase g, V g' := ⟨_, fun _ =>
      rfl⟩
  have hW : ∀ g, W g ≠ 0 := fun g => by
    rw [h_loc_14994]
    exact Finset.prod_ne_zero_iff.mpr fun g' _ => hV g'
  have hVW : ∀ g, V g * W g = ∏ g', V g' := fun g => by
    rw [h_loc_14994]
    exact Finset.mul_prod_erase _ _ (Finset.mem_univ g)
  have h_le_6269 : ∀ g (w : InfinitePlace F),
      w (W g : F) ≤ Real.exp (∑ g' ∈ Finset.univ.erase g, translated_modular_norm.lie_hom_of_commutator (V g')) := by
    intro g w
    rw [h_loc_14994, RingOfIntegers.coe_eq_algebraMap, map_prod, map_prod, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun g' _ => infinite_place_nonneg _ _) fun g' _ => infinite_place_le_exp_bound (V g') w
  obtain ⟨B, hB⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (mem_span_of_finite_place_bounds W hW (x : 𝓞 F) fun v => by
      obtain ⟨g, hg⟩ := hloc v
      exact ⟨g, by rw [h_loc_14994]; exact hg⟩)
  obtain ⟨g₀⟩ : Nonempty ι := by
    by_contra eva_108
    rw [not_nonempty_iff] at eva_108
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hB
    exact hx (by exact_mod_cast hB.symm)
  have h_loc_10644 : ∀ g, ∃ θ : 𝓞 F, ∀ w : InfinitePlace F,
      w ((B g : F) - (θ : F) * (V g : F)) ≤ Real.exp (number_field_degree_constant F d + translated_modular_norm.lie_hom_of_commutator (V g)) := by
    intro g
    obtain ⟨β, hβ⟩ := hR d F hd ((B g : F) / (V g : F))
    refine ⟨β, fun w => ?_⟩
    have h_loc_4486 : (V g : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (hV g)
    have heq : (B g : F) - (β : F) * (V g : F) = (V g : F) * ((B g : F) / (V g : F) - (β : F)) := by
      field_simp <;> ring
    rw [heq, map_mul, Real.exp_add, mul_comm (Real.exp _)]
    exact mul_le_mul (infinite_place_le_exp_bound (V g) w) (hβ w) (infinite_place_nonneg _ _) (Real.exp_pos _).le
  choose θ hθ using h_loc_10644
  obtain ⟨A, h_ne_zero_861, h_ne_zero_421⟩ : ∃ A : ι → 𝓞 F,
      A g₀ = B g₀ + (∑ g' ∈ Finset.univ.erase g₀, θ g') * V g₀ ∧
      ∀ g, g ≠ g₀ → A g = B g - θ g * V g :=
    ⟨fun g => if g = g₀ then B g₀ + (∑ g' ∈ Finset.univ.erase g₀, θ g') * V g₀ else B g - θ g * V g,
      if_pos rfl, fun g hg => if_neg hg⟩
  have hsum : ∑ g, A g * W g = (x : 𝓞 F) := by
    rw [← hB, ← Finset.add_sum_erase _ _ (Finset.mem_univ g₀),
      ← Finset.add_sum_erase _ (fun g => B g * W g) (Finset.mem_univ g₀)]
    have h1 : ∑ g ∈ Finset.univ.erase g₀, A g * W g =
        ∑ g ∈ Finset.univ.erase g₀, (B g * W g - θ g * ∏ g', V g') :=
      Finset.sum_congr rfl fun g hg => by
        rw [h_ne_zero_421 g (Finset.ne_of_mem_erase hg), sub_mul, mul_assoc, hVW]
    rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, h_ne_zero_861, add_mul, mul_assoc, hVW]
    ring
  have h_loc_20630 : ∀ g, g ≠ g₀ → ∀ w : InfinitePlace F,
      w (A g : F) ≤ Real.exp (number_field_degree_constant F d + translated_modular_norm.lie_hom_of_commutator (V g)) := by
    intro g hg w
    rw [h_ne_zero_421 g hg]
    simpa only [RingOfIntegers.coe_eq_algebraMap, map_sub, map_mul] using hθ g w
  have h_loc_9433 : ∀ w : InfinitePlace F, w (A g₀ : F) ≤ Real.exp (w_arith.derivation_finset_prod x + number_field_degree_constant F d + L +
      (Fintype.card ι : ℝ) + ((d : ℝ) - 1) * L) := by
    intro w
    let ψ : 𝓞 F →+* ℂ := w.embedding.comp (algebraMap (𝓞 F) F)
    have hψ : ∀ a : 𝓞 F, w (a : F) = ‖ψ a‖ := fun a => (InfinitePlace.norm_embedding_eq w _).symm
    have hsplit : A g₀ * W g₀ = (x : 𝓞 F) - ∑ g ∈ Finset.univ.erase g₀, A g * W g := by
      rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ g₀)]
      ring
    have hnorm : ‖ψ (A g₀)‖ * ‖ψ (W g₀)‖ ≤
        Real.exp (w_arith.derivation_finset_prod x) + (Fintype.card ι : ℝ) * Real.exp (number_field_degree_constant F d + L) := by
      rw [← norm_mul, ← map_mul, hsplit, map_sub, map_sum]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [map_intCast, Complex.norm_intCast]
        unfold w_arith.derivation_finset_prod
        rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
        exact le_max_right _ _
      · refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ (Real.exp (number_field_degree_constant F d + L)) fun g hg => ?_).trans ?_
        · rw [map_mul, norm_mul, ← hψ, ← hψ]
          calc w (A g : F) * w (W g : F) ≤ Real.exp (number_field_degree_constant F d + translated_modular_norm.lie_hom_of_commutator (V g)) *
                Real.exp (∑ g' ∈ Finset.univ.erase g, translated_modular_norm.lie_hom_of_commutator (V g')) :=
                mul_le_mul (h_loc_20630 g (Finset.ne_of_mem_erase hg) w) (h_le_6269 g w) (infinite_place_nonneg _ _)
                  (Real.exp_pos _).le
            _ = Real.exp (number_field_degree_constant F d + L) := by
                rw [← Real.exp_add, add_assoc,
                  Finset.add_sum_erase _ (fun g' => translated_modular_norm.lie_hom_of_commutator (V g')) (Finset.mem_univ g), h_loc_21268]
        · rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _)
              (Real.exp_pos _).le
    have h_lt_1284 : Real.exp (-(((d : ℝ) - 1) * L)) ≤ ‖ψ (W g₀)‖ := by
      have h_le_8702 : translated_modular_norm.lie_hom_of_commutator (W g₀) ≤ L := by
        refine (height_le_of_infinite_place_le_exp (W g₀) (Finset.sum_nonneg fun g _ => h_loc_1131 _) (h_le_6269
            g₀)).trans ?_
        rw [h_loc_21268]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun g _ _ => h_loc_1131 _
      have hpos : 0 < w (W g₀ : F) := InfinitePlace.pos_iff.mpr
          (RingOfIntegers.coe_ne_zero_iff.mpr (hW g₀))
      have h1 := (hN d F hd (W g₀)).2 (hW g₀) w
      rw [← hψ, ← Real.exp_log hpos]
      exact Real.exp_le_exp.mpr (le_trans (neg_le_neg (mul_le_mul_of_nonneg_left h_le_8702 hdm)) h1)
    have h_loc_3525 : Real.exp (w_arith.derivation_finset_prod x) + (Fintype.card ι : ℝ) * Real.exp (number_field_degree_constant F d + L) ≤
        Real.exp (w_arith.derivation_finset_prod x + number_field_degree_constant F d + L + (Fintype.card ι : ℝ)) := by
      have e1 : Real.exp (w_arith.derivation_finset_prod x) ≤ Real.exp (w_arith.derivation_finset_prod x + number_field_degree_constant F d +
          L) := Real.exp_le_exp.mpr (by linarith)
      have e2 : Real.exp (number_field_degree_constant F d + L) ≤ Real.exp (w_arith.derivation_finset_prod x + number_field_degree_constant F d + L) :=
        Real.exp_le_exp.mpr (by linarith)
      have spe_100 : 1 + (Fintype.card ι : ℝ) ≤ Real.exp (Fintype.card ι : ℝ) := by
        linarith [Real.add_one_le_exp (Fintype.card ι : ℝ)]
      calc Real.exp (w_arith.derivation_finset_prod x) + (Fintype.card ι : ℝ) * Real.exp (number_field_degree_constant F d + L)
          ≤ Real.exp (w_arith.derivation_finset_prod x + number_field_degree_constant F d + L) + (Fintype.card ι : ℝ) * Real.exp (w_arith.derivation_finset_prod x +
              number_field_degree_constant F d + L) :=
            add_le_add e1 (mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg _))
        _ = Real.exp (w_arith.derivation_finset_prod x + number_field_degree_constant F d + L) * (1 + (Fintype.card ι : ℝ)) := by ring
        _ ≤ Real.exp (w_arith.derivation_finset_prod x + number_field_degree_constant F d + L) * Real.exp (Fintype.card ι : ℝ) :=
            mul_le_mul_of_nonneg_left spe_100 (Real.exp_pos _).le
        _ = Real.exp (w_arith.derivation_finset_prod x + number_field_degree_constant F d + L + (Fintype.card ι : ℝ)) := by rw [← Real.exp_add]
    have key : ‖ψ (A g₀)‖ * Real.exp (-(((d : ℝ) - 1) * L)) ≤
        Real.exp (w_arith.derivation_finset_prod x + number_field_degree_constant F d + L + (Fintype.card ι : ℝ)) :=
      (mul_le_mul_of_nonneg_left h_lt_1284 (norm_nonneg _)).trans (hnorm.trans h_loc_3525)
    rw [hψ]
    calc ‖ψ (A g₀)‖ = ‖ψ (A g₀)‖ * Real.exp (-(((d : ℝ) - 1) * L)) * Real.exp (((d : ℝ) - 1) *
           L) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ Real.exp (w_arith.derivation_finset_prod x + number_field_degree_constant F d + L + (Fintype.card ι : ℝ)) * Real.exp (((d : ℝ) - 1) *
          L) :=
          mul_le_mul_of_nonneg_right key (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]
  have hn : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) * number_field_degree_constant F d :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hS1
  have uniform_point_valuation_bound : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  refine ⟨A, ?_, fun g => ?_⟩
  · rw [← hsum]
    exact Finset.sum_congr rfl fun g _ => by rw [h_loc_14994]
  · by_cases hg : g = g₀
    · rw [hg]
      refine (height_le_of_infinite_place_le_exp (A g₀) (by nlinarith) h_loc_9433).trans ?_
      rw [← h_loc_21268]
      nlinarith
    · refine (height_le_of_infinite_place_le_exp (A g) (by linarith [h_loc_1131 (V g)]) (h_loc_20630 g hg)).trans ?_
      have h_subset_62 : translated_modular_norm.lie_hom_of_commutator (V g) ≤ L := h_loc_21268 ▸ Finset.single_le_sum (fun g' _ => h_loc_1131 (V
          g')) (Finset.mem_univ g)
      rw [← h_loc_21268]
      nlinarith

end ExplicitBounds_1.EffectiveSubspace_1
