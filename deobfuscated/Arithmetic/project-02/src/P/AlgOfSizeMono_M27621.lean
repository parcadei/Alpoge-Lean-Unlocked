module
public import P.MvPolynomialReductionCondition_M00728
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
open AbcStatement_1 Module w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.weighted_order_bound w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime Function
open w_arith.V.weighted_order_bound.is_surjective_mod_prime (AbsoluteValueExtensionLaws)

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : Alg_102 g y x) (hg : g ≤ g') : Alg_102 g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, he⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hs.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, he⟩

private theorem zero_alg_of_size {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    Alg_102 g y (0 : K) := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
    simpa using (Nat.one_le_two_pow : 1 ≤ 2 ^ g)

private theorem alg_103 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    Alg_102 g y (1 : K) := by
  classical
  refine ⟨MvPolynomial.X none - 1, ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (MvPolynomial.eval (0 : Option τ → ℤ)) h
    simp at this
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X]; exact hg
    · simp
  · have hsub : (MvPolynomial.X (none : Option τ) - 1 : MvPolynomial (Option τ) ℤ).support ⊆
        {Finsupp.single none 1, 0} := by
      intro a ha
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
        MvPolynomial.coeff_one] at ha
      by_contra h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      split_ifs at ha with h1 h2 <;> simp_all [eq_comm]
    calc _ ≤ ∑ a ∈ ({Finsupp.single none 1, 0} : Finset _),
          ((MvPolynomial.X (none : Option τ) - 1 : MvPolynomial (Option τ) ℤ).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ = 2 := by
          rw [Finset.sum_pair (Finsupp.single_ne_zero.2 one_ne_zero)]
          simp [MvPolynomial.coeff_X, MvPolynomial.coeff_one]
          have eva_108 : (0 : Option τ →₀ ℕ) ≠ Finsupp.single none 1 :=
            (Finsupp.single_ne_zero.2 one_ne_zero).symm
          simp [eva_108]
      _ ≤ 2 ^ g := Nat.le_self_pow (by omega) 2

private theorem polynomial_size_bounds_mono_2 {X : AnalyticLocalSection} {g g' : ℕ} (h : X.Pol_100 g) (hg : g ≤ g') : X.Pol_100 g' := by
  unfold AnalyticLocalSection.Pol_100 at h ⊢
  exact ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => alg_111 (h.size.1 j) hg,
    fun l => alg_111 (h.size.2.1 l) hg, fun i => alg_111 (h.size.2.2 i) hg⟩

private theorem genus_height_bound_mono {X : AnalyticLocalSection} {g g' : ℕ} {J : ℝ} (h : X.genus_height_bound_2 g J) (hg : g ≤ g')
    (blo_104 : 0 ≤ J) : X.genus_height_bound_2 g' J := by
  have hm : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) blo_104
  unfold AnalyticLocalSection.genus_height_bound_2 at h ⊢
  exact ⟨fun l => (h.1 l).trans hm, fun i => (h.2 i).trans hm⟩

private theorem prime_power_fiber_scaling_mono {X : AnalyticLocalSection} {g g' : ℕ} {Φ : Finset X.K} (h : X.PrimePowerFiberScaling g Φ)
    (hg : g ≤ g') : X.PrimePowerFiberScaling g' Φ := by
  unfold AnalyticLocalSection.PrimePowerFiberScaling subgroup_growth_condition at h ⊢
  exact ⟨⟨h.1.1.trans hg, fun x hx => alg_111 (h.1.2 x hx) hg⟩, h.2⟩

private theorem separated_basis_data_mono {X : AnalyticLocalSection} {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K}
    (h : X.SeparatedBasisData g v) (hg : g ≤ g') : X.SeparatedBasisData g' v := by
  unfold AnalyticLocalSection.SeparatedBasisData at h ⊢
  exact ⟨h.1, h.2.1, fun a i => alg_111 (h.2.2 a i) hg⟩

private theorem separated_basis_of_polynomial_bounds (X : AnalyticLocalSection) {g : ℕ} (hg : 1 ≤ g) : X.SeparatedBasisData g X.D := by
  unfold AnalyticLocalSection.SeparatedBasisData
  refine ⟨X.vertical, ?_, fun a i => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrFun (congrArg Derivation.coeFnAddMonoidHom hc) (X.T j)
    rw [map_sum, Finset.sum_apply] at h
    simpa [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, X.dual] using h
  · rw [X.dual]
    split_ifs
    · exact alg_103 _ hg
    · exact zero_alg_of_size _ hg

private theorem finsum_option_primes (a : ℝ) (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    (support fun w : Option Nat.Primes => w.elim a fun q => if q ∈ S then f q else 0).Finite ∧
      (∑ᶠ w : Option Nat.Primes, w.elim a fun q => if q ∈ S then f q else 0) =
        a + ∑ q ∈ S, f q := by
  have hsub :
      support (fun w : Option Nat.Primes => w.elim a fun q => if q ∈ S then f q else 0) ⊆
      ↑(insert none (S.map Function.Embedding.some)) := by
    rintro (_ | q) hw
    · simp
    · by_cases hq : q ∈ S
      · simp [hq]
      · simp [hq] at hw
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_insert (by simp), Finset.sum_map]
  congr 1
  exact Finset.sum_congr rfl fun q hq => by simp [hq]

private theorem finite_support_polynomial_relation {A B c g e p : Option Nat.Primes → ℝ}
    (h : ∀ w, A w + c w ≤ B w + g w + e w + p w) (hA : (support A).Finite)
    (hB : (support B).Finite) (hc : (support c).Finite) (hg : (support g).Finite)
    (he : (support e).Finite) (hp : (support p).Finite) :
    ∑ᶠ w, A w + ∑ᶠ w, c w ≤
      ∑ᶠ w, B w + ∑ᶠ w, g w + ∑ᶠ w, e w + ∑ᶠ w, p w := by
  have h_loc_13737 : (support fun w => A w + c w).Finite := (hA.union hc).subset (support_add _ _)
  have hBg : (support fun w => B w + g w).Finite := (hB.union hg).subset (support_add _ _)
  have h_loc_14285 : (support fun w => B w + g w + e w).Finite := (hBg.union he).subset (support_add _ _)
  have h_loc_19823 : (support fun w => B w + g w + e w + p w).Finite :=
    (h_loc_14285.union hp).subset (support_add _ _)
  rw [← finsum_add_distrib hA hc, ← finsum_add_distrib hB hg, ← finsum_add_distrib hBg he,
    ← finsum_add_distrib h_loc_14285 hp]
  exact finsum_le_finsum h_loc_13737 h_loc_19823 h

theorem polynomial_reduction_theorem : mv_polynomial_reduction_condition_1 := by
  intro wronskian_product_bounds_mono_1 place G G' hL val volume projection_mul_transport_absorb gate quot X E Φ r g v J h_loc_9909 hΦ wed_100
    ⟨b, t, h_loc_19016, ht, polynomial_criterion_of_level_bounds, hvt⟩
  have hG := hL.1
  have blo_104 : ((G^[99] g : ℕ) : ℝ) ≤ J := by
    obtain ⟨g', hg', h_le_1859, -⟩ := h_loc_9909.2.2
    exact le_trans (by exact_mod_cast (hG.iterate_le_size_add_mul le_rfl hg').trans (hL.2 g')) h_le_1859.1
  have h_loc_16021 : 0 ≤ J := le_trans (Nat.cast_nonneg _) blo_104
  have h_loc_10168 : g ≤ G g := (hG.weight_lt_of_boundary_bound g).le
  have h_loc_17431 : G g ≤ G (G g) := (hG.weight_lt_of_boundary_bound _).le
  have h_loc_6908 : X.Wro_100 G (G (G g)) J :=
    wronskian_product_bounds_mono_1 G G' X g (G (G g)) 2 J hG (h_loc_10168.trans h_loc_17431) le_rfl
      (fun b _ => (hG.iterate_le_size_add_mul (by norm_num) le_rfl).trans (hL.2 b)) h_loc_9909
  have h_loc_2898 := (val X (G (G g)) J).1 h_loc_6908
  have h_loc_24198 : X.ArithmeticScaleConditions (G g) (G (G g)) J := by
    unfold AnalyticLocalSection.ArithmeticScaleConditions at h_loc_2898 ⊢
    exact ⟨polynomial_size_bounds_mono_2 h_loc_9909.1 h_loc_10168, genus_height_bound_mono h_loc_9909.2.1 h_loc_10168 h_loc_16021, h_loc_2898.2.2.1, h_loc_2898.2.2.2⟩
  have h_le_5345 : 1 ≤ G g := le_trans (by omega) (hG.add_two_le_majorant_1 g)
  obtain ⟨D, h_loc_6143, h_loc_17918⟩ := (projection_mul_transport_absorb X g h_loc_9909.1).2 b t polynomial_criterion_of_level_bounds ht
  obtain ⟨Δ, hΔ, hloc⟩ := quot X E Φ b r (G g) t D v J h_loc_24198 (prime_power_fiber_scaling_mono hΦ h_loc_10168) h_loc_19016 ht
    (fun k => alg_111 (polynomial_criterion_of_level_bounds k) h_loc_10168) h_loc_6143 h_loc_17918 (separated_basis_data_mono wed_100 h_loc_10168) hvt
  choose τ h_le_4907 hτ h_le_2088 using hloc
  obtain ⟨h_ne_138, h_mem_1830⟩ := gate X b (G (G g)) t D J τ h_loc_6908 ht
    (fun k => alg_111 (polynomial_criterion_of_level_bounds k) (h_loc_10168.trans h_loc_17431)) h_loc_6143 fun w => ⟨h_le_4907 w, hτ w⟩
  have h_loc_13548 := prime_power_fiber_scaling_mono hΦ h_loc_10168
  have h_loc_19744 := volume X E Φ (G g) (Fin X.s) X.D J h_loc_24198 h_loc_13548 (separated_basis_of_polynomial_bounds X h_le_5345)
  have h_loc_11028 := volume X E Φ (G g) (Fin r) v J h_loc_24198 h_loc_13548 (separated_basis_data_mono wed_100 h_loc_10168)
  obtain ⟨h_arg_10839, h_arg_10220, -⟩ := place.2.2 Δ hΔ
  obtain ⟨P, hP, hcard⟩ : ∃ P : Finset Nat.Primes,
      (∀ q : Nat.Primes, q ∈ P ↔ (q : ℕ) ≤ G (G g)) ∧ P.card ≤ G (G g) + 1 := by
    refine ⟨(Finset.range (G (G g) + 1)).subtype Nat.Prime, fun q => ?_, ?_⟩
    · exact (Finset.mem_subtype (p := Nat.Prime) (a := q)).trans
        (Finset.mem_range.trans Nat.lt_succ_iff)
    · exact ((Finset.card_subtype Nat.Prime _).trans_le (Finset.card_filter_le _ _)).trans
        (Finset.card_range _).le
  obtain ⟨he, h_arg_8456⟩ := finsum_option_primes (G (G g) : ℝ) P fun _ => (G (G g) : ℝ)
  obtain ⟨hp, h_arg_13675⟩ := finsum_option_primes 0 E fun q => Real.log (q : ℕ)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ w, Real.log (X.local_derivation_bound_1 E Φ X.D w) + Real.log (rational_place_norm w Δ) ≤
      Real.log (X.local_derivation_bound_1 E Φ v w) + place_contribution X D (τ w) w +
        (w.elim (G (G g) : ℝ) fun q => if q ∈ P then (G (G g) : ℝ) else 0) +
        (w.elim 0 fun q => if q ∈ E then Real.log (q : ℕ) else 0) := by
    intro w
    have h := h_le_2088 w
    rcases w with _ | q
    · simp only [Option.elim] at h ⊢
      linarith
    · simp only [Option.elim, hP] at h ⊢
      linarith
  have hsum := finite_support_polynomial_relation exists_ad_nilpotent_eigenvector_of_row_pairings h_loc_19744.2.1 h_loc_11028.2.1 h_arg_10839 h_ne_138 he hp
  rw [h_arg_8456, h_arg_13675, h_arg_10220, Finset.sum_const, nsmul_eq_mul] at hsum
  have hN2 : 2 * (g + 1) ≤ G g := by
    have := (Nat.pow_le_pow_right (by omega : 0 < g + 2) (by omega : 2 ≤ g + 2)).trans (hG.2 g)
    nlinarith
  have hM : G (G g) * (G (G g) + 2) * (2 * (g + 1)) ≤ G^[99] g := by
    have a : G (G g) ≤ G^[2] g := le_rfl
    have two : 2 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_majorant g)
    have c : G (G g) + 2 ≤ G^[3] g := hG.lev_100 a two
    have d : G (G g) * (G (G g) + 2) ≤ G^[4] g := hG.mat_101 (hG.up a (by norm_num)) c
    have e : 2 * (g + 1) ≤ G^[4] g := hG.up (i := 1) hN2 (by norm_num)
    exact hG.up (hG.mat_101 d e) (by norm_num)
  have hg1 : (0 : ℝ) < g + 1 := by positivity
  have log_size_le : (2 : ℝ) * (g + 1) ≤ G (G g) + 1 := by
    exact_mod_cast (by omega : 2 * (g + 1) ≤ G (G g) + 1)
  have hMr : ((G (G g) : ℝ) * (G (G g) + 2)) * (2 * (g + 1)) ≤ J :=
    le_trans (by exact_mod_cast hM) blo_104
  have h1 : J / (G (G g) + 1) ≤ J / (2 * (g + 1)) :=
    div_le_div_of_nonneg_left h_loc_16021 (by positivity) log_size_le
  have h2 : (G (G g) : ℝ) * G (G g) + 2 * G (G g) ≤ J / (2 * (g + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hMr]
  have h3 : J / (2 * (g + 1)) * 2 = J / (g + 1) := by field_simp
  have h4 : (P.card : ℝ) * G (G g) ≤ G (G g) * G (G g) + G (G g) := by
    have : (P.card : ℝ) ≤ G (G g) + 1 := by exact_mod_cast hcard
    nlinarith [(Nat.cast_nonneg (G (G g)) : (0 : ℝ) ≤ _)]
  unfold AnalyticLocalSection.exists_large_parameter_threshold AnalyticLocalSection.compact_chart_density_gluing
  rw [paired_integrals_eq_diagonal]
  linarith

end w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
