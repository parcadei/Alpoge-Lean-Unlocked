import Mathlib
import P.BoundedLatticePairs_M92253

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra
open Matrix MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv uniform_polynomial_criterion Gal_100 root_coroot_compatibility ContainsSpecialLinear_1 pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials arithmetic_function_family_of_intertwining filtered_action_condition admissible_real_coordinates ScaledLaurentMonomialData GermExpressionBound has_normalized_inverse_data PeriodIsogenyData mem_and_fixed_by_compatible_automorphisms SublatticeShiftAndTailConditions graded_family_bound_2 point_set_condition bounded_root_coordinate_condition AdjointReductionConditions)

theorem valuation_eq_one_of_not_dvd (V : ValuationSubring ℂ) {p d : ℕ} (hp : p.Prime)
    (hV : V.valuation (p : ℂ) < 1) (hd : ¬ p ∣ d) : V.valuation (d : ℂ) = 1 := by
  have hle : ∀ z : ℤ, V.valuation (z : ℂ) ≤ 1 := fun z =>
    (V.valuation_le_one_iff _).2 (intCast_mem V z)
  have hcop : Nat.Coprime p d := (Nat.Prime.coprime_iff_not_dvd hp).2 hd
  have hg := Nat.gcd_eq_gcd_ab p d
  rw [Nat.Coprime.gcd_eq_one hcop] at hg
  have h1 : (1 : ℂ) = (p : ℂ) * (Nat.gcdA p d : ℂ) + (d : ℂ) * (Nat.gcdB p d : ℂ) := by
    exact_mod_cast hg
  have h_le_4336 : V.valuation (d : ℂ) ≤ 1 := by simpa using hle d
  by_contra eva_108
  have hlt : V.valuation (d : ℂ) < 1 := lt_of_le_of_ne h_le_4336 eva_108
  have h2 : V.valuation (1 : ℂ) < 1 := by
    rw [h1]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hV
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hlt
  simp at h2

theorem integral_mem_valuation_subring (V : ValuationSubring ℂ) (x : ℂ) (hx : IsIntegral ℤ x) : x ∈ V := by
  have wed_100 : V.valuation.Integers V :=
    ⟨Subtype.val_injective, fun y => (V.valuation_le_one_iff _).2 y.2,
      fun r h => ⟨⟨r, (V.valuation_le_one_iff _).1 h⟩, rfl⟩⟩
  have h := wed_100.mem_of_integral (IsIntegral.tower_top (A := V) hx)
  exact (V.valuation_le_one_iff _).1 ((Valuation.mem_integer_iff _ _).1 h)

theorem algebraic_integral_away_from_finite_primes (a : ℂ) (ha : a ∈ Alg_100) : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ →
    ∀ V : ValuationSubring ℂ, V.valuation (p : ℂ) < 1 → a ∈ V := by
  have hq : IsAlgebraic ℚ a := mem_algebraicClosure_iff.1 ha
  have hz : IsAlgebraic ℤ a := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hq
  obtain ⟨y, hy0, hyi⟩ := hz.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, fun p hp hpn V hV => ?_⟩
  have hmem : (y : ℂ) * a ∈ V := by
    have := integral_mem_valuation_subring V _ hyi
    rwa [zsmul_eq_mul] at this
  have hyv : V.valuation (y : ℂ) = 1 := by
    have h := valuation_eq_one_of_not_dvd V hp hV hpn
    rcases Int.natAbs_eq y with hy | hy
    · rw [hy, Int.cast_natCast]; exact h
    · rw [hy, Int.cast_neg, Int.cast_natCast, Valuation.map_neg]; exact h
  have com_102 : V.valuation a = V.valuation ((y : ℂ) * a) := by rw [map_mul, hyv, one_mul]
  exact (V.valuation_le_one_iff a).1 (com_102 ▸ (V.valuation_le_one_iff _).2 hmem)

theorem eventual_valuation_property_and {P Q : ℕ → ValuationSubring ℂ → Prop} (hP : eventual_valuation_property P) (hQ : eventual_valuation_property Q) :
    eventual_valuation_property fun p V => P p V ∧ Q p V := by
  obtain ⟨N, hN, h⟩ := hP
  obtain ⟨N', hN', h'⟩ := hQ
  exact ⟨N * N', Nat.mul_pos hN hN', fun p hp hpd V hV =>
    ⟨h p hp (fun hd => hpd (Dvd.dvd.mul_right hd _)) V hV,
      h' p hp (fun hd => hpd (Dvd.dvd.mul_left hd _)) V hV⟩⟩

theorem eventual_valuation_forall_finite {ι : Type} [Fintype ι] {P : ι → ℕ → ValuationSubring ℂ → Prop}
    (h : ∀ i, eventual_valuation_property (P i)) : eventual_valuation_property fun p V => ∀ i, P i p V := by
  choose N hN hP using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => hN i, fun p hp hpd V hV i =>
    hP i p hp (fun hd => hpd (hd.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i)))) V hV⟩

theorem weight_filtration_mono_15 {K K' : BoundedLieFiltration} (hle : K ≤ K') (V : ValuationSubring ℂ) (p : ℕ)
    (h : WeightFiltrationSplitting K' V p) : WeightFiltrationSplitting K V p := fun a ha wed_100 => h a (hle ha) wed_100

theorem finite_extension_forall {ι : Type} [Fintype ι] {P : ι → ∀ p, PadicComplexValuation p → Prop} (h : ∀ i, holds_after_finite_extension (P i)) :
    holds_after_finite_extension fun p v => ∀ i, P i p v := by
  choose K hK hP using h
  have hfin : ∀ i, FiniteDimensional ℚ (K i) := hK
  obtain ⟨N, hN, hh⟩ := eventual_valuation_forall_finite (P := fun i p V => ∀ h, WeightFiltrationSplitting (K i) V p → P i p ⟨V, h⟩) hP
  exact ⟨⨆ i, K i, IntermediateField.finiteDimensional_iSup_of_finite, N, hN,
    fun p hp hpd V hV hl h_loc_18939 i => hh p hp hpd V hV i hl (weight_filtration_mono_15 (le_iSup K i) V p h_loc_18939)⟩

theorem finite_extension_and_1 {P Q : ∀ p, PadicComplexValuation p → Prop} (hP : holds_after_finite_extension P) (hQ : holds_after_finite_extension Q) :
    holds_after_finite_extension fun p v => P p v ∧ Q p v := by
  have := finite_extension_forall (ι := Bool) (P := fun b => if b then P else Q) (by
    intro b; cases b <;> simpa)
  obtain ⟨K, hK, h⟩ := this
  obtain ⟨N, hN, hh⟩ := h
  exact ⟨K, hK, N, hN, fun p hp hpd V hV hl hs =>
    ⟨by simpa using hh p hp hpd V hV hl hs true, by simpa using hh p hp hpd V hV hl hs false⟩⟩

theorem finite_extension_of_eventually {P : ∀ p, PadicComplexValuation p → Prop} (h : EventuallyRingHom P) : holds_after_finite_extension P := by
  obtain ⟨N, hN, h⟩ := h
  exact ⟨⊥, inferInstance, N, hN, fun p hp hpd V hV hl _ => h p hp hpd V hV hl⟩

theorem eventually_ring_hom_of_valuation {Q : ℕ → ValuationSubring ℂ → Prop} (h : eventual_valuation_property Q) : EventuallyRingHom fun p v => Q p v.V := by
  obtain ⟨N, hN, h⟩ := h
  exact ⟨N, hN, fun p hp hpd V hV _ => h p hp hpd V hV⟩

theorem valuation_lt_one_of_single_combination {n : ℕ} (V : ValuationSubring ℂ) (l : ℕ) (c : Fin l → ℂ) (g : Fin l → Fin n → ℂ)
    (hc : ∀ i, c i ∈ V) (a : Fin n → ℂ) (hg : ∀ i, V.valuation (∑ e, a e * g i e) < 1) (b : Fin n)
    (hsum : ∑ i, c i • g i = Pi.single b 1) : V.valuation (a b) < 1 := by
  have local_valuation_transfer_of_variable_family : a b = ∑ i, c i * ∑ e, a e * g i e := by
    calc a b = ∑ e, a e * (∑ i, c i • g i) e := by rw [hsum]; simp [Pi.single_apply]
      _ = ∑ i, c i * ∑ e, a e * g i e := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [local_valuation_transfer_of_variable_family]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hc i))) (hg i)

theorem exists_algebraic_linear_combination {n : ℕ} (W : Set (Fin n → ℂ)) (halg : ∀ ξ ∈ W, ∀ b, ξ b ∈ Alg_100)
    (commuting_matrix_polynomial_relation : Submodule.span ℂ W = ⊤) (b : Fin n) : ∃ (l : ℕ) (c : Fin l → ℂ) (g : Fin l → Fin n → ℂ),
    (∀ i, c i ∈ Alg_100) ∧ (∀ i, g i ∈ W) ∧ ∑ i, c i • g i = Pi.single b 1 := by
  let ι : Alg_100 →+* ℂ := algebraMap Alg_100 ℂ
  let up : (Fin n → Alg_100) → (Fin n → ℂ) := fun η e => ι (η e)
  let W' : Set (Fin n → Alg_100) := {η | up η ∈ W}
  have hmem : (Pi.single b 1 : Fin n → Alg_100) ∈ Submodule.span Alg_100 W' := by
    by_contra hx
    obtain ⟨f, hf, is_unit_of_matrix_base_change⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
    let F : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun v => ∑ e, v e * ι (f (Pi.single e 1))
        map_add' := by intro v w; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intro r v; simp [Finset.mul_sum, mul_assoc] }
    have hF : ∀ η : Fin n → Alg_100, F (up η) = ι (f η) := by
      intro η
      have hf' : f η = ∑ e, η e * f (Pi.single e 1) := by
        rw [LinearMap.pi_apply_eq_sum_univ f η]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [smul_eq_mul]
        congr 2
        ext j; simp [Pi.single_apply, eq_comm]
      show ∑ e, ι (η e) * ι (f (Pi.single e 1)) = ι (f η)
      rw [hf', map_sum]
      simp [map_mul]
    have hW : ∀ ξ ∈ W, F ξ = 0 := by
      intro ξ hξ
      let η : Fin n → Alg_100 := fun e => ⟨ξ e, halg ξ hξ e⟩
      have hη : up η = ξ := rfl
      have h_mem_50 : η ∈ W' := by simpa [W', hη] using hξ
      have : f η = 0 := by
        have : f η ∈ (Submodule.span Alg_100 W').map f := Submodule.mem_map_of_mem (Submodule.subset_span h_mem_50)
        rw [is_unit_of_matrix_base_change] at this; simpa using this
      rw [← hη, hF, this, map_zero]
    have exists_det_difference_representation : Submodule.span ℂ W ≤ LinearMap.ker F := Submodule.span_le.2 fun ξ hξ => hW ξ hξ
    rw [commuting_matrix_polynomial_relation] at exists_det_difference_representation
    have h0 : F (up (Pi.single b 1)) = 0 := exists_det_difference_representation Submodule.mem_top
    rw [hF] at h0
    exact hf (by simpa [ι] using h0)
  obtain ⟨l, c, g, hs⟩ := Submodule.mem_span_set'.1 hmem
  refine ⟨l, fun i => ι (c i), fun i => up (g i), fun i => (c i).2, fun i => (g i).2, ?_⟩
  ext e
  have := congrArg (fun v : Fin n → Alg_100 => ι (v e)) hs
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at this
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, up, this]
  by_cases h : e = b <;> simp [Pi.single_apply, h]

theorem eval_homogeneous_smul_3 {T : CompatibleLevelOperators} (m : T.PadicComplexRealization) (s : ℂˣ) (x : T.X) (c : m.κ →₀ ℕ) :
    T.ev (s • x) (m.compare_compatible_matrix_images c) = s.1 ^ c.degree * T.ev x (m.compare_compatible_matrix_images c) := by
  have hz : ∀ i, T.ev (s • x) (m.z i) = s.1 * T.ev x (m.z i) := fun i => by
    simpa using m.map_zeta_ratio_inv_action i s x
  simp only [PadicComplexRealization.compare_compatible_matrix_images, Finsupp.prod, map_prod, map_pow, hz, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

theorem valuation_eq_one_of_witt_lifts {T : CompatibleLevelOperators} (m : T.PadicComplexRealization) (V : ValuationSubring ℂ) (x : T.X) (s : ℂˣ)
    (h1 : m.WittCoordinateLift V x) (h2 : m.WittCoordinateLift V (s • x)) : V.valuation s.1 = 1 := by
  have key : ∀ (y : T.X) (t : ℂˣ), m.WittCoordinateLift V y → m.WittCoordinateLift V (t • y) → V.valuation t.1 ≤ 1 := by
    intro y t hy h_loc_18247
    obtain ⟨c, hc, h_le_1258⟩ := hy.2
    have hint : T.ev (t • y) (m.compare_compatible_matrix_images c) ∈ V := by
      simp only [PadicComplexRealization.compare_compatible_matrix_images, Finsupp.prod, map_prod, map_pow]
      exact prod_mem fun i _ => pow_mem (h_loc_18247.1 i) _
    have exists_weighted_homogeneous_monic_relation : 0 < c.degree := by rw [m.common_positive_degree.2 c hc]; exact m.common_positive_degree.1
    rw [eval_homogeneous_smul_3] at hint
    have h := (V.valuation_le_one_iff _).2 hint
    rw [map_mul, map_pow, h_le_1258, mul_one] at h
    by_contra hlt
    exact absurd h (not_le.2 (one_lt_pow' (not_le.1 hlt) exists_weighted_homogeneous_monic_relation.ne'))
  refine le_antisymm (key x s h1 h2) ?_
  have h3 : V.valuation (s⁻¹).1 ≤ 1 := key (s • x) s⁻¹ h2 (by rwa [inv_smul_smul])
  calc (1 : _) = V.valuation (s.1 * (s⁻¹).1) := by simp
    _ = V.valuation s.1 * V.valuation (s⁻¹).1 := map_mul _ _ _
    _ ≤ V.valuation s.1 * 1 := by gcongr
    _ = V.valuation s.1 := mul_one _

theorem padic_condition_of_unit_smul {T : CompatibleLevelOperators} (V : ValuationSubring ℂ) (Δ : Subgroup T.G) (x : T.X) (s : ℂˣ)
    (hs : V.valuation s.1 = 1) (f : T.R) (h : padic_matrix_polynomial_condition V Δ x f) : padic_matrix_polynomial_condition V Δ (s • x) f := by
  intro η hη t ht
  have := h η hη (t * s) (by rw [Units.val_mul, map_mul, ht, hs, one_mul])
  rwa [T.adjoint_commutator_estimate, smul_smul]

theorem ideal_point_smul {T : CompatibleLevelOperators} (m : T.PadicComplexRealization) (V : ValuationSubring ℂ) (Δ : Subgroup T.G) (x : T.X) (s : ℂˣ)
    (hs : V.valuation s.1 = 1) (h : polynomial_ideal_point_set_condition m V Δ x) : polynomial_ideal_point_set_condition m V Δ (s • x) := by
  intro a ha
  apply h a
  have := padic_condition_of_unit_smul V Δ (s • x) s⁻¹ (by simp [hs]) a.1 ha
  rwa [inv_smul_smul] at this

theorem ideal_tuple_condition_mul_2 {T : CompatibleLevelOperators} {a b : ℕ} {f g : T.R} (hf : T.ideal_tuple_condition a f) (hg : T.ideal_tuple_condition b g) :
    T.ideal_tuple_condition (a + b) (f * g) := by
  intro s x
  have h1 : T.ev (s • x) f = s.1 ^ a * T.ev x f := hf s x
  have h2 : T.ev (s • x) g = s.1 ^ b * T.ev x g := hg s x
  show T.ev (s • x) (f * g) = s.1 ^ (a + b) * T.ev x (f * g)
  rw [map_mul, map_mul, h1, h2, pow_add]; ring

theorem ideal_tuple_condition_pow {T : CompatibleLevelOperators} {a : ℕ} {f : T.R} (hf : T.ideal_tuple_condition a f) (k : ℕ) : T.ideal_tuple_condition (a * k) (f ^ k) := by
  intro s x
  have h1 : T.ev (s • x) f = s.1 ^ a * T.ev x f := hf s x
  show T.ev (s • x) (f ^ k) = s.1 ^ (a * k) * T.ev x (f ^ k)
  rw [map_pow, map_pow, h1, mul_pow, pow_mul]

theorem ideal_tuple_condition_of_mul {T : CompatibleLevelOperators} (hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0) {f g P : T.R} {j N : ℕ}
    (hg : T.ideal_tuple_condition j g) (hg0 : g ≠ 0) (hP : T.ideal_tuple_condition N P) (he : f * g = P) : T.ideal_tuple_condition (N - j) f := by
  obtain ⟨L, u, hu, hfu⟩ := T.transfer_invariant_valuation_predicate f
  have key : ∀ i ∈ Finset.range L, i + j ≠ N → u i = 0 := by
    intro i hi eva_108
    have hz : u i * g = 0 := by
      apply hG
      intro x
      let Q : Polynomial ℂ := (∑ i' ∈ Finset.range L, Polynomial.monomial (i' + j) (T.ev x (u i' * g))) -
        Polynomial.monomial N (T.ev x P)
      have scaled_root_bound : ∀ s : ℂˣ, Q.eval s.1 = 0 := by
        intro s
        simp only [Q, Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_monomial]
        have hs : ∀ i', T.ev (s • x) (u i' * g) = s.1 ^ (i' + j) * T.ev x (u i' * g) := fun i' =>
          ideal_tuple_condition_mul_2 (hu i') hg s x
        have hsP : T.ev (s • x) P = s.1 ^ N * T.ev x P := hP s x
        have h := congrArg (T.ev (s • x)) he
        rw [hfu, Finset.sum_mul, map_sum, hsP] at h
        simp only [hs] at h
        rw [sub_eq_zero]
        simpa [mul_comm] using h
      have hQ : Q = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        refine Set.Infinite.mono (s := ({0}ᶜ : Set ℂ)) ?_ (Set.finite_singleton 0).infinite_compl
        intro z hz
        exact scaled_root_bound (Units.mk0 z hz)
      have hc := congrArg (fun q => Polynomial.coeff q (i + j)) hQ
      simpa [Q, Polynomial.coeff_monomial, Polynomial.finset_sum_coeff, eva_108.symm, hi] using hc
    exact (mul_eq_zero.1 hz).resolve_right hg0
  intro s x
  show T.ev (s • x) f = s.1 ^ (N - j) * T.ev x f
  by_cases h_le_4657 : j ≤ N ∧ N - j < L
  · have hf' : f = u (N - j) := by
      rw [hfu, Finset.sum_eq_single (N - j)]
      · intro i hi eva_108; exact key i hi (by omega)
      · intro h; exact absurd (Finset.mem_range.2 h_le_4657.2) h
    rw [hf']; exact hu (N - j) s x
  · have eq_zero_of_rat_mul_integral : f = 0 := by
      rw [hfu]
      refine Finset.sum_eq_zero fun i hi => key i hi ?_
      intro h; apply h_le_4657; have := Finset.mem_range.1 hi; constructor <;> omega
    rw [eq_zero_of_rat_mul_integral]; simp

theorem ideal_tuple_condition_jacobian {T : CompatibleLevelOperators} (hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0) (m : T.PadicComplexRealization) (I : FiniteRelationWitnesses m) :
    T.ideal_tuple_condition (T.k * (T.n + 1) + 1) (m.J I) := by
  have ht : ∀ b : Fin T.n, ∃ t : T.F, T.φ t = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)) := fun b =>
    (T.mem_range_iff_exists_quotient _).2 ⟨1, _, _, m.map_zeta_ratio_inv_action _, m.map_zeta_ratio_inv_action _, rfl⟩
  choose t ht using ht
  have hj := m.jac I t ht
  obtain ⟨j, f', g', hf', hg', he⟩ :=
    (T.mem_range_iff_exists_quotient (T.φ ((T.h : T.F) * (Matrix.of fun a b => T.d a (t b)).det ^ T.k))).1 ⟨_, rfl⟩
  have wed_100 : T.compact_chart_density_gluing t = T.ι T.ν * (T.ι f' / T.ι g') := by rw [CompatibleLevelOperators.compact_chart_density_gluing, he]
  by_cases hg0 : g' = 0
  · have h0 : T.ι (m.J I) = 0 := by rw [hj, wed_100, hg0, map_zero, div_zero, mul_zero, mul_zero]
    have blo_104 : m.J I = 0 := IsFractionRing.injective T.R T.Ω (by rw [h0, map_zero])
    rw [blo_104]; intro s x; show T.ev (s • x) 0 = _; simp
  · have eva_108 : T.ι g' ≠ 0 := fun h => hg0 (IsFractionRing.injective T.R T.Ω (by rw [h, map_zero]))
    have hP : m.J I * g' = m.z (I 0) ^ (T.k * (T.n + 1)) * T.ν * f' := by
      apply IsFractionRing.injective T.R T.Ω
      rw [map_mul, hj, wed_100]
      simp only [map_mul, map_pow]
      have hc : T.ι f' / T.ι g' * T.ι g' = T.ι f' := div_mul_cancel₀ _ eva_108
      linear_combination (T.ι (m.z (I 0)) ^ (T.k * (T.n + 1)) * T.ι T.ν) * hc
    have exists_weighted_homogeneous_monic_relation : T.ideal_tuple_condition (1 * (T.k * (T.n + 1)) + 1 + j) (m.z (I 0) ^ (T.k * (T.n + 1)) * T.ν * f') :=
      ideal_tuple_condition_mul_2 (ideal_tuple_condition_mul_2 (ideal_tuple_condition_pow (m.map_zeta_ratio_inv_action _) _) T.denominator_ne_zero_and_spec.2) hf'
    have := ideal_tuple_condition_of_mul hG hg' hg0 exists_weighted_homogeneous_monic_relation hP
    have intertwine_transformed_operator : 1 * (T.k * (T.n + 1)) + 1 + j - j = T.k * (T.n + 1) + 1 := by omega
    rwa [intertwine_transformed_operator] at this

theorem ideal_tuple_condition_derivation {T : CompatibleLevelOperators} (hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0) (m : T.PadicComplexRealization)
    (c : m.κ →₀ ℕ) (I : FiniteRelationWitnesses m) : T.ideal_tuple_condition (c.degree + (1 + (T.k * (T.n + 1) + 1))) (transfer_derivation_bounds m c I) :=
  ideal_tuple_condition_mul_2 (fun s x => eval_homogeneous_smul_3 m s x c) (ideal_tuple_condition_mul_2 (m.map_zeta_ratio_inv_action _) (ideal_tuple_condition_jacobian hG m I))

theorem eval_ne_zero_of_smul {T : CompatibleLevelOperators} {d : ℕ} {h : T.R} (hd : T.ideal_tuple_condition d h) (s : ℂˣ) (y : T.X)
    (eva_108 : T.ev (s • y) h ≠ 0) : T.ev y h ≠ 0 := fun h0 => eva_108 (by
  have e : T.ev (s • y) h = s.1 ^ d * T.ev y h := hd s y
  rw [e, h0, mul_zero])

theorem eventual_valuation_property_mono {P Q : ℕ → ValuationSubring ℂ → Prop} (h : eventual_valuation_property P) (hPQ : ∀ p V, P p V → Q p V) :
    eventual_valuation_property Q := by
  obtain ⟨N, hN, h⟩ := h
  exact ⟨N, hN, fun p hp hpd V hV => hPQ p V (h p hp hpd V hV)⟩

theorem finite_extension_property_mono {P Q : ∀ p, PadicComplexValuation p → Prop} (h : holds_after_finite_extension P) (hPQ : ∀ p v, P p v → Q p v) : holds_after_finite_extension Q := by
  obtain ⟨K, hK, N, hN, h⟩ := h
  exact ⟨K, hK, N, hN, fun p hp hpd V hV hl hs => hPQ p ⟨V, hl⟩ (h p hp hpd V hV hl hs)⟩

abbrev root_coordinate_space {D : IsHypersurfacePresentation} (c : complex_coordinate_condition D.n ℝ) (𝔱 : RootCorootAxioms D.n) := {U : RootCorootAxioms D.n // root_coroot_compatibility c 𝔱 U}

theorem intermediate_field_valuation_bound_holds : local_polynomial_valuation_of_field_extension := by
  intro h_arg_6975 h_arg_6647 h_arg_7224 h_arg_7830 h_arg_13548 h_arg_272 h_loc_8440 h_arg_12793 h_arg_7542 h_arg_7916 h_arg_14190
  intro S hS D c 𝔱 M T o m contains_special_linear_2 hM h3 hIs
  have hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0 := (h_arg_6647 T).1
  obtain ⟨h_loc_15807, h_mem_1007, -⟩ := h_loc_8440 D c 𝔱 contains_special_linear_2
  have hB := h_arg_272 D (S.C D) M T o m hM h3 hIs
  obtain ⟨x₀, h_cont_94, h_arg_13409⟩ := hB.1 c h_loc_15807
  have h_subset_83 : c ∈ D.X := h_loc_15807.1
  obtain ⟨s₀, hs₀⟩ : ∃ s : ℂˣ, x₀ = s • o.sec c :=
    (o.im.2 _ _).1 ((o.sc c h_subset_83).1.trans h_cont_94.symm)
  haveI : Finite (root_coordinate_space c 𝔱) := h_mem_1007.to_subtype
  haveI : Fintype (root_coordinate_space c 𝔱) := Fintype.ofFinite _
  obtain ⟨K, hK, N, hN, hL'⟩ := h_arg_14190 S hS D c 𝔱 M T o m contains_special_linear_2 hM h3 hIs
  refine ⟨K, hK, N, hN, fun r hr hrN is_projective_tensor_power hVr hl h_loc_18939 => ?_⟩
  have hLr := hL' r hr hrN is_projective_tensor_power hVr hl h_loc_18939
  choose W h_finite_114 h_loc_13403 h_loc_999 h_arg_9683 using
    fun (q : root_coordinate_space c 𝔱 × FiniteRelationWitnesses m) => hLr q.1.1 q.1.2 x₀ h_cont_94 h_arg_13409 q.2
  have hAI : ∀ q : FiniteRelationWitnesses m × Fin (T.n + 1), eventual_valuation_property fun _ V =>
      Submodule.span ℂ (⋃ u : root_coordinate_space c 𝔱, W (u, q.1)) = ⊤ →
      ∃ (l : ℕ) (a : Fin l → ℂ) (g : Fin l → Fin (T.n + 1) → ℂ), (∀ i, a i ∈ V) ∧
        (∀ i, g i ∈ ⋃ u : root_coordinate_space c 𝔱, W (u, q.1)) ∧ ∑ i, a i • g i = Pi.single q.2 1 := by
    intro q
    by_cases commuting_matrix_polynomial_relation : Submodule.span ℂ (⋃ u : root_coordinate_space c 𝔱, W (u, q.1)) = ⊤
    · obtain ⟨l, a, g, ha, hg, hs⟩ := exists_algebraic_linear_combination _ (fun ξ hξ => by
          obtain ⟨u, hu⟩ := Set.mem_iUnion.1 hξ
          exact h_loc_13403 _ ξ hu) commuting_matrix_polynomial_relation q.2
      have := eventual_valuation_forall_finite (P := fun i _ V => a i ∈ V) fun i => algebraic_integral_away_from_finite_primes (a i) (ha i)
      exact eventual_valuation_property_mono this fun p V hV _ => ⟨l, a, g, hV, hg, hs⟩
    · exact ⟨1, one_pos, fun p _ _ V _ h => absurd h commuting_matrix_polynomial_relation⟩
  have A1 := finite_extension_forall h_arg_9683
  have A2 := finite_extension_of_eventually hB.2
  have root_pairing_trichotomy_2 := finite_extension_of_eventually (h_arg_7916 D (S.C D) M T o m hM h3 hIs)
  obtain ⟨N₄, h_arg_8395, matrix_differential_eq⟩ := hS D D
  have derivative_independence : holds_after_finite_extension fun p v => ∀ d α y, WeightedPullbackData D D d α → admissible_real_coordinates v (S.C D) y → admissible_real_coordinates v (S.C D) (trdeg_of_independent_coordinate_polynomials α y) :=
    finite_extension_of_eventually ⟨N₄, h_arg_8395, fun p hp hpd V hV h => (matrix_differential_eq p hp hpd ⟨V, h⟩).2.1⟩
  have differential_independence_3 := finite_extension_of_eventually (eventually_ring_hom_of_valuation ((h_arg_6975 T m m).2 x₀ h_arg_13409))
  have local_analytic_sublevel_bound_1 := finite_extension_of_eventually (eventually_ring_hom_of_valuation (eventual_valuation_forall_finite hAI))
  have h_le_6895 : 0 < Nat.card (GL (Fin D.n) (ZMod r)) := by
    haveI : NeZero r := ⟨hr.ne_zero⟩
    exact Nat.card_pos
  have local_section_differentiability_condition : holds_after_finite_extension fun p (_ : PadicComplexValuation p) => p ≠ r ∧ ¬ p ∣ r * Nat.card (GL (Fin D.n) (ZMod r)) :=
    finite_extension_of_eventually (eventually_ring_hom_of_valuation (Q := fun p _ => p ≠ r ∧ ¬ p ∣ r * Nat.card (GL (Fin D.n) (ZMod r)))
      ⟨r * Nat.card (GL (Fin D.n) (ZMod r)), Nat.mul_pos hr.pos h_le_6895, fun p hp hpd V hV =>
        ⟨fun h => hpd (by rw [h]; exact dvd_mul_right _ _), hpd⟩⟩)
  unfold subalgebra_compatibility
  refine finite_extension_property_mono (finite_extension_and_1 A1 (finite_extension_and_1 A2 (finite_extension_and_1 root_pairing_trichotomy_2 (finite_extension_and_1 derivative_independence
    (finite_extension_and_1 differential_independence_3 (finite_extension_and_1 local_analytic_sublevel_bound_1 local_section_differentiability_condition)))))) ?_
  rintro p v ⟨h1, h2, h_loc_24669, h4, h5, abv_100, hpr, hcard⟩ Δ x hΔ hxc h_arg_5962
  have h_loc_19712 := h2.1
  obtain ⟨s, hs⟩ : ∃ s : ℂˣ, x = s • x₀ := (o.im.2 _ _).1 (h_cont_94.trans hxc.symm)
  have finite_family_of_valuation_bound : v.V.valuation s.1 = 1 := valuation_eq_one_of_witt_lifts m v.V x₀ s h5 (hs ▸ h_arg_5962)
  rw [hs]
  refine ideal_point_smul m v.V Δ x₀ s finite_family_of_valuation_bound ?_
  obtain ⟨I, τ, h_arg_13405⟩ := (h_arg_7830 T m v.V p h_loc_19712 x₀).1 h5
  have h_loc_8746 : preserves_product_and_polynomial m v.V Δ := by
    intro η hη
    obtain ⟨⟨j, hj⟩, -⟩ := (hΔ η).1 hη
    have hcop : Nat.Coprime (r ^ j) p :=
      Nat.Coprime.pow_left j ((Nat.coprime_primes hr h_loc_19712.1).2 (Ne.symm hpr))
    have szp_100 : r ^ j ∈ filtered_action_condition D.n p := ⟨pow_pos hr.pos j, fun l hl h_diff_61 => by
      have := (Nat.prime_dvd_prime_iff_eq hl hr).1 (hl.dvd_of_dvd_pow h_diff_61)
      subst this; exact hcard⟩
    exact h_loc_24669 h4 (r ^ j) hcop (Or.inl szp_100) η hj η (Subgroup.mem_zpowers η)
  apply h_arg_13548 T m v.V p h_loc_19712 Δ x₀ I τ h_loc_8746 h_arg_13405
  intro j f hfB h_loc_4093 hfI h_ne_zero_128 b
  obtain ⟨c', hc', h_arg_4076⟩ := h_arg_13405.2.1
  have h_ne_zero_207 : T.ev x₀ (transfer_derivation_bounds m c' I) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h_arg_4076; exact zero_ne_one h_arg_4076
  have eva_108 : T.ev (o.sec c) (transfer_derivation_bounds m c' I) ≠ 0 :=
    eval_ne_zero_of_smul (ideal_tuple_condition_derivation hG m c' I) s₀ (o.sec c) (by rw [← hs₀]; exact h_ne_zero_207)
  have commuting_matrix_polynomial_relation := h_arg_7542 D (S.C D) M T o m hM h3 hIs c 𝔱 contains_special_linear_2 c' hc' I eva_108
  have h_loc_15016 : Submodule.span ℂ (⋃ u : root_coordinate_space c 𝔱, W (u, I)) = ⊤ := by
    rw [eq_top_iff, ← commuting_matrix_polynomial_relation, Submodule.span_le]
    intro ξ hξ
    simp only [Set.mem_iUnion] at hξ
    obtain ⟨U, hU, hξ⟩ := hξ
    exact Submodule.span_mono (Set.subset_iUnion (fun u : root_coordinate_space c 𝔱 => W (u, I)) ⟨U, hU⟩)
      (h_loc_999 (⟨U, hU⟩, I) hξ)
  obtain ⟨l, a, g, ha, hg, hsum⟩ := abv_100 (I, b) h_loc_15016
  refine valuation_lt_one_of_single_combination v.V l a g ha (fun e => coeff (.single e 1) (τ f)) ?_ b hsum
  intro i
  obtain ⟨u, hu⟩ := Set.mem_iUnion.1 (hg i)
  obtain ⟨h_loc_24364, Δ', -, h_loc_21985⟩ := (h_arg_12793 D (S.C D) M T o m hM h3 hIs).1 r M u.1
  have h_mem_816 : padic_matrix_polynomial_condition v.V Δ' x₀ (f * f) := by
    intro η hη t ht
    have complex_coordinates : η ∈ Δ := (hΔ η).2 ((h_loc_21985 η).1 hη).1
    have := h_ne_zero_128 η complex_coordinates t ht
    rw [map_mul, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' this.le) this
  obtain ⟨symmetric_shear_conjugation, hg0, -, hW⟩ := (h1 (u, I)).2 Δ' j j h_loc_21985 f hfB f hfB h_loc_4093 h_loc_4093
    (fun y I' τ' h => ⟨hfI y I' τ' h, hfI y I' τ' h⟩) h_mem_816
  have h_loc_1196 : symmetric_shear_conjugation = f := by simpa using hg0
  subst h_loc_1196
  exact hW τ h_arg_13405 (g i) hu

end finite_scale_index.ValuationLinearAlgebra
