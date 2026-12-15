import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

namespace base_condition_holds_3

open MvPolynomial

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem valuation_of_nonzero_constant_coeff {O : ValuationSubring K} {x : K} (hx : x ≠ 0) (h1 : x ∈ O)
    (h2 : x⁻¹ ∈ O) : O.valuation x = 1 := by
  have a1 := (O.valuation_le_one_iff x).2 h1
  have a2 := (O.valuation_le_one_iff _).2 h2
  have hm : O.valuation x * O.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  refine le_antisymm a1 ?_
  calc (1 : O.ValueGroup) = O.valuation x * O.valuation x⁻¹ := hm.symm
    _ ≤ O.valuation x := mul_le_of_le_one_right' a2

theorem valuation_of_not_mem_prime {Y : ProjectiveImageCriterion L K} {b : Fin (Y.M + 1)} {finite_witnesses_for_derivation_defect_drop : ValuationSubring K}
    {c1 : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)} (h_loc_15053 : (finite_witnesses_for_derivation_defect_drop : Set K) = Y.localRing_1 b c1)
    {α : Y.exists_chart_for_parameter_fiber b} (hα : α ∉ c1.asIdeal) : finite_witnesses_for_derivation_defect_drop.valuation (α : K) = 1 := by
  refine valuation_of_nonzero_constant_coeff (coe_ne_zero_of_not_mem_prime_2 hα) ?_ ?_
  · rw [← SetLike.mem_coe, h_loc_15053]; exact mem_local_ring_of_mem_ring c1 α.2
  · rw [← SetLike.mem_coe, h_loc_15053]; exact inv_mem_local_ring hα

theorem mem_prime_of_valuation_lt_one {Y : ProjectiveImageCriterion L K} {b : Fin (Y.M + 1)} {finite_witnesses_for_derivation_defect_drop : ValuationSubring K}
    {c1 : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)} (h_loc_15053 : (finite_witnesses_for_derivation_defect_drop : Set K) = Y.localRing_1 b c1)
    {α : Y.exists_chart_for_parameter_fiber b} (hlt : finite_witnesses_for_derivation_defect_drop.valuation (α : K) < 1) : α ∈ c1.asIdeal := by
  by_contra hn
  rw [valuation_of_not_mem_prime h_loc_15053 hn] at hlt
  exact lt_irrefl _ hlt

theorem projective_local_ring_criterion {Y : ProjectiveImageCriterion L K} {b : Fin (Y.M + 1)} {O finite_witnesses_for_derivation_defect_drop : ValuationSubring K}
    (h : ∀ a ∈ Y.exists_chart_for_parameter_fiber b, a ∈ O) {c1 : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)}
    (hc1 : c1.asIdeal ≤ (exists_balanced_affine_rescaling O h).asIdeal) (h_loc_15053 : (finite_witnesses_for_derivation_defect_drop : Set K) = Y.localRing_1 b c1)
    {x : K} (hx : x ∈ Y.localRing_1 b (exists_balanced_affine_rescaling O h)) (hlt : finite_witnesses_for_derivation_defect_drop.valuation x < 1) :
    O.valuation x < 1 := by
  obtain ⟨s, hs, hsx⟩ := hx
  have hs1 : finite_witnesses_for_derivation_defect_drop.valuation (s : K) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff, ← SetLike.mem_coe, h_loc_15053]
    exact mem_local_ring_of_mem_ring c1 s.2
  have h1 : finite_witnesses_for_derivation_defect_drop.valuation (((⟨_, hsx⟩ : Y.exists_chart_for_parameter_fiber b)) : K) < 1 := by
    show finite_witnesses_for_derivation_defect_drop.valuation ((s : K) * x) < 1
    rw [map_mul]; exact (mul_le_of_le_one_left' hs1).trans_lt hlt
  have h2 : O.valuation ((s : K) * x) < 1 := hc1 (mem_prime_of_valuation_lt_one h_loc_15053 h1)
  have hs' : ¬ O.valuation (s : K) < 1 := hs
  have wed_100 : O.valuation (s : K) = 1 :=
    le_antisymm ((O.valuation_le_one_iff _).2 (h _ s.2)) (not_lt.1 hs')
  rwa [map_mul, wed_100, one_mul] at h2

theorem eval_fin_succ_equiv {n : ℕ} (z : Fin n → K) (a : K) (P : MvPolynomial (Fin (n + 1)) L) :
    aeval (Fin.cons a z : Fin (n + 1) → K) P =
      Polynomial.eval₂ (aeval z).toRingHom a (MvPolynomial.finSuccEquiv L n P) := by
  refine MvPolynomial.induction_on (motive := fun P => aeval (Fin.cons a z : Fin (n + 1) → K) P =
      Polynomial.eval₂ (aeval z).toRingHom a (MvPolynomial.finSuccEquiv L n P)) P ?_ ?_ ?_
  · intro r
    simp [MvPolynomial.finSuccEquiv_apply]
  · intro p q hp hq
    rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  · intro p i hp
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · simp [MvPolynomial.finSuccEquiv_X_succ]

theorem eval₂_mem (S : Subalgebra L K) {n : ℕ} (z : Fin n → K) (hz : ∀ i, z i ∈ S) {a : K}
    (ha : a ∈ S) (F : Polynomial (MvPolynomial (Fin n) L)) :
    Polynomial.eval₂ (aeval z).toRingHom a F ∈ S := by
  have hG : ∀ G : MvPolynomial (Fin n) L, aeval z G ∈ S := fun G => by
    refine MvPolynomial.induction_on (motive := fun G => aeval z G ∈ S) G ?_ ?_ ?_
    · intro r; rw [aeval_C]; exact S.algebraMap_mem r
    · intro p q hp hq; rw [map_add]; exact S.add_mem hp hq
    · intro p i hp; rw [map_mul, aeval_X]; exact S.mul_mem hp (hz i)
  have e : ∀ G : MvPolynomial (Fin n) L, (aeval z).toRingHom G = aeval z G := fun _ => rfl
  rw [Polynomial.eval₂_eq_sum_range]
  refine S.sum_mem fun i _ => ?_
  rw [e]
  exact S.mul_mem (hG _) (S.pow_mem ha _)

theorem rescaled_ideal_valuation_condition {n : ℕ} {Y : ProjectiveImageCriterion L K} {b : Fin (Y.M + 1)} {O finite_witnesses_for_derivation_defect_drop : ValuationSubring K}
    (h : ∀ a ∈ Y.exists_chart_for_parameter_fiber b, a ∈ O) {c1 : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)}
    (hc1 : c1.asIdeal ≤ (exists_balanced_affine_rescaling O h).asIdeal) (h_loc_15053 : (finite_witnesses_for_derivation_defect_drop : Set K) = Y.localRing_1 b c1)
    (z : Fin n → K) (hme_109 : SeparatedBasisData L O z) (hz : ∀ i, z i ∈ Y.localRing_1 b (exists_balanced_affine_rescaling O h))
    (P : MvPolynomial (Fin (n + 1)) L) (hP : P ≠ 0) (a : Y.exists_chart_for_parameter_fiber b)
    (ha : a ∈ (exists_balanced_affine_rescaling O h).asIdeal)
    (hlt : finite_witnesses_for_derivation_defect_drop.valuation (aeval (Fin.cons (a : K) z : Fin (n + 1) → K) P) < 1) :
    a ∈ c1.asIdeal := by
  by_contra hac
  have hva : finite_witnesses_for_derivation_defect_drop.valuation (a : K) = 1 := valuation_of_not_mem_prime h_loc_15053 hac
  set Q := MvPolynomial.finSuccEquiv L n P with h_loc_22225
  have h_ne_zero_368 : Q ≠ 0 := by
    rw [h_loc_22225]; exact (MvPolynomial.finSuccEquiv L n).injective.ne_iff' (map_zero _) |>.2 hP
  obtain ⟨Q', hQ'⟩ : Polynomial.X ^ Q.natTrailingDegree ∣ Q :=
    Polynomial.X_pow_dvd_iff.2 fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hc0 : Q'.coeff 0 ≠ 0 := by
    have e := Polynomial.coeff_X_pow_mul Q' Q.natTrailingDegree 0
    rw [zero_add, ← hQ'] at e
    rw [← e]
    exact mt Polynomial.trailingCoeff_eq_zero.1 h_ne_zero_368
  set ψ := (aeval z : MvPolynomial (Fin n) L →ₐ[L] K).toRingHom
  have hloc : ∀ F, Polynomial.eval₂ ψ (a : K) F ∈ exists_column_choice_for_det_product (exists_balanced_affine_rescaling O h) :=
    eval₂_mem _ z hz (mem_local_ring_of_mem_ring _ a.2)
  have hR1 : finite_witnesses_for_derivation_defect_drop.valuation (Polynomial.eval₂ ψ (a : K) Q') < 1 := by
    rw [eval_fin_succ_equiv, ← h_loc_22225, hQ', Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, map_mul,
      map_pow, hva, one_pow, one_mul] at hlt
    exact hlt
  have h_le_389 := projective_local_ring_criterion h hc1 h_loc_15053 (hloc Q') hR1
  have hsplit := Polynomial.divX_mul_X_add Q'
  rw [← hsplit, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at h_le_389
  have h_loc_534 : O.valuation (ψ (Q'.coeff 0)) = 1 := hme_109 _ hc0
  have h_loc_18716 : O.valuation (Polynomial.eval₂ ψ (a : K) Q'.divX * (a : K)) <
      O.valuation (ψ (Q'.coeff 0)) := by
    rw [h_loc_534, map_mul]
    have hd : O.valuation (Polynomial.eval₂ ψ (a : K) Q'.divX) ≤ 1 :=
      (O.valuation_le_one_iff _).2 (local_ring_subset_valuation_ring O h (hloc _))
    exact (mul_le_of_le_one_left' hd).trans_lt ha
  rw [Valuation.map_add_eq_of_lt_right _ h_loc_18716, h_loc_534] at h_le_389
  exact lt_irrefl _ h_le_389

end base_condition_holds_3

theorem base_condition_holds_3 : meromorphic_valuation_of_comparison := by
  intro hSC h_loc_20087 hlo_138 L K _ _ _ _ Y p b O z hT hM hO h hme_109 hz
  classical
  have hL : ∀ a : L, algebraMap L K a ∈ O := fun a => h _ ((Y.exists_chart_for_parameter_fiber b).algebraMap_mem a)
  obtain _ | n := p
  · obtain ⟨P, i, -⟩ := hlo_138 L K 0 O Fin.elim0 hT hO hL (fun i => i.elim0)
    exact i.elim0
  have aev_102 := hSC L K Y (n + 1) hT hM b
  have : Algebra.FiniteType L (Y.exists_chart_for_parameter_fiber b) := (Subalgebra.fg_iff_finiteType _).1 aev_102.1
  have : IsNoetherianRing (Y.exists_chart_for_parameter_fiber b) := Algebra.FiniteType.isNoetherianRing L _
  set c := exists_balanced_affine_rescaling O h with h_arg_12545
  obtain ⟨a0, h_arg_3243, ha0⟩ : ∃ a0 ∈ c.asIdeal, a0 ≠ 0 := by
    by_contra! szp_100
    refine hO (eq_top_iff.2 fun y _ => ?_)
    obtain ⟨α, s, hα, hs, hs0, rfl⟩ := exists_factor_of_residue_zero Y b y
    refine local_ring_subset_valuation_ring O h ⟨⟨s, hs⟩, fun hm => hs0 ?_, ?_⟩
    · exact congrArg Subtype.val (szp_100 _ hm)
    · show s * (α / s) ∈ Y.exists_chart_for_parameter_fiber b
      rwa [mul_div_cancel₀ _ hs0]
  have : Submodule.IsPrincipal (Ideal.span {a0}) := ⟨⟨a0, rfl⟩⟩
  obtain ⟨h_loc_7735, stable_subspace_of_commuting_span, hle⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem _).2 h_arg_3243)
  have hpr : h_loc_7735.IsPrime := stable_subspace_of_commuting_span.1.1
  have h_le_2133 : h_loc_7735.height = 1 := by
    refine le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ stable_subspace_of_commuting_span)
      (Order.one_le_iff_ne_zero.2 fun h0 => ha0 ?_)
    have hb := Ideal.height_eq_zero_iff_eq_bot.1 h0
    have : a0 ∈ h_loc_7735 := stable_subspace_of_commuting_span.1.2 (Ideal.subset_span rfl)
    rw [hb] at this
    exact (Submodule.mem_bot _).1 this
  set c1 : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b) := ⟨h_loc_7735, hpr⟩
  obtain ⟨finite_witnesses_for_derivation_defect_drop, height_ratio_le, h_loc_15053⟩ := h_loc_20087 L K (n + 1) (Y.exists_chart_for_parameter_fiber b) aev_102 hT c1 h_le_2133
  have h_loc_14587 : (finite_witnesses_for_derivation_defect_drop : Set K) = Y.localRing_1 b c1 := h_loc_15053
  have h_loc_22856 : ∀ q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b), q.asIdeal ≤ c.asIdeal → ∀ i,
      z i ∈ Y.localRing_1 b q := by
    intro q hq i
    obtain ⟨g, hg, k, hk, hkv, hzi⟩ := hz i
    have matrix_comparison_of_local_data : k ≠ 0 := by
      intro matrix_comparison_of_local_data; rw [matrix_comparison_of_local_data, map_zero] at hkv; exact zero_ne_one hkv
    refine ⟨⟨k, hk⟩, fun hm => ?_, ?_⟩
    · have : O.valuation k < 1 := hq hm
      rw [hkv] at this; exact lt_irrefl _ this
    · show k * z i ∈ Y.exists_chart_for_parameter_fiber b
      rwa [hzi, mul_div_cancel₀ _ matrix_comparison_of_local_data]
  have h_loc_17496 : c.asIdeal ≤ h_loc_7735 := by
    intro a ha
    by_cases h_loc_12293 : a = 0
    · rw [h_loc_12293]; exact zero_mem _
    have hy : ∀ i, (Fin.cons (a : K) z : Fin (n + 1) → K) i ∈ finite_witnesses_for_derivation_defect_drop := by
      refine Fin.cases ?_ (fun j => ?_)
      · rw [Fin.cons_zero, ← SetLike.mem_coe, h_loc_14587]; exact mem_local_ring_of_mem_ring c1 a.2
      · rw [Fin.cons_succ, ← SetLike.mem_coe, h_loc_14587]; exact h_loc_22856 c1 hle j
    obtain ⟨P, i, hlt, has_deriv_at_radial_eval⟩ := hlo_138 L K (n + 1) finite_witnesses_for_derivation_defect_drop _ hT height_ratio_le.2.1 height_ratio_le.1 hy
    have hP : P ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, map_zero] at has_deriv_at_radial_eval
      exact zero_ne_one has_deriv_at_radial_eval
    exact base_condition_holds_3.rescaled_ideal_valuation_condition h (c1 := c1) hle h_loc_14587 z hme_109 (h_loc_22856 c le_rfl) P hP a ha hlt
  have h_loc_5494 : c1 = c := PrimeSpectrum.ext (le_antisymm hle h_loc_17496)
  rw [h_loc_5494] at h_loc_14587
  refine ⟨hO, b, c, Set.ext fun x =>
    ⟨fun hx => ?_, fun hx => local_ring_subset_valuation_ring O h hx⟩⟩
  rw [← h_loc_14587]
  by_contra hx1
  have hx0 : x ≠ 0 := by rintro rfl; exact hx1 (zero_mem finite_witnesses_for_derivation_defect_drop)
  have hinv : x⁻¹ ∈ finite_witnesses_for_derivation_defect_drop := (finite_witnesses_for_derivation_defect_drop.mem_or_inv_mem x).resolve_left hx1
  have h_lt_299 : finite_witnesses_for_derivation_defect_drop.valuation x⁻¹ < 1 := by
    refine lt_of_le_of_ne ((finite_witnesses_for_derivation_defect_drop.valuation_le_one_iff _).2 hinv) fun he => hx1 ?_
    rw [map_inv₀, inv_eq_one] at he
    exact (finite_witnesses_for_derivation_defect_drop.valuation_le_one_iff _).1 he.le
  have hxl : x⁻¹ ∈ Y.localRing_1 b c := by rw [← h_loc_14587]; exact hinv
  have hlt := base_condition_holds_3.projective_local_ring_criterion h le_rfl h_loc_14587 hxl h_lt_299
  have h_loc_13692 : O.valuation x ≤ 1 := (O.valuation_le_one_iff _).2 hx
  have hm : O.valuation x * O.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
  have := (mul_le_of_le_one_left' h_loc_13692).trans_lt hlt
  rw [hm] at this
  exact lt_irrefl _ this

end w_arith.ValuedFieldExtensions_1
