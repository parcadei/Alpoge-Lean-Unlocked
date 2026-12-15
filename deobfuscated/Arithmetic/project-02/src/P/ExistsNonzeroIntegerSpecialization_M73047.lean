module
public import P.ToProperIntegralVariety_M25134
public import P.ExistsAnalyticInverseAdd_M62924

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness
open AlgebraicGeometry NumberField Module MvPolynomial TopologicalSpace IsDedekindDomain
  w_arith.V.SchemeSetting_1 ProperIntegralVariety

namespace has_rational_point

variable {k : Type} [Field k] [NumberField k]

private def exists_nonzero_integer_specialization (V : ProperIntegralSchemeData k) (b : Fin (V.M + 1))
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) : V.K :=
  aeval (fun i => V.coord i / V.coord b) (g.map (algebraMap (𝓞 k) k))

omit [NumberField k] in
private theorem aeval_div_homogeneous {K : Type} [Field K] [Algebra k K] {n : ℕ}
    (G : MvPolynomial (Fin n) (𝓞 k)) {d : ℕ} (hG : G.IsHomogeneous d) (y : Fin n → K) (c : K) :
    aeval (fun i => y i / c) (G.map (algebraMap (𝓞 k) k)) =
      aeval y (G.map (algebraMap (𝓞 k) k)) / c ^ d := by
  classical
  simp only [aeval_def, eval₂_map]
  rw [eval₂_eq', eval₂_eq', Finset.sum_div]
  refine Finset.sum_congr rfl fun α hα => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, α i = d := by
    have h := hG (mem_support_iff.1 hα)
    rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  rw [mul_div_assoc]
  congr 1
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]

omit [NumberField k] in
private theorem formal_series_relation_specialization (V : ProperIntegralSchemeData k) {x : V.X} {b : Fin (V.M + 1)}
    (hx : x ∈ (V.exists_chart_for_parameter_fiber b).1) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) :
    formal_series_relation x (exists_nonzero_integer_specialization V b g) := by
  refine (V.chart_relation_iff b _).2 ?_ x hx
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

omit [NumberField k] in
private theorem formal_series_relation_aeval_and_value (V : ProperIntegralSchemeData k) {F : Type} [Field F] [Algebra k F]
    (P : (to_proper_integral_variety V).FieldValuedPoint F) {n : ℕ} (t : Fin n → V.K) (ht : ∀ i, formal_series_relation P.pt (t i))
    (p : MvPolynomial (Fin n) k) :
    formal_series_relation P.pt (aeval t p) ∧ P.value_1 (aeval t p) = aeval (fun i => P.value_1 (t i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact ⟨formal_relation_constant (V := to_proper_integral_variety V) P.pt a, P.stalk_closed_point_to_apply a⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨(localRing_1 P.pt).add_mem hp.1 hq.1, by rw [P.value_derivation_add hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact ⟨(localRing_1 P.pt).mul_mem hp.1 (ht i), by rw [P.theta_eq_base_mul_eval hp.1 (ht i), hp.2]⟩

omit [NumberField k] in
private theorem value_specialization_eq_aeval (V : ProperIntegralSchemeData k) {F : Type} [Field F] [Algebra k F]
    (P : (to_proper_integral_variety V).FieldValuedPoint F) {b : Fin (V.M + 1)} (hP : P.pt ∈ (V.exists_chart_for_parameter_fiber b).1)
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) :
    P.value_1 (exists_nonzero_integer_specialization V b g) =
      aeval (fun i => P.value_1 (V.coord i / V.coord b)) (g.map (algebraMap (𝓞 k) k)) :=
  (formal_series_relation_aeval_and_value V P _ (fun i => (V.mem_chart_iff_exists_polynomial b P.pt).1 hP i) _).2

omit [NumberField k] in
private theorem exists_proper_closed_chart_complement (V : ProperIntegralSchemeData k) (b : Fin (V.M + 1)) :
    ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x, x ∉ Z → x ∈ (V.exists_chart_for_parameter_fiber b).1 := by
  refine ⟨⟨((V.exists_chart_for_parameter_fiber b).1 : Set V.X)ᶜ, (V.exists_chart_for_parameter_fiber b).1.isOpen.isClosed_compl⟩, ?_, ?_⟩
  · intro h
    have hη : genericPoint V.X ∈ (V.exists_chart_for_parameter_fiber b).1 :=
      (V.mem_chart_iff_exists_polynomial b _).2 fun i => formal_relation_generic_point _
    have : genericPoint V.X ∈ (⊤ : Closeds V.X) := trivial
    rw [← h] at this
    exact this hη
  · exact fun x hx => by_contra fun h => hx h

private theorem exists_factorial_multiple_mem_span (V : ProperIntegralSchemeData k) (D : V.X.IdealSheafData) :
    ∃ (r : ℕ) (g : Fin r → MvPolynomial (Fin (V.M + 1)) (𝓞 k)), (∀ i, V.mem_witt_ideal_saturation D (g i)) ∧
      ∀ G, V.mem_witt_ideal_saturation D G → G ∈ Ideal.span (Set.range g) := by
  classical
  obtain ⟨s, hsS, hlo_136⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    {G : MvPolynomial (Fin (V.M + 1)) (𝓞 k) | V.mem_witt_ideal_saturation D G}).1
      (IsNoetherian.noetherian (Ideal.span {G | V.mem_witt_ideal_saturation D G}))
  refine ⟨s.card, fun i => (s.equivFin.symm i : MvPolynomial _ _),
    fun i => hsS (s.equivFin.symm i).2, fun G hG => ?_⟩
  have hrange : Set.range (fun i => (s.equivFin.symm i : MvPolynomial (Fin (V.M + 1)) (𝓞 k))) =
      (s : Set _) := by
    ext x
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (s.equivFin.symm i).2, fun hx => ⟨s.equivFin ⟨x, hx⟩, by simp⟩⟩
  have hmem : G ∈ Ideal.span {G | V.mem_witt_ideal_saturation D G} := Ideal.subset_span hG
  rw [hrange]
  change G ∈ Submodule.span _ _ at hmem
  rw [hlo_136] at hmem
  exact hmem

omit [NumberField k] in
private theorem valuation_aeval_map_le_one {F : Type} [Field F] [NumberField F] [Algebra k F]
    {n : ℕ} (w : HeightOneSpectrum (𝓞 F)) (z : Fin n → F) (hz : ∀ j, w.valuation F (z j) ≤ 1)
    (c : MvPolynomial (Fin n) (𝓞 k)) :
    w.valuation F (aeval z (c.map (algebraMap (𝓞 k) k))) ≤ 1 := by
  induction c using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, aeval_C]
    exact w.valuation_le_one (K := F) ⟨algebraMap k F a, IsIntegral.algebraMap a.2⟩
  | add p q hp hq =>
    rw [map_add, map_add]
    exact le_trans (Valuation.map_add _ _ _) (max_le hp hq)
  | mul_X p j hp =>
    rw [map_mul, map_X, map_mul, aeval_X, map_mul]
    exact mul_le_one' hp (hz j)

omit [NumberField k] in
private theorem valuation_bound_of_mem_ideal_span {F : Type} [Field F] [NumberField F] [Algebra k F]
    {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) (𝓞 k)) (G : MvPolynomial (Fin n) (𝓞 k))
    (hG : G ∈ Ideal.span (Set.range g)) (w : HeightOneSpectrum (𝓞 F)) (z : Fin n → F)
    (hz : ∀ j, w.valuation F (z j) ≤ 1)
    (hg : ∀ i, w.valuation F (aeval z ((g i).map (algebraMap (𝓞 k) k))) < 1) :
    w.valuation F (aeval z (G.map (algebraMap (𝓞 k) k))) < 1 := by
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hg i
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
  | smul c x _ hx =>
    rw [smul_eq_mul, map_mul, map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_aeval_map_le_one w z hz c)) hx

omit [NumberField k] in
private theorem finite_exceptional_places_of_homogeneous_eval {F : Type} [Field F] [NumberField F] [Algebra k F] {n : ℕ}
    (G : MvPolynomial (Fin n) (𝓞 k)) (e : ℕ) (hG : G.IsHomogeneous e) (y : Fin n → F)
    (hy : aeval y (G.map (algebraMap (𝓞 k) k)) ≠ 0) :
    {w : HeightOneSpectrum (𝓞 F) | ∃ b, y b ≠ 0 ∧
      (∀ i, w.valuation F (y i) ≤ w.valuation F (y b)) ∧
      w.valuation F (aeval (fun i => y i / y b) (G.map (algebraMap (𝓞 k) k))) < 1}.Finite := by
  set PolynomialMatrixConditions := aeval y (G.map (algebraMap (𝓞 k) k)) with h_loc_7876
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) PolynomialMatrixConditions⁻¹).union
    (Set.finite_iUnion fun i => HeightOneSpectrum.Support.finite (𝓞 F) (y i))).subset ?_
  rintro w ⟨b, hb, -, hlt⟩
  by_contra hw
  simp only [Set.mem_union, Set.mem_iUnion, HeightOneSpectrum.Support, Set.mem_ofPred_eq,
    not_or, not_exists, not_lt] at hw
  obtain ⟨h1, h2⟩ := hw
  rw [aeval_div_homogeneous G hG y (y b), ← h_loc_7876, map_div₀, map_pow] at hlt
  have h_ne_zero_550 : 1 ≤ w.valuation F PolynomialMatrixConditions := by
    rw [map_inv₀] at h1
    exact (inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))).1 h1
  have hyb : w.valuation F (y b) ^ e ≤ 1 := pow_le_one' (h2 b) e
  have hpos : w.valuation F (y b) ^ e ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hb)
  have : w.valuation F PolynomialMatrixConditions ≤ w.valuation F PolynomialMatrixConditions / w.valuation F (y b) ^ e := by
    rw [le_div_iff₀ (zero_lt_iff.2 hpos)]
    exact mul_le_of_le_one_right' hyb
  exact absurd (h_ne_zero_550.trans this) (not_le.2 hlt)

private theorem finite_place_norm_le_iff {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (x y : F) :
    Place_1.norm (.inr w) x ≤ Place_1.norm (.inr w) y ↔
      w.maximalIdeal.valuation F x ≤ w.maximalIdeal.valuation F y := by
  change w x ≤ w y ↔ _
  rw [← FinitePlace.norm_embedding_eq, ← FinitePlace.norm_embedding_eq,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)).le_iff_le

omit [NumberField k] in
private theorem not_mem_ideal_support_of_not_mem_divisor_support (V : ProperIntegralSchemeData k) {D : V.X.IdealSheafData}
    {D' : (to_proper_integral_variety V).CartierDivisor} (hD : ideal_sheaf_condition_2 D) (h_loc_11894 : divisor_ideal_condition D' D) {x : V.X}
    (hx : x ∉ D'.log_has_finite_support_of_finite_ne_one) : x ∉ D.support := by
  intro hxD
  obtain ⟨-, U, hxU, n, f, J, -, h_loc_9715⟩ := hD x
  have hu := h_loc_11894 U (∏ i ∈ J, f i) x hxU h_loc_9715
  have hx' : is_unit_at (V := to_proper_integral_variety V) x (D'.eqn x) := by
    simpa [CartierDivisor.log_has_finite_support_of_finite_ne_one] using hx
  have hunit : is_unit_at (V := to_proper_integral_variety V) x
      (algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU (∏ i ∈ J, f i))) := by
    have := hu.mul hx'
    rwa [div_mul_cancel₀ _ (CartierDivisor.cartier_eqn_ne_zero _ _)] at this
  rw [unit_at_iff_stalk_unit] at hunit
  rw [D.mem_support_iff_of_mem hxU] at hxD
  exact (Scheme.mem_zeroLocus_iff _ _ _).1 hxD _ (h_loc_9715 ▸ Ideal.mem_span_singleton_self _)
    ((Scheme.mem_basicOpen _ _ x hxU).2 hunit)

private theorem ideal_section_on_projective_chart (V : ProperIntegralSchemeData k) {D : V.X.IdealSheafData}
    {D' : (to_proper_integral_variety V).CartierDivisor} (hD : ideal_sheaf_condition_2 D) (h_loc_11894 : divisor_ideal_condition D' D)
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (wed_100 : V.mem_witt_ideal_saturation D g) (x : V.X)
    (b : Fin (V.M + 1)) (hx : x ∈ (V.exists_chart_for_parameter_fiber b).1) :
    ∃ e : ℕ, formal_series_relation x (exists_nonzero_integer_specialization V b g ^ e / D'.eqn x) := by
  classical
  obtain ⟨-, U, hxU, n, f, J, -, h_loc_9715⟩ := hD x
  obtain ⟨s, qua_113, hxs⟩ := U.2.exists_basicOpen_le (V := (V.exists_chart_for_parameter_fiber b).1) ⟨x, hx⟩ hxU
  set U' : V.X.affineOpens := V.X.affineBasicOpen s with hU'
  have h_le_3277 : U' ≤ U := V.X.affineBasicOpen_le s
  set h' : Γ(V.X, U'.1) :=
    (V.X.presheaf.map (CategoryTheory.homOfLE h_le_3277).op).hom (∏ i ∈ J, f i) with hh'
  have h_loc_13933 : D.ideal U' = Ideal.span {h'} := by
    rw [← D.map_ideal h_le_3277, h_loc_9715, Ideal.map_span, Set.image_singleton]
  have h_loc_4638 : x ∈ U'.1 := hxs
  have h_mem_1584 : ∀ z ∈ U'.1, z ∈ (V.exists_chart_for_parameter_fiber b).1 := fun z hz => qua_113 hz
  have : Nonempty U'.1 := ⟨⟨x, h_loc_4638⟩⟩
  obtain ⟨sq, hsq⟩ := (mem_germ_range_iff U'.2 (exists_nonzero_integer_specialization V b g)).2
    fun z hz => formal_series_relation_specialization V (h_mem_1584 z hz) g
  have h_loc_1568 : sq ∈ (Ideal.span {h'}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro p ⟨hp, hpp⟩
    let P : PrimeSpectrum Γ(V.X, U'.1) := ⟨p, hpp⟩
    have hz : U'.2.fromSpec P ∈ U'.1 := from_spec_mem_affine_open U'.2 P
    have h_loc_5154 : U'.2.fromSpec P ∈ D.support := by
      rw [D.mem_support_iff_of_mem hz, Scheme.mem_zeroLocus_iff]
      intro a ha hza
      rw [h_loc_13933] at ha
      have h1 : P ∈ U'.2.fromSpec ⁻¹ᵁ V.X.basicOpen a := hza
      rw [U'.2.fromSpec_preimage_basicOpen] at h1
      exact h1 (hp ha)
    obtain ⟨c, hc, h_loc_4405⟩ := wed_100.2 _ h_loc_5154 b (h_mem_1584 _ hz)
    let _ : Algebra Γ(V.X, U'.1) (V.X.presheaf.stalk (U'.2.fromSpec P)) :=
      TopCat.Presheaf.algebra_section_stalk V.X.presheaf ⟨U'.2.fromSpec P, hz⟩
    have : IsLocalization.AtPrime (V.X.presheaf.stalk (U'.2.fromSpec P)) P.asIdeal :=
      U'.2.isLocalization_stalk' P hz
    have h_loc_18476 : algebraMap Γ(V.X, U'.1) (V.X.presheaf.stalk (U'.2.fromSpec P)) sq = c := by
      apply stalk_to_function_field_injective (U'.2.fromSpec P)
      refine ((Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hz sq).trans hsq).trans ?_
      exact h_loc_4405.symm
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (V.X.presheaf.stalk (U'.2.fromSpec P)) P.asIdeal sq).1 (h_loc_18476 ▸ hc)
  obtain ⟨e, he⟩ := h_loc_1568
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 he
  refine ⟨e, ?_⟩
  have h_loc_22479 := h_loc_11894 U' h' x h_loc_4638 h_loc_13933
  have hg : algebraMap _ V.K (V.X.presheaf.germ U'.1 x h_loc_4638 h') =
      V.X.germToFunctionField U'.1 h' :=
    Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) h_loc_4638 h'
  have hq : exists_nonzero_integer_specialization V b g ^ e =
      V.X.germToFunctionField U'.1 a * V.X.germToFunctionField U'.1 h' := by
    rw [← hsq, ← map_pow, ← ha, map_mul]
  rw [hq, mul_div_assoc, ← hg]
  exact (localRing_1 x).mul_mem ⟨V.X.presheaf.germ U'.1 x h_loc_4638 a,
    Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) h_loc_4638 a⟩ h_loc_22479.2.1

private theorem exists_chart_series_parameter (V : ProperIntegralSchemeData k) {A : (to_proper_integral_variety V).CartierDivisor}
    (hA : cartier_divisor_condition V A) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ}
    (hg : g.IsHomogeneous d) {x : V.X} {b : Fin (V.M + 1)} (hx : x ∈ (V.exists_chart_for_parameter_fiber b).1) :
    ∃ u : V.K, formal_series_relation x u ∧ exists_nonzero_integer_specialization V 0 g * A.eqn x ^ d = exists_nonzero_integer_specialization V b g * u ^ d := by
  have h0 : V.coord 0 ≠ 0 := V.diagonal_generator_ne_zero_1 0
  have hb : V.coord b ≠ 0 := V.diagonal_generator_ne_zero_1 b
  have hAx : A.eqn x ≠ 0 := A.cartier_eqn_ne_zero x
  have hu := hA b x hx
  refine ⟨A.eqn x / (V.coord 0 / V.coord b), ?_, ?_⟩
  · simpa [inv_div] using hu.2.2
  · have key : exists_nonzero_integer_specialization V b g = exists_nonzero_integer_specialization V 0 g / (V.coord b / V.coord 0) ^ d := by
      rw [exists_nonzero_integer_specialization, exists_nonzero_integer_specialization, ← aeval_div_homogeneous g hg _ _]
      simp only [div_div_div_cancel_right₀ h0]
    rw [key]
    field_simp
    ring

private theorem regular_divisor_twist_of_specialization (V : ProperIntegralSchemeData k)
    {D' A : (to_proper_integral_variety V).CartierDivisor} (hA : cartier_divisor_condition V A)
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ} (hg : g.IsHomogeneous d) (e : ℕ) (x : V.X)
    (h : formal_series_relation x (exists_nonzero_integer_specialization V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)))) :
    formal_series_relation x
      (exists_nonzero_integer_specialization V 0 g ^ (e + 1) * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ (((e + 1) * d : ℕ) : ℤ))) := by
  obtain ⟨b, hb⟩ := V.exists_chart_mem x
  obtain ⟨u, hu, h_le_3146⟩ := exists_chart_series_parameter V hA g hg hb
  have hreg : formal_series_relation x (exists_nonzero_integer_specialization V 0 g * A.eqn x ^ d) := by
    rw [h_le_3146]
    exact (localRing_1 x).mul_mem (formal_series_relation_specialization V hb g) ((localRing_1 x).pow_mem hu d)
  have : exists_nonzero_integer_specialization V 0 g ^ (e + 1) * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ (((e + 1) * d : ℕ) : ℤ)) =
      exists_nonzero_integer_specialization V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)) *
        (exists_nonzero_integer_specialization V 0 g * A.eqn x ^ d) := by
    simp only [zpow_natCast, add_mul, one_mul, pow_add, pow_one]
    ring
  rw [this]
  exact (localRing_1 x).mul_mem h hreg

private theorem homogeneous_section_divisor_bound (V : ProperIntegralSchemeData k) {D : V.X.IdealSheafData}
    {D' A : (to_proper_integral_variety V).CartierDivisor} (hD : ideal_sheaf_condition_2 D) (h_loc_11894 : divisor_ideal_condition D' D)
    (hA : cartier_divisor_condition V A) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ}
    (hg : g.IsHomogeneous d) (wed_100 : V.mem_witt_ideal_saturation D g) (x : V.X) :
    ∃ e : ℕ, formal_series_relation x
      (exists_nonzero_integer_specialization V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ))) := by
  obtain ⟨b, hb⟩ := V.exists_chart_mem x
  obtain ⟨e, he⟩ := ideal_section_on_projective_chart V hD h_loc_11894 g wed_100 x b hb
  obtain ⟨u, hu, h_le_3146⟩ := exists_chart_series_parameter V hA g hg hb
  refine ⟨e, ?_⟩
  have : exists_nonzero_integer_specialization V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)) =
      exists_nonzero_integer_specialization V b g ^ e / D'.eqn x * (u ^ d) ^ e := by
    rw [zpow_natCast, zpow_neg_one, pow_mul']
    have : exists_nonzero_integer_specialization V 0 g ^ e * ((D'.eqn x)⁻¹ * (A.eqn x ^ d) ^ e) =
        (exists_nonzero_integer_specialization V 0 g * A.eqn x ^ d) ^ e * (D'.eqn x)⁻¹ := by ring
    rw [this, h_le_3146]
    ring
  rw [this]
  exact (localRing_1 x).mul_mem he ((localRing_1 x).pow_mem ((localRing_1 x).pow_mem hu d) e)

omit [NumberField k] in
private theorem exists_open_of_regular_divisor_twist (V : ProperIntegralSchemeData k)
    {D' A : (to_proper_integral_variety V).CartierDivisor} (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (d e : ℕ) (x : V.X)
    (h : formal_series_relation x (exists_nonzero_integer_specialization V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)))) :
    ∃ U : V.X.Opens, x ∈ U ∧ ∀ y ∈ U,
      formal_series_relation y (exists_nonzero_integer_specialization V 0 g ^ e * (D'.eqn y ^ (-1 : ℤ) * A.eqn y ^ ((e * d : ℕ) : ℤ))) := by
  obtain ⟨U₁, hx₁, h₁⟩ := exists_generic_open_formal_series_relation h
  obtain ⟨U₂, hx₂, h₂⟩ := D'.locally x
  obtain ⟨U₃, hx₃, h₃⟩ := A.locally x
  refine ⟨U₁ ⊓ U₂ ⊓ U₃, ⟨⟨hx₁, hx₂⟩, hx₃⟩, fun y hy => ?_⟩
  obtain ⟨⟨hy₁, hy₂⟩, h_ne_zero_942⟩ := hy
  obtain ⟨hne_103, hlo_117, hAx, h_loc_19519⟩ : D'.eqn x ≠ 0 ∧ D'.eqn y ≠ 0 ∧ A.eqn x ≠ 0 ∧ A.eqn y ≠ 0 :=
    ⟨D'.cartier_eqn_ne_zero x, D'.cartier_eqn_ne_zero y, A.cartier_eqn_ne_zero x, A.cartier_eqn_ne_zero y⟩
  have : exists_nonzero_integer_specialization V 0 g ^ e * (D'.eqn y ^ (-1 : ℤ) * A.eqn y ^ ((e * d : ℕ) : ℤ)) =
      exists_nonzero_integer_specialization V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)) *
        (D'.eqn x / D'.eqn y) * ((A.eqn x / A.eqn y)⁻¹) ^ (e * d) := by
    rw [zpow_natCast, zpow_natCast, zpow_neg_one, zpow_neg_one, inv_div]
    have hn : A.eqn x ^ (e * d) ≠ 0 := pow_ne_zero _ hAx
    rw [div_pow]
    field_simp
  rw [this]
  exact (localRing_1 y).mul_mem ((localRing_1 y).mul_mem (h₁ y hy₁) (h₂ y hy₂).2.1)
    ((localRing_1 y).pow_mem (h₃ y h_ne_zero_942).2.2 _)

private theorem homogeneous_section_local_bound (V : ProperIntegralSchemeData k) {D : V.X.IdealSheafData}
    {D' A : (to_proper_integral_variety V).CartierDivisor} (hD : ideal_sheaf_condition_2 D) (h_loc_11894 : divisor_ideal_condition D' D)
    (hA : cartier_divisor_condition V A) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ}
    (hg : g.IsHomogeneous d) (wed_100 : V.mem_witt_ideal_saturation D g) :
    ∃ e : ℕ, ∀ x, formal_series_relation x
      (exists_nonzero_integer_specialization V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ))) := by
  let R : ℕ → V.X → Prop := fun e y =>
    formal_series_relation y (exists_nonzero_integer_specialization V 0 g ^ e * (D'.eqn y ^ (-1 : ℤ) * A.eqn y ^ ((e * d : ℕ) : ℤ)))
  let O : ℕ → Set V.X := fun e => {y | ∃ U : V.X.Opens, y ∈ U ∧ ∀ z ∈ U, R e z}
  have hO : ∀ e, IsOpen (O e) := fun e => by
    refine isOpen_iff_forall_mem_open.2 fun y ⟨U, hy, hU⟩ => ⟨U, fun z hz => ⟨U, hz, hU⟩, U.2, hy⟩
  have hmono : Monotone O := by
    refine monotone_nat_of_le_succ fun e y ⟨U, hy, hU⟩ => ⟨U, hy, fun z hz => ?_⟩
    exact regular_divisor_twist_of_specialization V (D' := D') hA g hg e z (hU z hz)
  have hcover : (Set.univ : Set V.X) ⊆ ⋃ e, O e := fun x _ => by
    obtain ⟨e, he⟩ := homogeneous_section_divisor_bound V hD h_loc_11894 hA g hg wed_100 x
    obtain ⟨U, hx, hU⟩ := exists_open_of_regular_divisor_twist V (D' := D') (A := A) g d e x he
    exact Set.mem_iUnion.2 ⟨e, U, hx, hU⟩
  have : CompactSpace V.X := QuasiCompact.compactSpace_of_compactSpace V.toBase
  obtain ⟨e, he⟩ := isCompact_univ.elim_directed_cover O hO hcover hmono.directed_le
  exact ⟨e, fun x => (he (Set.mem_univ x)).elim fun U ⟨hx, hU⟩ => hU x hx⟩

end has_rational_point

open has_rational_point in
theorem exists_rational_point : has_rational_point := by
  intro hPL h_arg_9520 h_le_3977 h_le_2196 hSB hHG h_arg_10210 k _ _ V D D' l hD h_loc_11894 hl
  classical
  obtain ⟨A, hA, -⟩ := h_le_2196 k V
  obtain ⟨legendre_parameter, h_loc_10252⟩ := h_le_3977 k (to_proper_integral_variety V) A
  obtain ⟨r, g, h_loc_6259, hlo_136⟩ := exists_factorial_multiple_mem_span V D
  choose d hd using fun i => (h_loc_6259 i).1
  choose e he using fun i => homogeneous_section_local_bound V hD h_loc_11894 hA (g i) (hd i) (h_loc_6259 i)
  obtain ⟨hypersurface_coefficient_family, hZc, h_arg_12592⟩ := exists_proper_closed_chart_complement V 0
  have h_loc_2874 : ∀ i, ∃ (Z : Closeds V.X) (N : ℕ+), Z ≠ ⊤ ∧ ∀ (F : Type) [Field F] [NumberField F]
      [Algebra k F] (P : (to_proper_integral_variety V).FieldValuedPoint F) (w : Place_1 F), P.pt ∉ Z → exists_nonzero_integer_specialization V 0 (g i) ≠ 0 →
        Real.log (w.norm (P.value_1 (exists_nonzero_integer_specialization V 0 (g i) ^ e i))) ≤
          -l F P w + ((e i * d i : ℕ) : ℝ) * legendre_parameter F P w + Real.log (w.bound N) := by
    intro i
    by_cases h0 : exists_nonzero_integer_specialization V 0 (g i) = 0
    · exact ⟨hypersurface_coefficient_family, 1, hZc, fun F _ _ _ P w _ h => absurd h0 h⟩
    obtain ⟨Z, N, int_109, hb⟩ := hSB k (to_proper_integral_variety V) (Fin 2) ![D', A] ![l, legendre_parameter]
      ![-1, ((e i * d i : ℕ) : ℤ)] (exists_nonzero_integer_specialization V 0 (g i) ^ e i)
      (by intro j; fin_cases j <;> simpa) (pow_ne_zero _ h0)
      (by intro x; simpa [Fin.prod_univ_two] using he i x)
    refine ⟨Z, N, int_109, fun F _ _ _ P w hP _ => ?_⟩
    have := hb F P w hP
    simpa [Fin.sum_univ_two] using this
  choose integral_matrix_candidates analytic_germ_over h_le_7113 h_mem_1729 using h_loc_2874
  have h_mem_1180 : ∀ x b, x ∈ (V.exists_chart_for_parameter_fiber b).1 → ∃ u : V.K, is_unit_at (V := to_proper_integral_variety V) x u ∧
      A.eqn x = V.coord 0 / V.coord b * u := by
    intro x b hx
    have h := hA b x hx
    refine ⟨(V.coord 0 / V.coord b / A.eqn x)⁻¹, h.exi_104, ?_⟩
    have h1 : V.coord 0 / V.coord b ≠ 0 := div_ne_zero (V.diagonal_generator_ne_zero_1 0) (V.diagonal_generator_ne_zero_1 b)
    rw [inv_div, ← mul_div_assoc, mul_div_cancel_left₀ _ h1]
  obtain ⟨ideal_measure_space, is_double_indexing, CA, h_mem_405, hgen⟩ := hHG k (to_proper_integral_variety V) A legendre_parameter (V.M + 1)
    (fun j => V.coord j / V.coord 0) h_loc_10252
    (by
      intro j x
      obtain ⟨b, hb⟩ := V.exists_chart_mem x
      obtain ⟨u, hu, h_loc_24253⟩ := h_mem_1180 x b hb
      have : V.coord j / V.coord 0 * A.eqn x ^ 1 = V.coord j / V.coord b * u := by
        rw [pow_one, h_loc_24253]
        field_simp [V.diagonal_generator_ne_zero_1 0, V.diagonal_generator_ne_zero_1 b]
      change formal_series_relation x (V.coord j / V.coord 0 * A.eqn x ^ 1)
      rw [this]
      exact (localRing_1 x).mul_mem ((V.mem_chart_iff_exists_polynomial b x).1 hb j) hu.2.1)
    (by
      intro x
      obtain ⟨b, hb⟩ := V.exists_chart_mem x
      obtain ⟨u, hu, h_loc_24253⟩ := h_mem_1180 x b hb
      refine ⟨b, ?_⟩
      have : V.coord b / V.coord 0 * A.eqn x = u := by
        rw [h_loc_24253]
        field_simp [V.diagonal_generator_ne_zero_1 0, V.diagonal_generator_ne_zero_1 b]
      rw [this]
      exact hu)
  obtain ⟨valued_polynomial_condition_4, h_loc_1763, h_arg_74⟩ := (h_arg_10210 k (to_proper_integral_variety V)).2.1 D'
  obtain ⟨rational_matrix_subspace_power_bounds, map_zeta_ratio, h_arg_12251⟩ := (h_arg_10210 k (to_proper_integral_variety V)).2.2 (Fin r) integral_matrix_candidates h_le_7113
  obtain ⟨Z, int_109, h_le_6929⟩ := (h_arg_10210 k (to_proper_integral_variety V)).2.2 (Fin 4) ![rational_matrix_subspace_power_bounds, ideal_measure_space, hypersurface_coefficient_family, valued_polynomial_condition_4]
    (by intro j; fin_cases j <;> simpa)
  have h_le_6912 : rational_matrix_subspace_power_bounds ≤ Z := by simpa using h_le_6929 0
  have h_le_3932 : ideal_measure_space ≤ Z := by simpa using h_le_6929 1
  have h_le_4788 : hypersurface_coefficient_family ≤ Z := by simpa using h_le_6929 2
  have h_le_5688 : valued_polynomial_condition_4 ≤ Z := by simpa using h_le_6929 3
  refine ⟨Z, ∏ i, (is_double_indexing ^ (e i * d i) * analytic_germ_over i), int_109, ?_⟩
  intro F _ _ _ P c h_loc_3635 hc
  have hP0 : P.pt ∈ (V.exists_chart_for_parameter_fiber 0).1 := h_arg_12592 _ fun h => h_loc_3635 (h_le_4788 h)
  have h_loc_22298 : P.pt ∉ D'.log_has_finite_support_of_finite_ne_one := fun h => h_loc_3635 (h_le_5688 (h_arg_74 h))
  have h_loc_6093 : P.pt ∉ ideal_measure_space := fun h => h_loc_3635 (h_le_3932 h)
  have hPs : ∀ i, P.pt ∉ integral_matrix_candidates i := fun i h => h_loc_3635 (h_le_6912 (h_arg_12251 i h))
  set u : Fin (V.M + 1) → F := fun j => P.value_1 (V.coord j / V.coord 0) with hu
  have hu0 : u 0 = 1 := by
    simp only [hu, div_self (V.diagonal_generator_ne_zero_1 0)]
    rw [← map_one (algebraMap k V.K), FieldValuedPoint.stalk_closed_point_to_apply, map_one]
  have h_loc_99 : (c • fun i => P.value_1 (V.coord i / V.coord 0)) = fun j => c * u j :=
    funext fun j => by simp [hu]
  rw [h_loc_99]
  refine ⟨?_, ?_⟩
  · have hxD : P.pt ∉ D.support := not_mem_ideal_support_of_not_mem_divisor_support V hD h_loc_11894 h_loc_22298
    obtain ⟨G, h_loc_16674, h_loc_23757, h_loc_10308, h_loc_17460⟩ := h_arg_9520 k V D P.pt hxD
    obtain ⟨cc, hcc, h_arg_9823⟩ := h_loc_17460 0 hP0
    have h_loc_25061 : aeval u (G.map (algebraMap (𝓞 k) k)) ≠ 0 := by
      rw [← value_specialization_eq_aeval V P hP0 G, FieldValuedPoint.value_ne_zero_iff_is_unit_at_1]
      have : exists_nonzero_integer_specialization V 0 G = algebraMap _ V.K cc := h_arg_9823.symm
      rw [this]
      exact unit_at_iff_stalk_unit.2 hcc
    have hy : aeval (fun j => c * u j) (G.map (algebraMap (𝓞 k) k)) ≠ 0 := by
      intro h0
      apply h_loc_25061
      have := aeval_div_homogeneous G h_loc_23757 (fun j => c * u j) c
      simp only [mul_div_cancel_left₀ _ hc] at this
      rw [this, h0, zero_div]
    refine (finite_exceptional_places_of_homogeneous_eval G h_loc_16674 h_loc_23757 _ hy).subset ?_
    intro w hw
    exact hw G h_loc_10308
  · intro w hnot
    simp only [ProperIntegralSchemeData.local_projective_condition] at hnot
    push Not at hnot
    obtain ⟨G, h_loc_10308, hG⟩ := hnot
    set v := w.maximalIdeal.valuation F with wed_100
    set wp : Place_1 F := .inr w with hwp
    obtain ⟨exi_122, -, analytic_polynomial_condition_of_special_linear⟩ := Finset.exists_max_image Finset.univ (fun j => v (c * u j))
      Finset.univ_nonempty
    have hy0 : c * u 0 ≠ 0 := by rw [hu0, mul_one]; exact hc
    have h_ne_zero_1025 : c * u exi_122 ≠ 0 := by
      intro h
      have := analytic_polynomial_condition_of_special_linear 0 (Finset.mem_univ _)
      rw [h, map_zero] at this
      exact hy0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
    have h_ne_zero_243 : u exi_122 ≠ 0 := right_ne_zero_of_mul h_ne_zero_1025
    have continuous_matrix_eq := hG exi_122 h_ne_zero_1025 (fun j => analytic_polynomial_condition_of_special_linear j (Finset.mem_univ _))
    set z : Fin (V.M + 1) → F := fun j => c * u j / (c * u exi_122) with hz
    have h_le_6314 : ∀ j, v (z j) ≤ 1 := by
      intro j
      rw [hz, map_div₀]
      exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h_ne_zero_1025))).2
        (analytic_polynomial_condition_of_special_linear j (Finset.mem_univ _))
    obtain ⟨i, hi⟩ : ∃ i, 1 ≤ v (aeval z ((g i).map (algebraMap (𝓞 k) k))) := by
      by_contra hcon
      push Not at hcon
      exact absurd (valuation_bound_of_mem_ideal_span g G (hlo_136 G h_loc_10308) w.maximalIdeal z h_le_6314 hcon)
        (not_lt.2 continuous_matrix_eq)
    obtain ⟨hmul, noe_100, -, -, -⟩ := hPL F
    have h_loc : ∀ x y, wp.norm (x * y) = wp.norm x * wp.norm y := fun x y => (hmul wp x y).1
    have hnpos : ∀ x, x ≠ 0 → 0 < wp.norm x := fun x hx =>
      lt_of_le_of_ne (hmul wp x x).2.2.1 (Ne.symm fun h => hx ((hmul wp x x).2.2.2.1.1 h))
    have hn1 : wp.norm 1 = 1 := map_one w
    have h_loc_12331 : ∀ x (m : ℕ), wp.norm (x ^ m) = wp.norm x ^ m := by
      intro x m
      induction m with
      | zero => simp [hn1]
      | succ m ih => rw [pow_succ, h_loc, ih, pow_succ]
    have h_loc_569 : ∀ N N' : ℕ+, Real.log (wp.bound (N * N')) =
        Real.log (wp.bound N) + Real.log (wp.bound N') := by
      intro N N'
      have h1 := (noe_100 wp N N').1
      have h2 := (noe_100 wp N' N).1
      rw [(noe_100 wp N N').2.1, Real.log_mul (by linarith) (by linarith)]
    have h_loc_18616 : ∀ N : ℕ+, 0 ≤ Real.log (wp.bound N) := fun N => Real.log_nonneg (noe_100 wp N N).1
    have h_mem_555 : ∀ (N : ℕ+) (m : ℕ), Real.log (wp.bound (N ^ m)) = m * Real.log (wp.bound N) := by
      intro N m
      induction m with
      | zero =>
        have h := h_loc_569 1 1
        rw [mul_one] at h
        simp only [pow_zero, Nat.cast_zero, zero_mul]
        linarith
      | succ m ih => rw [pow_succ, h_loc_569, ih]; push_cast; ring
    have h_loc_1164 : ∀ (f : V.K) (m : ℕ), formal_series_relation P.pt f →
        P.value_1 (f ^ m) = P.value_1 f ^ m ∧ formal_series_relation P.pt (f ^ m) := by
      intro f m hf
      induction m with
      | zero =>
        refine ⟨?_, ?_⟩
        · rw [pow_zero, pow_zero, ← map_one (algebraMap k V.K), FieldValuedPoint.stalk_closed_point_to_apply, map_one]
        · rw [pow_zero, ← map_one (algebraMap k V.K)]
          exact formal_relation_constant _ _
      | succ m ih =>
        refine ⟨?_, ?_⟩
        · rw [pow_succ, P.theta_eq_base_mul_eval ih.2 hf, ih.1, pow_succ]
        · rw [pow_succ]
          exact (localRing_1 P.pt).mul_mem ih.2 hf
    have hzu : z = fun j => u j / u exi_122 := by
      ext j
      simp only [hz]
      exact mul_div_mul_left _ _ hc
    have h_ne_zero_509 : aeval z ((g i).map (algebraMap (𝓞 k) k)) ≠ 0 := fun h => by
      rw [h, map_zero] at hi; exact absurd hi (by simp)
    have hgu : aeval u ((g i).map (algebraMap (𝓞 k) k)) =
        aeval z ((g i).map (algebraMap (𝓞 k) k)) * u exi_122 ^ d i := by
      rw [hzu, aeval_div_homogeneous (g i) (hd i) u (u exi_122), div_mul_cancel₀ _ (pow_ne_zero _ h_ne_zero_243)]
    have com_102 : P.value_1 (exists_nonzero_integer_specialization V 0 (g i)) = aeval u ((g i).map (algebraMap (𝓞 k) k)) :=
      value_specialization_eq_aeval V P hP0 (g i)
    have h_ne_zero_304 : aeval u ((g i).map (algebraMap (𝓞 k) k)) ≠ 0 := by
      rw [hgu]
      exact mul_ne_zero h_ne_zero_509 (pow_ne_zero _ h_ne_zero_243)
    have h_ne_zero_715 : exists_nonzero_integer_specialization V 0 (g i) ≠ 0 := ((FieldValuedPoint.value_ne_zero_iff_is_unit_at_1 P).1 (com_102 ▸ h_ne_zero_304)).1
    have qua_113 := h_mem_1729 i F P wp (hPs i) h_ne_zero_715
    rw [(h_loc_1164 _ (e i) (formal_series_relation_specialization V hP0 (g i))).1, com_102, h_loc_12331, hgu, h_loc, h_loc_12331,
      Real.log_pow, Real.log_mul (hnpos _ h_ne_zero_509).ne' (pow_pos (hnpos _ h_ne_zero_243) _).ne',
      Real.log_pow] at qua_113
    have h_le_5522 : 0 ≤ Real.log (wp.norm (aeval z ((g i).map (algebraMap (𝓞 k) k)))) := by
      apply Real.log_nonneg
      rw [← hn1]
      exact (finite_place_norm_le_iff w 1 _).2 (by rw [map_one]; exact hi)
    have h_le_821 : ∀ j, wp.norm (u j) ≤ wp.norm (u exi_122) := by
      intro j
      have h := (finite_place_norm_le_iff w (c * u j) (c * u exi_122)).2 (analytic_polynomial_condition_of_special_linear j (Finset.mem_univ _))
      have hcpos := hnpos c hc
      change wp.norm (c * u j) ≤ wp.norm (c * u exi_122) at h
      rw [h_loc, h_loc] at h
      exact le_of_mul_le_mul_left h hcpos
    have hsup : (⨆ j, wp.norm (u j)) = wp.norm (u exi_122) :=
      le_antisymm (ciSup_le h_le_821)
        (le_ciSup (f := fun j => wp.norm (u j)) (Set.finite_range _).bddAbove exi_122)
    have hA' := ((hgen F P h_loc_6093).1 wp)
    change |legendre_parameter F P wp - Real.log (⨆ j, wp.norm (u j))| ≤ _ at hA'
    rw [hsup] at hA'
    have h_loc_22028 := (abs_le.1 hA').2
    have height_bound_prod : Real.log (wp.bound (is_double_indexing ^ (e i * d i) * analytic_germ_over i)) ≤
        Real.log (wp.bound (∏ i, (is_double_indexing ^ (e i * d i) * analytic_germ_over i))) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        h_loc_569 (is_double_indexing ^ (e i * d i) * analytic_germ_over i)]
      linarith [h_loc_18616 (∏ j ∈ Finset.univ.erase i, (is_double_indexing ^ (e j * d j) * analytic_germ_over j))]
    rw [h_loc_569, h_mem_555] at height_bound_prod
    have key : ((e i * d i : ℕ) : ℝ) * legendre_parameter F P wp ≤ ((e i * d i : ℕ) : ℝ) *
        (Real.log (wp.norm (u exi_122)) + Real.log (wp.bound is_double_indexing)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hcast : ((e i * d i : ℕ) : ℝ) = (e i : ℝ) * d i := by push_cast; ring
    rw [hcast] at key height_bound_prod qua_113
    have h_le_1840 : 0 ≤ (e i : ℝ) * Real.log (wp.norm (aeval z ((g i).map (algebraMap (𝓞 k) k)))) :=
      mul_nonneg (Nat.cast_nonneg _) h_le_5522
    change l F P wp ≤ _
    nlinarith [qua_113, key, height_bound_prod, h_le_1840]

end w_arith.MonotoneChainCompleteness
