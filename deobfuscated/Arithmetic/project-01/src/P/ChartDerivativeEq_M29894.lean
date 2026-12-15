import Mathlib
import P.ValuativeRankOneBounds_M62595

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.Z.AnalyticPolynomial_4

open Filter Polynomial Set Topology

noncomputable section

theorem exists_directional_representative {β : Type} (g : DirectionalValuationData β) : ∃ f : ℕ → β, (f : DirectionalValuationData β) = g :=
  Filter.Germ.inductionOn g fun f => ⟨f, rfl⟩

theorem directional_eq_zero_iff {β : Type} [Zero β] (f : ℕ → β) :
    (f : DirectionalValuationData β) = 0 ↔ ∀ᶠ m in hyp, f m = 0 := by
  show (f : DirectionalValuationData β) = ((0 : ℕ → β) : DirectionalValuationData β) ↔ _
  exact Filter.Germ.coe_eq

theorem directional_map_comp {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (g : ℕ → A) :
    map_directional_valuation_data f (g : DirectionalValuationData A) = ((fun m => f (g m) : ℕ → B) : DirectionalValuationData B) := rfl

theorem analytic_field_property : AnalyticFieldExtensions_1.Z.map_directional_valuation_data_injective := AnalyticFieldExtensions_1.Z.field_condition_8

theorem analytic_field_bound : AnalyticFieldExtensions_1.Z.analytic_extension_condition_48 := by
  intro C _ _
  refine IsAlgClosed.of_exists_root _ fun p h_monic_17 hirr => ?_
  have has_matrix_derivative_at_ratio : 0 < p.natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr)
  choose rep hrep using fun g : DirectionalValuationData C => exists_directional_representative g
  let q : ℕ → C[X] := fun m =>
    X ^ p.natDegree + ∑ i : Fin p.natDegree, Polynomial.C (rep (p.coeff i) m) * X ^ (i : ℕ)
  have h_loc_14663 : ∀ m, (q m).degree ≠ 0 := by
    intro m
    have h1 : (q m).degree = (p.natDegree : WithBot ℕ) := by
      simp only [q]
      rw [Polynomial.degree_add_eq_left_of_degree_lt
        (by rw [Polynomial.degree_X_pow]; exact Polynomial.degree_sum_fin_lt _),
        Polynomial.degree_X_pow]
    rw [h1]
    exact_mod_cast has_matrix_derivative_at_ratio.ne'
  choose r hr using fun m => IsAlgClosed.exists_root (q m) (h_loc_14663 m)
  have h_loc_24996 : (r ^ p.natDegree + ∑ i : Fin p.natDegree, rep (p.coeff i) * r ^ (i : ℕ) : ℕ → C) = 0 := by
    funext m
    have := hr m
    simp only [Polynomial.IsRoot, q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at this
    simpa [Finset.sum_apply] using this
  have hg := congrArg (Filter.Germ.coeRingHom hyp) h_loc_24996
  simp only [map_add, map_pow, map_sum, map_mul, map_zero, Filter.Germ.coe_coeRingHom] at hg
  simp only [hrep] at hg
  refine ⟨(r : DirectionalValuationData C), ?_⟩
  conv_lhs => rw [h_monic_17.as_sum]
  rw [Finset.sum_range]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  exact hg

theorem field_filter_property_1 : AnalyticFieldExtensions_1.Z.germ_derivation_constants_descend := by
  intro C F _ _ _ D hD f hf
  obtain ⟨g, rfl⟩ := exists_directional_representative f
  classical
  have exi_115 : ∀ᶠ m in hyp, D (g m) = 0 := by
    have : ((D ∘ g : ℕ → F) : DirectionalValuationData F) = 0 := by rw [← Filter.Germ.map_coe]; exact hf
    exact (directional_eq_zero_iff _).1 this
  refine ⟨((fun m => if h : D (g m) = 0 then Classical.choose (hD _ h) else 0 : ℕ → C) : DirectionalValuationData C), ?_⟩
  rw [directional_map_comp]
  refine Filter.Germ.coe_eq.2 ?_
  filter_upwards [exi_115] with m hm
  simp only [dif_pos hm]
  exact Classical.choose_spec (hD _ hm)

theorem field_filter_bound : AnalyticFieldExtensions_1.Z.analytic_field_condition_14 := by
  intro C F _ _ _ D
  letI : Algebra (DirectionalValuationData C) (DirectionalValuationData F) := (map_directional_valuation_data (algebraMap C F)).toAlgebra
  refine ⟨{ toFun := Filter.Germ.map D
            map_add' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
              congrArg Filter.Germ.ofFun (funext fun m => D.map_add (u m) (v m))
            map_smul' := fun c u => Filter.Germ.inductionOn₂ c u fun c u =>
              congrArg Filter.Germ.ofFun (funext fun m => by
                show D (algebraMap C F (c m) * u m) = c m • D (u m)
                rw [Algebra.smul_def, D.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul])
            map_one_eq_zero' := congrArg Filter.Germ.ofFun (funext fun _ => D.map_one_eq_zero)
            leibniz' := fun a b => Filter.Germ.inductionOn₂ a b fun a b =>
              congrArg Filter.Germ.ofFun (funext fun m => by
                show D (a m * b m) = a m * D (b m) + b m * D (a m)
                rw [D.leibniz, smul_eq_mul, smul_eq_mul]) }, fun f => rfl⟩

theorem sum_monomials_eq_zero_iff {R σ : Type} [CommSemiring R] (S : Finset (σ →₀ ℕ))
    (a : (σ →₀ ℕ) → R) :
    (∑ s ∈ S, MvPolynomial.monomial s (a s)) = 0 ↔ ∀ s ∈ S, a s = 0 := by
  classical
  constructor
  · intro h s hs
    have := congrArg (fun p : MvPolynomial _ _ => p.coeff s) h
    simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hs] using this
  · intro h
    exact Finset.sum_eq_zero fun s hs => by rw [h s hs, map_zero]

theorem germ_polynomial_evaluation {C F σ : Type} [Field C] [Field F] [Algebra C F] (S : Finset (σ →₀ ℕ))
    (c : (σ →₀ ℕ) → ℕ → C) (y : ℕ → σ → F) :
    MvPolynomial.eval₂ (map_directional_valuation_data (algebraMap C F)) (fun i => (Filter.Germ.ofFun (fun m => y m i) : DirectionalValuationData F))
      (∑ s ∈ S, MvPolynomial.monomial s (Filter.Germ.ofFun (c s) : DirectionalValuationData C)) =
    Filter.Germ.ofFun (fun m =>
      MvPolynomial.eval₂ (algebraMap C F) (y m) (∑ s ∈ S, MvPolynomial.monomial s (c s m))) := by
  have h_loc_24996 : (fun m => MvPolynomial.eval₂ (algebraMap C F) (y m)
      (∑ s ∈ S, MvPolynomial.monomial s (c s m))) =
      ∑ s ∈ S, (fun m => algebraMap C F (c s m)) * s.prod (fun n e => (fun m => y m n) ^ e) := by
    funext m
    simp [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, Finset.sum_apply, Finsupp.prod,
      Finset.prod_apply]
  rw [h_loc_24996]
  show _ = Filter.Germ.coeRingHom hyp _
  simp only [map_sum, map_mul, map_finsuppProd, map_pow, Filter.Germ.coe_coeRingHom,
    MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, directional_map_comp]

theorem analytic_polynomial_property_1 : AnalyticFieldExtensions_1.Z.analytic_extension_condition_2 := by
  intro C F _ _ _ σ _ S c y
  constructor
  · rw [Ne, sum_monomials_eq_zero_iff]
    simp only [directional_eq_zero_iff]
    rw [← Filter.eventually_all_finset, ← (Filter.hyperfilter ℕ).eventually_not]
    simp only [Ne, sum_monomials_eq_zero_iff]
  · rw [germ_polynomial_evaluation, directional_eq_zero_iff]

theorem analytic_intermediate_field_property : AnalyticFieldExtensions_1.Z.analytic_field_condition_9 := by
  intro β _ f
  by_contra h
  have h1 := not_exists.1 h
  have h2 : ∀ b : β, ∀ᶠ m in hyp, f m ≠ b := fun b => (Filter.hyperfilter ℕ).eventually_not.2 (h1 b)
  have h3 : ∀ᶠ m in hyp, ∀ b : β, f m ≠ b := Filter.eventually_all.2 h2
  obtain ⟨m, hm⟩ := h3.exists
  exact hm (f m) rfl

theorem exists_analytic_extension {f : analytic_parameter_space → ℂ} :
    f ∈ analytic_on_complex_ball ↔ ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Ioo 0 1) ∧ ∀ t : analytic_parameter_space, f t = F t := Iff.rfl

def mat_110 : analytic_parameter_space := ⟨1 / 2, by norm_num, by norm_num⟩

theorem analytic_ne_zero_iff_exists_ne_zero (f : analytic_on_complex_ball) : f ≠ 0 ↔ ∃ t : analytic_parameter_space, (f : analytic_parameter_space → ℂ) t ≠ 0 := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact h (Subtype.ext (funext h'))
  · rintro ⟨t, ht⟩ rfl
    exact ht rfl

theorem eventually_ne_zero_punctured_1 {F : ℝ → ℂ} (hF : AnalyticOnNhd ℝ F (Ioo 0 1)) (h : ∃ t ∈ Ioo (0 : ℝ) 1, F t ≠ 0)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : ∀ᶠ z in 𝓝[≠] p, F z ≠ 0 := by
  rcases (hF p hp).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · exfalso
    obtain ⟨t, ht, h_loc_6618⟩ := h
    exact h_loc_6618 (hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo hp h0 ht)
  · exact h0

theorem exists_nonzero_on_interval {f : analytic_on_complex_ball} (hf : f ≠ 0) {F : ℝ → ℂ} (h_inj_66 : ∀ t : analytic_parameter_space, (f : analytic_parameter_space → ℂ) t = F t) :
    ∃ t ∈ Ioo (0 : ℝ) 1, F t ≠ 0 := by
  obtain ⟨t, ht⟩ := (analytic_ne_zero_iff_exists_ne_zero f).1 hf
  exact ⟨t, t.2, by rwa [← h_inj_66]⟩

theorem analytic_zero_bound : AnalyticFieldExtensions_1.Z.analytic_on_ball_is_domain := by
  letI : Nontrivial analytic_on_complex_ball := ⟨⟨0, 1, fun h => by
      have := congrArg (fun f : analytic_on_complex_ball => (f : analytic_parameter_space → ℂ) mat_110) h
      simp at this⟩⟩
  letI : NoZeroDivisors analytic_on_complex_ball := ⟨fun {f g} hfg => by
      by_contra eva_108
      push Not at eva_108
      obtain ⟨F, hF, h_inj_66⟩ := exists_analytic_extension.1 f.2
      obtain ⟨G, hG, h_le_7478⟩ := exists_analytic_extension.1 g.2
      have e1 := eventually_ne_zero_punctured_1 hF (exists_nonzero_on_interval eva_108.1 h_inj_66) mat_110.2
      have e2 := eventually_ne_zero_punctured_1 hG (exists_nonzero_on_interval eva_108.2 h_le_7478) mat_110.2
      have spe_100 : ∀ᶠ z in 𝓝[≠] (mat_110 : ℝ), z ∈ Ioo (0 : ℝ) 1 :=
        nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds mat_110.2)
      obtain ⟨z, coordinate_height_bound_one, hz2, hz3⟩ := (e1.and (e2.and spe_100)).exists
      have := congrArg (fun h : analytic_on_complex_ball => (h : analytic_parameter_space → ℂ) ⟨z, hz3⟩) hfg
      simp only [Subalgebra.coe_mul, Pi.mul_apply, h_inj_66, h_le_7478, ZeroMemClass.coe_zero, Pi.zero_apply,
        mul_eq_zero] at this
      rcases this with h | h
      exacts [coordinate_height_bound_one h, hz2 h]⟩
  exact NoZeroDivisors.to_isDomain _

theorem analytic_subfield_condition_holds : AnalyticFieldExtensions_1.Z.rank_one_analytic_subfield_condition := by
  intro f hf eva_108
  obtain ⟨F, hF, h_inj_66⟩ := exists_analytic_extension.1 hf
  have hF' : ∃ t ∈ Ioo (0 : ℝ) 1, F t ≠ 0 := by
    by_contra h
    push Not at h
    exact eva_108 (funext fun t => by rw [h_inj_66]; exact h t t.2)
  let Z : Set ℝ := {x | x ∈ Ioo (0 : ℝ) 1 ∧ F x = 0}
  have int_109 : DiscreteTopology Z := by
    rw [discreteTopology_subtype_iff]
    intro x hx
    rw [Filter.inf_principal_eq_bot]
    exact (eventually_ne_zero_punctured_1 hF hF' hx.1).mono fun z hz h_loc_568 => hz h_loc_568.2
  have hZc : Z.Countable := Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)
  refine (hZc.preimage Subtype.val_injective).mono ?_
  intro t ht
  exact ⟨t.2, by rw [← h_inj_66]; exact ht⟩

theorem analytic_intermediate_field_bound_1 : AnalyticFieldExtensions_1.Z.transcendental_of_nonconstant_on_ball := by
  haveI : IsDomain analytic_on_complex_ball := analytic_zero_bound
  rintro f ⟨s, t, hst⟩ ⟨p, hp0, hpf⟩
  have hsplit := IsAlgClosed.splits p
  rw [hsplit.eq_prod_roots] at hpf
  simp only [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map, Function.comp_def,
    map_sub, Polynomial.aeval_X] at hpf
  rcases mul_eq_zero.1 hpf with h | h
  · exact hp0 (Polynomial.leadingCoeff_eq_zero.1 ((map_eq_zero_iff _ (algebraMap ℂ analytic_on_complex_ball).injective).1 h))
  · obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
    have period_pairing_add_left_1 : f = algebraMap ℂ analytic_on_complex_ball a := sub_eq_zero.1 ha
    apply hst
    rw [period_pairing_add_left_1]
    simp

section IsFractionFieldImage

variable {R A K : Type} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A] [Field K]
  [Algebra A K] [IsFractionRing A K] [Algebra R K] [IsScalarTower R A K]

def quotient_derivative (K : Type) [Field K] [Algebra A K] (d : Derivation R A A) (a b : A) : K :=
  (algebraMap A K (d a) * algebraMap A K b - algebraMap A K a * algebraMap A K (d b)) /
    algebraMap A K b ^ 2

omit [Algebra R K] [IsScalarTower R A K] in
theorem algebra_map_ne_zero {b : A} (hb : b ≠ 0) : algebraMap A K b ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hb

omit [Algebra R K] [IsScalarTower R A K] in
theorem fraction_derivative_well_defined (d : Derivation R A A) {u : K} {a b a' b' : A} (hb : b ≠ 0) (hb' : b' ≠ 0)
    (h : u * algebraMap A K b = algebraMap A K a) (h' : u * algebraMap A K b' = algebraMap A K a') :
    quotient_derivative K d a b = quotient_derivative K d a' b' := by
  have hB := algebra_map_ne_zero (K := K) hb
  have hB' := algebra_map_ne_zero (K := K) hb'
  have hab : a * b' = a' * b := IsFractionRing.injective A K (by
    rw [map_mul, map_mul, ← h, ← h']; ring)
  have hd := congrArg (algebraMap A K) (congrArg d hab)
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at hd
  unfold quotient_derivative
  rw [div_eq_div_iff (pow_ne_zero 2 hB) (pow_ne_zero 2 hB')]
  rw [← h, ← h'] at hd ⊢
  linear_combination (algebraMap A K b * algebraMap A K b') * hd

def fraction_derivation (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] (d : Derivation R A A) (u : K) : K :=
  quotient_derivative K d (IsLocalization.surj (nonZeroDivisors A) u).choose.1
    ((IsLocalization.surj (nonZeroDivisors A) u).choose.2 : A)

omit [Algebra R K] [IsScalarTower R A K] in
theorem fraction_expression_identity (d : Derivation R A A) {u : K} {a b : A} (hb : b ≠ 0)
    (h : u * algebraMap A K b = algebraMap A K a) : fraction_derivation K d u = quotient_derivative K d a b :=
  fraction_derivative_well_defined d (nonZeroDivisors.ne_zero (IsLocalization.surj (nonZeroDivisors A) u).choose.2.2) hb
    (IsLocalization.surj (nonZeroDivisors A) u).choose_spec h

theorem derivation_eq_fraction_derivative (d : Derivation R A A) :
    ∃ D : Derivation R K K, (∀ a : A, D (algebraMap A K a) = algebraMap A K (d a)) ∧
      ∀ (u : K) (a b : A), b ≠ 0 → u * algebraMap A K b = algebraMap A K a → D u = quotient_derivative K d a b := by
  refine ⟨{ toFun := fraction_derivation K d
            map_add' := ?_
            map_smul' := ?_
            map_one_eq_zero' := ?_
            leibniz' := ?_ }, ?_, fun u a b hb h => fraction_expression_identity d hb h⟩
  · intro u v
    obtain ⟨⟨a, b⟩, hu⟩ := IsLocalization.surj (nonZeroDivisors A) u
    obtain ⟨⟨a', b'⟩, wed_100⟩ := IsLocalization.surj (nonZeroDivisors A) v
    have hb := nonZeroDivisors.ne_zero b.2
    have hb' := nonZeroDivisors.ne_zero b'.2
    have hB := algebra_map_ne_zero (K := K) hb
    have hB' := algebra_map_ne_zero (K := K) hb'
    have huv : (u + v) * algebraMap A K ((b : A) * b') = algebraMap A K (a * b' + a' * b) := by
      simp only [map_mul, map_add]; rw [← hu, ← wed_100]; ring
    show fraction_derivation K d (u + v) = fraction_derivation K d u + fraction_derivation K d v
    rw [fraction_expression_identity d (mul_ne_zero hb hb') huv, fraction_expression_identity d hb hu, fraction_expression_identity d hb' wed_100]
    unfold quotient_derivative
    simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
    field_simp
    ring
  · intro r u
    obtain ⟨⟨a, b⟩, hu⟩ := IsLocalization.surj (nonZeroDivisors A) u
    have hb := nonZeroDivisors.ne_zero b.2
    have hB := algebra_map_ne_zero (K := K) hb
    have h_loc_16199 : (r • u) * algebraMap A K (b : A) = algebraMap A K (algebraMap R A r * a) := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R A K, map_mul, ← hu]; ring
    show fraction_derivation K d (r • u) = (RingHom.id R r) • fraction_derivation K d u
    rw [fraction_expression_identity d hb h_loc_16199, fraction_expression_identity d hb hu, RingHom.id_apply, Algebra.smul_def,
      IsScalarTower.algebraMap_apply R A K]
    have hdr : d (algebraMap R A r * a) = algebraMap R A r * d a := by
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
    unfold quotient_derivative
    rw [hdr]
    simp only [map_mul]
    field_simp
  · show fraction_derivation K d 1 = 0
    rw [fraction_expression_identity d one_ne_zero (by simp : (1 : K) * algebraMap A K 1 = algebraMap A K 1)]
    simp [quotient_derivative]
  · intro u v
    obtain ⟨⟨a, b⟩, hu⟩ := IsLocalization.surj (nonZeroDivisors A) u
    obtain ⟨⟨a', b'⟩, wed_100⟩ := IsLocalization.surj (nonZeroDivisors A) v
    have hb := nonZeroDivisors.ne_zero b.2
    have hb' := nonZeroDivisors.ne_zero b'.2
    have hB := algebra_map_ne_zero (K := K) hb
    have hB' := algebra_map_ne_zero (K := K) hb'
    have huv : (u * v) * algebraMap A K ((b : A) * b') = algebraMap A K (a * a') := by
      rw [map_mul, map_mul, ← hu, ← wed_100]; ring
    show fraction_derivation K d (u * v) = u • fraction_derivation K d v + v • fraction_derivation K d u
    rw [fraction_expression_identity d (mul_ne_zero hb hb') huv, fraction_expression_identity d hb hu, fraction_expression_identity d hb' wed_100,
      smul_eq_mul, smul_eq_mul, eq_div_of_mul_eq hB hu, eq_div_of_mul_eq hB' wed_100]
    unfold quotient_derivative
    simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
    field_simp
    ring
  · intro a
    show fraction_derivation K d _ = _
    rw [fraction_expression_identity d one_ne_zero (by simp : algebraMap A K a * algebraMap A K 1 = algebraMap A K a)]
    simp [quotient_derivative]

end IsFractionFieldImage

theorem analytic_extension_eventually_eq {f : analytic_parameter_space → ℂ} {F : ℝ → ℂ} (h_inj_66 : ∀ t : analytic_parameter_space, f t = F t) (t : analytic_parameter_space) :
    analytic_extension f =ᶠ[𝓝 (t : ℝ)] F := by
  filter_upwards [isOpen_Ioo.mem_nhds t.2] with x hx
  simp only [analytic_extension, dif_pos hx]
  exact h_inj_66 ⟨x, hx⟩

theorem chart_derivative_eq {f : analytic_parameter_space → ℂ} {F : ℝ → ℂ} (h_inj_66 : ∀ t : analytic_parameter_space, f t = F t) (t : analytic_parameter_space) :
    det_eq_vandermonde_sum f t = deriv F t := (analytic_extension_eventually_eq h_inj_66 t).deriv_eq

theorem analytic_on_ball_closed_under_operator {f : analytic_parameter_space → ℂ} (hf : f ∈ analytic_on_complex_ball) : det_eq_vandermonde_sum f ∈ analytic_on_complex_ball := by
  obtain ⟨F, hF, h_inj_66⟩ := exists_analytic_extension.1 hf
  exact exists_analytic_extension.2 ⟨deriv F, hF.deriv, chart_derivative_eq h_inj_66⟩

def padic_differential_relation : Derivation ℂ analytic_on_complex_ball analytic_on_complex_ball where
  toFun f := ⟨det_eq_vandermonde_sum f, analytic_on_ball_closed_under_operator f.2⟩
  map_add' f g := by
    obtain ⟨F, hF, h_inj_66⟩ := exists_analytic_extension.1 f.2
    obtain ⟨G, hG, h_le_7478⟩ := exists_analytic_extension.1 g.2
    have hfg : ∀ t : analytic_parameter_space, ((f + g : analytic_on_complex_ball) : analytic_parameter_space → ℂ) t = (F + G) t := fun t => by simp [h_inj_66, h_le_7478]
    apply Subtype.ext
    funext t
    show det_eq_vandermonde_sum ((f + g : analytic_on_complex_ball) : analytic_parameter_space → ℂ) t = det_eq_vandermonde_sum f t + det_eq_vandermonde_sum g t
    rw [chart_derivative_eq hfg, chart_derivative_eq h_inj_66, chart_derivative_eq h_le_7478,
      deriv_add (hF t t.2).differentiableAt (hG t t.2).differentiableAt]
  map_smul' c f := by
    obtain ⟨F, hF, h_inj_66⟩ := exists_analytic_extension.1 f.2
    have hcf : ∀ t : analytic_parameter_space, ((c • f : analytic_on_complex_ball) : analytic_parameter_space → ℂ) t = (fun x => c * F x) t := fun t => by
      simp [h_inj_66]
    apply Subtype.ext
    funext t
    show det_eq_vandermonde_sum ((c • f : analytic_on_complex_ball) : analytic_parameter_space → ℂ) t = c * det_eq_vandermonde_sum f t
    rw [chart_derivative_eq (F := fun x => c * F x) hcf, chart_derivative_eq h_inj_66, deriv_const_mul c (hF t t.2).differentiableAt]
  map_one_eq_zero' := by
    have h1 : ∀ t : analytic_parameter_space, ((1 : analytic_on_complex_ball) : analytic_parameter_space → ℂ) t = (fun _ : ℝ => (1 : ℂ)) t := fun t => rfl
    apply Subtype.ext
    funext t
    show det_eq_vandermonde_sum ((1 : analytic_on_complex_ball) : analytic_parameter_space → ℂ) t = 0
    rw [chart_derivative_eq (F := fun _ : ℝ => (1 : ℂ)) h1, deriv_const]
  leibniz' f g := by
    obtain ⟨F, hF, h_inj_66⟩ := exists_analytic_extension.1 f.2
    obtain ⟨G, hG, h_le_7478⟩ := exists_analytic_extension.1 g.2
    have hfg : ∀ t : analytic_parameter_space, ((f * g : analytic_on_complex_ball) : analytic_parameter_space → ℂ) t = (F * G) t := fun t => by simp [h_inj_66, h_le_7478]
    apply Subtype.ext
    funext t
    show det_eq_vandermonde_sum ((f * g : analytic_on_complex_ball) : analytic_parameter_space → ℂ) t = (f : analytic_parameter_space → ℂ) t * det_eq_vandermonde_sum g t + (g : analytic_parameter_space → ℂ) t * det_eq_vandermonde_sum f t
    rw [chart_derivative_eq hfg, chart_derivative_eq h_inj_66, chart_derivative_eq h_le_7478,
      deriv_mul (hF t t.2).differentiableAt (hG t t.2).differentiableAt, h_inj_66, h_le_7478]
    ring

theorem coe_differential_relation (f : analytic_on_complex_ball) : ((padic_differential_relation f : analytic_on_complex_ball) : analytic_parameter_space → ℂ) = det_eq_vandermonde_sum f := rfl

theorem proportional_of_wronskian_zero {F G : ℝ → ℂ} (hF : AnalyticOnNhd ℝ F (Ioo 0 1))
    (hG : AnalyticOnNhd ℝ G (Ioo 0 1)) (hne_106 : ∃ t ∈ Ioo (0 : ℝ) 1, G t ≠ 0)
    (hW : ∀ t ∈ Ioo (0 : ℝ) 1, deriv F t * G t = F t * deriv G t) :
    ∃ c : ℂ, ∀ t ∈ Ioo (0 : ℝ) 1, F t = c * G t := by
  obtain ⟨t0, exc_101, h_ne_zero_1279⟩ := hne_106
  have exi_115 : ∀ᶠ t in 𝓝 t0, t ∈ Ioo (0 : ℝ) 1 ∧ G t ≠ 0 :=
    (show ∀ᶠ t in 𝓝 t0, t ∈ Ioo (0 : ℝ) 1 from isOpen_Ioo.mem_nhds exc_101).and ((hG t0 exc_101).continuousAt.eventually_ne h_ne_zero_1279)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 exi_115
  have heq : EqOn (F / G) (fun _ => F t0 / G t0) (Metric.ball t0 ε) := by
    apply IsOpen.eqOn_of_deriv_eq Metric.isOpen_ball (convex_ball t0 ε).isPreconnected
    · intro t ht
      exact ((hF t (hball t ht).1).differentiableAt.div (hG t (hball t ht).1).differentiableAt
        (hball t ht).2).differentiableWithinAt
    · exact differentiableOn_const _
    · intro t ht
      obtain ⟨h1, h2⟩ := hball t ht
      have hd := ((hF t h1).differentiableAt.hasDerivAt).div ((hG t h1).differentiableAt.hasDerivAt) h2
      rw [hd.deriv, deriv_const, hW t h1, sub_self, zero_div]
    · exact Metric.mem_ball_self hε
    · rfl
  have hH : AnalyticOnNhd ℝ (fun t => F t - F t0 / G t0 * G t) (Ioo 0 1) :=
    hF.sub (analyticOnNhd_const.mul hG)
  have hz : (fun t => F t - F t0 / G t0 * G t) =ᶠ[𝓝 t0] 0 := by
    filter_upwards [Metric.ball_mem_nhds t0 hε] with t ht
    have h1 := heq ht
    have h2 := (hball t ht).2
    simp only [Pi.div_apply] at h1
    rw [div_eq_iff h2] at h1
    simp [← h1]
  refine ⟨F t0 / G t0, fun t ht => ?_⟩
  have := hH.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo exc_101 hz ht
  simpa [sub_eq_zero] using this

theorem analytic_extension_ring_property : AnalyticFieldExtensions_1.Z.intermediate_field_condition_88 := by
  intro inst
  obtain ⟨D, hD1, analytic_norm_bound_eq⟩ := derivation_eq_fraction_derivative (R := ℂ) (A := analytic_on_complex_ball) (K := FractionRing analytic_on_complex_ball) padic_differential_relation
  refine ⟨D, fun f => ⟨padic_differential_relation f, rfl, hD1 f⟩, ?_⟩
  intro u hu
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors analytic_on_complex_ball) u
  have hb : (b : analytic_on_complex_ball) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hB := algebra_map_ne_zero (K := FractionRing analytic_on_complex_ball) hb
  rw [analytic_norm_bound_eq u a b hb hab] at hu
  have hw : padic_differential_relation a * (b : analytic_on_complex_ball) = a * padic_differential_relation b := by
    unfold quotient_derivative at hu
    rw [div_eq_zero_iff, sub_eq_zero] at hu
    rcases hu with hu | hu
    · exact IsFractionRing.injective analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (by rw [map_mul, map_mul]; exact hu)
    · exact absurd ((pow_eq_zero_iff two_ne_zero).1 hu) hB
  obtain ⟨A', hA', h_le_6884⟩ := exists_analytic_extension.1 a.2
  obtain ⟨B', hB', h_le_1937⟩ := exists_analytic_extension.1 (b : analytic_on_complex_ball).2
  have hW : ∀ t ∈ Ioo (0 : ℝ) 1, deriv A' t * B' t = A' t * deriv B' t := by
    intro t ht
    have := congrArg (fun g : analytic_on_complex_ball => (g : analytic_parameter_space → ℂ) ⟨t, ht⟩) hw
    simp only [Subalgebra.coe_mul, Pi.mul_apply, coe_differential_relation] at this
    rwa [chart_derivative_eq h_le_6884, chart_derivative_eq h_le_1937, h_le_6884, h_le_1937] at this
  obtain ⟨c, hc⟩ := proportional_of_wronskian_zero hA' hB' (exists_nonzero_on_interval hb h_le_1937) hW
  refine ⟨c, ?_⟩
  have hac : a = algebraMap ℂ analytic_on_complex_ball c * (b : analytic_on_complex_ball) := by
    apply Subtype.ext
    funext t
    simp [h_le_6884, h_le_1937, hc t t.2]
  apply mul_right_cancel₀ hB
  rw [hab, hac, map_mul, ← IsScalarTower.algebraMap_apply]

end

end AnalyticFieldExtensions_1.Z.AnalyticPolynomial_4
