import P.WittCoordinateLift_M05499

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 valued_extension_condition Polynomial
open SmoothCurve_1 (embedding_pair_size is_curve_cover QuadraticAlgebraPresentation bivariate_height_1)
open scoped Classical

namespace ring_property_of_valuation

variable {E K : Type} [Field E] [NumberField E] [Algebra E base_field] [Field K] [Algebra base_field K]

theorem mem_algebra_map_range_of_algebraic {y : K} (hy : IsAlgebraic base_field y) : y ∈ (algebraMap base_field K).range := by
  have hi := hy.isIntegral
  rw [← minpoly.natDegree_eq_one_iff]
  have := IsAlgClosed.degree_eq_one_of_irreducible base_field (minpoly.irreducible hi)
  exact Polynomial.natDegree_eq_of_degree_eq_some this

section
variable (C : SmoothCurve_1 E)

theorem valuation_tuple_of_transcendental (hS : Scheme.Ari_101) {t : C.field} (ht : Transcendental E t) :
    SmoothCurve_1.valuation_tuple_condition E t := by
  have h_mem_1663 := (hS.differential_membership_iff E C).1
  have hsep := hS.valuation_growth_of_transcendental E C.field h_mem_1663.1
  have := hsep.1 t ht
  exact ⟨ht, inferInstance⟩

theorem bijective_smul_differential_pow (hS : Scheme.Ari_101) {t : C.field} (ht : Transcendental E t) (m : ℕ) :
    Function.Bijective fun s : C.field =>
      s • SmoothCurve_1.exists_joint_modular_model E m (KaehlerDifferential.D E C.field t) :=
  (hS.powers E C.field (hS.differential_membership_iff E C).1.1 t m (valuation_tuple_of_transcendental C hS ht)).1

theorem joint_modular_model_smul (hS : Scheme.Ari_101) {t : C.field} (ht : Transcendental E t) (m : ℕ) (c : C.field) :
    SmoothCurve_1.exists_joint_modular_model E m (c • KaehlerDifferential.D E C.field t) =
      c ^ m • SmoothCurve_1.exists_joint_modular_model E m (KaehlerDifferential.D E C.field t) := by
  have := (hS.powers E C.field (hS.differential_membership_iff E C).1.1 t m (valuation_tuple_of_transcendental C hS ht)).2 (fun _ => c)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  exact this

theorem base_field_is_algebraic : Algebra.IsAlgebraic E base_field := Algebra.IsAlgebraic.tower_top (K := ℚ) E

theorem exists_preimage_of_mem_field_range [Algebra C.field K] [Algebra E K] [IsScalarTower E C.field K]
    [IsScalarTower E base_field K]
    (hS : Scheme.Ari_101) (a : base_field) (h : algebraMap base_field K a ∈ Set.range (algebraMap C.field K)) :
    ∃ c : E, up c = a := by
  obtain ⟨φ, hφ⟩ := h
  have h1 : IsAlgebraic E (algebraMap base_field K a) := ((base_field_is_algebraic (E := E)).isAlgebraic a).algebraMap
  rw [← hφ] at h1
  have h2 : IsAlgebraic E φ := (isAlgebraic_algebraMap_iff (algebraMap C.field K).injective).1 h1
  obtain ⟨c, hc⟩ := (hS.differential_membership_iff E C).1.2 φ h2
  refine ⟨c, (algebraMap base_field K).injective ?_⟩
  rw [← hφ, ← hc, ← IsScalarTower.algebraMap_apply E base_field K,
    ← IsScalarTower.algebraMap_apply E C.field K]

end

section
variable (C : SmoothCurve_1 E) [Algebra C.field K] [Algebra E K] [IsScalarTower E C.field K]
  [IsScalarTower E base_field K]

theorem transcendental_of_derivation_eq_one (X : Frame base_field K) {t : C.field} (ht : algebraMap C.field K t = X.x) :
    Transcendental E t := by
  intro halg
  have h1 : IsAlgebraic E (algebraMap C.field K t) := halg.algebraMap
  have h2 : IsAlgebraic base_field X.x := ht ▸ h1.tower_top base_field
  obtain ⟨c, hc⟩ := mem_algebra_map_range_of_algebraic h2
  have := X.hD
  rw [← hc, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem analytic_realization_of_field_relations (X : Frame base_field K) {t : C.field} (ht : algebraMap C.field K t = X.x)
    (d : Derivation E C.field C.field)
    (hd : ∀ u, KaehlerDifferential.D E C.field u = d u • KaehlerDifferential.D E C.field t)
    (a : C.field) : X.D (algebraMap C.field K a) = algebraMap C.field K (d a) := by
  let δ : Derivation E C.field K := (X.D.restrictScalars E).compAlgebraMap C.field
  have hδ : ∀ u, δ u = X.D (algebraMap C.field K u) := fun u => rfl
  have key : δ a = d a • δ t := by
    rw [← Derivation.liftKaehlerDifferential_comp_D, hd a, LinearMap.map_smul,
      Derivation.liftKaehlerDifferential_comp_D]
  rw [hδ, hδ, ht, X.hD, Algebra.smul_def, mul_one] at key
  exact key

theorem scalar_tower_comparison {n : ℕ} (a : Fin n → E) (v : Fin n → C.field) :
    algebraMap C.field K (∑ j, a j • v j) = ∑ j, up (a j) • algebraMap C.field K (v j) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply E base_field K,
    ← Algebra.smul_def]

theorem mem_span_algebra_map {n : ℕ} (v : Fin n → C.field) (φ : C.field)
    (hφ : φ ∈ Submodule.span E (Set.range v)) :
    algebraMap C.field K φ ∈
      Submodule.span base_field (Set.range fun i => algebraMap C.field K (v i)) := by
  have : Submodule.span E (Set.range v) ≤
      ((Submodule.span base_field (Set.range fun i => algebraMap C.field K (v i))).restrictScalars
        E).comap
        (IsScalarTower.toAlgHom E C.field K).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  exact this hφ

theorem finite_place_eq_norm_valuation (σ : base_field →+* ℂ) (v : InfinitePlace E) (h : ∀ a : E, ‖σ (up a)‖ = v a) :
    InfinitePlace.mk (σ.comp (algebraMap E base_field)) = v := by
  ext a
  rw [InfinitePlace.apply]
  exact h a

variable [IsCurveFunctionField base_field K]

theorem aeval_map_subring (hS : Scheme.Ari_101) (h_loc_13004 : Scheme.absolute_value_bound_condition_6) (h_loc_22745 : Scheme.torsion_conjecture) (h_loc_8440 : Scheme.absolute_value_bound_5)
    (h_loc_13832 : Scheme.number_field_absolute_value_condition_9) (abc_polynomial_bound : Scheme.differential_parameter_change) (h_le_5382 : arithmetic_abs_bound_1)
    (hL : ScaledFiltrationCompatibility C (algebraMap C.field K)) (X : Frame base_field K) {t₀ : C.field}
    (ht₀ : algebraMap C.field K t₀ = X.x) (m : ℕ) (hm : 0 < m) (h : ℝ) :
    absolute_height_threshold E (Set.range (algebraMap C.field K)) X m h → number_field_height_condition_5 C m h := by
  intro hF n t s γ γ' trace_bound_of_entry_bounds hs hlo_136 hinf hfin hunit
  have h_loc_4960 := transcendental_of_derivation_eq_one C X ht₀
  obtain ⟨d, hdt, h_loc_20489, hreg, -, exh_100⟩ := h_loc_13004 E C t₀ h_loc_4960
  have h_mem_1663 := (hS.differential_membership_iff E C).1
  have hXD := analytic_realization_of_field_relations C X ht₀ d h_loc_20489
  have hadj : adjoin base_field (Set.range (algebraMap C.field K)) = ⊤ := hL.2
  have hx : X.x ∈ Set.range (algebraMap C.field K) := ⟨t₀, ht₀⟩
  have hG := h_loc_22745 E C.field h_mem_1663 K X d hadj hx hXD
  have h_loc_15577 := h_loc_8440 E C.field h_mem_1663 K X d hadj hx hXD
  have h_loc_16985 := h_loc_13832 E C.field h_mem_1663 K X d hadj hx hXD
  obtain ⟨c, hc0, hc⟩ := abc_polynomial_bound E C m t t₀ hm trace_bound_of_entry_bounds h_loc_4960
  have hbij := bijective_smul_differential_pow C hS h_loc_4960 m
  have hmem : ∀ φ,
      φ • SmoothCurve_1.exists_joint_modular_model E m (KaehlerDifferential.D E C.field t₀) ∈ C.tensor_differentials ∅ m ↔
      φ ∈ Submodule.span E (Set.range fun i => s i * c) := by
    intro φ
    rw [← hlo_136, Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, hbij.1 ?_⟩
      show (∑ i, a i • (s i * c)) • _ = φ • _
      rw [← ha, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hc (s i)).1, smul_assoc]
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rw [← ha, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hc (s i)).1, smul_assoc]
  have hsum : ∀ a : Fin n → E, algebraMap C.field K ((∑ j, a j • s j) * c) =
      ∑ j, up (a j) • algebraMap C.field K (s j * c) := by
    intro a
    rw [Finset.sum_mul, ← scalar_tower_comparison C a (fun j => s j * c)]
    simp only [smul_mul_assoc]
  have hli : LinearIndependent E fun i => s i * c :=
    hs.map' (LinearMap.mulRight E c) (LinearMap.ker_eq_bot.2 (mul_left_injective₀ hc0))
  refine hF n (fun i => algebraMap C.field K (s i * c)) γ γ'
    ⟨fun i => ⟨_, rfl⟩, ⟨hG.2.2 n _ hli, ?_⟩, fun v => ⟨(hinf v).1, ?_⟩,
      fun v => ⟨(hfin v).1, ?_⟩, hunit⟩
  · refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (h_loc_15577 m (s i * c)).1
        ((hreg m (s i * c)).1 ((hmem _).2 (Submodule.subset_span ⟨i, rfl⟩)))
    · rw [(h_loc_16985 m).1, Submodule.span_le]
      rintro _ ⟨φ, hφ, rfl⟩
      exact mem_span_algebra_map C _ φ ((hmem φ).1 ((hreg m φ).2 hφ))
  · intro i σ hσ
    have h1 := (hinf v).2 i _ (finite_place_eq_norm_valuation σ v hσ)
    rw [(hc _).2, ← h_le_5382 E K C (algebraMap C.field K) hL σ m, ht₀, hsum] at h1
    exact h1
  · intro i v' V hv' hV
    have h1 := (hfin v).2 i
    rw [(hc _).1] at h1
    obtain ⟨c', h_mem_556, u, hu⟩ := exh_100 m _ v.1 h1 (V.comap (algebraMap C.field K)) (fun a => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply E base_field K, hV, hv']
      rfl)
    refine ⟨algebraMap C.field K c', h_mem_556, algebraMap C.field K u, ⟨u, rfl⟩, ?_⟩
    rw [hXD u, ← map_div₀, ← map_pow, ← map_mul, ← hu, hsum]

end

section
variable (C : SmoothCurve_1 E) [Algebra C.field K] [Algebra E K] [IsScalarTower E C.field K]
  [IsScalarTower E base_field K] [IsCurveFunctionField base_field K]

theorem exists_local_pairing_coordinates (hS : Scheme.Ari_101) (h_loc_13004 : Scheme.absolute_value_bound_condition_6) (h_loc_22745 : Scheme.torsion_conjecture) (h_loc_8440 : Scheme.absolute_value_bound_5)
    (h_arg_13647 : Scheme.compatible_valuation_subring_extension) (h_le_5382 : arithmetic_abs_bound_1) (hPL : AbsoluteValueExtensionLaws)
    (hL : ScaledFiltrationCompatibility C (algebraMap C.field K)) (X : Frame base_field K) {t₀ : C.field}
    (ht₀ : algebraMap C.field K t₀ = X.x) (m : ℕ) (h : ℝ) :
    number_field_height_condition_5 C m h → absolute_height_threshold E (Set.range (algebraMap C.field K)) X m h := by
  intro hV N f γ γ' hF
  have h_loc_4960 := transcendental_of_derivation_eq_one C X ht₀
  obtain ⟨d, hdt, h_loc_20489, hreg, -, -⟩ := h_loc_13004 E C t₀ h_loc_4960
  have h_mem_1663 := (hS.differential_membership_iff E C).1
  have hXD := analytic_realization_of_field_relations C X ht₀ d h_loc_20489
  have hadj : adjoin base_field (Set.range (algebraMap C.field K)) = ⊤ := hL.2
  have hx : X.x ∈ Set.range (algebraMap C.field K) := ⟨t₀, ht₀⟩
  have hG := h_loc_22745 E C.field h_mem_1663 K X d hadj hx hXD
  have h_loc_15577 := h_loc_8440 E C.field h_mem_1663 K X d hadj hx hXD
  choose s hs using hF.mem
  obtain rfl : f = fun j => algebraMap C.field K (s j) := funext fun j => (hs j).symm
  have hbij := bijective_smul_differential_pow C hS h_loc_4960 m
  have hli : LinearIndependent E s := by
    have h1 : LinearIndependent E (fun j => algebraMap C.field K (s j)) :=
      hF.basis.1.restrict_scalars' E
    exact LinearIndependent.of_comp (IsScalarTower.toAlgHom E C.field K).toLinearMap h1
  refine hV N t₀ s γ γ' h_loc_4960 hli ?_ (fun v => ⟨(hF.inf v).1, ?_⟩) (fun v => ⟨(hF.fin v).1, ?_⟩)
    hF.unit
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (hreg m (s i)).2 ((h_loc_15577 m (s i)).2 (hF.basis.2 ▸ Submodule.subset_span ⟨i, rfl⟩))
    · intro ω hω
      obtain ⟨φ, rfl⟩ := hbij.2 ω
      have hφ : algebraMap C.field K φ ∈ X.R m 0 := (h_loc_15577 m φ).1 ((hreg m φ).1 hω)
      have h_surj_15 : φ ∈ Submodule.span E (Set.range s) := by
        by_contra hn
        have h2 := hG.2.2 (N + 1) (Fin.cons φ s) (linearIndependent_finCons.2 ⟨hli, hn⟩)
        rw [Fin.comp_cons] at h2
        exact (linearIndependent_finCons.1 h2).2 (hF.basis.2 ▸ hφ)
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 h_surj_15
      show (∑ i, a i • s i) • _ ∈ _
      rw [Finset.sum_smul]
      exact Submodule.sum_mem _ fun i _ => by
        rw [smul_assoc]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro i σ hσ
    let _ : Algebra E ℂ := σ.toAlgebra
    have : Algebra.IsAlgebraic E base_field := base_field_is_algebraic
    let σ' : base_field →+* ℂ := (IsAlgClosed.lift (R := E) (S := base_field) (M := ℂ)).toRingHom
    have hσ' : σ'.comp (algebraMap E base_field) = σ := by
      ext a
      exact (IsAlgClosed.lift (R := E) (S := base_field) (M := ℂ)).commutes a
    have h1 := (hF.inf v).2 i σ' (fun a => by
      rw [← hσ, InfinitePlace.apply, ← hσ']
      rfl)
    have h2 := h_le_5382 E K C (algebraMap C.field K) hL σ' m (∑ j, γ v i j • s j) t₀
    rw [hσ', ht₀, scalar_tower_comparison] at h2
    rw [hS.number_field_condition_8, ← h2]
    exact h1
  · intro i W hW
    obtain ⟨T, hT⟩ := hPL.ext E
    let K' := (algebraMap C.field K).fieldRange
    have hsurj : Function.Surjective (algebraMap C.field K).rangeRestrictField := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := RingHom.mem_fieldRange.1 hy
      exact ⟨x, rfl⟩
    let e : C.field ≃+* K' := RingEquiv.ofBijective (algebraMap C.field K).rangeRestrictField
      ⟨(algebraMap C.field K).rangeRestrictField.injective, hsurj⟩
    have he : ∀ x, (e x : K) = algebraMap C.field K x := fun x => rfl
    let W' : ValuationSubring K' := W.comap e.symm.toRingHom
    obtain ⟨V, hVl, hVW⟩ := h_arg_13647 K K' W' (T.fin v) (by rw [RingHom.coe_fieldRange]; exact hadj)
      (hT.fin v) (fun a ha => by
        obtain ⟨c, rfl⟩ := exists_preimage_of_mem_field_range C hS a (RingHom.mem_fieldRange.1 ha)
        have : e.symm ⟨algebraMap base_field K (up c), ha⟩ = algebraMap E C.field c := by
          rw [RingEquiv.symm_apply_eq]
          apply Subtype.ext
          show algebraMap base_field K (up c) = _
          rw [he]
          exact (IsScalarTower.algebraMap_apply E base_field K c).symm.trans
            (IsScalarTower.algebraMap_apply E C.field K c)
        rw [ValuationSubring.mem_comap]
        change e.symm _ ∈ W ↔ _
        rw [this, hW, T.exists_finite_homogeneous_equations]
        rfl)
    obtain ⟨c, h_mem_256, u, ⟨u₀, rfl⟩, hu⟩ := (hF.fin v).2 i (T.fin v) V (T.exists_finite_homogeneous_equations v) hVl
    rw [hXD, ← map_div₀, ← map_pow, ← scalar_tower_comparison] at hu
    have h_loc_13415 : SmoothCurve_1.exists_joint_modular_model E m ((u₀⁻¹) • KaehlerDifferential.D E C.field u₀) =
        (d u₀ / u₀) ^ m • SmoothCurve_1.exists_joint_modular_model E m (KaehlerDifferential.D E C.field t₀) := by
      rw [h_loc_20489, smul_smul, joint_modular_model_smul C hS h_loc_4960, div_eq_inv_mul]
    by_cases hz : (d u₀ / u₀) ^ m = 0
    · rw [hz, map_zero, mul_zero, map_eq_zero] at hu
      refine ⟨0, W.zero_mem, u₀, ?_⟩
      rw [hu, zero_smul, zero_smul]
    · refine ⟨(∑ j, γ' v i j • s j) / (d u₀ / u₀) ^ m, ?_, u₀, ?_⟩
      · have hc : algebraMap C.field K ((∑ j, γ' v i j • s j) / (d u₀ / u₀) ^ m) = c := by
          rw [map_div₀, hu, mul_div_assoc, div_self ((_root_.map_ne_zero _).2 hz), mul_one]
        have h3 := (hVW (e ((∑ j, γ' v i j • s j) / (d u₀ / u₀) ^ m))).1 (by rw [he, hc]; exact h_mem_256)
        rw [ValuationSubring.mem_comap] at h3
        simpa using h3
      · rw [h_loc_13415, smul_smul, div_mul_cancel₀ _ hz]

end

end ring_property_of_valuation

theorem ring_property_of_valuation : witt_relation_ring_hypothesis := by
  intro h_arg_8842 hPL hS h_loc_13004 h_loc_22745 h_loc_8440 h_loc_13832 h_arg_13647 abc_polynomial_bound h_le_5382 E K _ _ _ _ _ _ C j hL X m h hx hm
  letI : Algebra C.field K := j.toAlgebra
  letI : Algebra E K := ((algebraMap base_field K).comp (algebraMap E base_field)).toAlgebra
  have : IsScalarTower E base_field K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E C.field K := IsScalarTower.of_algebraMap_eq fun a => (hL.1 a).symm
  obtain ⟨t₀, ht₀⟩ := hx
  exact ⟨ring_property_of_valuation.exists_local_pairing_coordinates C hS h_loc_13004 h_loc_22745 h_loc_8440 h_arg_13647 h_le_5382 hPL hL X ht₀ m h,
    ring_property_of_valuation.aeval_map_subring C hS h_loc_13004 h_loc_22745 h_loc_8440 h_loc_13832 abc_polynomial_bound h_le_5382 hL X ht₀ m hm h⟩

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem
