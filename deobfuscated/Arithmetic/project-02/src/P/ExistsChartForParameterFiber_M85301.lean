import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



namespace stability_condition_holds

open CategoryTheory AlgebraicGeometry KaehlerDifferential

section Extend
variable {O B K : Type} [CommRing O] [CommRing B] [IsDomain B] [Algebra O B] [Field K] [Algebra B K]
  [IsFractionRing B K]

def exists_factor_cyclic_quotient (d : Derivation O B B) (b s : B) : K :=
  (algebraMap B K (d b) * algebraMap B K s - algebraMap B K b * algebraMap B K (d s)) /
    algebraMap B K s ^ 2

omit [IsDomain B] in
theorem derivation_ratio_eq_shift (d : Derivation O B B) (b s b' s' : B) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (h : algebraMap B K b / algebraMap B K s = algebraMap B K b' / algebraMap B K s') :
    exists_factor_cyclic_quotient (K := K) d b s = exists_factor_cyclic_quotient d b' s' := by
  have i := IsFractionRing.injective B K
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hS' : algebraMap B K s' ≠ 0 := (map_ne_zero_iff _ i).2 hs'
  have e1 : algebraMap B K b * algebraMap B K s' = algebraMap B K b' * algebraMap B K s := by
    field_simp at h; linear_combination h
  have e0 : b * s' = b' * s := i (by simpa using e1)
  have e2 := congrArg (fun x => algebraMap B K (d x)) e0
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at e2
  unfold exists_factor_cyclic_quotient
  field_simp
  linear_combination (algebraMap B K s * algebraMap B K s') * e2 -
    (algebraMap B K (d s) * algebraMap B K s' + algebraMap B K (d s') * algebraMap B K s) * e1

def exists_countable_compatible_extension (d : Derivation O B B) (x : K) : K :=
  exists_factor_cyclic_quotient d (IsFractionRing.div_surjective (A := B) x).choose
    (IsFractionRing.div_surjective (A := B) x).choose_spec.choose

theorem fraction_derivation_apply (d : Derivation O B B) (b s : B) (hs : s ≠ 0) :
    exists_countable_compatible_extension d (algebraMap B K b / algebraMap B K s) = exists_factor_cyclic_quotient d b s := by
  set x := algebraMap B K b / algebraMap B K s
  obtain ⟨h1, h2⟩ := (IsFractionRing.div_surjective (A := B) x).choose_spec.choose_spec
  exact derivation_ratio_eq_shift d _ _ _ _ (nonZeroDivisors.ne_zero h1) hs h2

theorem exists_valuation_extension_adjoin (x : K) : ∃ b s : B, s ≠ 0 ∧ x = algebraMap B K b / algebraMap B K s := by
  obtain ⟨b, s, hs, h⟩ := IsFractionRing.div_surjective (A := B) x
  exact ⟨b, s, nonZeroDivisors.ne_zero hs, h.symm⟩

theorem compatible_extension_add (d : Derivation O B B) (x y : K) :
    exists_countable_compatible_extension d (x + y) = exists_countable_compatible_extension d x + exists_countable_compatible_extension d y := by
  have i := IsFractionRing.injective B K
  obtain ⟨b, s, hs, rfl⟩ := exists_valuation_extension_adjoin (B := B) x
  obtain ⟨c, t, ht, rfl⟩ := exists_valuation_extension_adjoin (B := B) y
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hT : algebraMap B K t ≠ 0 := (map_ne_zero_iff _ i).2 ht
  have e : algebraMap B K b / algebraMap B K s + algebraMap B K c / algebraMap B K t =
      algebraMap B K (b * t + c * s) / algebraMap B K (s * t) := by
    simp only [map_add, map_mul]; field_simp
  rw [e, fraction_derivation_apply d _ _ (mul_ne_zero hs ht), fraction_derivation_apply d _ _ hs, fraction_derivation_apply d _ _ ht]
  unfold exists_factor_cyclic_quotient
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  field_simp
  ring

theorem extended_derivation_product_rule (d : Derivation O B B) (x y : K) :
    exists_countable_compatible_extension d (x * y) = x * exists_countable_compatible_extension d y + y * exists_countable_compatible_extension d x := by
  have i := IsFractionRing.injective B K
  obtain ⟨b, s, hs, rfl⟩ := exists_valuation_extension_adjoin (B := B) x
  obtain ⟨c, t, ht, rfl⟩ := exists_valuation_extension_adjoin (B := B) y
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hT : algebraMap B K t ≠ 0 := (map_ne_zero_iff _ i).2 ht
  have e : algebraMap B K b / algebraMap B K s * (algebraMap B K c / algebraMap B K t) =
      algebraMap B K (b * c) / algebraMap B K (s * t) := by
    simp only [map_mul]; field_simp
  rw [e, fraction_derivation_apply d _ _ (mul_ne_zero hs ht), fraction_derivation_apply d _ _ hs, fraction_derivation_apply d _ _ ht]
  unfold exists_factor_cyclic_quotient
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  field_simp
  ring

theorem extended_derivation_algebra_map (d : Derivation O B B) (b : B) :
    exists_countable_compatible_extension d (algebraMap B K b) = algebraMap B K (d b) := by
  have := fraction_derivation_apply (K := K) d b 1 one_ne_zero
  rw [map_one, div_one] at this
  rw [this]; unfold exists_factor_cyclic_quotient; simp

end Extend

section indexed_field_extension_principle
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def derivation_of_leibniz_3 (E : K → K) (log_height_add_le_of_finrank_le : ∀ x y, E (x + y) = E x + E y)
    (hmul : ∀ x y, E (x * y) = x * E y + y * E x) (hc : ∀ c : F, E (algebraMap F K c) = 0) :
    Derivation F K K :=
  Derivation.mk' { toFun := E, map_add' := log_height_add_le_of_finrank_le, map_smul' := fun c x => (by
      simp only [Algebra.smul_def, hmul, hc, mul_zero, add_zero, RingHom.id_apply]) }
    (fun x y => by simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]; exact hmul x y)

theorem proportional_of_torsion (t : K) (d : Derivation F K K) (hd : ∀ x, D F K x = d x • D F K t)
    (δ : Derivation F K K) (x : K) : δ x = d x * δ t := by
  rw [← δ.liftKaehlerDifferential_comp_D x, hd x, LinearMap.map_smul,
    δ.liftKaehlerDifferential_comp_D, smul_eq_mul]

end indexed_field_extension_principle

section FixedPairDecomposition
variable {F : Type} [Field F] [NumberField F] (C : SmoothCurve_1 F)

omit [NumberField F] in
theorem eq_of_valuation_sub_lt_one (c : F) : algebraMap (Base C.hom) C.field
    ((Spec (.of F)).presheaf.germ ⊤ (C.hom (genericPoint C.X)) trivial
      ((Scheme.ΓSpecIso (.of F)).inv c)) = algebraMap F C.field c :=
  Scheme.Hom.germ_stalkMap_apply C.hom ⊤ (genericPoint C.X) trivial _

omit [NumberField F] in
theorem exists_scalar_of_base_element (b : Base C.hom) :
    ∃ c : F, algebraMap (Base C.hom) C.field b = algebraMap F C.field c := by
  obtain ⟨W, hW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (Spec (.of F)).presheaf b
  have htop : W = ⊤ := by
    refine eq_top_iff.2 fun q _ => ?_
    have : q = C.hom (genericPoint C.X) := Subsingleton.elim (α := PrimeSpectrum F) _ _
    rw [this]; exact hW
  subst htop
  refine ⟨(Scheme.ΓSpecIso (.of F)).hom s, ?_⟩
  rw [← eq_of_valuation_sub_lt_one C, Iso.hom_inv_id_apply]

variable {C}

def derivation_over_base (d : Derivation F C.field C.field) : Derivation (Base C.hom) C.field C.field :=
  Derivation.mk' { toFun := d, map_add' := d.map_add, map_smul' := fun b x => (by
      obtain ⟨c, hc⟩ := exists_scalar_of_base_element C b
      simp only [Algebra.smul_def, hc, Derivation.leibniz, Derivation.map_algebraMap,
        Algebra.algebraMap_self, RingHom.id_apply, mul_zero, add_zero]) }
    (fun x y => by simp only [LinearMap.coe_mk, AddHom.coe_mk]; exact d.leibniz x y)

omit [NumberField F] in
theorem differential_smul_over_base (t : C.field) (d : Derivation F C.field C.field)
    (hd : ∀ x, D F C.field x = d x • D F C.field t) (x : C.field) :
    D (Base C.hom) C.field x = d x • D (Base C.hom) C.field t := by
  let _ : Algebra F (Base C.hom) :=
    (((Spec (.of F)).presheaf.germ ⊤ (C.hom (genericPoint C.X)) trivial).hom.comp
      (Scheme.ΓSpecIso (.of F)).inv.hom).toAlgebra
  have : IsScalarTower F (Base C.hom) C.field :=
    IsScalarTower.of_algebraMap_eq fun c => (eq_of_valuation_sub_lt_one C c).symm
  have h1 := KaehlerDifferential.map_D F (Base C.hom) C.field C.field x
  have h2 := KaehlerDifferential.map_D F (Base C.hom) C.field C.field t
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1 h2
  rw [← h1, ← h2, hd x, LinearMap.map_smul]

variable (C)

theorem exists_normalized_derivation_and_basis_1 (hG : ValuationChainHypotheses) : ∃ (t : C.field) (d : Derivation F C.field C.field),
    Transcendental F t ∧ d t = 1 ∧ (∀ x, D F C.field x = d x • D F C.field t) ∧
      ∀ s s' : C.field, s • D F C.field t = s' • D F C.field t → s = s' := by
  have hW := (hG.words' F C).1
  obtain ⟨-, ⟨t, ht⟩, hbij⟩ := hG.finite_index_condition_42 F C.field hW.1
  let φ : C.field →ₗ[C.field] Ω[C.field⁄F] :=
    LinearMap.toSpanSingleton C.field _ (D F C.field t)
  let q := LinearEquiv.ofBijective φ (hbij t ht)
  refine ⟨t, (q.symm : Ω[C.field⁄F] →ₗ[C.field] C.field).compDer (D F C.field), ht.1, ?_,
    fun x => ?_, fun s s' h => (hbij t ht).1 h⟩
  · show q.symm (D F C.field t) = 1
    rw [LinearEquiv.symm_apply_eq]
    show D F C.field t = (1 : C.field) • D F C.field t
    rw [one_smul]
  · exact (q.apply_symm_apply (D F C.field x)).symm

omit [NumberField F] in
theorem exists_chart_for_parameter_fiber (hG : ValuationChainHypotheses) (hS : absolute_value_condition_12) (t : C.field) (d : Derivation F C.field C.field)
    (hd : ∀ x, D F C.field x = d x • D F C.field t)
    (hinj : ∀ s s' : C.field, s • D F C.field t = s' • D F C.field t → s = s') (y : C.X) :
    ∃ (U : C.X.Opens) (e : C.field), y ∈ U ∧ regular_differential_on C.hom U (e • D (Base C.hom) C.field t) ∧
      e ≠ 0 ∧ ∀ z ∈ U, ∀ s : C.field,
        (s • D F C.field t ∈ formsOn_1 F (localRing_1 z : Set C.field) ↔ s / e ∈ localRing_1 z) := by
  obtain ⟨V, hV, U, hU, hyU, hle, eval2_smul_of_is_homogeneous⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := C.hom) y
  have hη : genericPoint C.X ∈ U :=
    ((genericPoint_spec C.X).mem_open_set_iff U.isOpen).mpr ⟨y, trivial, hyU⟩
  let _ : Algebra Γ(Spec (.of F), V) Γ(C.X, U) := (C.hom.appLE V U hle).hom.toAlgebra
  obtain ⟨δ, h_loc_16134, hlo_136⟩ := hS _ _ eval2_smul_of_is_homogeneous
  have : Nonempty U := ⟨⟨y, hyU⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen C.X U hU
  let g : Γ(C.X, U) →+* C.field := (C.X.presheaf.germ U _ hη).hom
  have ginj : Function.Injective g := germ_injective_of_isIntegral C.X _ hη
  let E : C.field → C.field := exists_countable_compatible_extension (K := C.field) δ
  have h_le_943 : ∀ a, E (g a) = g (δ a) := fun a => extended_derivation_algebra_map δ a
  have h_loc_2874 := hG.sections' F C.X C.hom U hη
  have hconst : ∀ c : F, E (algebraMap F C.field c) = 0 := by
    intro c
    have h1 : algebraMap F C.field c = g (algebraMap Γ(Spec (.of F), V) Γ(C.X, U)
        ((Spec (.of F)).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso (.of F)).inv c))) := by
      show (C.X.presheaf.germ ⊤ _ trivial) (C.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv c)) =
        (C.X.presheaf.germ U _ hη) (C.hom.appLE V U hle
          ((Spec (.of F)).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso (.of F)).inv c)))
      have h2 : ∀ s, C.hom.appLE V U hle ((Spec (.of F)).presheaf.map (homOfLE le_top).op s) =
          C.X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op (C.hom.appTop s) := by
        intro s
        rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
        rfl
      rw [h2, C.X.presheaf.germ_res_apply]
    rw [h1, h_le_943, Derivation.map_algebraMap, map_zero]
  let deriv_adjoint_exponential := derivation_of_leibniz_3 (F := F) E (compatible_extension_add δ) (extended_derivation_product_rule δ) hconst
  have h_loc_758 : ∀ x, E x = d x * E t := fun x => proportional_of_torsion t d hd deriv_adjoint_exponential x
  have h_mem_1411 : E t ≠ 0 := by
    intro h0
    have hz : ∀ a, δ a = 0 := fun a => ginj (by rw [← h_le_943, h_loc_758, h0, mul_zero, map_zero])
    have h1 : (1 : Γ(C.X, U)) ∈ Ideal.span (Set.range δ) := hlo_136 ▸ Submodule.mem_top
    have hr : Set.range δ ⊆ {0} := by rintro _ ⟨a, rfl⟩; exact hz a
    have h2 := Ideal.span_mono hr h1
    rw [Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at h2
    exact one_ne_zero h2
  obtain ⟨e, h_arg_13085⟩ : ∃ e, e = (E t)⁻¹ := ⟨_, rfl⟩
  have he : e ≠ 0 := h_arg_13085 ▸ inv_ne_zero h_mem_1411
  have h_le_7000 : ∀ a, d (g a) = g (δ a) * e := by
    intro a
    have h1 := h_loc_758 (g a)
    rw [h_le_943] at h1
    rw [h1, h_arg_13085, mul_assoc, mul_inv_cancel₀ h_mem_1411, mul_one]
  have nodal : mordell_derivation_hypothesis δ := by
    unfold mordell_derivation_hypothesis
    rw [hlo_136]
    have : Subsingleton (Γ(C.X, U) ⧸ (⊤ : Ideal Γ(C.X, U))) :=
      Ideal.Quotient.subsingleton_iff.2 rfl
    exact ⟨Module.subsingleton (Γ(C.X, U) ⧸ (⊤ : Ideal Γ(C.X, U))) _⟩
  refine ⟨U, e, hyU, ⟨V, hle, hη, hU, hV, δ, h_loc_16134, nodal, fun a => ?_⟩, he, fun z hz s => ?_⟩
  · show D (Base C.hom) C.field (g a) = g (δ a) • e • D (Base C.hom) C.field t
    rw [differential_smul_over_base t d hd, h_le_7000, mul_smul]
  have hloc : ∀ a, g a ∈ localRing_1 z := fun a => ((h_loc_2874.2.1 (g a)).1 ⟨hη, a, rfl⟩) z hz
  have h_mem_1669 : ∀ c : F, algebraMap F C.field c ∈ localRing_1 z :=
    fun c => ((h_loc_2874.2.1 _).1 (h_loc_2874.1 c)) z hz
  have h_mem_1361 : ∀ u ∈ localRing_1 z, E u ∈ localRing_1 z := by
    intro u hu
    obtain ⟨w, ⟨h1, σ, rfl⟩, hw0, hwi, ⟨h2, β, hβ⟩⟩ := h_loc_2874.2.2 hU |>.1 z hz u hu
    have hm := extended_derivation_product_rule (K := C.field) δ (g σ) u
    have hβ' : g β = g σ * u := hβ
    have h3 : E u = (g σ)⁻¹ * (E (g β) - u * E (g σ)) := by
      have h_loc_12455 : g σ ≠ 0 := hw0
      rw [hβ']; change E (g σ * u) = _ at hm
      rw [hm, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ h_loc_12455, one_mul]
    rw [h3, h_le_943, h_le_943]
    exact mul_mem hwi (sub_mem (hloc _) (mul_mem hu (hloc _)))
  have hsub : ∀ ω ∈ formsOn_1 F (localRing_1 z : Set C.field),
      ∃ q ∈ localRing_1 z, ω = (q * e) • D F C.field t := by
    intro ω hω
    induction hω using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, u, hu, rfl⟩ := hx
      refine ⟨c * E u, mul_mem hc (h_mem_1361 u hu), ?_⟩
      rw [hd u, smul_smul, h_loc_758 u, h_arg_13085]
      congr 1
      field_simp
    | zero => exact ⟨0, zero_mem _, by rw [zero_mul, zero_smul]⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨q, hq, rfl⟩ := hy
      exact ⟨p + q, add_mem hp hq, by rw [add_mul, add_smul]⟩
    | smul r x _ hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      refine ⟨algebraMap F C.field r * q, mul_mem (h_mem_1669 r) hq, ?_⟩
      rw [← algebraMap_smul C.field r, smul_smul, mul_assoc]
  constructor
  · intro hs
    obtain ⟨q, hq, hq'⟩ := hsub _ hs
    rw [hinj _ _ hq', mul_div_assoc, div_self he, mul_one]
    exact hq
  · intro hs
    have h1 : (1 : Γ(C.X, U)) ∈ Submodule.span Γ(C.X, U) (Set.range δ) := by
      change (1 : Γ(C.X, U)) ∈ Ideal.span (Set.range δ)
      rw [hlo_136]; exact Submodule.mem_top
    obtain ⟨n, f, w, hw⟩ := Submodule.mem_span_set'.1 h1
    choose a ha using fun i => (w i).2
    have key : ∑ i, g (f i) * g (δ (a i)) = 1 := by
      rw [← map_one g, ← hw, map_sum]
      simp only [ha, smul_eq_mul, map_mul]
    have h_loc_5629 : ∀ i, (s / e * g (f i)) • D F C.field (g (a i)) =
        (s / e * g (f i) * (g (δ (a i)) * e)) • D F C.field t := by
      intro i; rw [hd (g (a i)), h_le_7000, smul_smul]
    have heq : s • D F C.field t = ∑ i, (s / e * g (f i)) • D F C.field (g (a i)) := by
      rw [Finset.sum_congr rfl fun i _ => h_loc_5629 i, ← Finset.sum_smul]
      congr 1
      calc s = s / e * e * ∑ i, g (f i) * g (δ (a i)) := by
              rw [key, div_mul_cancel₀ s he, mul_one]
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.subset_span ⟨_, mul_mem hs (hloc _), _, hloc _, rfl⟩

end FixedPairDecomposition

end stability_condition_holds

theorem stability_condition_holds : stability_condition := by
  intro hG hS _ F _ _ C
  obtain ⟨t, d, trace_bound_of_entry_bounds, hdt, hd, hinj⟩ := stability_condition_holds.exists_normalized_derivation_and_basis_1 C hG
  choose U e hyU h_loc_21914 he complex_function_pairing using stability_condition_holds.exists_chart_for_parameter_fiber C hG hS t d hd hinj
  refine ⟨t, e, ⟨trace_bound_of_entry_bounds, fun y => ⟨he y, fun s => complex_function_pairing y y (hyU y) s⟩⟩, ?_,
    fun y => ⟨U y, e y, hyU y, h_loc_21914 y, fun z hz => ?_⟩⟩
  · intro h0
    have h := (stability_condition_holds.derivation_over_base d).liftKaehlerDifferential_comp_D t
    rw [h0, map_zero] at h
    exact zero_ne_one (h.trans hdt)
  · have hy : e y • KaehlerDifferential.D F C.field t ∈ formsOn_1 F (localRing_1 z : Set C.field) :=
      (complex_function_pairing y z hz (e y)).2 (by rw [div_self (he y)]; exact one_mem _)
    have hz' : e z • KaehlerDifferential.D F C.field t ∈ formsOn_1 F (localRing_1 z : Set C.field) :=
      (complex_function_pairing z z (hyU z) (e z)).2 (by rw [div_self (he z)]; exact one_mem _)
    refine ⟨div_ne_zero (he y) (he z), (complex_function_pairing z z (hyU z) (e y)).1 hy, ?_⟩
    rw [inv_div]
    exact (complex_function_pairing y z hz (e z)).1 hz'

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
