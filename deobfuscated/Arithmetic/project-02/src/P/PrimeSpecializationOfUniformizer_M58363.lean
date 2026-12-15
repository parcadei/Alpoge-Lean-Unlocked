import P.Closed_M25736

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Scheme

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 SmoothCurve_1 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace polynomial_bound_of_ideal

theorem mem_valuation_subring_iff {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (a : F) :
    a ∈ (w.maximalIdeal.valuation F).valuationSubring ↔ w a ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← FinitePlace.norm_embedding_eq,
    FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]

theorem valuation_subring_ne_top {F : Type} [Field F] [NumberField F]
    (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    (l.valuation F).valuationSubring ≠ ⊤ := by
  intro h
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot l.ne_bot
  have hlt : l.valuation F (algebraMap (𝓞 F) F x) < 1 := (l.valuation_lt_one_iff_mem x).2 hx
  have eva_108 : algebraMap (𝓞 F) F x ≠ 0 := by
    simpa using hx0
  have hinv : (algebraMap (𝓞 F) F x)⁻¹ ∈ (l.valuation F).valuationSubring := by
    rw [h]; trivial
  rw [Valuation.mem_valuationSubring_iff, map_inv₀] at hinv
  have hpos : 0 < l.valuation F (algebraMap (𝓞 F) F x) := (Valuation.pos_iff _).2 eva_108
  exact absurd hlt (not_lt.2 ((inv_le_one₀ hpos).1 hinv))

theorem smul_mem_span_iff_of_injective {k L M : Type} [Field k] [Field L] [Algebra k L] [AddCommGroup M]
    [Module L M] [Module k M] [IsScalarTower k L M] (ω : M)
    (hω : Function.Injective fun φ : L => φ • ω) {ι : Type} (f : ι → L) (φ : L) :
    φ • ω ∈ Submodule.span k (Set.range fun j => f j • ω) ↔
      φ ∈ Submodule.span k (Set.range f) := by
  let Φ : L →ₗ[k] M :=
    { toFun := fun φ => φ • ω
      map_add' := fun a b => add_smul a b ω
      map_smul' := fun a φ => by rw [RingHom.id_apply, smul_assoc] }
  have hr : (Set.range fun j => f j • ω) = Φ '' Set.range f := by
    rw [← Set.range_comp]; rfl
  rw [hr, Submodule.span_image, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, h_arg_11126⟩
    rwa [hω h_arg_11126] at hy
  · intro h
    exact ⟨φ, h, rfl⟩

theorem span_scalar_tower {E K₁ K : Type} [Field E] [Field K₁] [Field K] [Algebra E K₁] [Algebra E base_field]
    [Algebra base_field K] [Algebra K₁ K] [Algebra E K] [IsScalarTower E K₁ K] [IsScalarTower E base_field K]
    (T : Set K₁) : Submodule.span base_field (algebraMap K₁ K '' (Submodule.span E T : Set K₁)) =
      Submodule.span base_field (algebraMap K₁ K '' T) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    induction hy using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply E base_field K, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

theorem app_100 (estimate_le_of_index_le Q M R L DomainScaleBound H h_arg_7200 h_arg_14706 ε ε' d G : ℝ) (hEF : 0 ≤ estimate_le_of_index_le) (hQ : 1 ≤ Q) (h_loc_7783 : Q ≤ d)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hD : 0 ≤ DomainScaleBound) (hε' : 0 < ε') (h_loc_6186 : ε' * (|h_arg_14706| + 1) = ε)
    (h_loc_11784 : Q * H ≤ h_arg_14706 * L + h_arg_14706 * DomainScaleBound + h_arg_14706) :
    estimate_le_of_index_le * Q * (M * ((R + (G + ε') * DomainScaleBound) / Q + ε' * H) + h_arg_7200) ≤
      estimate_le_of_index_le * (M * (R + ε * L + (G + ε) * DomainScaleBound) + (d * |h_arg_7200| + M * (ε' * |h_arg_14706|))) := by
  have h_ne_zero_368 : Q ≠ 0 := by positivity
  have h1 : Q * h_arg_7200 ≤ d * |h_arg_7200| := (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans
    (mul_le_mul_of_nonneg_right h_loc_7783 (abs_nonneg _))
  have h2 : h_arg_14706 * L + h_arg_14706 * DomainScaleBound + h_arg_14706 ≤ |h_arg_14706| * L + |h_arg_14706| * DomainScaleBound + |h_arg_14706| := by
    have := le_abs_self h_arg_14706
    nlinarith [mul_le_mul_of_nonneg_right this hL, mul_le_mul_of_nonneg_right this hD]
  have h3 : ε' * (Q * H) ≤ ε' * (|h_arg_14706| * L + |h_arg_14706| * DomainScaleBound + |h_arg_14706|) :=
    mul_le_mul_of_nonneg_left (h_loc_11784.trans h2) hε'.le
  have h5 : ε * L = ε' * |h_arg_14706| * L + ε' * L := by rw [← h_loc_6186]; ring
  have abv_100 : ε * DomainScaleBound = ε' * |h_arg_14706| * DomainScaleBound + ε' * DomainScaleBound := by rw [← h_loc_6186]; ring
  have h4 : ε' * DomainScaleBound + ε' * (Q * H) ≤ ε * L + ε * DomainScaleBound + ε' * |h_arg_14706| := by
    nlinarith [mul_nonneg hε'.le hL]
  have h7 : estimate_le_of_index_le * Q * (M * ((R + (G + ε') * DomainScaleBound) / Q + ε' * H) + h_arg_7200) =
      estimate_le_of_index_le * (M * (R + (G + ε') * DomainScaleBound + ε' * (Q * H)) + Q * h_arg_7200) := by
    field_simp
  rw [h7]
  apply mul_le_mul_of_nonneg_left _ hEF
  nlinarith [mul_le_mul_of_nonneg_left h4 hM]

theorem prime_specialization_of_uniformizer : prime_polynomial_reduction_2 := by
  intro hK h_arg_2837 h_loc_21843 h_loc_13004 h_loc_22745 h_loc_13832 h_arg_5386 h_loc_5772 hPL abc_polynomial_bound h_loc_8193 hSP h_le_6850 g d ε hg hε
  obtain ⟨n, h_arg_14706, h_arg_14295⟩ := hSP g hg d
  have hA1 : (0 : ℝ) < |h_arg_14706| + 1 := by positivity
  set ε' : ℝ := ε / (|h_arg_14706| + 1) with h_arg_2527
  have hε' : 0 < ε' := div_pos hε hA1
  have h_loc_6186 : ε' * (|h_arg_14706| + 1) = ε := div_mul_cancel₀ ε (ne_of_gt hA1)
  obtain ⟨m₀, hm₀⟩ := h_le_6850 g d n ε' hg hε'
  refine ⟨max m₀ 2, fun m hm => ?_⟩
  obtain ⟨h_arg_7200, h_arg_1487⟩ := hm₀ m (le_trans (le_max_left _ _) hm)
  have par_101 : 2 ≤ m := le_trans (le_max_right _ _) hm
  refine ⟨d * |h_arg_7200| + (m : ℝ) ^ 2 / 2 * (ε' * |h_arg_14706|), ?_⟩
  intro F E _ _ _ _ _ C C' p S r hd h_loc_20745 hbase hlo_168 hS N t s γ γ' ht hs hlo_136 hinf hfin hfinite
  have h_le_1248 := (hK.differential_membership_iff F C).1
  have h_le_3977 := (hK.differential_membership_iff E C').1
  obtain ⟨i, h_loc_24406, h_arg_3835, -⟩ := hK.integral_subfield_condition F E C C' p hbase
  obtain ⟨t₀, ht₀, -⟩ := h_le_1248.1
  have ht' : Transcendental E (i t₀) := by
    intro halg
    let _ : Algebra F C'.field := ((algebraMap E C'.field).comp (algebraMap F E)).toAlgebra
    have _ : IsScalarTower F E C'.field := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have h2 : IsAlgebraic F (i t₀) := halg.restrictScalars F
    let h_loc_19442 : C.field →ₐ[F] C'.field := { i with commutes' := fun a => h_loc_24406 a }
    exact ht₀ ((isAlgebraic_algHom_iff h_loc_19442 h_loc_19442.toRingHom.injective).1 h2)
  obtain ⟨d₀, h_arg_2287, -, -, h_arg_12533, -⟩ := h_loc_13004 F C t₀ ht₀
  obtain ⟨d₁, h_arg_8406, -, h_arg_10183, -, h_arg_5882⟩ := h_loc_13004 E C' (i t₀) ht'
  have h_ne_zero_306 : d₀ ≠ 0 := by
    intro h0; rw [h0] at h_arg_2287; simp at h_arg_2287
  obtain ⟨K, _, _, _, _, _, _, _, _, _, _, _, _, _, X, height_linear_forms_le, h_loc_21171, hadj, h_loc_12542, h_arg_11637, h_arg_9174⟩ :=
    h_loc_8193 F E C.field C'.field i t₀ d₀ d₁ h_le_1248 h_le_3977 h_loc_24406 h_arg_3835 h_arg_2287 h_arg_8406
  have hx0 : X.x ∈ Set.range (algebraMap C.field K) := ⟨t₀, h_loc_12542.symm⟩
  have hadj1 : IntermediateField.adjoin base_field (Set.range (algebraMap C'.field K)) = ⊤ := by
    rw [eq_top_iff, ← hadj]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨b, rfl⟩
    exact ⟨i b, h_loc_21171 b⟩
  have hx1 : X.x ∈ Set.range (algebraMap C'.field K) := ⟨i t₀, by rw [h_loc_21171, h_loc_12542]⟩
  have h_loc_3842 : ∀ a : E, algebraMap C'.field K (algebraMap E C'.field a) = algebraMap base_field K (up a) :=
    fun a => (IsScalarTower.algebraMap_apply E C'.field K a).symm.trans
      (IsScalarTower.algebraMap_apply E base_field K a)
  obtain ⟨z, G, h_loc_9730, hGH⟩ := h_arg_14295 F C S hd h_loc_20745 hlo_168
  obtain ⟨modular_divisibility_data_condition, h_loc_19150, h_ne_zero_173, h_arg_670, h_loc_14688⟩ := hPL F C.field h_le_1248 K X d₀ hadj hx0 h_arg_11637 n z G h_loc_9730

  have h_loc_8429 : prime_matrix_condition_of_siegel_geometry base_field K = g := by
    have h_loc_3260 := h_loc_13832 F C.field h_le_1248 K X d₀ hadj hx0 h_arg_11637 1
    have hsep : valuation_tuple_condition F t₀ := by
      have _ := (hK.valuation_growth_of_transcendental F C.field h_le_1248.1).1 t₀ ht₀
      exact ⟨ht₀, inferInstance⟩
    have hbij := (hK.valuation_growth_of_transcendental F C.field h_le_1248.1).2.2 t₀ hsep
    let Φ : C.field →ₗ[F] Ω[C.field⁄F] :=
      { toFun := fun φ => φ • D F C.field t₀
        map_add' := fun a b => add_smul a b _
        map_smul' := fun a φ => by rw [RingHom.id_apply, smul_assoc] }
    let V : Submodule F C.field := C.filtered_piece_le_homogeneous_image.comap Φ
    have hV : {φ | EquivariantDomainMap d₀ 1 φ} = (V : Set C.field) := by
      ext φ; exact (h_arg_12533 φ).symm
    have h_loc_1837 : finrank F V = C.prime_matrix_condition_of_siegel_geometry := by
      have e := Submodule.equivMapOfInjective Φ hbij.injective V
      rw [e.finrank_eq, Submodule.map_comap_eq_of_surjective hbij.surjective]
      rfl
    have _ : Module.Finite F V := Module.finite_of_finrank_pos (by rw [h_loc_1837, h_loc_20745]; omega)
    let b := Module.finBasis F V
    let e : Fin (finrank F V) → C.field := fun j => (b j : C.field)
    have hli : LinearIndependent F e := b.linearIndependent.map' V.subtype V.ker_subtype
    have h_loc_15923 : Submodule.span F (Set.range e) = V := by
      have : Set.range e = V.subtype '' Set.range b := by rw [← Set.range_comp]; rfl
      rw [this, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
    have h_linIndep_29 := (h_loc_22745 F C.field h_le_1248 K X d₀ hadj hx0 h_arg_11637).2.2 _ e hli
    have hR1 := h_loc_3260.1
    rw [Nat.cast_one] at hR1
    rw [← h_loc_3260.2.1, hR1, hV, ← h_loc_15923, span_scalar_tower, ← Set.range_comp, finrank_span_eq_card h_linIndep_29,
      Fintype.card_fin, h_loc_1837, h_loc_20745]

  let r' : FinitePlace F →₀ ℕ := Finsupp.onFinset (S.image FinitePlace.mk)
    (fun w => if w.maximalIdeal ∈ S then r w.maximalIdeal else 0) (by
      intro w hw
      by_cases h : w.maximalIdeal ∈ S
      · exact Finset.mem_image.2 ⟨_, h, FinitePlace.mk_maximalIdeal w⟩
      · simp [h] at hw)
  have hr' : ∀ w, r' w = if w.maximalIdeal ∈ S then r w.maximalIdeal else 0 :=
    fun w => Finsupp.onFinset_apply
  have hsum : r'.sum (fun l k => (k : ℝ) * Real.log (Ideal.absNorm l.maximalIdeal.asIdeal)) =
      ∑ l ∈ S, (r l : ℝ) * Real.log (Ideal.absNorm l.asIdeal) := by
    rw [Finsupp.onFinset_sum _ (fun _ => by simp), Finset.sum_image
      (fun a _ b _ h => FinitePlace.mk_eq_iff.1 h)]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp [FinitePlace.maximalIdeal_mk, hl]
  have h_loc_19563 : ∀ w : FinitePlace F, 2 * g - 2 ≤ r' w ∨ ∃ ν, finite_place_condition_at_indices modular_divisibility_data_condition X g w ν ∧ 3 * ν ≤ r' w := by
    intro w
    have mk : ∀ ν, exists_integral_model_at_level C (w.maximalIdeal.valuation F).valuationSubring ν →
        finite_place_condition_at_indices modular_divisibility_data_condition X g w ν := by
      intro ν hν
      obtain ⟨k, B, θ, ch, hat⟩ := h_arg_2837 F C _ ν d₀ (valuation_subring_ne_top _) h_ne_zero_306 hν
      have := h_arg_5386 F C.field h_le_1248 K X d₀ hadj hx0 h_arg_11637 n modular_divisibility_data_condition w _ k ν B θ ch (by omega)
        (mem_valuation_subring_iff w) h_arg_670 hat
      rwa [h_loc_8429] at this
    by_cases hS' : w.maximalIdeal ∈ S
    · have hr : r' w = r w.maximalIdeal := by rw [hr']; simp [hS']
      rcases hS _ hS' with h | ⟨ν, hν, h3⟩
      · left; rw [hr]; exact h
      · right; exact ⟨ν, mk ν hν, hr ▸ h3⟩
    · right
      refine ⟨0, mk 0 (h_loc_21843 F C _ (valuation_subring_ne_top _) (hlo_168 _ hS')), by omega⟩

  obtain ⟨c, hc0, hc⟩ := abc_polynomial_bound E C' m t (i t₀) (by omega) ht ht'
  have h_mem_873 : ∀ y, modular_divisibility_data_condition.cartier_image_condition F y → y ∈ Set.range (algebraMap C'.field K) := fun y hy => by
    obtain ⟨b, hb⟩ := (h_arg_670 y).1 hy
    exact ⟨i b, (h_loc_21171 b).trans hb⟩
  have hxt : algebraMap C'.field K (i t₀) = X.x := (h_loc_21171 t₀).trans h_loc_12542.symm
  have h_mem_2128 : ∀ a : Fin N → E, ∑ j, up (a j) • algebraMap C'.field K (s j * c) =
      algebraMap C'.field K ((∑ j, a j • s j) * c) := by
    intro a
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, Algebra.smul_def (a j) (s j * c),
      map_mul (algebraMap C'.field K) (algebraMap E C'.field (a j)), h_loc_3842, Algebra.smul_def]
  have h_loc_12987 : ∀ y : C'.field, algebraMap C'.field K y ∈ Subfield.closure
      (Set.range (algebraMap C.field K) ∪ Set.range fun a : E => algebraMap base_field K (up a)) := by
    intro y
    have hy : y ∈ (IntermediateField.adjoin E (Set.range i)).toSubfield := by
      rw [h_arg_3835]; trivial
    rw [IntermediateField.adjoin_toSubfield] at hy
    have hle : Subfield.closure (Set.range (algebraMap E C'.field) ∪ Set.range i) ≤
        (Subfield.closure (Set.range (algebraMap C.field K) ∪
          Set.range fun a : E => algebraMap base_field K (up a))).comap (algebraMap C'.field K) := by
      rw [Subfield.closure_le]
      rintro x (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact Subfield.subset_closure (Or.inr ⟨a, (h_loc_3842 a).symm⟩)
      · exact Subfield.subset_closure (Or.inl ⟨b, (h_loc_21171 b).symm⟩)
    exact hle hy
  have aev_102 : LinearIndependent E fun j => s j * c :=
    hs.map' (LinearMap.mulRight E c) (LinearMap.ker_eq_bot.2 (mul_left_injective₀ hc0))
  have h_loc_23603 := (h_loc_22745 E C'.field h_le_3977 K X d₁ hadj1 hx1 h_arg_9174).2.2 N _ aev_102
  have hsep : valuation_tuple_condition E (i t₀) := by
    have _ := (hK.valuation_growth_of_transcendental E C'.field h_le_3977.1).1 (i t₀) ht'
    exact ⟨ht', inferInstance⟩
  have hinj := ((hK.powers E C'.field h_le_3977.1 (i t₀) m hsep).1).injective
  have hc1 : ∀ x : C'.field, x • exists_joint_modular_model E m (D E C'.field t) =
      (x * c) • exists_joint_modular_model E m (D E C'.field (i t₀)) := fun x => (hc x).1
  simp only [hc1] at hlo_136
  have h_loc_1609 : {φ | EquivariantDomainMap d₁ m φ} =
      (Submodule.span E (Set.range fun j => s j * c) : Set C'.field) := by
    ext φ
    change EquivariantDomainMap d₁ m φ ↔ _
    rw [← h_arg_10183 m φ, ← hlo_136]
    exact smul_mem_span_iff_of_injective _ hinj _ φ
  have hsspan : Submodule.span base_field (Set.range fun j => algebraMap C'.field K (s j * c)) =
      X.R m 0 := by
    rw [(h_loc_13832 E C'.field h_le_3977 K X d₁ hadj1 hx1 h_arg_9174 m).1, h_loc_1609, span_scalar_tower, ← Set.range_comp]
    rfl

  have h_loc_18941 : ∀ v : InfinitePlace E, (γ v).det ≠ 0 ∧ ∀ i' (σ : base_field →+* ℂ),
      (∀ a : E, ‖σ (up a)‖ = v a) →
        embedding_order_condition modular_divisibility_data_condition X σ m (∑ j, up (γ v i' j) • algebraMap C'.field K (s j * c)) := by
    intro v
    refine ⟨(hinf v).1, fun i' σ hσ => ?_⟩
    have uniform_intermediate_valuation_condition_1 : InfinitePlace.mk (σ.comp (algebraMap E base_field)) = v :=
      InfinitePlace.ext _ _ fun a => by rw [InfinitePlace.apply]; exact hσ a
    have h1 := (hinf v).2 i' _ uniform_intermediate_valuation_condition_1
    rw [(hc _).2] at h1
    rw [h_mem_2128]
    exact h_loc_5772 E C'.field h_le_3977 K X d₁ hadj1 hx1 h_arg_9174 F n modular_divisibility_data_condition σ m _ (i t₀) par_101 hxt h_mem_873 h1
  have exh_100 : ∀ v : FinitePlace E, (γ' v).det ≠ 0 ∧ ∀ i' (v' : AbsoluteValue base_field ℝ)
      (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) → compatible_field_maps V v' →
        weighted_membership_condition X V m (∑ j, up (γ' v i' j) • algebraMap C'.field K (s j * c)) := by
    intro v
    refine ⟨(hfin v).1, fun i' v' V hv' hV => ?_⟩
    have h1 := (hfin v).2 i'
    rw [hc1] at h1
    obtain ⟨c', hc', u, hu⟩ := h_arg_5882 m _ v.1 h1 (V.comap (algebraMap C'.field K)) fun a => by
      rw [ValuationSubring.mem_comap, h_loc_3842, hV (up a), hv' a, FinitePlace.coe_apply]
    refine ⟨algebraMap C'.field K c', hc', algebraMap C'.field K u, ?_⟩
    rw [h_mem_2128, hu, map_mul, map_pow, map_div₀, h_arg_9174]
  have key := h_arg_1487 F E K modular_divisibility_data_condition X r' N (fun j => algebraMap C'.field K (s j * c)) γ γ'
    (fun a ha => by
      obtain ⟨b, hb⟩ := ha
      exact ⟨algebraMap F E b, by rw [height_linear_forms_le]; exact hb⟩)
    hd h_loc_8429 ((h_arg_670 X.x).2 hx0) h_loc_19563 (fun j => h_loc_14688 E _ (h_loc_12987 _)) h_loc_23603 hsspan h_loc_18941 exh_100
    hfinite
  rw [hsum] at key
  refine key.trans ?_

  have h_le_784 : (finrank ℚ E : ℝ) = finrank F E * finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  have hdist : ∑ l ∈ S, ((r l : ℝ) + ε) * Real.log (Ideal.absNorm l.asIdeal : ℝ) =
      ∑ l ∈ S, (r l : ℝ) * Real.log (Ideal.absNorm l.asIdeal : ℝ) +
        ε * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => add_mul _ _ _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rcases eq_or_ne (discr F) 0 with h | h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast Int.one_le_abs h)
  simp only [bound] at hGH
  rw [h_le_784, hdist]
  exact app_100 _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.cast_nonneg _) (by exact_mod_cast Module.finrank_pos)
    (by exact_mod_cast hd) (by positivity)
    (Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _) hD hε' h_loc_6186 (h_loc_19150.trans hGH)

end polynomial_bound_of_ideal

theorem polynomial_bound_of_ideal : prime_polynomial_reduction_2 := by
  exact w_arith.ValuedFieldExtensions_5.Scheme.polynomial_bound_of_ideal.prime_specialization_of_uniformizer

end w_arith.ValuedFieldExtensions_5.Scheme
