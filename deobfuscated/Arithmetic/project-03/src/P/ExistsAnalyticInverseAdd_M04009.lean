module
public import P.ValuationCoordinateAdd_M75891
public import P.FormallySmoothQuotientMap_M90359
public import P.HeightOneNormBound_M99019
public import P.ValuationEqExpNegOfOrderEq_M16539

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Dual

open NumberField IsDedekindDomain Neron_1
open scoped NNReal

namespace valuation_realizes_local_ring

section MatrixNormConvexity

variable {F : Type} [Field F] [Algebra base_field F] {g : ℕ}

def rational_derivation_coordinate_condition_1 (v : Valuation F ℝ≥0) (T : Fin g → F) (f : F) : Prop :=
  ∃ a : Fin g → F, (∀ i, v (a i) ≤ 1) ∧
    KaehlerDifferential.D base_field F f = ∑ i, a i • KaehlerDifferential.D base_field F (T i)

theorem derivation_coordinate_algebra_map (v : Valuation F ℝ≥0) (T : Fin g → F) (c : base_field) :
    rational_derivation_coordinate_condition_1 v T (algebraMap base_field F c) :=
  ⟨0, fun _ => by simp, by simp⟩

variable {v : Valuation F ℝ≥0} {T : Fin g → F} {x y : F}

theorem rational_derivation_coordinate_condition_1.add (hx : rational_derivation_coordinate_condition_1 v T x) (hy : rational_derivation_coordinate_condition_1 v T y) : rational_derivation_coordinate_condition_1 v T (x + y) := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨a + b, fun i => (Valuation.map_add _ _ _).trans (max_le (ha i) (hb i)), ?_⟩
  rw [map_add, hxa, hyb, ← Finset.sum_add_distrib]
  simp only [Pi.add_apply, add_smul]

theorem rational_derivation_coordinate_condition_1.mul (hx : rational_derivation_coordinate_condition_1 v T x) (hy : rational_derivation_coordinate_condition_1 v T y) (hx1 : v x ≤ 1) (hy1 : v y ≤ 1) :
    rational_derivation_coordinate_condition_1 v T (x * y) := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨fun i => x * b i + y * a i, fun i => (Valuation.map_add _ _ _).trans (max_le ?_ ?_), ?_⟩
  · rw [map_mul]; exact mul_le_one' hx1 (hb i)
  · rw [map_mul]; exact mul_le_one' hy1 (ha i)
  · rw [Derivation.leibniz, hxa, hyb, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    simp only [smul_smul, add_smul]

theorem rational_derivation_coordinate_condition_1.exi_104 (hx : rational_derivation_coordinate_condition_1 v T x) (h1 : v x = 1) : rational_derivation_coordinate_condition_1 v T x⁻¹ := by
  obtain ⟨a, ha, hxa⟩ := hx
  refine ⟨fun i => -x⁻¹ ^ 2 * a i, fun i => ?_, ?_⟩
  · rw [map_mul, Valuation.map_neg, map_pow, map_inv₀, h1, inv_one, one_pow, one_mul]
    exact ha i
  · rw [Derivation.leibniz_inv, hxa, Finset.smul_sum]
    simp only [smul_smul]

theorem derivation_of_smooth_local_coordinates {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {a : L →+* base_field}
    {ψ : K →+* F} (nonvanishing_on_closed_ball_of_frequently : ProperFlatModel a ψ) {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K}
    {T : Fin g → K} (hch : AnalyticGroupCoordinatesAtOne w O T) (wed_100 : ∀ z ∈ O, v (ψ z) ≤ 1) {z : K} (hz : z ∈ O) :
    rational_derivation_coordinate_condition_1 v (ψ ∘ T) (ψ z) := by
  obtain ⟨c, hc, hD⟩ := hch.span z hz
  letI : Algebra L base_field := a.toAlgebra
  letI : Algebra K F := ψ.toAlgebra
  letI : Algebra L F := (ψ.comp (algebraMap L K)).toAlgebra
  haveI : IsScalarTower L K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L base_field F := IsScalarTower.of_algebraMap_eq fun y => RingHom.congr_fun nonvanishing_on_closed_ball_of_frequently.1 y
  exact ⟨fun i => ψ (c i), fun i => wed_100 _ (hc i),
    number_ring_condition_3.padic_scalar_tower_condition (L₄ := base_field) (padic_subfield := F) T z c hD⟩

end MatrixNormConvexity

section Constants

theorem valuation_integer_le_one (s : AbsoluteValueExtensionPoint) {L : Type} [Field L] [NumberField L] (a : L →+* base_field) (r : 𝓞 L) :
    s.v (a r) ≤ 1 := by
  have hint : IsIntegral ℤ (a r) := (RingOfIntegers.isIntegral_coe r).map a.toIntAlgHom
  exact (Valuation.integer.integers s.v).mem_of_integral (hint.tower_top (A := s.v.integer))

theorem valuation_lt_one_iff_not_inv_le_one {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (u : Valuation K Γ)
    {x : K} (hx : x ≠ 0) : u x < 1 ↔ ¬ u x⁻¹ ≤ 1 := by
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff u).2 hx)), not_le]

theorem valuation_lt_one_iff_place {s : AbsoluteValueExtensionPoint} {L : Type} [Field L] [NumberField L] {a : L →+* base_field}
    {w : HeightOneSpectrum (𝓞 L)} (hw : s.UniformSectionFrameBounds a w) (c : L) : s.v (a c) < 1 ↔ w.valuation L c < 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [valuation_lt_one_iff_not_inv_le_one _ ((map_ne_zero a).2 hc), valuation_lt_one_iff_not_inv_le_one _ hc, ← map_inv₀, hw]

theorem exists_refining_valuation_subring (s : AbsoluteValueExtensionPoint) {L : Type} [Field L] [NumberField L] (a : L →+* base_field) :
    ∃ w : HeightOneSpectrum (𝓞 L), s.UniformSectionFrameBounds a w := by
  classical
  let f : 𝓞 L →+* base_field := a.comp (algebraMap (𝓞 L) L)
  have hle : ∀ r, s.v (f r) ≤ 1 := valuation_integer_le_one s a
  let P : Ideal (𝓞 L) :=
    { carrier := {r | s.v (f r) < 1}
      add_mem' := fun {x y} (hx : s.v (f x) < 1) (hy : s.v (f y) < 1) => show s.v (f (x + y)) < 1 by
        rw [map_add]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
      zero_mem' := show s.v (f 0) < 1 by simp
      smul_mem' := fun c x (hx : s.v (f x) < 1) => show s.v (f (c * x)) < 1 by
        rw [map_mul, map_mul]; exact (mul_le_of_le_one_left' (hle c)).trans_lt hx }
  have hmem : ∀ r, r ∈ P ↔ s.v (f r) < 1 := fun _ => Iff.rfl
  have hP : P.IsPrime := by
    refine ⟨fun h => ?_, fun {x y} hxy => ?_⟩
    · have h1 := (hmem 1).1 (h ▸ Submodule.mem_top)
      simp at h1
    · by_contra eva_108
      simp only [not_or, hmem, not_lt] at eva_108
      have h2 := (hmem _).1 hxy
      rw [map_mul, map_mul, le_antisymm (hle x) eva_108.1, le_antisymm (hle y) eva_108.2, one_mul] at h2
      exact lt_irrefl _ h2
  have hp : (s.p : base_field) ≠ 0 := Nat.cast_ne_zero.2 s.prime.ne_zero
  have eva_108 : P ≠ ⊥ := by
    intro h
    have hpP : (s.p : 𝓞 L) ∈ P := (hmem _).2 (by rw [map_natCast]; exact s.lt)
    rw [h, Ideal.mem_bot] at hpP
    have := congrArg f hpP
    rw [map_natCast, map_zero] at this
    exact hp this
  let w : HeightOneSpectrum (𝓞 L) := ⟨P, hP, eva_108⟩
  refine ⟨w, fun c => ?_⟩
  have key := number_ring_factorization.height_one_norm_bound L w (s.v.comap a).valuationSubring (fun r => hle r)
    (fun r hr x hx h1 => by
      have h2 : s.v (a ((r : L) * x)) < 1 := by
        rw [map_mul, map_mul]
        exact mul_lt_one_of_lt_of_le ((hmem r).1 hr) hx
      rw [h1, map_one, map_one] at h2
      exact lt_irrefl _ h2) c
  exact key

theorem height_one_place_compatibility {s : AbsoluteValueExtensionPoint} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] {a : L →+* base_field} {a' : L' →+* base_field} (hb : a'.comp (algebraMap L L') = a)
    {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')} (hw : s.UniformSectionFrameBounds a w) (hw' : s.UniformSectionFrameBounds a' w') :
    IsAbovePlace_1 w w' := fun c => by
  rw [← valuation_lt_one_iff_place hw', ← valuation_lt_one_iff_place hw, ← RingHom.comp_apply, hb]

theorem number_field_embedding_property {L : Type} [Field L] [NumberField L] (a : L →+* base_field) :
    (letI := a.toAlgebra; Algebra.IsAlgebraic L base_field) := by
  letI := a.toAlgebra
  haveI : IsScalarTower ℚ L base_field := IsScalarTower.of_algebraMap_eq fun q =>
    RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ base_field) (a.comp (algebraMap ℚ L))) q
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) L

end Constants

end valuation_realizes_local_ring

open valuation_realizes_local_ring in
theorem ideal_property_of_class_condition (hA : fractional_ideal_condition_1) (hB : ideal_class_condition_7) : admissibility_core_property := by
  intro _ h_measurable_7 _ h_loc_2448 backward_orbit_weight L K F _ _ _ _ _ _ a ψ nonvanishing_on_closed_ball_of_frequently g s w O T hlo_119 hch transcendence_basis_scaled_option
  classical
  obtain ⟨wK, hwK, h_arg_2533⟩ := hA L K w O (s.v.comap a) hch.smooth hch.above fun c => hlo_119 c
  obtain ⟨v, hvc, h_arg_1622⟩ := h_measurable_7 L base_field K F a (algebraMap L K) (algebraMap base_field F) ψ s.v wK nonvanishing_on_closed_ball_of_frequently
    (number_field_embedding_property a) fun x => (h_arg_2533 x).symm
  have h_iff_47 : ∀ x, v (ψ x) ≤ 1 ↔ x ∈ O := fun x => by rw [h_arg_1622]; exact hwK x
  obtain ⟨hfin, height_linear_forms_le⟩ := backward_orbit_weight L K F a ψ nonvanishing_on_closed_ball_of_frequently
  have h_loc_13319 : ∀ S : Finset F, ∃ (K₁ : Subfield F) (π : base_field), (S : Set F) ⊆ K₁ ∧
      algebraMap base_field F π ∈ K₁ ∧ π ≠ 0 ∧ s.v π < 1 ∧ (∀ x ∈ K₁, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n) ∧
      ∀ x ∈ K₁, v x ≤ 1 → rational_derivation_coordinate_condition_1 v (ψ ∘ T) x := by
    intro S
    obtain ⟨L₁, hL₁, -, hra, hS⟩ := hfin S ∅
    haveI : FiniteDimensional ℚ L₁ := hL₁
    haveI : NumberField L₁ := ⟨⟩
    let b : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
    let a' : L₁ →+* base_field := algebraMap L₁ base_field
    have hab : a'.comp b = a := RingHom.ext fun _ => rfl
    obtain ⟨⟨K', _, _, _, hK'⟩, szp_100⟩ := height_linear_forms_le L₁ b a' hab
    obtain ⟨ψ', h_loc_19099, h_arg_14072, hrange⟩ := szp_100 K' hK'
    obtain ⟨w', hw'⟩ := exists_refining_valuation_subring s a'
    letI : Algebra L L₁ := b.toAlgebra
    have h_loc_11385 : IsAbovePlace_1 w w' := height_one_place_compatibility hab hlo_119 hw'
    have h_loc_2970 : ∀ x : K, v (ψ' (algebraMap K K' x)) = v (ψ x) := fun x => by
      rw [← RingHom.comp_apply, h_arg_14072]
    have h_loc_6697 : ∀ c : L₁, v (ψ' (algebraMap L₁ K' c)) = s.v (a' c) := fun c => by
      rw [← RingHom.comp_apply, h_loc_19099.1, RingHom.comp_apply, hvc]
    obtain ⟨r, hr1, h_ne_126, h_loc_19293⟩ := hB L K L₁ K' w w' O (v.comap ψ') hch.smooth hch.above hK' h_loc_11385
      (fun x => by rw [Valuation.comap_apply, h_loc_2970]; exact h_iff_47 x)
      (fun c => by rw [Valuation.comap_apply, h_loc_6697]; exact hw' c)
    rw [Valuation.comap_apply, h_loc_6697] at hr1
    simp only [Valuation.comap_apply, h_loc_6697] at h_ne_126
    have hr0 : a' (r : L₁) ≠ 0 := by
      intro h0
      have hp : (s.p : L₁) ≠ 0 := Nat.cast_ne_zero.2 s.prime.ne_zero
      obtain ⟨n, hn⟩ := h_ne_126 (algebraMap L₁ K' s.p) ((map_ne_zero _).2 hp)
      rw [h_loc_6697, h0, map_zero, map_natCast] at hn
      rcases eq_or_ne n 0 with rfl | form_nonneg_of_mem
      · rw [zpow_zero] at hn
        exact (ne_of_lt s.lt) hn
      · rw [zero_zpow n form_nonneg_of_mem] at hn
        exact (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 s.prime.ne_zero) hn
    have hA : ∀ z ∈ Algebra.adjoin (𝓞 L₁) (algebraMap K K' '' O),
        v (ψ' z) ≤ 1 ∧ rational_derivation_coordinate_condition_1 v (ψ ∘ T) (ψ' z) := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨o, ho, rfl⟩ := hx
        rw [← RingHom.comp_apply, h_arg_14072]
        exact ⟨(h_iff_47 o).2 ho, derivation_of_smooth_local_coordinates nonvanishing_on_closed_ball_of_frequently hch (fun z hz => (h_iff_47 z).2 hz) ho⟩
      | algebraMap c =>
        rw [IsScalarTower.algebraMap_apply (𝓞 L₁) L₁ K', ← RingHom.comp_apply, h_loc_19099.1,
          RingHom.comp_apply]
        exact ⟨by rw [hvc]; exact (hw' _).2 (w'.valuation_le_one c), derivation_coordinate_algebra_map v _ _⟩
      | add x y _ _ hx hy =>
        rw [map_add]
        exact ⟨(Valuation.map_add _ _ _).trans (max_le hx.1 hy.1), hx.2.add hy.2⟩
      | mul x y _ _ hx hy =>
        rw [map_mul]
        exact ⟨by rw [map_mul]; exact mul_le_one' hx.1 hy.1, hx.2.mul hy.2 hx.1 hy.1⟩
    have h_le_308 : Set.range a' = (L₁ : Set base_field) := by
      ext x
      exact ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    refine ⟨ψ'.fieldRange, a' r, ?_, RingHom.mem_fieldRange.2 ⟨algebraMap L₁ K' r, ?_⟩, hr0, hr1, ?_, ?_⟩
    · rw [hrange, h_le_308]
      exact hS
    · rw [← RingHom.comp_apply, h_loc_19099.1]
      rfl
    · intro x hx hx0
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      exact h_ne_126 y fun h => hx0 (by rw [h, map_zero])
    · intro x hx hx1
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      obtain ⟨z, hz, t, ht, hvt, field_condition_of_dehomogenization_1⟩ := h_loc_19293 y hx1
      simp only [Valuation.comap_apply] at hvt
      have exc_101 : ψ' t ≠ 0 := fun h => by
        rw [h, map_zero] at hvt
        exact zero_ne_one hvt
      have height_ratio_le : ψ' y = ψ' z * (ψ' t)⁻¹ := by
        rw [← field_condition_of_dehomogenization_1, map_mul, mul_inv_cancel_right₀ exc_101]
      rw [height_ratio_le]
      exact (hA z hz).2.mul ((hA t ht).2.exi_104 hvt) (hA z hz).1 (by rw [map_inv₀, hvt, inv_one])
  refine ⟨v, ⟨hvc, fun S => ?_⟩, ⟨((h_loc_2448 L K F a ψ nonvanishing_on_closed_ball_of_frequently g 1 T).1).1 transcendence_basis_scaled_option, fun i => (h_iff_47 _).2 (hch.mem i),
    fun f hf => ?_⟩, fun x => (h_iff_47 x).symm⟩
  · obtain ⟨K₁, π, hS, hπ, uniformizer_ne_zero_1, h_loc_6046, h_ne_126, -⟩ := h_loc_13319 S
    exact ⟨K₁, π, hS, hπ, uniformizer_ne_zero_1, h_loc_6046, h_ne_126⟩
  · obtain ⟨K₁, -, hS, -, -, -, -, hfr⟩ := h_loc_13319 {f}
    exact hfr f (hS (by simp)) hf

public theorem ideal_arithmetic_property_1 : admissibility_core_property := ideal_property_of_class_condition valuation_realizes_local_ring.fractional_ideal_property valuation_realizes_local_ring.ideal_class_condition_7.exists_uniformizer_and_local_fractions

end w_arith.AbelianHeights_1.Dual
