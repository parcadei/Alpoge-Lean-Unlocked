module
public import P.WittCoordinateRelations_M53833
public import P.KrullDimensionLeOne_M16990
public import P.DerivationMvPolynomialAeval_M59310

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain Neron_1 Topology

namespace exists_smooth_place_preserved_by_endomorphism

theorem eq_of_specializes_same_fiber {X Y : Scheme.{0}} (f : X ⟶ Y) [LocallyQuasiFinite f] {x y : X} (h : x ⤳ y)
    (e : f x = f y) : x = y := by
  haveI : DiscreteTopology (f ⁻¹' {f y}) := (f.isDiscrete_preimage_singleton (f y)).to_subtype
  have hs : (⟨x, e⟩ : f ⁻¹' {f y}) ⤳ ⟨y, rfl⟩ := IsInducing.subtypeVal.specializes_iff.mp h
  exact congrArg Subtype.val hs.eq

theorem noetherian_and_dimension_bound (hD : geometric_ideal_condition) {X : Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]
    [Ring.DimensionLEOne R] (h : X ⟶ Spec (.of R)) [LocallyOfFiniteType h] [QuasiCompact h] :
    TopologicalSpace.NoetherianSpace X ∧ topologicalKrullDim X < ⊤ := by
  haveI : CompactSpace X :=
    ⟨by simpa using QuasiCompact.isCompact_preimage (f := h) Set.univ isOpen_univ isCompact_univ⟩
  haveI : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian h }
  exact ⟨inferInstance, hD X R h inferInstance inferInstance⟩

theorem map_generic_point_eq_self (hPG : dedekind_model_condition_2) {X : Scheme.{0}} [IsIntegral X]
    [TopologicalSpace.NoetherianSpace X] (hX : topologicalKrullDim X < ⊤) (g : X ⟶ X)
    (hg : ∀ x y, x ⤳ y → g x = g y → x = y) : g (genericPoint X) = genericPoint X := by
  obtain ⟨x, m, hm, hx, hmax⟩ := hPG X g g.continuous hX hg
  obtain rfl : genericPoint X = x := hmax _ (genericPoint_specializes x)
  have key : ∀ k, g^[k + 1] (genericPoint X) = genericPoint X → g (genericPoint X) = genericPoint X := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      apply ih
      rw [Function.iterate_succ_apply] at hk
      have := (genericPoint_specializes (g (genericPoint X))).map (g.continuous.iterate (k + 1))
      rw [hk] at this
      exact (this.antisymm (genericPoint_specializes _)).eq
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact key k hx

variable {X : Scheme.{0}} [IsIntegral X]

def function_field_pullback (g : X ⟶ X) (hg : g (genericPoint X) = genericPoint X) : X.functionField ⟶ X.functionField :=
  X.presheaf.stalkSpecializes (by rw [hg] : g (genericPoint X) ⤳ genericPoint X) ≫ g.stalkMap (genericPoint X)

theorem function_field_pullback_germ (g : X ⟶ X) (hg : g (genericPoint X) = genericPoint X) (V : X.Opens) [Nonempty V]
    [Nonempty (g ⁻¹ᵁ V)] (t : Γ(X, V)) :
    function_field_pullback g hg (X.germToFunctionField V t) = X.germToFunctionField (g ⁻¹ᵁ V) (g.app V t) := by
  have e : X.germToFunctionField V ≫ function_field_pullback g hg = g.app V ≫ X.germToFunctionField (g ⁻¹ᵁ V) := by
    simp only [Scheme.germToFunctionField, function_field_pullback]
    rw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes, Scheme.Hom.germ_stalkMap]
  have := congrArg (fun q => q t) e
  simpa only [CommRingCat.comp_apply] using this

theorem point_character_compatible_nsmul {K : Type} [Field K] {A : AbelianVariety_1 K} {P : A.poi_100 (algebraMap K A.coordinate_field_of_two_families)}
    (hP : point_character_compatible P (RingHom.id _)) (N : ℕ)
    (hg : (𝟙 A.toOver ^ N).left (genericPoint A.toOver.left) = genericPoint A.toOver.left) :
    point_character_compatible (N • P) (function_field_pullback (𝟙 A.toOver ^ N).left hg).hom := by
  unfold point_character_compatible at hP ⊢
  have e1 : Additive.toMul (N • P) = Additive.toMul P ≫ 𝟙 A.toOver ^ N := by
    rw [MonObj.comp_pow, Category.comp_id]; rfl
  rw [e1, Over.comp_left, hP]
  simp [function_field_pullback, Spec.map_comp, Category.assoc]

theorem coordinate_map_mul (hPL : ResidueMetricCompatibility) {K : Type} [Field K] {A : AbelianVariety_1 K} {a b : ℕ}
    {φ ψ : A.coordinate_field_of_two_families →ₐ[K] A.coordinate_field_of_two_families} (ha : coordinate_endomorphism_condition A a φ) (hb : coordinate_endomorphism_condition A b ψ) :
    coordinate_endomorphism_condition A (a * b) (φ * ψ) := by
  obtain ⟨P, hP, h_loc_18871⟩ := ha
  obtain ⟨Q, hQ, h_loc_24222⟩ := hb
  have L := hPL K A.coordinate_field_of_two_families A (algebraMap K _)
  obtain rfl : Q = P := (L.1 _ (RingHom.id_comp _)).unique hQ hP
  have hφ : (φ : A.coordinate_field_of_two_families →+* A.coordinate_field_of_two_families).comp (algebraMap K _) = algebraMap K _ := φ.comp_algebraMap
  have h1 := (L.2.2.2 A.coordinate_field_of_two_families φ (algebraMap K _) hφ).2 _ _ hQ
  have h2 := (L.2.2.2 A.coordinate_field_of_two_families φ (algebraMap K _) hφ).2 _ _ h_loc_24222
  rw [RingHom.comp_id] at h1
  have e : A.map_points (φ : A.coordinate_field_of_two_families →+* A.coordinate_field_of_two_families) hφ Q = a • Q := (L.1 _ hφ).unique h1 h_loc_18871
  rw [map_nsmul, e, smul_smul, mul_comm b a] at h2
  exact ⟨Q, hQ, h2⟩

theorem coordinate_map_pow (hPL : ResidueMetricCompatibility) {K : Type} [Field K] {A : AbelianVariety_1 K} {n : ℕ}
    {φ : A.coordinate_field_of_two_families →ₐ[K] A.coordinate_field_of_two_families} (h : coordinate_endomorphism_condition A n φ) (k : ℕ) : coordinate_endomorphism_condition A (n ^ k) (φ ^ k) := by
  induction k with
  | zero =>
    obtain ⟨P, hP, -⟩ := h
    exact ⟨P, hP, by rw [pow_zero, one_smul]; exact hP⟩
  | succ k ih => rw [pow_succ', pow_succ']; exact coordinate_map_mul hPL h ih

theorem pullback_of_commuting_square {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AbelianVariety_1 L}
    (𝒩 : SmoothSeparatedModel A R) (f : 𝒩.left ⟶ 𝒩.left) (g : A.toOver.left ⟶ A.toOver.left)
    (hg : g (genericPoint _) = genericPoint _) (e : 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top ≫ f = g ≫ 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top) {y : 𝒩.left}
    {x : A.coordinate_field_of_two_families} (hx : x ∈ 𝒩.localRing_1 (f y)) : function_field_pullback g hg x ∈ 𝒩.localRing_1 y := by
  obtain ⟨U, hU, eva_108, s, rfl⟩ := hx
  have gen : ∀ V : 𝒩.left.Opens, Nonempty (𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top ⁻¹ᵁ V) → 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top (genericPoint _) ∈ V := fun V h =>
    ((genericPoint_spec _).mem_open_set_iff (𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top ⁻¹ᵁ V).isOpen).mpr (by simpa using h)
  have pt : f (𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top (genericPoint A.toOver.left)) = 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top (genericPoint _) := by
    rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply, hg]
  have hne' : Nonempty (𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top ⁻¹ᵁ (f ⁻¹ᵁ U)) := ⟨⟨genericPoint _, by simpa [pt] using gen U eva_108⟩⟩
  haveI := eva_108
  haveI : Nonempty (g ⁻¹ᵁ (𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top ⁻¹ᵁ U)) := ⟨⟨genericPoint _, by simpa [hg] using gen U eva_108⟩⟩
  refine ⟨f ⁻¹ᵁ U, hU, hne', f.app U s, ?_⟩
  rw [function_field_pullback_germ]
  have key : ∀ (a b : A.toOver.left ⟶ 𝒩.left) (_ : a = b) (ha : genericPoint _ ∈ a ⁻¹ᵁ U)
      (hb : genericPoint _ ∈ b ⁻¹ᵁ U), A.toOver.left.presheaf.germ (a ⁻¹ᵁ U) _ ha (a.app U s) =
        A.toOver.left.presheaf.germ (b ⁻¹ᵁ U) _ hb (b.app U s) := by
    rintro a _ rfl _ _; rfl
  exact key (g ≫ 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top) (𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top ≫ f) e.symm _ _

theorem generic_map_of_commuting_square {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AbelianVariety_1 L}
    (𝒩 : SmoothSeparatedModel A R) (f : 𝒩.left ⟶ 𝒩.left) (g : A.toOver.left ⟶ A.toOver.left)
    (hg : g (genericPoint _) = genericPoint _) (e : 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top ≫ f = g ≫ 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top)
    (φ : A.coordinate_field_of_two_families →ₐ[L] A.coordinate_field_of_two_families) (hφ : ∀ x, φ x = function_field_pullback g hg x) (k : ℕ) :
    ∀ {y : 𝒩.left} {x : A.coordinate_field_of_two_families}, x ∈ 𝒩.localRing_1 (f^[k] y) → (φ ^ k) x ∈ 𝒩.localRing_1 y := by
  induction k with
  | zero => intro y x hx; simpa using hx
  | succ k ih =>
    intro y x hx
    rw [Function.iterate_succ_apply] at hx
    rw [pow_succ', AlgHom.mul_apply, hφ]
    exact pullback_of_commuting_square 𝒩 f g hg e (ih hx)

theorem valuation_of_smooth_place_map {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
    (w : HeightOneSpectrum (𝓞 K)) (O : Subalgebra (𝓞 K) F) (hO : IsSmoothPlace_1 K O)
    (hw : ∀ c : K, algebraMap K F c ∈ O ↔ w.valuation K c ≤ 1) (φ : F →ₐ[K] F) (h : ∀ x ∈ O, φ x ∈ O) (x : F) :
    φ x ∈ O ↔ x ∈ O := by
  refine ⟨fun hx => ?_, h x⟩
  by_cases x0 : x = 0
  · rw [x0]; exact O.zero_mem
  obtain ⟨c, c0, h1, h2⟩ := number_ring_condition_3.height_one_ideal_bound K F w O hO hw x x0
  have h_loc_2249 : algebraMap K F c ≠ 0 := (map_ne_zero _).mpr c0
  have hc : algebraMap K F c ∈ O := by
    have := O.mul_mem hx (h _ h2)
    rwa [← map_mul, mul_div_cancel₀ _ x0, AlgHom.commutes] at this
  have : x = algebraMap K F c * (x / algebraMap K F c) := by field_simp
  rw [this]
  exact O.mul_mem hc h1

theorem closed_fiber_dimension_condition (hPG : dedekind_model_condition_2) {X S : Scheme.{0}} (p : X ⟶ S) (f : X ⟶ X)
    [LocallyQuasiFinite f] (hf : f ≫ p = p) [TopologicalSpace.NoetherianSpace X] (hX : topologicalKrullDim X < ⊤)
    (s : S) (hs : IsClosed ({s} : Set S)) (eva_108 : ∃ x, p x = s) :
    ∃ (z : X) (m : ℕ), p z = s ∧ 0 < m ∧ f^[m] z = z ∧ ∀ y, y ⤳ z → p y = p z → y = z := by
  have hY : IsClosed (p ⁻¹' {s}) := hs.preimage p.continuous
  haveI : QuasiSober (p ⁻¹' {s}) := hY.isClosedEmbedding_subtypeVal.quasiSober
  have h_loc_21073 : ∀ y, p (f y) = p y := fun y => by rw [← Scheme.Hom.comp_apply, hf]
  obtain ⟨z₀, hz₀⟩ := eva_108
  haveI : Nonempty (p ⁻¹' {s}) := ⟨⟨z₀, hz₀⟩⟩
  let valuation_cutoff_1 : p ⁻¹' {s} → p ⁻¹' {s} := fun y => ⟨f y, (h_loc_21073 y).trans y.2⟩
  obtain ⟨⟨z, hz⟩, m, hm, hper, hmax⟩ := hPG (p ⁻¹' {s}) valuation_cutoff_1
    ((f.continuous.comp continuous_subtype_val).subtype_mk _)
    ((topologicalKrullDim_subspace_le _ _).trans_lt hX)
    (fun x y hxy e => Subtype.ext (eq_of_specializes_same_fiber f (hxy.map continuous_subtype_val) (congrArg Subtype.val e)))
  have iter : ∀ k (y : p ⁻¹' {s}), (valuation_cutoff_1^[k] y).1 = f^[k] y.1 := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih => intro y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  refine ⟨z, m, hz, hm, by rw [← iter m ⟨z, hz⟩, hper], fun y hy e => ?_⟩
  exact congrArg Subtype.val (hmax ⟨y, e.trans hz⟩ (IsInducing.subtypeVal.specializes_iff.mp hy))

theorem exists_coordinate_field_pullback (hPL : ResidueMetricCompatibility) {K : Type} [Field K] (A : AbelianVariety_1 K) (n : ℕ)
    (hξ : (𝟙 A.toOver ^ n).left (genericPoint A.toOver.left) = genericPoint A.toOver.left) :
    ∃ φ : A.coordinate_field_of_two_families →ₐ[K] A.coordinate_field_of_two_families, coordinate_endomorphism_condition A n φ ∧ ∀ x, φ x = function_field_pullback _ hξ x := by
  obtain ⟨P, hP, -⟩ := (hPL K A.coordinate_field_of_two_families A (algebraMap K _)).1 (RingHom.id _) (RingHom.id_comp _)
  have h_mem_1963 := point_character_compatible_nsmul hP n hξ
  have hcomp := ((hPL K A.coordinate_field_of_two_families A (algebraMap K _)).2.1 _ _ h_mem_1963).1
  refine ⟨{ (function_field_pullback _ hξ).hom with commutes' := fun c => congrArg (· c) hcomp }, ⟨P, hP, h_mem_1963⟩, fun _ => rfl⟩

end exists_smooth_place_preserved_by_endomorphism

open exists_smooth_place_preserved_by_endomorphism in
public theorem number_field_dedekind_ring_property : ring_extension_condition_5 := by
  intro _ hPL hPG h_loc_4848 K _ _ A 𝒩 w n hn hss
  have hD : geometric_ideal_condition := scheme_ring_condition
  obtain ⟨f, hqf, hf, hgen⟩ := hss.2 n hn
  haveI := hqf
  haveI : IsPreimmersion 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top := MorphismProperty.of_isPullback (P := @IsPreimmersion) 𝒩.isPullback.flip
    (IsPreimmersion.of_isLocalization (nonZeroDivisors (𝓞 K)))
  have sigma_mem_and_identities : ∀ x, f (𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top x) = 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top ((𝟙 A.toOver ^ n).left x) := fun x => by
    rw [← Scheme.Hom.comp_apply, hgen, Scheme.Hom.comp_apply]
  obtain ⟨hAN, valuation_test_element⟩ := noetherian_and_dimension_bound hD A.toOver.hom
  haveI := hAN
  have hξ : (𝟙 A.toOver ^ n).left (genericPoint _) = genericPoint _ :=
    map_generic_point_eq_self hPG valuation_test_element _ fun x y hxy e => 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top.isEmbedding.injective
      (eq_of_specializes_same_fiber f (hxy.map 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top.continuous) (by rw [sigma_mem_and_identities, sigma_mem_and_identities, e]))
  haveI := 𝒩.smooth
  haveI := 𝒩.quasi_compact
  obtain ⟨h_le_5481, h_mem_1673⟩ := noetherian_and_dimension_bound hD 𝒩.hom
  haveI := h_le_5481
  obtain ⟨z, m, hzs, hm, hzf, hmax⟩ := closed_fiber_dimension_condition hPG 𝒩.hom f hf h_mem_1673
    (⟨w.asIdeal, w.isPrime⟩ : PrimeSpectrum (𝓞 K))
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (w.isPrime.isMaximal w.ne_bot)) (hss.1.surj _)
  obtain ⟨O, hO, eval2_smul_of_is_homogeneous, com_102⟩ := h_loc_4848 K A 𝒩 w z (by rw [hzs]) hmax
  obtain ⟨φ, hmul, hφ⟩ := exists_coordinate_field_pullback hPL A n hξ
  have maps : ∀ x ∈ O, (φ ^ m) x ∈ O := by
    intro x hx
    have hx' : x ∈ 𝒩.localRing_1 (f^[m] z) := by rw [hzf, hO]; exact hx
    have := generic_map_of_commuting_square 𝒩 f _ hξ hgen φ hφ m hx'
    rw [hO] at this
    exact this
  exact ⟨z, O, m, φ ^ m, hm, hO, eval2_smul_of_is_homogeneous, com_102, coordinate_map_pow hPL hmul m, valuation_of_smooth_place_map w O eval2_smul_of_is_homogeneous com_102 _ maps⟩

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
