import Statements.LangSilvermanConjecture
import P.FieldTowerDerivationPropertyOfUniformi_M21797

noncomputable section
namespace LangSilvermanConjectureProof

open NumberField

theorem definitions_eq_2 :
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.placeOrder = @_root_.w_arith.AbelianHeights_1.placeOrder_1 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.IsAbovePlace = @_root_.w_arith.AbelianHeights_1.IsAbovePlace_1 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.normalizedLogAbs = @_root_.w_arith.AbelianHeights_1.normalizedLogAbs_1 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.InLogLattice = @_root_.w_arith.AbelianHeights_1.InLogLattice_1 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety.specOver = @_root_.w_arith.AbelianHeights_1.AbelianVariety_1.specOver_1 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety.sectionValue = @_root_.w_arith.AbelianHeights_1.AbelianVariety_1.sectionValue_1 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety.IsInertiaAt = @_root_.w_arith.AbelianHeights_1.AbelianVariety_1.IsInertiaAt_1 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.IsCompositum = @_root_.w_arith.AbelianHeights_1.IsCompositum_1 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.RegularOn = @_root_.w_arith.AbelianHeights_1.Neron_1.RegularOn_1 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.IsSmoothPlace = @_root_.w_arith.AbelianHeights_1.Neron_1.IsSmoothPlace_1 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.smoothMultipliers = @_root_.w_arith.AbelianHeights_1.Neron_1.smoothMultipliers_1 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.Eventually = @_root_.w_arith.AbelianHeights_1.Neron_1.Eventually_1 ∧
    @LangSilvermanConjecture.CanonicalHeights.Ground = @_root_.CanonicalHeights_1.Ground_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def toA {F : Type} [Field F] (A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety F) : _root_.w_arith.AbelianHeights_1.AbelianVariety_1 F where
  toOver := A.toOver
  grp := A.grp
  proper := A.proper
  integral := A.integral

def to_lang_silverman_variety {F : Type} [Field F] (A : _root_.w_arith.AbelianHeights_1.AbelianVariety_1 F) : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety F where
  toOver := A.toOver
  grp := A.grp
  proper := A.proper
  integral := A.integral

theorem inverse {F : Type} [Field F] :
    (∀ A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety F, to_lang_silverman_variety (toA A) = A) ∧ ∀ A : _root_.w_arith.AbelianHeights_1.AbelianVariety_1 F, toA (to_lang_silverman_variety A) = A :=
  ⟨fun _ => rfl, fun _ => rfl⟩

variable {K : _root_.CanonicalHeights_1.Ground_1} {A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety K} {m : ℕ}

def toM (ω : LangSilvermanConjecture.Arithmetic.AbelianHeights.TopFormModel K A.functionField A.dim) :
    _root_.w_arith.AbelianHeights_1.AffineFunctionFieldModel K (toA A).coordinate_field_of_two_families (toA A).dim where
  ring := ω.ring
  algebra_map_compatibility := ω.ring_fg
  isFractionRing := ω.isFractionRing
  coord := ω.coord
  isTranscendenceBasis := ω.isTranscendenceBasis
  coeff := ω.coeff
  coeff_ne_zero := ω.coeff_ne_zero

def ofM (ω : _root_.w_arith.AbelianHeights_1.AffineFunctionFieldModel K (toA A).coordinate_field_of_two_families (toA A).dim) :
    LangSilvermanConjecture.Arithmetic.AbelianHeights.TopFormModel K A.functionField A.dim where
  ring := ω.ring
  ring_fg := ω.algebra_map_compatibility
  isFractionRing := ω.isFractionRing
  coord := ω.coord
  isTranscendenceBasis := ω.isTranscendenceBasis
  coeff := ω.coeff
  coeff_ne_zero := ω.coeff_ne_zero

def toN (𝒩 : LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A (𝓞 K)) : _root_.w_arith.AbelianHeights_1.Neron_1.SmoothSeparatedModel (toA A) (𝓞 K) where
  left := 𝒩.left
  hom := 𝒩.hom
  smooth := 𝒩.smooth
  separated := 𝒩.separated
  quasi_compact := 𝒩.quasiCompact
  tangent_finrank_eq_trdeg_of_adjoin_eq_top := 𝒩.generic
  isPullback := 𝒩.isPullback

def to_smooth_model (𝒩 : _root_.w_arith.AbelianHeights_1.Neron_1.SmoothSeparatedModel (toA A) (𝓞 K)) : LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A (𝓞 K) where
  left := 𝒩.left
  hom := 𝒩.hom
  smooth := 𝒩.smooth
  separated := 𝒩.separated
  quasiCompact := 𝒩.quasi_compact
  generic := 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top
  isPullback := 𝒩.isPullback

def toE (c : LangSilvermanConjecture.CanonicalHeights.Embedding A m) : _root_.CanonicalHeights_1.ProjectiveCoordinateCover (toA A) m where
  U := c.U
  s := c.s
  cover := c.cover
  self := c.self
  inf := c.inf
  mul := c.mul
  inj := c.inj

def determinant_equations_of_extension (c : _root_.CanonicalHeights_1.ProjectiveCoordinateCover (toA A) m) : LangSilvermanConjecture.CanonicalHeights.Embedding A m where
  U := c.U
  s := c.s
  cover := c.cover
  self := c.self
  inf := c.inf
  mul := c.mul
  inj := c.inj

set_option maxHeartbeats 1000000 in
theorem below_iff_filtered_model_lift [NumberField K] (A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety K) (H : ℝ) : LangSilvermanConjecture.CanonicalHeights.Below A H ↔ _root_.CanonicalHeights_1.rooted_direction_relation (toA A) H :=
  ⟨fun h => ⟨h.1, h.2.1, fun ω hω => ⟨(h.2.2 (ofM ω) hω).1, (h.2.2 (ofM ω) hω).2.1,
      fun 𝒩 => (h.2.2 (ofM ω) hω).2.2 (to_smooth_model 𝒩)⟩⟩,
    fun h => ⟨h.1, h.2.1, fun ω hω => ⟨(h.2.2 (toM ω) hω).1, (h.2.2 (toM ω) hω).2.1,
      fun 𝒩 => (h.2.2 (toM ω) hω).2.2 (toN 𝒩)⟩⟩⟩

set_option maxHeartbeats 1000000 in
theorem canonical_height_polynomial_bound_iff [NumberField K] (A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety K) (H : ℝ) :
    LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.Over A H ↔ _root_.CanonicalHeights_1.Poly.Over (toA A) H :=
  ⟨fun h => ⟨h.1, fun ω hω => ⟨(h.2 (ofM ω) hω).1, fun 𝒩 => (h.2 (ofM ω) hω).2 (to_smooth_model 𝒩)⟩⟩,
    fun h => ⟨h.1, fun ω hω => ⟨(h.2 (toM ω) hω).1, fun 𝒩 => (h.2 (toM ω) hω).2 (toN 𝒩)⟩⟩⟩

set_option maxHeartbeats 1000000 in
theorem lang_silverman_iff : LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.LangSilverman ↔ _root_.CanonicalHeights_1.Poly.base_change_lang_silverman_height_condition :=
  ⟨fun h K _ A m c hd P hP => (below_iff_filtered_model_lift (to_lang_silverman_variety A) _).1 (h K (to_lang_silverman_variety A) m (determinant_equations_of_extension (A := to_lang_silverman_variety A) c) hd P hP),
    fun h K _ A m c hd P hP => (below_iff_filtered_model_lift A _).2 (h K (toA A) m (toE c) hd P hP)⟩

set_option maxHeartbeats 1000000 in
theorem over_ground_iff : LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.OverGround ↔ _root_.CanonicalHeights_1.Poly.is_period_pairing :=
  ⟨fun h K _ A m c hd =>
      ⟨fun P hP => (canonical_height_polynomial_bound_iff (to_lang_silverman_variety A) _).1 ((h K (to_lang_silverman_variety A) m (determinant_equations_of_extension (A := to_lang_silverman_variety A) c) hd).1 P hP),
        fun t ht => (canonical_height_polynomial_bound_iff (to_lang_silverman_variety A) _).1 ((h K (to_lang_silverman_variety A) m (determinant_equations_of_extension (A := to_lang_silverman_variety A) c) hd).2.1 t ht),
        fun r P hl hP => (canonical_height_polynomial_bound_iff (to_lang_silverman_variety A) _).1 ((h K (to_lang_silverman_variety A) m (determinant_equations_of_extension (A := to_lang_silverman_variety A) c) hd).2.2 r P hl hP)⟩,
    fun h K _ A m c hd =>
      ⟨fun P hP => (canonical_height_polynomial_bound_iff A _).2 ((h K (toA A) m (toE c) hd).1 P hP),
        fun t ht => (canonical_height_polynomial_bound_iff A _).2 ((h K (toA A) m (toE c) hd).2.1 t ht),
        fun r P hl hP => (canonical_height_polynomial_bound_iff A _).2 ((h K (toA A) m (toE c) hd).2.2 r P hl hP)⟩⟩

set_option maxHeartbeats 1000000 in
theorem height_gap_iff_bounded_specialization : LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.HeightGap ↔ _root_.CanonicalHeights_1.Poly.BoundedSpecialization :=
  ⟨fun h K _ A m c => h K (to_lang_silverman_variety A) m (determinant_equations_of_extension (A := to_lang_silverman_variety A) c), fun h K _ A m c => h K (toA A) m (toE c)⟩

theorem iff : LangSilvermanConjecture.Statement ↔
    ((type_of% @TwoTorsionCardinality.canonical_height_lang_silverman_condition) ∧ (type_of% @TwoTorsionCardinality.canonical_height_is_period_pairing) ∧ (type_of% @TwoTorsionCardinality.field_tower_derivation_property_of_uniformity)) :=
  and_congr lang_silverman_iff (and_congr over_ground_iff height_gap_iff_bounded_specialization)

theorem statement_proved_2 : LangSilvermanConjecture.Statement :=
  iff.2 ⟨TwoTorsionCardinality.canonical_height_lang_silverman_condition, TwoTorsionCardinality.canonical_height_is_period_pairing, TwoTorsionCardinality.field_tower_derivation_property_of_uniformity⟩

end LangSilvermanConjectureProof
end
