import P.PeriodPairSmul_M49963
import P.SeparatingFormFamily_M76739

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section h_arg_6438

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def iterate_bound_of_trivial_reduction (hb : TrivialPolynomialReduction L t) (a : Ω) : IterateUpperBound L t :=
  ⟨IntermediateField.adjoin L⟮t⟯ {a},
    IntermediateField.adjoin.finiteDimensional (hb.alg.isAlgebraic a).isIntegral⟩

theorem mem_reduction_field (hb : TrivialPolynomialReduction L t) (a : Ω) : a ∈ (iterate_bound_of_trivial_reduction hb a).1 :=
  IntermediateField.mem_adjoin_simple_self _ a

theorem generated_field_le_of_mem_1 (hb : TrivialPolynomialReduction L t) {a : Ω} {N : IterateUpperBound L t} (ha : a ∈ N.1) :
    (iterate_bound_of_trivial_reduction hb a).1 ≤ N.1 :=
  IntermediateField.adjoin_simple_le_iff.mpr ha

theorem parameter_mem_upper_bound (N : IterateUpperBound L t) : t ∈ N.1 :=
  N.1.algebraMap_mem (⟨t, IntermediateField.mem_adjoin_simple_self L t⟩ : L⟮t⟯)

theorem algebra_map_mem_upper_bound (N : IterateUpperBound L t) (c : L) : algebraMap L Ω c ∈ N.1 :=
  N.1.algebraMap_mem (algebraMap L L⟮t⟯ c)

theorem exists_curve_place_correspondence (hc : Bou_101) (hm : ValuationActionHypotheses L t) (N : IterateUpperBound L t) :
    ∃ π : AbsoluteValueExtensionPoint L t → Place_1 L N.1, Function.Surjective π ∧
      (∀ b b', π b = π b' ↔ AbsoluteValueExtensionPoint.SamePowerClasses N b b') ∧ IsCurveFunctionField L N.1 ∧
      ∀ b (a : N.1), (a ∈ (π b).R ↔ b.1 a ≤ 1) := by
  obtain ⟨hme_108, π, hs, h_loc_19963, h_loc_11950, -⟩ := hm.exists_finsupp_finite_place_exponents N
  refine ⟨π, hs, h_loc_19963, hme_108, fun b a => ?_⟩
  rw [hc.field_algebra_condition_4 L N.1 (π b) a]
  by_cases ha : a = 0
  · subst ha
    simp [Place_1.finrank_le_sum_local_contributions]
  · rw [Place_1.filtration_iff_le_valuation (π b) ha]
    have hu := (hm.eventually_norm_sub_fderiv_le_second_variable N b).1
    have h := h_loc_11950 b a
    have e1 : (0 : ℤ) ≤ (π b).valuation_pow_degree_le_of_total_degree_le a ↔ 0 ≤ eta_100 (b.1 a) := by
      rw [h, mul_nonneg_iff_of_pos_right hu]
      exact Int.cast_nonneg_iff.symm
    rw [e1, eta_100, neg_nonneg, Real.log_nonpos_iff (NNReal.coe_nonneg _)]
    exact NNReal.coe_le_one

def valuation_extension_compatible (V : ValuationSubring Ω) (N : IterateUpperBound L t) (b : AbsoluteValueExtensionPoint L t) : Prop :=
  ∀ a ∈ N.1, (b.1 a ≤ 1 ↔ a ∈ V)

theorem exists_valuation_witness (hb : TrivialPolynomialReduction L t) (hc : Bou_101) (hm : ValuationActionHypotheses L t)
    (V : ValuationSubring Ω) (hV : ∀ c : L, algebraMap L Ω c ∈ V) (eva_108 : V ≠ ⊤)
    (N : IterateUpperBound L t) : ∃ b, valuation_extension_compatible V N b := by
  obtain ⟨π, hs, -, hme_108, hr⟩ := exists_curve_place_correspondence hc hm N
  have := hme_108
  let R : ValuationSubring N.1 := V.comap (algebraMap N.1 Ω)
  have h_loc_1072 : ∀ c : L, algebraMap L N.1 c ∈ R := fun c =>
    ValuationSubring.mem_comap.mpr (hV c)
  have h_ne_7 : R ≠ ⊤ := by
    intro h
    apply eva_108
    have hF : ∀ a : N.1, algebraMap N.1 Ω a ∈ V := fun a => by
      have : a ∈ R := by rw [h]; exact ValuationSubring.mem_top a
      exact ValuationSubring.mem_comap.mp this
    let _ : Algebra N.1 V := ((algebraMap N.1 Ω).codRestrict V hF).toAlgebra
    have : IsScalarTower N.1 V Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have := hb.alg
    have : Algebra.IsAlgebraic N.1 Ω := Algebra.IsAlgebraic.tower_top (K := L⟮t⟯) N.1
    rw [eq_top_iff]
    intro e _
    have hi : IsIntegral N.1 e := (Algebra.IsAlgebraic.isAlgebraic e).isIntegral
    have hi' : IsIntegral V e := hi.tower_top
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi'
    rw [← hy]
    exact y.2
  obtain ⟨b, hb'⟩ := hs ⟨R, h_loc_1072, h_ne_7⟩
  refine ⟨b, fun a ha => ?_⟩
  rw [← hr b ⟨a, ha⟩, hb']
  exact ValuationSubring.mem_comap

theorem valuation_extensions_agree_on_field (hc : Bou_101) (hm : ValuationActionHypotheses L t) {V : ValuationSubring Ω}
    {N : IterateUpperBound L t} {b b' : AbsoluteValueExtensionPoint L t} (h : valuation_extension_compatible V N b) (h' : valuation_extension_compatible V N b') :
    ∀ a ∈ N.1, b.1 a = b'.1 a := by
  obtain ⟨π, -, h_loc_19963, hme_108, hr⟩ := exists_curve_place_correspondence hc hm N
  have := hme_108
  have e : π b = π b' := by
    apply Place_1.function_ext
    ext x
    rw [hr b x, hr b' x, h x x.2, h' x x.2]
  exact (h_loc_19963 b b').1 e

theorem valuation_extension_restriction_1 (hb : TrivialPolynomialReduction L t) (hc : Bou_101) (hm : ValuationActionHypotheses L t)
    (V : ValuationSubring Ω) (hV : ∀ c : L, algebraMap L Ω c ∈ V) (eva_108 : V ≠ ⊤) :
    ∃ v : Valuation Ω ℝ≥0, ∀ (N : IterateUpperBound L t) (b : AbsoluteValueExtensionPoint L t), valuation_extension_compatible V N b →
      ∀ a ∈ N.1, v a = b.1 a := by
  have good := exists_valuation_witness hb hc hm V hV eva_108
  choose bN h_le_3292 using good
  let f : Ω → ℝ≥0 := fun a => (bN (iterate_bound_of_trivial_reduction hb a)).1 a
  have key : ∀ (N : IterateUpperBound L t) (b : AbsoluteValueExtensionPoint L t), valuation_extension_compatible V N b → ∀ a ∈ N.1, f a = b.1 a := by
    intro N b h a ha
    exact valuation_extensions_agree_on_field hc hm (h_le_3292 (iterate_bound_of_trivial_reduction hb a))
      (fun x hx => h x (generated_field_le_of_mem_1 hb ha hx)) a (mem_reduction_field hb a)
  have two : ∀ a a' : Ω, ∃ N : IterateUpperBound L t, a ∈ N.1 ∧ a' ∈ N.1 := by
    intro a a'
    obtain ⟨N', hle, hs, -⟩ := hm.level (iterate_bound_of_trivial_reduction hb a) {a'}
    exact ⟨N', hle (mem_reduction_field hb a), hs a' (Finset.mem_singleton_self a')⟩
  refine ⟨{
      toFun := f
      map_zero' := ?_
      map_one' := ?_
      map_mul' := ?_
      map_add_le_max' := ?_ }, ?_⟩
  · rw [key _ _ (h_le_3292 (iterate_bound_of_trivial_reduction hb 0)) 0 (mem_reduction_field hb 0)]
    exact map_zero _
  · rw [key _ _ (h_le_3292 (iterate_bound_of_trivial_reduction hb 1)) 1 (mem_reduction_field hb 1)]
    exact map_one _
  · intro a a'
    obtain ⟨N, ha, ha'⟩ := two a a'
    have hG := h_le_3292 N
    rw [key N _ hG _ (N.1.mul_mem ha ha'), key N _ hG a ha, key N _ hG a' ha']
    exact map_mul _ _ _
  · intro a a'
    obtain ⟨N, ha, ha'⟩ := two a a'
    have hG := h_le_3292 N
    rw [key N _ hG _ (N.1.add_mem ha ha'), key N _ hG a ha, key N _ hG a' ha']
    exact Valuation.map_add _ _ _
  · exact key

end h_arg_6438

theorem valuation_extension_theorem_4 : valued_intermediate_field_compatibility := by
  rintro ⟨hc, hA⟩ L Ω _ _ _ t hb V hV
  have hm := hA.mean L Ω t hb
  by_cases eva_108 : V = ⊤
  · obtain ⟨π, hs, -, hme_108, -⟩ := exists_curve_place_correspondence hc hm (iterate_bound_of_trivial_reduction hb t)
    have := hme_108
    have := hc.algebraic_field_condition_1 L (iterate_bound_of_trivial_reduction hb t).1
    obtain ⟨P⟩ := (inferInstance : Nonempty (Place_1 L (iterate_bound_of_trivial_reduction hb t).1))
    obtain ⟨b, -⟩ := hs P
    exact ⟨b, fun a _ => eva_108 ▸ ValuationSubring.mem_top a⟩
  obtain ⟨v, wed_100⟩ := valuation_extension_restriction_1 hb hc hm V hV eva_108
  have good := exists_valuation_witness hb hc hm V hV eva_108
  obtain ⟨b₀, h₀⟩ := good (iterate_bound_of_trivial_reduction hb t)
  have e₀ := wed_100 _ _ h₀
  refine ⟨⟨v, fun c hc0 => ?_, ?_⟩, fun a ha => ?_⟩
  · rw [e₀ _ (algebra_map_mem_upper_bound _ c)]
    exact b₀.2.1 c hc0
  · rcases b₀.2.2 with h | ⟨c, h⟩
    · left
      rw [e₀ _ (parameter_mem_upper_bound _)]
      exact h
    · right
      refine ⟨c, ?_⟩
      rw [e₀ _ (IntermediateField.sub_mem _ (parameter_mem_upper_bound _) (algebra_map_mem_upper_bound _ c))]
      exact h
  · obtain ⟨b, hG⟩ := good (iterate_bound_of_trivial_reduction hb a)
    have e := wed_100 _ _ hG a (mem_reduction_field hb a)
    exact (hG a (mem_reduction_field hb a)).1 (e ▸ ha)

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
