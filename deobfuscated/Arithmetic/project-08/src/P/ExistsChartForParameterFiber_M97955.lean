import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace valuative_scheme_condition

open CategoryTheory AlgebraicGeometry Topology IntermediateField

variable {F : Type} [Field F] (C : SmoothCurve_1 F)

lemma exists_chart_for_parameter_fiber (h_loc_24591 : dedekind_specialization_condition_1) (h_le_1955 : dedekind_ideal_condition_5) (h_loc_9028 : EtaleCoordinateChart) (x : C.X) :
    ∃ (U : C.X.Opens) (B : Subalgebra F C.field) (z : C.field), x ∈ U ∧
      (B : Set C.field) = exists_polynomial_of_independent_ratios U ∧ IsDedekindDomain B ∧ IsFractionRing B C.field ∧
      Transcendental F z ∧ FiniteDimensional F⟮z⟯ C.field := by
  obtain ⟨U, B, z, hx, -, hB, hc⟩ :=
    h_loc_9028 F C.field C.X C.hom (RingEquiv.refl _) (fun _ => rfl) x
  have h_loc_12959 := h_le_1955 F C.field B z hc
  obtain ⟨hfr, hz, het⟩ := hc
  have h_loc_12983 : IsFractionRing B.val.range C.field := by rw [Subalgebra.range_val]; exact hfr
  obtain ⟨h_loc_18154, hsep, hfin, -⟩ := h_loc_24591 F B C.field ⟨z, hz⟩ B.val het h_loc_12959.2.2.2 h_loc_12983
  have h_loc_17024 := h_loc_18154.is_dedekind_domain
  rw [Subalgebra.range_val] at h_loc_17024
  refine ⟨U, B, z, hx, ?_, h_loc_17024, hfr, hsep.1, hfin⟩
  rw [hB]
  ext f
  simp

lemma local_ring_antitone {x y : C.X} (h : x ⤳ y) : localRing_1 y ≤ localRing_1 x := by
  rintro f ⟨a, rfl⟩
  refine ⟨(C.X.presheaf.stalkSpecializes h).hom a, ?_⟩
  simp only [RingHom.algebraMap_toAlgebra]
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]

lemma local_ring_generic_point_eq_top : localRing_1 (genericPoint C.X) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  refine ⟨f, ?_⟩
  simp only [RingHom.algebraMap_toAlgebra, TopCat.Presheaf.stalkSpecializes_refl]
  rfl

lemma dominating_valuation_eq_local_ring (hO : dedekind_global_condition_1) (h_loc_24591 : dedekind_specialization_condition_1) (h_le_1955 : dedekind_ideal_condition_5) (hS : affine_chart_data)
    (h_loc_9028 : EtaleCoordinateChart) (x : C.X) (W : ValuationSubring C.field) (hW : Dominates_1 W (localRing_1 x)) :
    W.toSubring = localRing_1 x ∧ (W ≠ ⊤ → IsCoatom W) := by
  obtain ⟨U, B, z, hx, hB, h_loc_17024, hfr, -, -⟩ := exists_chart_for_parameter_fiber C h_loc_24591 h_le_1955 h_loc_9028 x
  have hgen : genericPoint C.X ∈ U :=
    ((genericPoint_spec C.X).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩
  have h_loc_11024 : ∀ f ∈ B, f ∈ localRing_1 x := fun f hf =>
    ((hS F C.X C.hom U hgen).2.1 f).1 (hB ▸ hf) x hx
  have h_loc_25148 : IsDedekindDomain B.toSubring := h_loc_17024
  have h_loc_12983 : IsFractionRing B.toSubring C.field := hfr
  have h_mem_1894 : ((B.toSubring : Subring C.field) : Set C.field) ⊆ W := fun f hf => hW.1 (h_loc_11024 f hf)
  obtain ⟨hunit, h_arg_13320⟩ := (hO C.field B.toSubring h_loc_25148 h_loc_12983).2.2 W h_mem_1894
  refine ⟨?_, fun eva_108 => (h_arg_13320 eva_108).2⟩
  ext f
  constructor
  · intro hf
    obtain ⟨s, hs, wed_100, finite_place_sum_of_projective_image⟩ := hunit f hf
    have hs0 : s ≠ 0 := by rintro rfl; simp at wed_100
    have hinv : s⁻¹ ∈ localRing_1 x := hW.2 s (h_loc_11024 s hs) wed_100
    have : f = s⁻¹ * (s * f) := by field_simp
    rw [this]
    exact (localRing_1 x).mul_mem hinv (h_loc_11024 _ finite_place_sum_of_projective_image)
  · intro hf
    exact hW.1 hf

lemma weighted_coordinate_monomial_bound (hS : affine_chart_data) (x : C.X) :
    ∃ W : ValuationSubring C.field, Dominates_1 W (localRing_1 x) ∧ Over F W := by
  obtain ⟨W, hle, hloc⟩ :=
    (LocalSubring.range (algebraMap (C.X.presheaf.stalk x) C.field)).exists_le_valuationSubring
  have hdom : Dominates_1 W (localRing_1 x) := by
    refine ⟨fun f hf => hle hf, fun f hf wed_100 => ?_⟩
    have hu : IsUnit (Subring.inclusion hle ⟨f, hf⟩) :=
      (ValuationSubring.valuation_eq_one_iff W _).mpr wed_100
    obtain ⟨b, hb⟩ := (hloc.map_nonunit _ hu).exists_right_inv
    have hb' : f * (b : C.field) = 1 := congrArg Subtype.val hb
    rw [← eq_inv_of_mul_eq_one_right hb']
    exact b.2
  refine ⟨W, hdom, fun c => hdom.1 ?_⟩
  have h1 := (hS F C.X C.hom ⊤ trivial).1 c
  exact ((hS F C.X C.hom ⊤ trivial).2.1 _).1 h1 x trivial

end valuative_scheme_condition

theorem dedekind_domain_field_condition : field_inverse_condition := by
  intro hO h_loc_24591 h_le_1955 hCe hS h_loc_9028 F _ C
  refine ⟨?_, ?_⟩
  · obtain ⟨-, -, z, -, -, -, -, hz, hfin⟩ :=
      valuative_scheme_condition.exists_chart_for_parameter_fiber C h_loc_24591 h_le_1955 h_loc_9028 (genericPoint C.X)
    exact ⟨z, hz, hfin⟩
  choose h_arg_7035 hWx over_object using valuative_scheme_condition.weighted_coordinate_monomial_bound C hS
  have heq : ∀ x, (h_arg_7035 x).toSubring = localRing_1 x := fun x =>
    (valuative_scheme_condition.dominating_valuation_eq_local_ring C hO h_loc_24591 h_le_1955 hS h_loc_9028 x (h_arg_7035 x) (hWx x)).1
  let g : C.X → {W : ValuationSubring C.field // Over F W} := fun x => ⟨h_arg_7035 x, over_object x⟩
  have hinj : Function.Injective g := by
    intro x y hxy
    have h_loc_324 : h_arg_7035 x = h_arg_7035 y := congrArg Subtype.val hxy
    refine (hCe F C.X C.hom (h_arg_7035 x) (over_object x)).unique (hWx x) ?_
    rw [h_loc_324]
    exact hWx y
  have hsurj : Function.Surjective g := by
    rintro ⟨W, hW⟩
    obtain ⟨x, hx, -⟩ := hCe F C.X C.hom W hW
    refine ⟨x, Subtype.ext (ValuationSubring.toSubring_injective ?_)⟩
    rw [heq, (valuative_scheme_condition.dominating_valuation_eq_local_ring C hO h_loc_24591 h_le_1955 hS h_loc_9028 x W hx).1]
  refine ⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, fun x => ⟨heq x, fun eva_108 => ?_⟩⟩
  change h_arg_7035 x ≠ ⊤ at eva_108
  refine ⟨?_, ?_⟩
  · rw [← closure_subset_iff_isClosed]
    intro y hy
    rw [← specializes_iff_mem_closure] at hy
    have hle : h_arg_7035 y ≤ h_arg_7035 x := by
      intro f hf
      have hf' : f ∈ localRing_1 y := by rw [← heq]; exact hf
      have := valuative_scheme_condition.local_ring_antitone C hy hf'
      rw [← heq] at this
      exact this
    have h_mem_2362 : h_arg_7035 y ≠ ⊤ := fun h => eva_108 (top_le_iff.mp (h ▸ hle))
    have h_loc_4247 := (valuative_scheme_condition.dominating_valuation_eq_local_ring C hO h_loc_24591 h_le_1955 hS h_loc_9028 y (h_arg_7035 y) (hWx y)).2 h_mem_2362
    have : h_arg_7035 y = h_arg_7035 x := by
      rcases hle.lt_or_eq with hlt | h
      · exact absurd (h_loc_4247.2 _ hlt) eva_108
      · exact h
    exact hinj (Subtype.ext this)
  · rintro rfl
    apply eva_108
    apply ValuationSubring.toSubring_injective
    rw [heq, valuative_scheme_condition.local_ring_generic_point_eq_top]
    rfl

end w_arith.SmoothCurve_1
