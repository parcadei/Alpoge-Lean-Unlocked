import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace punctured_curve_sections

theorem valuation_subring_ne_top {k K : Type} [Field k] [Field K] [Algebra k K] (h : sharp_mordell_conjecture k K)
    (P : ValuationSubring K) (hP : P ∈ exists_finsupp_finite_place_exponents k K) : P ≠ ⊤ := by
  obtain ⟨t, ht, -⟩ := h
  rintro rfl
  obtain ⟨c, hc⟩ := hP.2 t (ValuationSubring.mem_top t)
  have h0 : t - algebraMap k K c = 0 := by
    by_contra eva_108
    have hu : IsUnit
        (⟨t - algebraMap k K c, ValuationSubring.mem_top _⟩ : (⊤ : ValuationSubring K)) :=
      isUnit_iff_exists_inv.2 ⟨⟨(t - algebraMap k K c)⁻¹, ValuationSubring.mem_top _⟩,
        Subtype.ext (mul_inv_cancel₀ eva_108)⟩
    have h1 := ((⊤ : ValuationSubring K).valuation_eq_one_iff _).1 hu
    exact (ne_of_lt hc) h1
  rw [sub_eq_zero] at h0
  exact ht (h0 ▸ isAlgebraic_algebraMap c)

theorem eq_of_le_of_coatom {K : Type} [Field K] (P Q : ValuationSubring K) (hQ : Q ≠ ⊤)
    (hP : P ≠ ⊤ → IsCoatom P) (hle : P ≤ Q) : P = Q := by
  by_cases htop : P = ⊤
  · rw [htop] at hle
    exact absurd (top_le_iff.1 hle) hQ
  · by_contra eva_108
    exact hQ ((hP htop).2 Q (lt_of_le_of_ne hle eva_108))

end punctured_curve_sections

theorem valued_field_property_3 : field_descent_property := by
  intro hPl h_loc_14536 h_loc_3106 h_loc_16342 h_loc_22492 F _ _ C
  obtain ⟨e, he⟩ := h_loc_22492 F C
  obtain ⟨h_loc_12620, e', lie_bracket_eq_zero_of_ne⟩ := h_loc_16342 F C
  obtain ⟨-, -, -, hW⟩ := hPl F C.field h_loc_12620
  have eva_108 : ∀ x : C.FieldValuedPoint, (e x).1 ≠ ⊤ := fun x => punctured_curve_sections.valuation_subring_ne_top h_loc_12620 _ (e x).2
  have h_loc_5752 : ∀ (x : C.FieldValuedPoint) (f : C.field), f ∈ (e x).1 ↔ f ∈ localRing_1 x.exists_balanced_affine_rescaling := by
    intro x f
    rw [← he x, ValuationSubring.mem_toSubring]
  refine ⟨fun x => ?_, fun j hj => ?_, fun x => ?_⟩
  · obtain ⟨j, hj1, hj2⟩ := (h_loc_14536 F C.field).1 (e x).1 (e x).2 ((hW _ (e x).2.1).1 (eva_108 x)).1
    exact ⟨j, hj1, fun f => (hj2 f).trans (h_loc_5752 x f)⟩
  · obtain ⟨P, hP, hj2⟩ := (h_loc_14536 F C.field).2 j
    refine ⟨e.symm ⟨P, hP⟩, hj, fun f => (hj2 f).trans ?_⟩
    have := h_loc_5752 (e.symm ⟨P, hP⟩) f
    rwa [Equiv.apply_symm_apply] at this
  · set y := x.exists_balanced_affine_rescaling with h_arg_2900
    have hy : (e' y).1 = (e x).1 :=
      ValuationSubring.toSubring_injective ((lie_bracket_eq_zero_of_ne y).1.trans (he x).symm)
    obtain ⟨hclosed, hgen⟩ := (lie_bracket_eq_zero_of_ne y).2 (hy ▸ eva_108 x)
    let U : C.X.Opens := ⟨{y}ᶜ, hclosed.isOpen_compl⟩
    refine ⟨U, rfl, fun j hj => ?_⟩
    have hgU : genericPoint C.X ∈ U := by
      show genericPoint C.X ∈ ({y}ᶜ : Set C.X)
      exact fun h => hgen (Set.mem_singleton_iff.1 h).symm
    obtain ⟨hconst, h_loc_2874, -⟩ := h_loc_3106 F C.X C.hom U hgU
    have h_loc_23654 : ∀ P : ValuationSubring C.field, (∀ a, algebraMap F C.field a ∈ P) →
        ((∃ w ∈ P, (j w).order < 0) ↔ P ≠ (e x).1) := by
      intro P hP
      constructor
      · rintro ⟨w, hw, hlt⟩ rfl
        exact absurd ((hj.2 w).2 ((h_loc_5752 x w).1 hw)) (not_le.2 hlt)
      · intro hPx
        by_contra hno
        simp only [not_exists, not_and, not_lt] at hno
        refine hPx (punctured_curve_sections.eq_of_le_of_coatom P _ (eva_108 x) (fun h => ((hW P hP).1 h).2) ?_)
        intro w hw
        exact (h_loc_5752 x w).2 ((hj.2 w).1 (hno w hw))
    have hcoe : ∀ f, f ∈ exists_polynomial_of_independent_ratios U ↔ ∀ P : ValuationSubring C.field,
        (∀ a, algebraMap F C.field a ∈ P) → (∃ w ∈ P, (j w).order < 0) → f ∈ P := by
      intro f
      rw [h_loc_2874]
      constructor
      · intro hf P hP hlo_148
        have hz : e'.symm ⟨P, hP⟩ ∈ U := by
          show e'.symm ⟨P, hP⟩ ∈ ({y}ᶜ : Set C.X)
          intro h
          rw [Set.mem_singleton_iff] at h
          apply (h_loc_23654 P hP).1 hlo_148
          have := congrArg (fun z => (e' z).1) h
          simpa [hy] using this
        have := hf _ hz
        rw [← (lie_bracket_eq_zero_of_ne (e'.symm ⟨P, hP⟩)).1, Equiv.apply_symm_apply] at this
        exact (ValuationSubring.mem_toSubring _ _).1 this
      · intro hf z hz
        rw [← (lie_bracket_eq_zero_of_ne z).1, ValuationSubring.mem_toSubring]
        refine hf _ (e' z).2 ((h_loc_23654 _ (e' z).2).2 ?_)
        intro h
        apply hz
        show z ∈ ({y} : Set C.X)
        rw [Set.mem_singleton_iff]
        exact e'.injective (Subtype.ext (h.trans hy.symm))
    let T : Subalgebra F C.field :=
      { carrier := exists_polynomial_of_independent_ratios U
        mul_mem' := fun {a b} ha hb =>
          (h_loc_2874 _).2 fun z hz => mul_mem ((h_loc_2874 a).1 ha z hz) ((h_loc_2874 b).1 hb z hz)
        one_mem' := (h_loc_2874 _).2 fun z _ => one_mem _
        add_mem' := fun {a b} ha hb =>
          (h_loc_2874 _).2 fun z hz => add_mem ((h_loc_2874 a).1 ha z hz) ((h_loc_2874 b).1 hb z hz)
        zero_mem' := (h_loc_2874 _).2 fun z _ => zero_mem _
        algebraMap_mem' := fun r => hconst r }
    have h_loc_4613 : {f | ∀ P : ValuationSubring C.field, (∀ a, algebraMap F C.field a ∈ P) →
        (∃ y ∈ P, (j y).order < 0) → f ∈ P} = (T : Set C.field) :=
      Set.ext fun f => (hcoe f).symm
    unfold regular_away_from_pole_algebra
    rw [h_loc_4613, Algebra.adjoin_image, Algebra.adjoin_eq, Subalgebra.coe_map]
    rfl

end w_arith.SmoothCurve_1
