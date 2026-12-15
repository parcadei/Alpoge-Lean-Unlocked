module
public import P.ConeTangentCoordinates_M52403
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.cone_tangent_specialization_condition
open MvPolynomial w_arith.V.EffectiveForm_1 NumberField Height Module Fintype Matrix

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem height_polynomial_bound_mono {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : height_polynomial_bound g q) : height_polynomial_bound g' q :=
  ⟨hq.1.trans h, fun k => effective_form_bound_mono h (hq.2 k)⟩

theorem exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} (h : e ≤ e') {t : σ → F}
    (ht : Exceptional_1 e t) : Exceptional_1 e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, effective_form_bound_mono h hb, hz⟩

theorem exceptional_algebra_map {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {e : ℕ} {t : σ → A}
    (ht : Exceptional_1 e t) : Exceptional_1 e (f ∘ t) := by
  obtain ⟨H, h0, hb, hz⟩ := ht
  refine ⟨H, h0, hb, ?_⟩
  have : aeval (f ∘ t) H = f (aeval t H) := by
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    exact RingHom.ext_int _ _
  rw [this, hz, map_zero]

theorem weighted_polynomial_bound_mono {σ : Type} {g g' : ℕ} (h : g ≤ g') {I : Ideal (MvPolynomial σ ℤ)}
    (hI : number_field_absolute_value_condition_33.WeightedPolynomialBound g I) : number_field_absolute_value_condition_33.WeightedPolynomialBound g' I := by
  obtain ⟨f, hf, hlo_136⟩ := hI
  refine ⟨fun j => if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0, fun j => ?_, fun F hF => ?_⟩
  · by_cases hj : (j : ℕ) < g
    · simp only [hj, dite_true]
      exact ⟨(hf _).1, effective_form_bound_mono h (hf _).2⟩
    · simp only [hj, dite_false]
      exact ⟨I.zero_mem, by simp [Bounded_1]⟩
  · obtain ⟨a, ha⟩ := hlo_136 F hF
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial h
    have hle : Ideal.span (Set.range f) ≤ Ideal.span (Set.range fun j : Fin g' =>
        if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0) := by
      refine Ideal.span_mono ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨⟨j, j.2.trans_le h⟩, ?_⟩
      simp [j.2]
    refine ⟨a, ?_⟩
    have : Nat.factorial g' ^ a • F = ((q ^ a : ℕ) : MvPolynomial σ ℤ) * (Nat.factorial g ^ a • F) := by
      rw [nsmul_eq_mul, nsmul_eq_mul, hq, mul_pow]
      push_cast
      ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (hle ha)

variable {𝒞 : Cone} {g : ℕ} {𝓗 : ConePolynomialSystem 𝒞 g}

theorem sized_mono {s s' : ℕ} (h : s ≤ s') (hS : 𝓗.Sized_1 s) : 𝓗.Sized_1 s' where
  deg_101 := hS.deg_101.trans h
  filtered_piece_le_homogeneous_image := ⟨fun f => effective_form_bound_mono h (hS.filtered_piece_le_homogeneous_image.1 f), fun E => effective_form_bound_mono h (hS.filtered_piece_le_homogeneous_image.2.1 E),
    fun a e e' c => effective_form_bound_mono h (hS.filtered_piece_le_homogeneous_image.2.2.1 a e e' c), fun α => effective_form_bound_mono h (hS.filtered_piece_le_homogeneous_image.2.2.2 α)⟩
  generated := weighted_polynomial_bound_mono h hS.generated
  integral := fun y =>
    let ⟨q, hq, hb, hI⟩ := hS.integral y
    ⟨q, hq, height_polynomial_bound_mono h hb, hI⟩

theorem indexed_coordinate_data_mono {b s s' : ℕ} (h : s ≤ s') (hC : 𝓗.IndexedCoordinateData b s) : 𝓗.IndexedCoordinateData b s' :=
  fun p _ hp => hC p (h.trans_lt hp)

theorem differential_coordinate_criterion {s s' : ℕ} (h : s ≤ s') {E : FinitelyIndexedField} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F]
    {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {aev_100 : E.τ → Derivation ℚ E.K E.K} {x : ι → F} {v : E.τ → ι → F}
    (hG : DifferentialCoordinateSystem s E w a₀ T aev_100 x v) : DifferentialCoordinateSystem s' E w a₀ T aev_100 x v where
  pro_100 := ⟨hG.pro_100.1.trans h, hG.pro_100.2.1.trans h, fun l => exceptional_mono_1 h (hG.pro_100.2.2 l)⟩
  one := hG.one
  free := hG.free
  dual := hG.dual
  derivation_minor_specialises := hG.derivation_minor_specialises

theorem specialises_comp {τ τ' K F : Type} [CommRing K] [CommRing F] (f : τ' → τ) {w : τ → K} {w' : τ → F}
    (h : Specialises_1 w w') : Specialises_1 (w ∘ f) (w' ∘ f) := fun P hP => by
  have := h (rename f P) (by rw [aeval_rename]; exact hP)
  rwa [aeval_rename] at this

theorem differential_coordinate_bound_1 {s : ℕ} {E : FinitelyIndexedField} [DecidableEq E.τ] {θ η F : Type} [Fintype θ] [Fintype η] [Field F]
    {w : θ ⊕ η → E.K} {a₀ : θ} {T : E.τ → θ} {aev_100 : E.τ → Derivation ℚ E.K E.K} {x : θ ⊕ η → F}
    {v : E.τ → θ ⊕ η → F} (hG : DifferentialCoordinateSystem s E w (.inl a₀) (.inl ∘ T) aev_100 x v) :
    DifferentialCoordinateSystem s E (w ∘ .inl) a₀ T aev_100 (x ∘ .inl) (fun t => v t ∘ .inl) where
  pro_100 := ⟨hG.pro_100.1, le_trans (by rw [Fintype.card_sum]; exact Nat.le_add_right _ _) hG.pro_100.2.1,
    fun l => hG.pro_100.2.2 (.inl l)⟩
  one := hG.one
  free := hG.free
  dual := hG.dual
  derivation_minor_specialises := by
    have := specialises_comp (Sum.map Sum.inl (Prod.map id Sum.inl)) hG.derivation_minor_specialises
    convert this using 1 <;> funext q <;> rcases q with q | q <;> rfl

end w_arith.AbelianHeights_1.GradedOperatorExpansion.cone_tangent_specialization_condition
