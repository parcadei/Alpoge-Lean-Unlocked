module
public import P.WittLiftSubtractionCompatibility_M59692
public import P.PlaneCurveAtInfinity_M21385

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial finite_index_polynomial_reduction Pointwise

namespace valuation_estimate_reduction
variable (S : SmoothHomogeneousPresentation)

theorem homogeneous_aeval_eq_zero_iff {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] {P : S.G.FieldValuedPoint L}
    {x : Fin (S.r + 1) → L} (h : P.BaseChangeCompatibility x) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  have := h.affine_ratio_cover_compatibility (σ := fun _ : Unit => q) (fun _ => ⟨e, hq⟩)
  simpa [HomogeneousCoefficientSystem.FieldValuedPoint.power_series_evaluation_condition] using this

theorem projective_addition_field_extension (h_loc_21030 : arithmetic_valuation_property) (h_exists_135 : S.G.projective_addition_condition) {ι' : Type}
    {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.E} (hσ : Homogeneous_1 σ) {Γ Γ₀ : AddSubgroup (S.G.FieldValuedPoint S.E)}
    (h_arg_8977 : Γ₀.FG) (height_ratio_le : ∀ γ ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ n • γ ∈ Γ₀) {o : Fin (S.r + 1)} (ho : S.ω.Λ o = ∅)
    {I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E)}
    (h_mem_816 : ∀ q, (∀ P x, P ∈ Γ → P.power_series_evaluation_condition σ → P.BaseChangeCompatibility x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I)
    {K : Type} [Field K] [Algebra S.E K] [Algebra S.k K] [IsScalarTower S.k S.E K] (ξ : Fin (S.r + 1) → K)
    (hξ : ∀ q, aeval ξ q = 0 ↔ q ∈ I) (hadj : IntermediateField.adjoin S.E (Set.range ξ) = ⊤) :
    subgroup_ideal_condition Γ σ o I := by
  classical
  by_cases eva_108 : ∃ s₀, PlaneCurveAtInfinity Γ σ o I s₀
  swap
  · exact ⟨∅, by simp, fun P hP => (eva_108 ⟨P, hP⟩).elim⟩
  obtain ⟨s₀, hs₀⟩ := eva_108
  have hmem : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, (∀ P x, P ∈ Γ → P.power_series_evaluation_condition σ → P.BaseChangeCompatibility x → x o = 1 →
      (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → aeval ξ q = 0 := fun q h => (hξ q).2 (h_mem_816 q h)
  have h_loc_23709 : ξ o = 1 := by
    have := hmem (X o - 1) fun P x _ _ _ h4 _ => by simp [h4]
    simpa [sub_eq_zero] using this
  have h_loc_23112 : ∀ i, aeval ξ (S.ρ i) = 0 := by
    intro i
    rw [← MvPolynomial.aeval_map_algebraMap S.E]
    refine hmem _ fun P x _ _ h3 _ _ => ?_
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact h3.polynomial_window_estimate S.homogeneous i
  have hIn : S.ω.projective_chart_condition_1 o ξ := ⟨ho, h_loc_23709, h_loc_23112⟩
  obtain ⟨P₀, hP₀⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := S.ω) S.homogeneous h_loc_23112 ⟨o, ho, by rw [h_loc_23709]; exact one_ne_zero⟩
  have hspec : ∀ P, PlaneCurveAtInfinity Γ σ o I P → P ∈ S.binary_witt_polynomials P₀ := by
    rintro P ⟨-, -, x, h3, h4, h5⟩
    refine (HomogeneousCoefficientSystem.FieldValuedPoint.specialises_iff_vanishing (E := S.E) hP₀ h3 h_loc_23709 h4).2 fun q hq => ?_
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    exact h5 q ((hξ q).1 hq)
  have hgen : S.projective_polynomial_condition P₀ := ⟨o, ξ, hIn, hP₀, hadj⟩
  have nonvanishing_on_closed_ball_of_frequently : S.point_specialization_condition {p ∈ S.binary_witt_polynomials P₀ | ∃ n : ℕ, n ≠ 0 ∧ n • p ∈ Γ₀} P₀ := by
    intro q e hq h
    rw [homogeneous_aeval_eq_zero_iff S hP₀ hq]
    refine hmem q fun P x h1 h2 h3 h4 h5 => ?_
    have hP := h P ⟨hspec P ⟨h1, h2, x, h3, h4, h5⟩, height_ratio_le P h1⟩
    rwa [homogeneous_aeval_eq_zero_iff S h3 hq, MvPolynomial.aeval_def, Algebra.algebraMap_self] at hP
  have h_loc_10705 := h_loc_21030 S K P₀ h_exists_135 hgen Γ₀ h_arg_8977 nonvanishing_on_closed_ball_of_frequently
  have hstab : ∀ b ∈ S.point_subgroup P₀, ∀ p ∈ S.binary_witt_polynomials P₀, b + p ∈ S.binary_witt_polynomials P₀ := by
    intro b hb p hp
    have h := Set.vadd_mem_vadd_set (a := b) hp
    rwa [AddAction.mem_stabilizer_iff.1 hb, vadd_eq_add] at h
  have h_loc_19902 : HomogeneousCoefficientSystem.FieldValuedPoint.power_series_evaluation_condition P₀ σ := (hP₀.affine_ratio_cover_compatibility hσ).2 fun i => hmem (σ i) fun P x _ h2 h3 _ _ => by
    have := (h3.affine_ratio_cover_compatibility hσ).1 h2 i
    rwa [MvPolynomial.aeval_def, Algebra.algebraMap_self] at this
  have h_loc_25102 := hspec s₀ hs₀
  let H : AddSubgroup (S.G.FieldValuedPoint S.E) :=
    { carrier := {b | b ∈ Γ ∧ s₀ + b ∈ S.binary_witt_polynomials P₀}
      zero_mem' := ⟨Γ.zero_mem, by simpa using h_loc_25102⟩
      add_mem' := fun {a b} ha hb => ⟨Γ.add_mem ha.1 hb.1, by
        have := hstab _ (h_loc_10705 _ ha.2 _ h_loc_25102) _ hb.2
        rwa [show s₀ + a - s₀ + (s₀ + b) = s₀ + (a + b) by abel] at this⟩
      neg_mem' := fun {a} ha => ⟨Γ.neg_mem ha.1, by
        have := hstab _ (h_loc_10705 _ h_loc_25102 _ ha.2) _ h_loc_25102
        rwa [show s₀ - (s₀ + a) + s₀ = s₀ + -a by abel] at this⟩ }
  have h_loc_16477 : ∀ P : S.G.FieldValuedPoint S.E, s₀ + (P - s₀) = P := fun P => by abel
  refine ⟨{(s₀, H)}, ?_, fun P hP => ⟨(s₀, H), Finset.mem_singleton_self _, Γ.sub_mem hP.1 hs₀.1, ?_⟩⟩
  · simp only [Finset.mem_singleton]
    rintro c rfl P ⟨h1, h2⟩
    rw [h_loc_16477] at h2
    have h2' : P₀.Specialises_1 S.E P := h2
    refine ⟨by simpa [h_loc_16477] using Γ.add_mem hs₀.1 h1, fun i => ?_⟩
    obtain ⟨e, he⟩ := hσ i
    exact h2' (σ i) e he (h_loc_19902 i)
  · show s₀ + (P - s₀) ∈ S.binary_witt_polynomials P₀
    rw [h_loc_16477]
    exact hspec P hP

theorem projective_addition_algebraic_closure (h_loc_21030 : arithmetic_valuation_property) (h_exists_135 : S.G.projective_addition_condition) {ι' : Type}
    {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.E} (hσ : Homogeneous_1 σ) {Γ Γ₀ : AddSubgroup (S.G.FieldValuedPoint S.E)}
    (h_arg_8977 : Γ₀.FG) (height_ratio_le : ∀ γ ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ n • γ ∈ Γ₀) {o : Fin (S.r + 1)} (ho : S.ω.Λ o = ∅)
    (I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E)) [I.IsPrime]
    (h_mem_816 : ∀ q, (∀ P x, P ∈ Γ → P.power_series_evaluation_condition σ → P.BaseChangeCompatibility x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I) :
    subgroup_ideal_condition Γ σ o I := by
  let A := MvPolynomial (Fin (S.r + 1)) S.E ⧸ I
  let ξ : Fin (S.r + 1) → FractionRing A := fun l => algebraMap A (FractionRing A) (Ideal.Quotient.mk I (X l))
  have h1 : ∀ q, aeval ξ q = algebraMap A (FractionRing A) (Ideal.Quotient.mk I q) := by
    intro q
    have : (IsScalarTower.toAlgHom S.E A (FractionRing A)).comp (Ideal.Quotient.mkₐ S.E I) = aeval ξ :=
      MvPolynomial.algHom_ext fun l => by simp [ξ]; rfl
    rw [← this]
    rfl
  refine projective_addition_field_extension S h_loc_21030 h_exists_135 hσ h_arg_8977 height_ratio_le ho h_mem_816 ξ (fun q => ?_) ?_
  · rw [h1, map_eq_zero_iff _ (IsFractionRing.injective A (FractionRing A)), Ideal.Quotient.eq_zero_iff_mem]
  · refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hmem : ∀ c : A, algebraMap A (FractionRing A) c ∈ IntermediateField.adjoin S.E (Set.range ξ) := by
      intro c
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [← h1]
      refine IntermediateField.algebra_adjoin_le_adjoin S.E _ ?_
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨q, rfl⟩
    exact div_mem (hmem a) (hmem b)

end valuation_estimate_reduction

theorem valuation_estimate_reduced : valuation_estimate_reduction := by
  intro h_loc_21030 k _ _ r ι ι' ρ hρ ω G hS h_le_1259 h_exists_135 E _ _ _ σ hσ Γ Γ₀ h_arg_8977 height_ratio_le
  classical
  let S : SmoothHomogeneousPresentation :=
    { k := k, r := r, ι := ι, ρ := ρ, homogeneous := hρ, ω := ω, G := G, spanning := hS, closed := h_le_1259, E := E }
  have hcov : ∀ o, ω.Λ o = ∅ → subgroup_ideal_condition Γ σ o ⊥ := fun o ho =>
    period_evaluation_of_valued_subfield (fun I _ h_mem_816 => valuation_estimate_reduction.projective_addition_algebraic_closure S h_loc_21030 h_exists_135 hσ h_arg_8977 height_ratio_le ho I h_mem_816) ⊥
  let s : Finset (G.FieldValuedPoint E × AddSubgroup (G.FieldValuedPoint E)) :=
    Finset.univ.biUnion fun o => if h : ω.Λ o = ∅ then (hcov o h).choose else ∅
  refine ⟨s, fun P => ⟨fun ⟨h_loc_7445, h_loc_9292⟩ => ?_, fun ⟨c, hc, hPc⟩ => ?_⟩⟩
  · obtain ⟨o, x, ⟨ho, hxo, -⟩, hx⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates hρ (P : ω.FieldValuedPoint E)
    obtain ⟨c, hc, hPc⟩ := (hcov o ho).choose_spec.2 P
      ⟨h_loc_7445, h_loc_9292, x, hx, hxo, fun q hq => by rw [Ideal.mem_bot.1 hq, map_zero]⟩
    exact ⟨c, Finset.mem_biUnion.2 ⟨o, Finset.mem_univ _, by rw [dif_pos ho]; exact hc⟩, hPc⟩
  · obtain ⟨o, -, ho'⟩ := Finset.mem_biUnion.1 hc
    split_ifs at ho' with ho
    · exact (hcov o ho).choose_spec.1 c ho' P hPc
    · simp at ho'

end Corollaries_1.LogCotangent_1
