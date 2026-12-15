module
public import P.FiniteIndexPolynomialReduction_M78258

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial

namespace finite_index_polynomial_reduction
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ}
  {G : ω.CompleteProjectiveAdditionLaws} {E : Type} [Field E] [Algebra k E]

def PlaneCurveAtInfinity (Γ : AddSubgroup (G.FieldValuedPoint E)) (σ : ι' → MvPolynomial (Fin (r + 1)) E) (o : Fin (r + 1))
    (I : Ideal (MvPolynomial (Fin (r + 1)) E)) (P : G.FieldValuedPoint E) : Prop :=
  P ∈ Γ ∧ P.power_series_evaluation_condition σ ∧ ∃ x, P.BaseChangeCompatibility x ∧ x o = 1 ∧ ∀ q ∈ I, eval x q = 0

def subgroup_ideal_condition (Γ : AddSubgroup (G.FieldValuedPoint E)) (σ : ι' → MvPolynomial (Fin (r + 1)) E) (o : Fin (r + 1))
    (I : Ideal (MvPolynomial (Fin (r + 1)) E)) : Prop :=
  ∃ s : Finset (G.FieldValuedPoint E × AddSubgroup (G.FieldValuedPoint E)), (∀ c ∈ s, ∀ P, P - c.1 ∈ c.2 → P ∈ Γ ∧ P.power_series_evaluation_condition σ) ∧
    ∀ P, PlaneCurveAtInfinity Γ σ o I P → ∃ c ∈ s, P - c.1 ∈ c.2

variable {Γ : AddSubgroup (G.FieldValuedPoint E)} {σ : ι' → MvPolynomial (Fin (r + 1)) E} {o : Fin (r + 1)}

theorem subgroup_ideal_of_imp {I J : Ideal (MvPolynomial (Fin (r + 1)) E)} (blo_104 : subgroup_ideal_condition Γ σ o J)
    (h : ∀ P, PlaneCurveAtInfinity Γ σ o I P → PlaneCurveAtInfinity Γ σ o J P) : subgroup_ideal_condition Γ σ o I := by
  obtain ⟨s, hs, hs'⟩ := blo_104
  exact ⟨s, hs, fun P hP => hs' P (h P hP)⟩

theorem subgroup_ideal_of_or {I J J' : Ideal (MvPolynomial (Fin (r + 1)) E)} (blo_104 : subgroup_ideal_condition Γ σ o J)
    (hJ' : subgroup_ideal_condition Γ σ o J') (h : ∀ P, PlaneCurveAtInfinity Γ σ o I P → PlaneCurveAtInfinity Γ σ o J P ∨ PlaneCurveAtInfinity Γ σ o J' P) : subgroup_ideal_condition Γ σ o I := by
  classical
  obtain ⟨s, hs, hs'⟩ := blo_104
  obtain ⟨s', ht, ht'⟩ := hJ'
  refine ⟨s ∪ s', fun c hc => ?_, fun P hP => ?_⟩
  · rcases Finset.mem_union.1 hc with hc | hc
    exacts [hs c hc, ht c hc]
  · rcases h P hP with hP | hP
    · obtain ⟨c, hc, hPc⟩ := hs' P hP
      exact ⟨c, Finset.mem_union_left _ hc, hPc⟩
    · obtain ⟨c, hc, hPc⟩ := ht' P hP
      exact ⟨c, Finset.mem_union_right _ hc, hPc⟩

theorem subgroup_ideal_top : subgroup_ideal_condition Γ σ o ⊤ :=
  ⟨∅, by simp, fun _ ⟨_, _, x, _, _, hx⟩ => absurd (hx 1 Submodule.mem_top) (by simp)⟩

theorem vanishes_iff_le_eval_kernel (I : Ideal (MvPolynomial (Fin (r + 1)) E)) (x : Fin (r + 1) → E) :
    (∀ q ∈ I, eval x q = 0) ↔ I ≤ RingHom.ker (eval x) :=
  ⟨fun h _ hq => RingHom.mem_ker.2 (h _ hq), fun h _ hq => RingHom.mem_ker.1 (h hq)⟩

theorem period_evaluation_of_valued_subfield (exists_square_parameter_configuration : ∀ I : Ideal (MvPolynomial (Fin (r + 1)) E), I.IsPrime →
      (∀ q, (∀ P x, P ∈ Γ → P.power_series_evaluation_condition σ → P.BaseChangeCompatibility x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I) →
      subgroup_ideal_condition Γ σ o I) (I : Ideal (MvPolynomial (Fin (r + 1)) E)) : subgroup_ideal_condition Γ σ o I := by
  classical
  induction I using IsNoetherian.induction with
  | hgt I IH =>
  let J : Ideal (MvPolynomial (Fin (r + 1)) E) := ⨅ (x : Fin (r + 1) → E)
    (_ : ∃ P, P ∈ Γ ∧ P.power_series_evaluation_condition σ ∧ P.BaseChangeCompatibility x ∧ x o = 1 ∧ ∀ q ∈ I, eval x q = 0), RingHom.ker (eval x)
  have blo_104 : ∀ q, q ∈ J ↔
      ∀ P x, P ∈ Γ → P.power_series_evaluation_condition σ → P.BaseChangeCompatibility x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0 := by
    intro q
    simp only [J, Submodule.mem_iInf, RingHom.mem_ker]
    constructor
    · intro h P x h1 h2 h3 h4 h5
      exact h x ⟨P, h1, h2, h3, h4, h5⟩
    · rintro h x ⟨P, h1, h2, h3, h4, h5⟩
      exact h P x h1 h2 h3 h4 h5
  have hIJ : I ≤ J := fun q hq => (blo_104 q).2 fun P x _ _ _ _ h5 => h5 q hq
  rcases hIJ.lt_or_eq with hlt | heq
  · refine subgroup_ideal_of_imp (IH J hlt) ?_
    rintro P ⟨h1, h2, x, h3, h4, h5⟩
    exact ⟨h1, h2, x, h3, h4, fun q hq => (blo_104 q).1 hq P x h1 h2 h3 h4 h5⟩
  have h_mem_816 : ∀ q, (∀ P x, P ∈ Γ → P.power_series_evaluation_condition σ → P.BaseChangeCompatibility x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) →
      eval x q = 0) → q ∈ I := fun q h => heq ▸ (blo_104 q).2 h
  by_cases htop : I = ⊤
  · subst htop
    exact subgroup_ideal_top
  by_cases hprime : Ideal.IsPrime I
  · exact exists_square_parameter_configuration I hprime h_mem_816
  obtain ⟨f, g, hfg, hf, hg⟩ : ∃ f g, f * g ∈ I ∧ f ∉ I ∧ g ∉ I := by
    by_contra h
    push_neg at h
    refine hprime ⟨htop, fun {f g} hfg => ?_⟩
    by_contra hc
    push_neg at hc
    exact hc.2 (h f g hfg hc.1)
  have hlt : ∀ f, f ∉ I → I < I ⊔ Ideal.span {f} := fun f hf =>
    SetLike.lt_iff_le_and_exists.2 ⟨le_sup_left, f, Ideal.mem_sup_right (Ideal.subset_span rfl), hf⟩
  refine subgroup_ideal_of_or (IH _ (hlt f hf)) (IH _ (hlt g hg)) ?_
  rintro P ⟨h1, h2, x, h3, h4, h5⟩
  have hx : eval x f = 0 ∨ eval x g = 0 := by
    rw [← mul_eq_zero, ← map_mul]
    exact h5 _ hfg
  have hI := (vanishes_iff_le_eval_kernel I x).1 h5
  rcases hx with hx | hx
  · exact Or.inl ⟨h1, h2, x, h3, h4, (vanishes_iff_le_eval_kernel _ x).2
      (sup_le hI ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hx)))⟩
  · exact Or.inr ⟨h1, h2, x, h3, h4, (vanishes_iff_le_eval_kernel _ x).2
      (sup_le hI ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hx)))⟩

theorem projective_addition_field_extension {p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop}
    (hC : finite_incidence_condition p) (h_loc_21030 : intermediate_field_condition_108) [NumberField k] (hρ : Homogeneous_1 ρ) (G : ω.CompleteProjectiveAdditionLaws)
    (hS : ω.IntegralSubsetMonomials) (h_le_1259 : ω.Closed_1) (hp : p ω.Λ) [IsAlgClosure k E] {σ : ι' → MvPolynomial (Fin (r + 1)) E}
    (hσ : Homogeneous_1 σ) {Γ : AddSubgroup (G.FieldValuedPoint E)} (hΓ : Γ.FG) {o : Fin (r + 1)} (ho : ω.Λ o = ∅)
    {I : Ideal (MvPolynomial (Fin (r + 1)) E)}
    (h_mem_816 : ∀ q, (∀ P x, P ∈ Γ → P.power_series_evaluation_condition σ → P.BaseChangeCompatibility x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I)
    {K : Type} [Field K] [Algebra E K] [Algebra k K] [IsScalarTower k E K] (ξ : Fin (r + 1) → K)
    (hξ : ∀ q, aeval ξ q = 0 ↔ q ∈ I) (hadj : IntermediateField.adjoin E (Set.range ξ) = ⊤) :
    subgroup_ideal_condition Γ σ o I := by
  classical
  haveI : IsAlgClosed E := IsAlgClosure.isAlgClosed k
  by_cases eva_108 : ∃ s₀, PlaneCurveAtInfinity Γ σ o I s₀
  swap
  · exact ⟨∅, by simp, fun P hP => (eva_108 ⟨P, hP⟩).elim⟩
  obtain ⟨s₀, hs₀⟩ := eva_108
  have hmem : ∀ q : MvPolynomial (Fin (r + 1)) E, (∀ P x, P ∈ Γ → P.power_series_evaluation_condition σ → P.BaseChangeCompatibility x → x o = 1 →
      (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → aeval ξ q = 0 := fun q h => (hξ q).2 (h_mem_816 q h)
  have h_loc_23709 : ξ o = 1 := by
    have := hmem (X o - 1) fun P x _ _ _ h4 _ => by simp [h4]
    simpa [sub_eq_zero] using this
  have h_loc_23112 : ∀ i, aeval ξ (ρ i) = 0 := by
    intro i
    rw [← MvPolynomial.aeval_map_algebraMap E]
    refine hmem _ fun P x _ _ h3 _ _ => ?_
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact h3.polynomial_window_estimate hρ i
  have hIn : ω.projective_chart_condition_1 o ξ := ⟨ho, h_loc_23709, h_loc_23112⟩
  have h_loc_17519 : ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q ≠ 0 → ∃ γ ∈ Γ, ∃ x, γ.BaseChangeCompatibility x ∧ eval x q ≠ 0 ∧
      ∀ q' : MvPolynomial (Fin (r + 1)) E, aeval ξ q' = 0 → eval x q' = 0 := by
    intro q hq
    have h_mem_1049 : q ∉ I := fun h => hq ((hξ q).2 h)
    have h := mt (h_mem_816 q) h_mem_1049
    push_neg at h
    obtain ⟨P, x, h1, -, h3, -, h5, abv_100⟩ := h
    exact ⟨P, h1, x, h3, abv_100, fun q' hq' => h5 q' ((hξ q').1 hq')⟩
  have hconst := hC k r ι ρ hρ ω G hS h_le_1259 hp E K o ξ hIn hadj Γ hΓ h_loc_17519
  obtain ⟨P₀, hP₀⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := ω) hρ h_loc_23112 ⟨o, ho, by rw [h_loc_23709]; exact one_ne_zero⟩
  have h_loc_10705 := h_loc_21030 k r ι ρ hρ ω G hS E K o ξ P₀ hIn hP₀ hadj hconst
  have hspec : ∀ P, PlaneCurveAtInfinity Γ σ o I P → HomogeneousCoefficientSystem.FieldValuedPoint.Specialises_1 E P₀ P := by
    rintro P ⟨-, -, x, h3, h4, h5⟩
    refine (HomogeneousCoefficientSystem.FieldValuedPoint.specialises_iff_vanishing (E := E) hP₀ h3 h_loc_23709 h4).2 fun q hq => ?_
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    exact h5 q ((hξ q).1 hq)
  have h_loc_19902 : HomogeneousCoefficientSystem.FieldValuedPoint.power_series_evaluation_condition P₀ σ := (hP₀.affine_ratio_cover_compatibility hσ).2 fun i => hmem (σ i) fun P x _ h2 h3 _ _ => by
    have := (h3.affine_ratio_cover_compatibility hσ).1 h2 i
    rwa [MvPolynomial.aeval_def, Algebra.algebraMap_self] at this
  have h_loc_25102 := hspec s₀ hs₀
  let H : AddSubgroup (G.FieldValuedPoint E) :=
    { carrier := {b | b ∈ Γ ∧ HomogeneousCoefficientSystem.FieldValuedPoint.Specialises_1 E P₀ (s₀ + b)}
      zero_mem' := ⟨Γ.zero_mem, by simpa using h_loc_25102⟩
      add_mem' := fun {a b} ha hb => ⟨Γ.add_mem ha.1 hb.1, by
        have := h_loc_10705 _ _ _ ha.2 h_loc_25102 hb.2
        rwa [show s₀ + a - s₀ + (s₀ + b) = s₀ + (a + b) by abel] at this⟩
      neg_mem' := fun {a} ha => ⟨Γ.neg_mem ha.1, by
        have := h_loc_10705 _ _ _ h_loc_25102 ha.2 h_loc_25102
        rwa [show s₀ - (s₀ + a) + s₀ = s₀ + -a by abel] at this⟩ }
  have h_loc_16477 : ∀ P : G.FieldValuedPoint E, s₀ + (P - s₀) = P := fun P => by abel
  refine ⟨{(s₀, H)}, ?_, fun P hP => ⟨(s₀, H), Finset.mem_singleton_self _, Γ.sub_mem hP.1 hs₀.1, ?_⟩⟩
  · simp only [Finset.mem_singleton]
    rintro c rfl P ⟨h1, h2⟩
    rw [h_loc_16477] at h2
    refine ⟨by simpa [h_loc_16477] using Γ.add_mem hs₀.1 h1, fun i => ?_⟩
    obtain ⟨e, he⟩ := hσ i
    exact h2 (σ i) e he (h_loc_19902 i)
  · show HomogeneousCoefficientSystem.FieldValuedPoint.Specialises_1 E P₀ (s₀ + (P - s₀))
    rw [h_loc_16477]
    exact hspec P hP

theorem projective_addition_algebraic_closure {p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop}
    (hC : finite_incidence_condition p) (h_loc_21030 : intermediate_field_condition_108) [NumberField k] (hρ : Homogeneous_1 ρ) (G : ω.CompleteProjectiveAdditionLaws)
    (hS : ω.IntegralSubsetMonomials) (h_le_1259 : ω.Closed_1) (hp : p ω.Λ) [IsAlgClosure k E] {σ : ι' → MvPolynomial (Fin (r + 1)) E}
    (hσ : Homogeneous_1 σ) {Γ : AddSubgroup (G.FieldValuedPoint E)} (hΓ : Γ.FG) {o : Fin (r + 1)} (ho : ω.Λ o = ∅)
    (I : Ideal (MvPolynomial (Fin (r + 1)) E)) [I.IsPrime]
    (h_mem_816 : ∀ q, (∀ P x, P ∈ Γ → P.power_series_evaluation_condition σ → P.BaseChangeCompatibility x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I) :
    subgroup_ideal_condition Γ σ o I := by
  let A := MvPolynomial (Fin (r + 1)) E ⧸ I
  let ξ : Fin (r + 1) → FractionRing A := fun l => algebraMap A (FractionRing A) (Ideal.Quotient.mk I (X l))
  have h1 : ∀ q, aeval ξ q = algebraMap A (FractionRing A) (Ideal.Quotient.mk I q) := by
    intro q
    have : (IsScalarTower.toAlgHom E A (FractionRing A)).comp (Ideal.Quotient.mkₐ E I) = aeval ξ :=
      MvPolynomial.algHom_ext fun l => by simp [ξ]; rfl
    rw [← this]
    rfl
  refine projective_addition_field_extension hC h_loc_21030 hρ G hS h_le_1259 hp hσ hΓ ho h_mem_816 ξ (fun q => ?_) ?_
  · rw [h1, map_eq_zero_iff _ (IsFractionRing.injective A (FractionRing A)), Ideal.Quotient.eq_zero_iff_mem]
  · refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hmem : ∀ c : A, algebraMap A (FractionRing A) c ∈ IntermediateField.adjoin E (Set.range ξ) := by
      intro c
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [← h1]
      refine IntermediateField.algebra_adjoin_le_adjoin E _ ?_
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨q, rfl⟩
    exact div_mem (hmem a) (hmem b)

end finite_index_polynomial_reduction

theorem finite_index_polynomial_reduction_holds : finite_index_polynomial_reduction := by
  intro p hC h_loc_21030 k _ _ r ι ι' ρ hρ ω G hS h_le_1259 hp E _ _ _ σ hσ Γ hΓ
  classical
  have hcov : ∀ o, ω.Λ o = ∅ → finite_index_polynomial_reduction.subgroup_ideal_condition Γ σ o ⊥ := fun o ho =>
    finite_index_polynomial_reduction.period_evaluation_of_valued_subfield (fun I _ h_mem_816 => finite_index_polynomial_reduction.projective_addition_algebraic_closure hC h_loc_21030 hρ G hS h_le_1259 hp hσ hΓ ho I h_mem_816) ⊥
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
