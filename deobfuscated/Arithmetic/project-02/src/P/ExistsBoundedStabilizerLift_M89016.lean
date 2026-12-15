import P.GradedCoefficientSystem_M40050

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical

namespace FiniteSupport_4

variable {L : Type} [Field L] (S : FiniteFieldFamily L)

theorem finite_support_sigma (g : ∀ i, Place_1 L (S.K i) × ℕ → L) (h : ∀ i, (Function.support (g i)).Finite) :
    (Function.support fun x : S.monodromy_comparison_condition × ℕ => g x.1.1 (x.1.2, x.2)).Finite := by
  refine (Set.finite_iUnion fun i => (h i).image fun p => ((⟨i, p.1⟩ : S.monodromy_comparison_condition), p.2)).subset ?_
  rintro ⟨⟨i, P⟩, m⟩ hx
  exact Set.mem_iUnion.2 ⟨i, ⟨(P, m), hx, rfl⟩⟩

def exists_bounded_stabilizer_lift (i : S.ι) (v : S.monodromy_comparison_condition × ℕ →₀ L) : Place_1 L (S.K i) × ℕ →₀ L :=
  Finsupp.comapDomain (fun p : Place_1 L (S.K i) × ℕ => ((⟨i, p.1⟩ : S.monodromy_comparison_condition), p.2)) v
    (fun a _ b _ h => by simp_all [Prod.ext_iff])

end FiniteSupport_4

open FiniteSupport_4 in
theorem integral_matrix_support_estimate : integral_matrix_entry_bound := by
  intro hcs L _ S n z hz
  have h := fun i => hcs L (S.K i) (S.X i) n (fun P => z ⟨i, P⟩) (fun P => hz ⟨i, P⟩)
  choose Y hc hG mem_adjoint_orbit_approximation_1 hT using h
  let Z : DerivationEmbeddingInvariance L (∀ i, S.K i) S.monodromy_comparison_condition :=
    { c := fun β j => (Y β.1).c β.2 j ∘ₗ LinearMap.proj β.1
      t := fun β j => Pi.single β.1 ((Y β.1).t β.2 j)
      fin := fun f => finite_support_sigma S (fun i p => (Y i).c p.1 (polynomial_family_relation_of_det_bound p.2) (f i)) fun i => (Y i).fin (f i)
      dual := fun β i j => by simpa using (Y β.1).dual β.2 i j }
  have int_109 : ∀ β j f, Z.c β j f = (Y β.1).c β.2 j (f β.1) := fun _ _ _ => rfl
  have h_iff_52 : ∀ β i f, Z.G β i f ↔ (Y β.1).G β.2 i (f β.1) := fun _ _ _ => Iff.rfl
  refine ⟨Z, fun β i q => hc β.1 β.2 i (q β.1), fun β i q => (h_iff_52 β i q).trans (hG β.1 β.2 i (q β.1)),
    fun Q v => ?_, fun f => ?_⟩
  · choose q hq using fun i => mem_adjoint_orbit_approximation_1 i (Q i) (exists_bounded_stabilizer_lift S i v)
    exact ⟨q, fun ⟨⟨i, P⟩, m⟩ hy => hq i (P, m) hy⟩
  · choose T pol_110 polynomial_relation_iff using fun i => hT i (f i)
    choose D N hB using fun i => (polynomial_relation_iff i).indicator_transform_at_six
    refine ⟨LinearMap.pi fun i => T i ∘ₗ LinearMap.proj i, fun q => funext fun i => pol_110 i (q i), ?_⟩
    refine ⟨⟨Finset.univ.sigma D, Finset.univ.sup N, fun β i g hg => ?_, fun β hβ g hg => ?_⟩,
      fun β j l => ?_, finite_support_sigma S _ fun i => (polynomial_relation_iff i).fin⟩
    · have hle : N β.1 ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ _)
      intro l hl
      exact (hB β.1).1 β.2 i (g β.1) hg l (by omega)
    · exact (hB β.1).2 β.2 (by simpa using hβ) (g β.1) hg
    · obtain ⟨i, P⟩ := β
      have ht : Z.t ⟨i, P⟩ l i = (Y i).t P l := by simp [Z]
      simpa [DerivationEmbeddingInvariance.m, int_109, ht] using (polynomial_relation_iff i).entry P j l

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
