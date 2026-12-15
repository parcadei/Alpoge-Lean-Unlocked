module
public import P.MatrixBoundsOfEntrywiseApprox_M48802

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1
open _root_.w_arith.AbelianHeights_1.Dual _root_.w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39 IntermediateField

namespace ComplexFieldGenerators

theorem is_algebraic_of_subset [Algebra base_field ℂ] {X Y : Set ℂ} (h : X ⊆ Y) {y : ℂ}
    (hy : IsAlgebraic (adjoin base_field X) y) : IsAlgebraic (adjoin base_field Y) y := by
  have hle : adjoin base_field X ≤ adjoin base_field Y := adjoin.mono _ _ _ h
  let : Algebra (adjoin base_field X) (adjoin base_field Y) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (adjoin base_field X) (adjoin base_field Y) ℂ := .of_algebraMap_eq fun _ => rfl
  exact hy.extendScalars (IntermediateField.inclusion hle).injective

theorem algebraic_dependence_of_basis [Algebra base_field ℂ] {X S : Set ℂ} (h : ∀ s ∈ S, IsAlgebraic (adjoin base_field X) s)
    {y : ℂ} (hy : y ∈ adjoin base_field S) : IsAlgebraic (adjoin base_field X) y := by
  have hle : adjoin base_field S ≤ (algebraicClosure (adjoin base_field X) ℂ).restrictScalars base_field :=
    adjoin_le_iff.2 fun s hs => (mem_restrictScalars _).2 (mem_algebraicClosure_iff.2 (h s hs))
  exact mem_algebraicClosure_iff.1 ((mem_restrictScalars _).1 (hle hy))

theorem algebraic_independent_of_character [Algebra base_field ℂ] (k : WittHomogeneityHypotheses) {K : Ground_1} {A : AbelianVariety_1 K} {g : ℕ}
    {x : Fin g → A.coordinate_field_of_two_families} (hx : Dua_100 K x) {P : A.poi_100 (exists_valuation_adapted_coordinates K)} {χ : A.coordinate_field_of_two_families →+* ℂ}
    (hP : point_character_compatible P χ) : AlgebraicIndependent base_field (χ ∘ x) := by
  have hc : χ.comp (algebraMap K A.coordinate_field_of_two_families) = exists_valuation_adapted_coordinates K := ((k.finite_valuation_data K ℂ A (exists_valuation_adapted_coordinates K)).2.1 P χ hP).1
  let χ' : A.coordinate_field_of_two_families →ₐ[K] ℂ := { χ with commutes' := fun c => RingHom.congr_fun hc c }
  have h1 : AlgebraicIndependent K (χ' ∘ x) := hx.1.map' χ'.toRingHom.injective
  exact h1.extendScalars base_field

end ComplexFieldGenerators

public theorem finite_bound_of_witt_witness : WittHomogeneityHypotheses → arithmetic_dedekind_polynomial_condition → WittPolynomialWitness_1 → dedekind_integrality_condition_1 := by
  intro k has_deriv_at_radial_eval hex _ K _ A g φ x R I _ _ t P χ hx trace_bound_of_entry_bounds hind hP
  classical
  have key : ∀ s : Finset R, ∃ ζ : A.coordinate_field_of_two_families →+* ℂ, point_character_compatible (P none + ∑ r ∈ s, P (some r)) ζ ∧
      (∀ y, bounded_algebraic_relation_1 (fun p : {p : Option R × I // p.1 = none ∨ ∃ r ∈ s, p.1 = some r} => t p.1.1 p.1.2)
        (ζ y)) ∧ ∀ D : Fin g → Derivation base_field ℂ ℂ, (∀ k, ∀ r ∈ s, ∀ i, D k (t (some r) i) = 0) →
          value_1 φ x ζ D = value_1 φ x (χ none) D ∨ value_1 φ x ζ D = -value_1 φ x (χ none) D := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨χ none, by simpa using (hP none).1, fun y => ?_, fun D _ => Or.inl rfl⟩
      refine ComplexFieldGenerators.is_algebraic_of_subset ?_ ((hP none).2 y)
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨(none, i), Or.inl rfl⟩, rfl⟩
    | insert r₀ s hr₀ ih =>
      obtain ⟨ζ, h_le_3158, h_arg_14199, h_arg_2827⟩ := ih
      have hB : ∀ y ∈ adjoin base_field (Set.range (χ (some r₀))), bounded_algebraic_relation_1 (t (some r₀)) y := fun y hy =>
        ComplexFieldGenerators.algebraic_dependence_of_basis (by rintro _ ⟨z, rfl⟩; exact (hP (some r₀)).2 z) hy
      have hinj : Function.Injective (Sum.elim (fun i : I => (some r₀, i))
          (fun p : {p : Option R × I // p.1 = none ∨ ∃ r ∈ s, p.1 = some r} => p.1)) := by
        have hout : ∀ i : I, ¬((some r₀, i).1 = none ∨ ∃ r ∈ s, (some r₀, i).1 = some r) := by
          rintro i (hq | ⟨r, hr, hq⟩)
          · simp at hq
          · simp only [Option.some.injEq] at hq
            subst hq
            exact hr₀ hr
        rintro (i | ⟨p, hp⟩) (j | ⟨q, hq⟩) h
        · simp only [Sum.elim_inl, Prod.mk.injEq, true_and] at h
          rw [h]
        · simp only [Sum.elim_inl, Sum.elim_inr] at h
          subst h
          exact absurd hq (hout i)
        · simp only [Sum.elim_inl, Sum.elim_inr] at h
          subst h
          exact absurd hp (hout j)
        · simp only [Sum.elim_inr] at h
          subst h
          rfl
      have hsum : AlgebraicIndependent base_field (Sum.elim (t (some r₀))
          (fun p : {p : Option R × I // p.1 = none ∨ ∃ r ∈ s, p.1 = some r} => t p.1.1 p.1.2)) := by
        convert hind.comp _ hinj using 1
        funext z
        cases z <;> rfl
      have hme_109 : AlgebraicIndependent (adjoin base_field (Set.range (χ (some r₀)))) (ζ ∘ x) :=
        (hex I _ (t (some r₀)) _ _ hsum).1 hB (Fin g) (ζ ∘ x)
          (ComplexFieldGenerators.algebraic_independent_of_character k hx h_le_3158) fun j => h_arg_14199 (x j)
      obtain ⟨ζ', h_arg_6622, h_arg_13643, h_arg_2330⟩ := trace_bound_of_entry_bounds.2 _ _ ζ (χ (some r₀)) (adjoin base_field (Set.range (χ (some r₀)))) h_le_3158 (hP (some r₀)).1
        (fun y => subset_adjoin _ _ ⟨y, rfl⟩) hme_109
      refine ⟨ζ', ?_, fun y => ?_, fun D hD => ?_⟩
      · rw [Finset.sum_insert hr₀]
        convert h_arg_6622 using 1
        abel
      · refine ComplexFieldGenerators.algebraic_dependence_of_basis ?_ (h_arg_13643 y)
        rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
        · refine ComplexFieldGenerators.is_algebraic_of_subset ?_ (h_arg_14199 z)
          rintro _ ⟨⟨p, hp⟩, rfl⟩
          exact ⟨⟨p, hp.imp id fun ⟨r, hr, h⟩ => ⟨r, Finset.mem_insert_of_mem hr, h⟩⟩, rfl⟩
        · refine ComplexFieldGenerators.is_algebraic_of_subset ?_ ((hP (some r₀)).2 z)
          rintro _ ⟨i, rfl⟩
          exact ⟨⟨(some r₀, i), Or.inr ⟨r₀, Finset.mem_insert_self _ _, rfl⟩⟩, rfl⟩
      · have h1 : ∀ k y, D k (χ (some r₀) y) = 0 := fun k y =>
          ((has_deriv_at_radial_eval I (t (some r₀))).2 (D k) _ ((hP (some r₀)).2 y)).1 (hD k r₀ (Finset.mem_insert_self _ _))
        rcases h_arg_2330 D h1 with h | h <;>
          rcases h_arg_2827 D (fun k r hr i => hD k r (Finset.mem_insert_of_mem hr) i) with h' | h' <;>
          simp [h, h']
  obtain ⟨ζ, h_le_3158, -, h_arg_2827⟩ := key Finset.univ
  exact ⟨ζ, by rwa [Fintype.sum_option], fun D hD => h_arg_2827 D fun k r _ i => hD k r i⟩

end w_arith.AbelianHeights_1.RelativeForm_1
