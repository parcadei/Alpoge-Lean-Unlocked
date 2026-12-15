import P.BoundedFiltration_M50963
import P.BihomogeneousAtlasHypotheses_M32477

noncomputable section

open MvPolynomial NumberField SmoothHypersurfaces_1 ProjectiveVarieties_1.ShafarevichVarieties_2 ProjectiveVarieties_1.FieldCase_1

namespace ProjectiveVarieties_1.F

def Hom {N : ℕ} {A : Type} [CommRing A] (I : Ideal (is_polynomial_map N A)) : Prop := ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I

def ChartPartitionOfUnity {N : ℕ} {A : Type} [CommRing A] (I P : Ideal (is_polynomial_map N A)) : Prop := P.IsPrime ∧ Hom P ∧ I ≤ P ∧ (∃ l, X l ∉ P) ∧
  ∃ (e : ℕ) (a : Fin N → is_polynomial_map N A), ∀ l, (a l).IsHomogeneous e ∧ X l ^ e - a l ∈ P ∧ ∀ f ∈ P, IsSaturated_1 I (a l * f)

def valuation_ideal_principle (Q : ∀ (N _n : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : O) (_ : Ideal (is_polynomial_map N K))
    (_ : Ideal (is_polynomial_map N O)), Prop) : Prop := ∀ (N n : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (π : O)
  (I : Ideal (is_polynomial_map N K)), IsDiscreteValuationRing O → Irreducible π → FiberwisePrimePresentation n I → exists_nsmul_mem_lattice_span I = I → Hom I →
    FieldCase_1.Smooth_1 n (I.comap (map O.subtype)) → Q N n K O π I (I.comap (map O.subtype))

def exists_ideal_generation_bound_of_hom : Prop := ∀ (N : ℕ) (k : Type) [Field k] (I : Ideal (is_polynomial_map N k)), Hom I → ∃ e, ideal_generation_bound e I

def number_field_valuation_condition_219 : Prop := valuation_ideal_principle fun N n _ _ O _ _ J => ∀ (q : ℕ) (G : Fin q → is_polynomial_map N O), gen G = J →
  polynomial_map_family_bound (N - (n + 1)) G

def MatrixSplittingConditions : Prop := ∀ (N c : ℕ) (k J : Type) [Field k] [IsAlgClosed k] [Fintype J] (G : J → is_polynomial_map N k) (x : Fin N → k),
  Hom (gen G) → polynomial_map_family_bound c G → power_series_evaluation_condition (gen G) (RingHom.id k) x → ∃ P, ChartPartitionOfUnity (gen G) P

def number_field_valuation_condition_23 : Prop := ∀ (N c : ℕ) (k : Type) [Field k] (G : Fin c → is_polynomial_map N k) (κ : Fin c → Fin N) (P : Ideal (is_polynomial_map N k)),
  P.IsPrime → gen G ≤ P → row_100 G id κ ∉ P → (∀ f ∈ P, ∃ h ∉ P, h * f ∈ gen G) →
    ∀ f : MvPolynomial {i // i ∉ Set.range κ} k, rename Subtype.val f ∈ P → f = 0

def number_field_valuation_condition_189 : Prop := valuation_ideal_principle fun N _ _ _ O π _ J => ∀ P, ChartPartitionOfUnity (J ⊔ Ideal.span {C π}) P → ∀ m, ∃ j₀, ∀ (f h : is_polynomial_map N O) (j : ℕ),
  f.IsHomogeneous m → f ∉ J ⊔ Ideal.span {C π} → h ∉ P → h * f ∈ J ⊔ Ideal.span {C π ^ j} → j ≤ j₀

def FixedDegree_1 : Prop := valuation_ideal_principle fun _ _ _ _ _ π _ J => ∀ P, ChartPartitionOfUnity (J ⊔ Ideal.span {C π}) P → P = exists_nsmul_mem_lattice_span (J ⊔ Ideal.span {C π})

def prime_map_of_prime_over_alg_closed : Prop := ∀ (N : ℕ) (k k₀ k₁ : Type) [Field k] [Field k₀] [IsAlgClosed k₀] [Field k₁] (φ₀ : k →+* k₀)
  (φ₁ : k →+* k₁) (I : Ideal (is_polynomial_map N k)), (I.map (map φ₀)).IsPrime → (I.map (map φ₁)).IsPrime

def presentation_parameter_condition : Prop := valuation_ideal_principle fun _ _ K _ O _ _ J => ∀ [NumberField K] (k : Type) [Field k] (φ : O →+* k),
  (exists_nsmul_mem_lattice_span (J.map (map φ))).IsPrime

def valuation_ideal_stabilizer {N : ℕ} {K : Type} [Field K] (O : ValuationSubring K) (I : Ideal (is_polynomial_map N K)) (g : GL (Fin N) K) : Prop :=
  (∀ i j, g.val i j ∈ O) ∧ ∀ i l, ∃ (e : ℕ) (f : is_polynomial_map N O), f.IsHomogeneous (e + 1) ∧
    X l ^ e * ∑ j, C ((g⁻¹).val i j) * X j - map O.subtype f ∈ I

def HeightTransfer_1 : Prop := valuation_ideal_principle fun _ n _ _ O _ I _ => ∀ g, valuation_ideal_stabilizer O I g → FieldCase_1.Smooth_1 n ((move g I).comap (map O.subtype))

def intermediate_field_valuation_principle : Prop := valuation_ideal_principle fun N _ _ _ O π I J => (exists_nsmul_mem_lattice_span (J ⊔ Ideal.span {C π})).IsPrime → ∃ g, valuation_ideal_stabilizer O I g ∧
  ∀ l : Fin N → O, IsSaturated_1 ((move g I).comap (map O.subtype) ⊔ Ideal.span {C π}) (∑ i, C (l i) * X i) → ∀ i, π ∣ l i

def ring_relation_condition : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] (S) (I : Ideal (is_polynomial_map N K)), FiberwisePrimePresentation n I →
  (∀ f, f ∈ I ↔ IsSaturated_1 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) → GoodOutside_1 n S I →
    ∀ v ∉ S, exists_move_with_fiberwise_prime_comap n (v.valuation K).valuationSubring I

structure ProperReductionHypotheses : Prop extends ReductionAndAtlasHypotheses where
  exists_bihomogeneous_coordinates : W.EquivariantRadialContraction
  ideal_condition_of_reduction : W.radial_contraction_valued_subfield_condition
  proper : D.system_label_condition
  summand : D.specialization_valuation_extension_condition

structure ValuationIdealConsequences : Prop where
  basic_result_eq : ProperReductionHypotheses → exists_ideal_generation_bound_of_hom
  prime_ideal_eq : ProperReductionHypotheses → number_field_valuation_condition_219
  split : ProperReductionHypotheses → MatrixSplittingConditions
  aux_identity_eq : ProperReductionHypotheses → number_field_valuation_condition_23
  multivariate_polynomial_eq : ProperReductionHypotheses → number_field_valuation_condition_219 → number_field_valuation_condition_23 → number_field_valuation_condition_189
  exists_uniform_bound_of_induction : ProperReductionHypotheses → exists_ideal_generation_bound_of_hom → number_field_valuation_condition_189 → FixedDegree_1
  aux_multivariate_polynomial_eq : ProperReductionHypotheses → prime_map_of_prime_over_alg_closed
  connected : ProperReductionHypotheses → number_field_valuation_condition_219 → MatrixSplittingConditions → FixedDegree_1 → prime_map_of_prime_over_alg_closed → presentation_parameter_condition
  transfer : ProperReductionHypotheses → HeightTransfer_1
  maximal : ProperReductionHypotheses → number_field_valuation_condition_189 → intermediate_field_valuation_principle
  natural : ProperReductionHypotheses → presentation_parameter_condition → HeightTransfer_1 → intermediate_field_valuation_principle → ring_relation_condition

theorem ring_relation_of_valuation_ideals (o : ProperReductionHypotheses) (q : ValuationIdealConsequences) : ring_relation_condition :=
  have h_loc_1623 := q.basic_result_eq o
  have h_loc_17478 := q.prime_ideal_eq o
  have h_loc_667 := q.split o
  have h_loc_3293 := q.aux_identity_eq o
  have h_loc_17069 := q.multivariate_polynomial_eq o h_loc_17478 h_loc_3293
  have h_loc_1522 := q.exists_uniform_bound_of_induction o h_loc_1623 h_loc_17069
  have h_loc_15381 := q.aux_multivariate_polynomial_eq o
  have h_loc_7509 := q.connected o h_loc_17478 h_loc_667 h_loc_1522 h_loc_15381
  have h_loc_14069 := q.transfer o
  have h_loc_15891 := q.maximal o h_loc_17069
  have h_loc_19398 := q.natural o h_loc_7509 h_loc_14069 h_loc_15891
  h_loc_19398

theorem field_case_of_bounded_filtration (l : W.EquivariantRadialContraction) (h : ring_relation_condition) {a b : ℕ} {c : ℕ → ℕ → ℕ → ℕ} (w : ShafarevichVarieties_2.BoundedFiltration a b c) :
    FieldCase_1.BoundedFiltration a b c := fun N n d K _ _ S =>
  (w N n d K S).imp fun _ t => ⟨t.1, t.2.1, fun I m ln g => t.2.2 I m ln (h N n d K S I ((l N n K I).1 d a b m).1 m.cut g)⟩

theorem arithmetic_growth_of_auxiliary_bounds (l : W.EquivariantRadialContraction) (h : ring_relation_condition) : (ShafarevichVarieties_2.Torsion_1 → FieldCase_1.Torsion_1) ∧ (ShafarevichVarieties_2.intermediate_field_valuation_extension_1 → FieldCase_1.intermediate_field_valuation_extension_1) ∧
    (point_set_with_small_value_inclusion.residue_model_polynomial_vector_condition → FieldCase_1.projective_valuation_matrix_condition) :=
  ⟨Exists.imp fun _ t => ⟨t.1, fun a ha => field_case_of_bounded_filtration l h (t.2 a ha)⟩,
    Exists.imp fun _ t => ⟨t.1, fun a b ha hb => field_case_of_bounded_filtration l h (t.2 a b ha hb)⟩,
    Exists.imp fun _ t => ⟨t.1, fun N n d K _ _ S κ e =>
      ⟨fun I i g => (t.2 N n d K S κ e).1 I ⟨i.1, i.2.1, i.2.2, h N n d K S I i.1 i.2.1 g⟩, (t.2 N n d K S κ e).2.imp
        fun _ u => ⟨u.1, fun I i g => u.2 I ⟨i.1, i.2.1, i.2.2, h N n d K S I i.1 i.2.1 g⟩⟩⟩⟩⟩

end ProjectiveVarieties_1.F
