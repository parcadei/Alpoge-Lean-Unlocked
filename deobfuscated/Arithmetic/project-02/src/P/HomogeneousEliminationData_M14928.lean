import P.DisjointAverageNormDistBounds_M26994

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2

open Module
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

structure CoordinateDerivationData {K : Type} [Field K] [Algebra L K] (T : K) (pt : Option L → Place_1 L K) : Prop where
  bij : Function.Bijective pt
  inf : ∀ c, (pt none).valuation_pow_degree_le_of_total_degree_le (T - algebraMap L K c) = -1
  fin : ∀ l c, (pt (some l)).valuation_pow_degree_le_of_total_degree_le (T - algebraMap L K c) = if l = c then 1 else 0
  prime_matrix_condition_of_siegel_geometry : prime_matrix_condition_of_siegel_geometry L K = 0

variable (L Ω F) in
structure CutOutInWeight_1 where
  K : Type
  [field : Field K]
  [alg : Algebra L K]
  [has_100 : IsCurveFunctionField L K]
  X : Frame L K
  pt : Option L → Place_1 L K
  line : CoordinateDerivationData X.x pt
  m : Valuation F ℝ≥0
  red : F → K
  z : F
  τ : Place_1 Ω F → Option L

attribute [instance] CutOutInWeight_1.field CutOutInWeight_1.alg CutOutInWeight_1.has_100

abbrev CutOutInWeight_1.induced_field_family (C : CutOutInWeight_1 L Ω F) : FiniteFieldFamily L where
  ι := Unit
  K _ := C.K
  X _ := C.X
  adj_100 := id
  pos := ⟨()⟩
  pointwise_refl_eq_1 _ := rfl
  fin := by simp
  other _ h := (h rfl).elim

abbrev CutOutInWeight_1.normal_level_of_local_section (C : CutOutInWeight_1 L Ω F) : ResidueValuationFamily F C.induced_field_family := ⟨fun _ => C.m, fun _ => C.red, fun _ => C.z⟩

structure ValuedChartConditions (b : Valuation Ω ℝ≥0) {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) (β : S.monodromy_comparison_condition) (c : Ω) (C : CutOutInWeight_1 L Ω F) : Prop where
  inv_product_pos_and_le_inv_mul_pow : M.AdjointInvariantProjector b β c
  mid : M.monodromy_valuation_condition_2 b β c C.m
  verts : CompatibleValuationReductions b C.normal_level_of_local_section
  coord : C.z = M.par β / algebraMap Ω F c
  out : ∀ x, M.Over x β → (C.τ x = none ↔ b c < b (x.val (M.par β)))
  dir : ∀ x, M.Over x β → ∀ l, C.τ x = some l ↔ b (x.val (M.par β) / c - algebraMap L Ω l) < 1

namespace FiniteFieldFamily
variable (S : FiniteFieldFamily L)

def admissible_finite_set (E : Finset S.monodromy_comparison_condition) : Prop := ∀ β ∈ E, β ∈ S.filtration_data_of_injective_cast ∧ S.adj_100 β ∉ E

def combined_field_family {E : Finset S.monodromy_comparison_condition} (C : E → CutOutInWeight_1 L Ω F) : S.ι ⊕ E → Type
  | .inl i => S.K i
  | .inr e => (C e).K

instance sum_family_field {E : Finset S.monodromy_comparison_condition} (C : E → CutOutInWeight_1 L Ω F) : ∀ i, Field (S.combined_field_family C i)
  | .inl i => S.field i
  | .inr e => (C e).field

instance sum_family_algebra {E : Finset S.monodromy_comparison_condition} (C : E → CutOutInWeight_1 L Ω F) : ∀ i, Algebra L (S.combined_field_family C i)
  | .inl i => S.alg i
  | .inr e => (C e).alg

instance sum_family_derivative {E : Finset S.monodromy_comparison_condition} (C : E → CutOutInWeight_1 L Ω F) : ∀ i, IsCurveFunctionField L (S.combined_field_family C i)
  | .inl i => S.has_100 i
  | .inr e => (C e).has_100

def padic_complex_valuation_partial_deriv {E : Finset S.monodromy_comparison_condition} (C : E → CutOutInWeight_1 L Ω F) (β : S.monodromy_comparison_condition) : Σ i, Place_1 L (S.combined_field_family C i) := ⟨.inl β.1, β.2⟩

def field_ring_property_of_local_comparison {E : Finset S.monodromy_comparison_condition} (C : E → CutOutInWeight_1 L Ω F) (e : E) (l : Option L) : Σ i, Place_1 L (S.combined_field_family C i) :=
  ⟨.inr e, (C e).pt l⟩

structure FinitaryPlaceInvolution {E : Finset S.monodromy_comparison_condition} (C : E → CutOutInWeight_1 L Ω F) where
  adj_100 : (Σ i, Place_1 L (S.combined_field_family C i)) → Σ i, Place_1 L (S.combined_field_family C i)
  pointwise_refl_eq_1 : ∀ β, adj_100 (adj_100 β) = β
  fin : {β | adj_100 β ≠ β}.Finite
  other : ∀ β, adj_100 β ≠ β → (adj_100 β).1 ≠ β.1
  keep : ∀ β, β ∉ E → S.adj_100 β ∉ E → adj_100 (S.padic_complex_valuation_partial_deriv C β) = S.padic_complex_valuation_partial_deriv C (S.adj_100 β)
  head : ∀ e : E, adj_100 (S.padic_complex_valuation_partial_deriv C e.1) = S.field_ring_property_of_local_comparison C e none
  tail : ∀ e : E, adj_100 (S.padic_complex_valuation_partial_deriv C (S.adj_100 e.1)) = S.field_ring_property_of_local_comparison C e (some 0)
  free : ∀ e l, l ≠ 0 → adj_100 (S.field_ring_property_of_local_comparison C e (some l)) = S.field_ring_property_of_local_comparison C e (some l)

def FinitaryPlaceInvolution.induced_field_family {S : FiniteFieldFamily L} {E : Finset S.monodromy_comparison_condition} {C : E → CutOutInWeight_1 L Ω F} (I : S.FinitaryPlaceInvolution C) : FiniteFieldFamily L where
  ι := S.ι ⊕ E
  K := S.combined_field_family C
  X | .inl i => S.X i
    | .inr e => (C e).X
  adj_100 := I.adj_100
  pos := S.pos.map .inl
  pointwise_refl_eq_1 := I.pointwise_refl_eq_1
  fin := I.fin
  other := I.other

def FinitaryPlaceInvolution.normal_level_of_local_section {S : FiniteFieldFamily L} {E : Finset S.monodromy_comparison_condition} {C : E → CutOutInWeight_1 L Ω F} (I : S.FinitaryPlaceInvolution C) (V : ResidueValuationFamily F S) : ResidueValuationFamily F I.induced_field_family where
  v := Sum.elim V.v fun e => (C e).m
  red | .inl i => V.red i
      | .inr e => (C e).red
  z := Sum.elim V.z fun e => (C e).z

def next (T : Set S.ι) (β : S.monodromy_comparison_condition) : S.monodromy_comparison_condition := if (S.adj_100 β).1 ∈ T then S.nonproportional_of_distinct_unit_residues β else S.adj_100 β

structure LowValenceSubset (T : Set S.ι) : Prop where
  small : ∀ i ∈ T, prime_matrix_condition_of_siegel_geometry L (S.K i) = 0 ∧ (S.val i = 1 ∨ S.val i = 2)
  exists_uniform_weight_relation : S.quadruple_pair_condition T
  level_seven_fiber_relations : ∀ β ∈ S.filtration_data_of_injective_cast, (S.adj_100 β).1 ∈ T → S.nonproportional_of_distinct_unit_residues β ≠ β → (S.nonproportional_of_distinct_unit_residues β).1 ≠ β.1

def uniform_test_estimate (T : Set S.ι) (β : Σ i : {i // i ∉ T}, Place_1 L (S.K i.1)) : S.monodromy_comparison_condition := ⟨β.1.1, β.2⟩

structure FinitePlacePairing (T : Set S.ι) where
  adj_100 : (Σ i : {i // i ∉ T}, Place_1 L (S.K i.1)) → Σ i : {i // i ∉ T}, Place_1 L (S.K i.1)
  pos : Nonempty {i // i ∉ T}
  pointwise_refl_eq_1 : ∀ β, adj_100 (adj_100 β) = β
  fin : {β | adj_100 β ≠ β}.Finite
  other : ∀ β, adj_100 β ≠ β → (adj_100 β).1 ≠ β.1
  spec : ∀ β, S.uniform_test_estimate T (adj_100 β) = S.next T (S.uniform_test_estimate T β)

def FinitePlacePairing.induced_field_family {S : FiniteFieldFamily L} {T : Set S.ι} (D : S.FinitePlacePairing T) : FiniteFieldFamily L where
  ι := {i // i ∉ T}
  K i := S.K i.1
  X i := S.X i.1
  adj_100 := D.adj_100
  pos := D.pos
  pointwise_refl_eq_1 := D.pointwise_refl_eq_1
  fin := D.fin
  other := D.other

def degree_nonneg_and_genus_zero_of_degree_zero : Prop := ∀ i, 0 ≤ S.d i ∧ (S.d i = 0 → prime_matrix_condition_of_siegel_geometry L (S.K i) = 0)

end FiniteFieldFamily

namespace AnalyticLocalSection
variable {S S' : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S)

def DirectionalValuationData (i : S.ι) (x : Place_1 Ω F) : Prop := ∃ γ : S.monodromy_comparison_condition, γ.1 = i ∧ M.Over x γ

def monodromy_valuation_condition_1 (b : Valuation Ω ℝ≥0) (β : S.monodromy_comparison_condition) (m : Valuation F ℝ≥0) : Prop :=
  ∃ c, c ≠ 0 ∧ 2 * eta_100 (b c) = M.sum_nat_abs_coeff_le β ∧ M.monodromy_valuation_condition_2 b β c m

def PositiveTraceInvolution (j : SemilinearFieldEquiv Ω F F) : Prop := ∀ i, ∃ i', ∀ f, M.v i' (j.σ f) = M.v i f

def ApproximateInvariantBounds : Prop := ∀ β a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.adj_100 β).1 (c' • a) = 1 →
  ∑ᶠ (x) (_ : M.Over x β), x.valuation_pow_degree_le_of_total_degree_le a = β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (c • a)) +
    if β ∈ S.filtration_data_of_injective_cast then (S.adj_100 β).2.valuation_pow_degree_le_of_total_degree_le (M.red (S.adj_100 β).1 (c' • a)) else 0

def HomogeneousEliminationData (b : Valuation Ω ℝ≥0) : Prop := ∀ β, M.par β ∈ M.Pol_101 β ∧ β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (M.par β)) = 1 ∧
  (β ∈ S.filtration_data_of_injective_cast → ∃ c, c ≠ 0 ∧ b c < 1 ∧ M.par β * M.par (S.adj_100 β) = algebraMap Ω F c)

def valuation_tuple_compatibility (b : Valuation Ω ℝ≥0) : Prop :=
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → ∃ β, ∀ a ∈ M.Pol_101 β, w a ≤ 1

def ValuedEmbeddingAgreement (M' : AnalyticLocalSection Ω F S') (e : S.monodromy_comparison_condition ≃ S'.monodromy_comparison_condition) : Prop := ∀ β, M'.v (e β).1 = M.v β.1 ∧ ∀ f, M.v β.1 f ≤ 1 →
  (e β).2.valuation_pow_degree_le_of_total_degree_le (M'.red (e β).1 f) = β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 f) ∧ (e β).2.val (M'.red (e β).1 f) = β.2.val (M.red β.1 f)

def polynomial_direction_condition_1 (β : S.monodromy_comparison_condition) (p : F) : Prop :=
  (∀ x, M.DirectionalValuationData (S.adj_100 β).1 x → x.finrank_le_sum_local_contributions 0 p) ∧ M.v β.1 p = 1 ∧ β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 p) = 1

structure TaggedMatrixPreservation (M' : AnalyticLocalSection Ω F S') where
  ι : S.ι ↪ S'.ι
  up : S.monodromy_comparison_condition ↪ S'.monodromy_comparison_condition
  fst : ∀ β, (up β).1 = ι β.1
  exists_theta_mem_mul_with_smul_identity : ∀ (β' : S'.monodromy_comparison_condition) i, β'.1 = ι i → ∃ β, up β = β'
  prime_matrix_condition_of_siegel_geometry : ∀ i, prime_matrix_condition_of_siegel_geometry L (S'.K (ι i)) = prime_matrix_condition_of_siegel_geometry L (S.K i)
  v : ∀ i, M'.v (ι i) = M.v i
  ord : ∀ β a, (up β).2.valuation_pow_degree_le_of_total_degree_le (M'.red (up β).1 a) = β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 a)

def exists_real_invertible_intertwiner {T : Set S.ι} (D : S.FinitePlacePairing T) (sp : Place_1 Ω F → D.induced_field_family.monodromy_comparison_condition) (p : S.monodromy_comparison_condition → F) : AnalyticLocalSection Ω F D.induced_field_family where
  v i := M.v i.1
  red i := M.red i.1
  z i := M.z i.1
  sp := sp
  par β := if (S.adj_100 (S.uniform_test_estimate T β)).1 ∈ T then p (S.uniform_test_estimate T β) else M.par (S.uniform_test_estimate T β)

def section_of_specialization {E : Finset S.monodromy_comparison_condition} {C : E → CutOutInWeight_1 L Ω F} (I : S.FinitaryPlaceInvolution C) (sp : Place_1 Ω F → I.induced_field_family.monodromy_comparison_condition) (p : I.induced_field_family.monodromy_comparison_condition → F) :
    AnalyticLocalSection Ω F I.induced_field_family := { I.normal_level_of_local_section M.toResidueValuationFamily with sp := sp, par := p }

end AnalyticLocalSection

variable (L) in
def SmallRangeSequence (b : Valuation Ω ℝ≥0) (j : SemilinearFieldEquiv Ω F F) : Prop :=
  (∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c) ∧ ∀ c, b (j.τ c) = b c

structure TaggedIndexExtension {S S' : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} {M' : AnalyticLocalSection Ω F S'} (e : M.TaggedMatrixPreservation M') (E : Finset S.monodromy_comparison_condition)
    (new : S.monodromy_comparison_condition → S'.ι) : Prop where
  all : ∀ i', (∃ i, e.ι i = i') ∨ ∃ β ∈ E, new β = i'
  scaled_box_comparison : ∀ β ∈ E, (∀ i, e.ι i ≠ new β) ∧ prime_matrix_condition_of_siegel_geometry L (S'.K (new β)) = 0 ∧ S'.val (new β) = 2
  inj : Set.InjOn new E
  nodes : ∀ β, e.up β ∈ S'.filtration_data_of_injective_cast ↔ β ∈ S.filtration_data_of_injective_cast
  val : ∀ i, S'.val (e.ι i) = S.val i
  keep : ∀ β, β ∉ E → S.adj_100 β ∉ E → S'.adj_100 (e.up β) = e.up (S.adj_100 β)
  cut : ∀ β ∈ E, (S'.adj_100 (e.up β)).1 = new β ∧ (S'.adj_100 (e.up (S.adj_100 β))).1 = new β
  par : ∀ β, M'.par (e.up β) = M.par β

structure PlacePreservationConditions {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) {E : Finset S.monodromy_comparison_condition} {C : E → CutOutInWeight_1 L Ω F} (I : S.FinitaryPlaceInvolution C)
    (sp : Place_1 Ω F → I.induced_field_family.monodromy_comparison_condition) (p : I.induced_field_family.monodromy_comparison_condition → F) : Prop where
  keep : ∀ β, β ∉ E → S.adj_100 β ∉ E → ∀ x, (M.section_of_specialization I sp p).Over x (S.padic_complex_valuation_partial_deriv C β) ↔ M.Over x β
  cut : ∀ e l x, (M.section_of_specialization I sp p).Over x (S.field_ring_property_of_local_comparison C e l) ↔ M.Over x e.1 ∧ (C e).τ x = l
  padic_complex_valuation_partial_deriv : ∀ β, p (S.padic_complex_valuation_partial_deriv C β) = M.par β
  inf : ∀ e, p (S.field_ring_property_of_local_comparison C e none) = (C e).z⁻¹
  fin : ∀ e l, p (S.field_ring_property_of_local_comparison C e (some l)) = (C e).z - algebraMap Ω F (algebraMap L Ω l)
  nodes : (∀ β, S.padic_complex_valuation_partial_deriv C β ∈ I.induced_field_family.filtration_data_of_injective_cast ↔ β ∈ S.filtration_data_of_injective_cast) ∧
    ∀ e l, S.field_ring_property_of_local_comparison C e l ∈ I.induced_field_family.filtration_data_of_injective_cast ↔ l = none ∨ l = some 0
  cases : ∀ β' : I.induced_field_family.monodromy_comparison_condition, (∃ β, β' = S.padic_complex_valuation_partial_deriv C β) ∨ ∃ e l, β' = S.field_ring_property_of_local_comparison C e l

end w_arith.IntermediateFieldIndependence_2
