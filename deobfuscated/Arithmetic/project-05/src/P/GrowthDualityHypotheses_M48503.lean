module
public import P.AdditionLawBound_M62209
public import P.NumberFieldValuationHypothesis_M82260
public import P.StableLiftOfPrimePowerWindow_M96912
public import P.AdmissibleMultiIndex_M34581

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

def GrowthDualityHypotheses (G : ℕ → ℕ) : Prop :=
  Pol_100.EquivariantRadialContraction G ∧ Field.coordinate_condition_of_specialization ∧ Field.log_height_bound_of_nonvanishing G ∧ Field.absolute_height_condition_37 G ∧ Field.sized_number_field_absolute_value_condition G ∧
    quot_of_size_height_bound G ∧ Lang_1.specialized_root_height_bound G ∧ Lang_1.prime_power_specialization_condition G ∧ GeometricAuxiliaryHypotheses.arithmetic_mv_polynomial_condition_2 G

namespace SmoothHomogeneousPresentation
variable (S : SmoothHomogeneousPresentation)

def homogeneous_chart_data (g : ℕ) (θ : S.k) : Prop := ∃ _ : Fintype S.ι, effective_coset_condition_1 g θ S.ρ S.ω ∧ S.G.addition_law_bound_1 g θ

def field_point_coordinate_condition_1 (g : ℕ) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] (δ : S.G.FieldValuedPoint L) (o : Fin (S.r + 1))
    (b : Fin (S.r + 1) → L) (T : Finset (Fin (S.r + 1))) : Prop :=
  S.ω.projective_chart_condition_1 o b ∧ δ.BaseChangeCompatibility b ∧ AlgebraicIndependent S.E (fun t : T => b t) ∧ ∀ l, Alg_102 g (fun t : T => b t) (b l)

structure FieldPointCoordinateData (g : ℕ) (θ : S.k) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (P : S.G.FieldValuedPoint Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω) (C : Type) [Field C]
    [Algebra C Ω] where
  a : ℕ
  u : Fin a → C
  T : Finset (Fin (S.r + 1))
  p : ℕ
  lam : Fin p → Fin S.ω.g → S.E
  reindex_auxiliary_polynomial : S.ω.projective_chart_condition_1 o ξ
  is_unit_of_invertible_change : P.BaseChangeCompatibility ξ
  card : a + p + S.r + 1 ≤ g
  basis : IsTranscendenceBasis ℚ (Sum.elim (fun i => algebraMap C Ω (u i)) fun t : T => ξ t)
  closure : ∀ x, x ∈ (algebraMap C Ω).range ↔ IsAlgebraic (gen fun i => algebraMap C Ω (u i)) x
  size : ∀ l, Alg_102 g (Sum.elim (fun i => algebraMap C Ω (u i)) fun t : T => ξ t) (ξ l)
  quot : ∀ i, Quo_100 g (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) (algebraMap C Ω (u i))
  exceptional_parameter : ∀ i b, Exceptional_1 g (fun _ : Unit => lam i b) ∧
    Quo_100 g (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) (algebraMap S.E Ω (lam i b))
  stationary : ∀ D, derivation_coordinate_condition_1 (fun D : Derivation S.E Ω Ω => S.point_derivation_coordinate D P) D ↔ ∀ i, D (algebraMap C Ω (u i)) = 0
  kernel : ∀ D : Derivation S.E Ω Ω,
    (∀ i, D (algebraMap C Ω (u i)) = 0) ↔ ∀ i, ∑ b, lam i b • S.point_derivation_coordinate D P b = 0
  constant : ∀ v : Fin S.ω.g → S.E,
    (∀ i, ∑ b, lam i b * v b = 0) ↔ ∃ D, S.point_derivation_coordinate D P = fun b => algebraMap S.E Ω (v b)

end SmoothHomogeneousPresentation

variable (G G' : ℕ → ℕ)

def growth_duality_valuation_comparison : Prop :=
  ∀ (g : ℕ) (ι E : Type) [Fintype ι] [Field E] [CharZero E] (x : ι → E), Fintype.card ι ≤ g + 1 →
    ∃ (m : ℕ) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra E Ω) (W : ι → Ω) (T : Finset ι),
      g ≤ m ∧ G^[50] m ≤ G' g ∧ is_specialization_over E W x ∧ IsTranscendenceBasis E (fun t : T => W t) ∧
      (∀ i, Alg_102 m (fun t : T => W t) (W i)) ∧
      ∀ h : MvPolynomial ι ℤ, Bounded_1 (G^[50] m) h → aeval W h ≠ 0 → aeval x h ≠ 0

def alg_size_bound_of_polynomial_root : Prop :=
  ∀ (E : FinitelyIndexedField) (g : ℕ) (R : Polynomial E.K) (x : E.K), Fintype.card E.τ ≤ g → R ≠ 0 → R.natDegree ≤ g →
    (∀ i, Alg_102 g E.y (R.coeff i)) → R.eval x = 0 → Alg_102 (G g) E.y x

def prime_ideal_bound_1 : Prop :=
  ∀ (g : ℕ) (Ω C τ τ' ι : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field C] [Algebra C Ω] [Fintype τ]
    [Fintype τ'] [Fintype ι] (u : τ → C) (t : τ' → Ω) (w : ι → Ω),
    Fintype.card τ + Fintype.card τ' + Fintype.card ι ≤ g →
    AlgebraicIndependent ℚ (Sum.elim (fun i => algebraMap C Ω (u i)) t) →
    (∀ x, x ∈ (algebraMap C Ω).range ↔ IsAlgebraic (gen fun i => algebraMap C Ω (u i)) x) →
    (∀ l, Alg_102 g (Sum.elim (fun i => algebraMap C Ω (u i)) t) (w l)) →
    ∃ a : MvPolynomial τ' ℤ, a ≠ 0 ∧ a.totalDegree ≤ G g ∧ ∀ (g' : ℕ) (c : τ' → ℕ), g ≤ g' → (∀ i, c i ≤ g') →
      eval (fun i => (c i : ℤ)) a ≠ 0 → ∃ w' : ι → C, (∀ l, Alg_102 (G g') u (w' l)) ∧
        is_specialization_over C (Sum.elim t w) (Sum.elim (fun i => (c i : C)) w')

def full_locus_witness : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k), S.homogeneous_chart_data g θ → ∀ (K : Type) [Field K] [Algebra S.k K] (o : Fin (S.r + 1))
    (ζ : Fin (S.r + 1) → K), S.ω.normalized_at o ζ →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.FieldValuedPoint K₀) (h_loc_18639 : Fin (S.r + 1)) (h_loc_4676 : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
      S.field_point_coordinate_condition_1 (G g) Z h_loc_18639 h_loc_4676 T₀ ∧ S.binary_witt_polynomials Z = Set.univ

def local_arithmetic_condition_2 : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k), S.homogeneous_chart_data g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.FieldValuedPoint Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (T : Finset (Fin (S.r + 1))), S.field_point_coordinate_condition_1 g P o ξ T → IsTranscendenceBasis S.E (fun t : T => ξ t) →
    ∃ C : IntermediateField S.E Ω, Nonempty (S.FieldPointCoordinateData (G g) θ P o ξ C)

def local_valuation_property : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k), S.homogeneous_chart_data g θ → ∀ (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.FieldValuedPoint Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.FieldPointCoordinateData g θ P o ξ C),
    ∃ (Q : S.G.FieldValuedPoint C) (η : Fin (S.r + 1) → C) (H : AddSubgroup (S.G.FieldValuedPoint S.E)) (δ : S.G.FieldValuedPoint Ω)
      (o' : Fin (S.r + 1)) (b : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1))),
      S.ω.projective_chart_condition_1 o η ∧ Q.BaseChangeCompatibility η ∧ (∀ l, Alg_102 (G g) Γ.u (η l)) ∧ is_specialization_over C ξ η ∧
      δ = P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q ∧ S.binary_witt_polynomials δ = H ∧ H ≤ S.point_subgroup P ∧
      S.field_point_coordinate_condition_1 (G g) δ o' b T

def normalized_homogeneous_specialization : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k), S.homogeneous_chart_data g θ → ∀ (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (Z : S.G.FieldValuedPoint K₀) (h_loc_18639 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.field_point_coordinate_condition_1 g Z h_loc_18639 ζ T₀ → S.binary_witt_polynomials Z = Set.univ →
    ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (δ : S.G.FieldValuedPoint L) o b T,
    S.field_point_coordinate_condition_1 g δ o b T →
    ∃ (R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ)) (K₁ : Type) (_ : Field K₁)
      (_ : Algebra S.k K₁) (_ : Algebra S.E K₁) (κ : S.G.FieldValuedPoint K₁),
      (∀ l, height_polynomial_bound (G g) (R l) ∧ aeval ζ (R l).leadingCoeff ≠ 0) ∧
      ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.FieldValuedPoint M) x,
        X.BaseChangeCompatibility x → x h_loc_18639 = 1 →
        (∀ (η : S.G.FieldValuedPoint M) y, κ.Specialises_1 S.E η → δ.Specialises_1 S.E (X - η) → η.BaseChangeCompatibility y → y h_loc_18639 = 1 →
          ∀ l, (R l).eval₂ (aeval x).toRingHom (y l) = 0) ∧
        (IsAlgClosed M → (∀ l, aeval x (R l).leadingCoeff ≠ 0) → ∃ (η : S.G.FieldValuedPoint M) (y : Fin (S.r + 1) → M),
          κ.Specialises_1 S.E η ∧ δ.Specialises_1 S.E (X - η) ∧ η.BaseChangeCompatibility y ∧ y h_loc_18639 = 1)

def valuation_transfer_hypothesis : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k), S.homogeneous_chart_data g θ → ∀ (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (Z : S.G.FieldValuedPoint K₀) (h_loc_18639 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.field_point_coordinate_condition_1 g Z h_loc_18639 ζ T₀ → S.binary_witt_polynomials Z = Set.univ →
    ∀ q : MvPolynomial (Fin (S.r + 1)) ℤ, Bounded_1 g q → aeval ζ q ≠ 0 →
    ∃ (N : ℕ) (s : Fin N → S.G.FieldValuedPoint S.E) (y : Fin N → Fin (S.r + 1) → S.E), N ≤ G g ∧
      (∀ j, (s j).BaseChangeCompatibility (y j) ∧ ∀ l, Exceptional_1 (G g) fun _ : Unit => y j l) ∧
      ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.FieldValuedPoint M),
        ∃ j, ∀ τ, ∃ x, (X - S.const M (S.arithmeticAction_1 τ (s j))).BaseChangeCompatibility x ∧ x h_loc_18639 = 1 ∧ aeval x q ≠ 0

def integral_coordinate_derivation_witnesses : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k), S.homogeneous_chart_data g θ → ∀ (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (Z : S.G.FieldValuedPoint K₀) (h_loc_18639 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.field_point_coordinate_condition_1 g Z h_loc_18639 ζ T₀ → S.binary_witt_polynomials Z = Set.univ →
    ∀ (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.FieldValuedPoint Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.FieldPointCoordinateData g θ P o ξ C),
    ∃ (N : ℕ) (n : Fin N → ℕ) (o' : Fin N → Fin (S.r + 1)) (y : Fin N → Fin (S.r + 1) → C), N ≤ G g ∧
      (∀ j, 0 < n j ∧ n j ≤ G g ∧ S.ω.projective_chart_condition_1 (o' j) (y j) ∧ (∀ l, Alg_102 (G g) Γ.u (y j l) ∧
        algebraMap C Ω (y j l) ∈ gen fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) ∧
        ∀ (D : Derivation S.E Ω Ω) (D' : Derivation S.E C C), (∀ f, D (algebraMap C Ω f) = algebraMap C Ω (D' f)) →
          ∀ i, algebraMap C Ω (∑ b, Γ.lam i b • S.ω.value_1 b (o' j) (y j) D') =
            n j • ∑ b, Γ.lam i b • S.point_derivation_coordinate D P b) ∧
      ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) → IntegralAt_1 S.ω.Λ O ξ →
        ∃ j, IntegralAt_1 S.ω.Λ O fun l => algebraMap C Ω (y j l)

def finite_place_coordinate_condition_1 {r : ℕ} (Λ : Fin (r + 1) → Finset (Fin (r + 1))) {F : Type} [Field F] [NumberField F]
    (w : FinitePlace F) (x : Fin (r + 1) → F) : Prop :=
  ∃ o, Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, w (x l) ≤ w (x o)

def polynomial_growth_condition_4 : Prop :=
  ∀ (E : FinitelyIndexedField) (g r N : ℕ) (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (ξ : Option (Fin N) × Fin (r + 1) → E.K),
    E.Inv_100 g ξ → (∀ O : ValuationSubring E.K, (∀ c : ℚ, (c : E.K) ∈ O) → IntegralAt_1 Λ O (fun l => ξ (none, l)) →
      ∃ j, IntegralAt_1 Λ O fun l => ξ (some j, l)) →
    ∃ (h : MvPolynomial (Option (Fin N) × Fin (r + 1)) ℤ) (R : ℕ), Bounded_1 (G g) h ∧ aeval ξ h ≠ 0 ∧ 0 < R ∧
      R ≤ G g ∧ ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin N) × Fin (r + 1) → F), Specialises_1 ξ x →
        aeval x h ≠ 0 → ∀ w : FinitePlace F, w R = 1 → finite_place_coordinate_condition_1 Λ w (fun l => x (none, l)) →
          ∃ j, finite_place_coordinate_condition_1 Λ w fun l => x (some j, l)

def global_valuation_bound_1 : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k), S.homogeneous_chart_data g θ → ∀ (C : Type) [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C]
    [IsScalarTower S.k S.E C] (a N p : ℕ) (u : Fin a → C) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E) (w : Derivation S.E C C → Fin p → C),
    0 < N → a + N + p ≤ g → AlgebraicIndependent ℚ u → (∀ i, Alg_102 g u (y i)) →
    (∀ i, Exceptional_1 g fun _ : Unit => lam i) →
    (∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.projective_chart_condition_1 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value_1 b (o j) (fun l => y (j, l)) D = n j • w D i) →
    (∀ D, derivation_coordinate_condition_1 w D → D = 0) →
    let W : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C :=
      fun i => i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (lam i)) y)
    ∃ h : MvPolynomial _ ℤ, Bounded_1 (G g) h ∧ aeval W h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F]
      (x : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F), Specialises_1 W x → aeval x h ≠ 0 →
      ∀ T : Finset (FinitePlace F), (∀ v ∉ T, ∃ j, finite_place_coordinate_condition_1 S.ω.Λ v fun l => x (some (.inr (j, l)))) →
        ∑ i, logHeight₁ (x i) ≤ G g * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) +
          G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def number_field_valuation_condition_83 : Prop := ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → growth_duality_valuation_comparison G G'
def number_field_absolute_value_comparison_1 : Prop := ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → alg_size_bound_of_polynomial_root G'
def local_field_condition : Prop := ∀ G G', theta_locus_at 1 G G' → prime_ideal_bound_1 G'
def number_field_valuation_test_1 : Prop := number_field_valuation_hypothesis_2 → ∀ G G', Num_100 G → growth_duality_valuation_comparison G G' → full_locus_witness G'
def growth_duality_valuation_bound : Prop := intermediate_field_of_derivation_constants → ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → local_arithmetic_condition_2 G'
def local_valuation_of_growth_duality : Prop :=
  fiber_difference_membership → theta_embedding_of_point_specialization → ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → prime_ideal_bound_1 G → local_valuation_property G'
def normalized_valuation_condition_2 : Prop := ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → prime_ideal_bound_1 G → normalized_homogeneous_specialization G'
def lifted_polynomial_growth : Prop := ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → prime_ideal_bound_1 G → valuation_transfer_hypothesis G'
def valued_point_condition : Prop := theta_embedding_of_point_specialization → exists_valuation_subgroup → ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → alg_size_bound_of_polynomial_root G → local_valuation_property G →
  normalized_homogeneous_specialization G → valuation_transfer_hypothesis G → integral_coordinate_derivation_witnesses G'
def number_field_specialization_condition_2 : Prop := ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → polynomial_growth_condition_4 G'
def number_field_valuation_condition_17 : Prop := ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → global_valuation_bound_1 G'
def growth_duality_local_valuation_bound : Prop := ∀ G G' G'', theta_locus_at 1 G G' → theta_locus_at 1 G' G'' → GrowthDualityHypotheses G → growth_duality_valuation_comparison G G' →
  full_locus_witness G → local_arithmetic_condition_2 G → local_valuation_property G → integral_coordinate_derivation_witnesses G → polynomial_growth_condition_4 G → global_valuation_bound_1 G →
  extension_degree_and_log_height_bounds G'' (faltings_coset_bound G'')

end Corollaries_1.LogCotangent_1
