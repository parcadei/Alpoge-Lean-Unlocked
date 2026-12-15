import P.FlatUltrafilterModel_M48514

noncomputable section

namespace w_arith.ValuativeSubspaces.dedekind_arithmetic_condition

open IntermediateFieldIndependence_2 IntermediateField Module Set
open scoped NNReal

def pair_family_condition : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (v : Valuation M ℝ≥0), real_valuation_condition_2 F v →
  (∀ (ι : Type) (f : ι → M), (∀ i, f i ≠ 0) → Function.Injective (fun i => v (f i)) → LinearIndependent F f) ∧
    ∀ z, z ≠ 0 → IsAlgebraic F z → v z = 1

def weighted_submodule_criterion : Prop := ∀ (M σ : Type) [Field M] (v : Valuation M ℝ≥0) (q : σ → ℝ≥0), (∀ i, q i ≠ 0) →
  ∃ w : Valuation (MvPolynomial σ M) ℝ≥0, ∀ P, w P = P.support.sup fun α => v (P.coeff α) * α.prod fun i n => q i ^ n

def local_field_comparison_condition : Prop := ∀ (F M σ : Type) [Field F] [Field M] [Algebra F M] (x : σ → M) (q : σ → ℝ≥0),
  AlgebraicIndependent F x → (∀ i, q i ≠ 0) → ∃ v, real_valuation_condition_2 F v ∧ ∀ i, v (x i) = q i

def EventualResidueModel : Prop := ∀ (M : Type) [Field M] (A B : Finset M), ∃ S, A ⊆ S ∧ B ⊆ S ∧ is_algebraic_of_mem_adjoin_1 id S = is_algebraic_of_mem_adjoin_1 id A + is_algebraic_of_mem_adjoin_1 id B

def BoundedArithmeticTheta : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (A B : Finset M), projective_measure_condition F A →
  ∃ c : ℕ, c • is_algebraic_of_mem_adjoin_1 id A - is_algebraic_of_mem_adjoin_1 id B ∈ EffectiveForm_1 F

def local_field_extension_condition_1 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (η : Finset M → ℝ), finset_weight_condition F η →
  (∀ A B S, is_algebraic_of_mem_adjoin_1 id S = is_algebraic_of_mem_adjoin_1 id A + is_algebraic_of_mem_adjoin_1 id B → η S = η A + η B) ∧ ∀ A B, is_algebraic_of_mem_adjoin_1 id B - is_algebraic_of_mem_adjoin_1 id A ∈ EffectiveForm_1 F → η A ≤ η B

def local_scalar_congruence : Prop := field_tower_principle fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s : Finset ι) (w : ι → E),
  AlgebraicIndependent M w → ∀ φ (r : ℕ) (f : Fin r → M) (c : Fin r → MvPolynomial (Option ι) F),
    (∀ l, f l ∈ EquivariantPeriodMap F φ) → ∑ l, MvPolynomial.aeval
      (fun o : Option ι => o.elim (∑ i ∈ s, w i * algebraMap M E (a i)) w) (c l) * algebraMap M E (f l) = 0 →
      ∃ Q : MvPolynomial (Option ι) M, (∀ α, Q.coeff α ∈ EquivariantPeriodMap F (φ - is_algebraic_of_mem_adjoin_1 a s)) ∧
        ∑ l, MvPolynomial.map (algebraMap F M) (c l) * .C (f l) = (.X none - ∑ i ∈ s, .X (some i) * .C (a i)) * Q

def SiegelGeneratorStep : Prop := field_tower_principle fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s : Finset ι) (w : ι → E) (y : E),
  y = ∑ i ∈ s, w i * algebraMap M E (a i) → AlgebraicIndependent M w →
  AlgebraicIndependent F (fun o : Option ι => o.elim y w) → ∀ φ d e, ring_prime_ideal_condition F (EquivariantPeriodMap F (φ - is_algebraic_of_mem_adjoin_1 a s)) d →
    ring_prime_ideal_condition (adjoin F (insert y (range w))) (algebraMap M E '' EquivariantPeriodMap F φ) e → ring_prime_ideal_condition F (EquivariantPeriodMap F φ) (d + e)

def valuation_condition_by_degree (m : ℕ) : Prop := field_tower_principle fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s : Finset ι)
  (W : Fin m × ι → E), AlgebraicIndependent M W → Equ_100 F (field_range_le_of_ratios_generate W a fun _ => s) → ∀ n : ℕ,
    ring_prime_ideal_condition F (EquivariantPeriodMap F (n • is_algebraic_of_mem_adjoin_1 a s)) (finrank_adjoin_le_card_of_galois_labels F (field_range_le_of_ratios_generate W a fun _ => s) * (n + m).choose m)

def valuation_extension_condition_215 (m : ℕ) : Prop := field_tower_principle fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s₀ s : Finset ι)
  (W : Fin (m + 1) × ι → E), AlgebraicIndependent M W → Equ_100 F (field_range_le_of_ratios_generate W a (Fin.cons s₀ fun _ => s)) →
    ∀ (n : ℕ) φ d, φ ≤ n • is_algebraic_of_mem_adjoin_1 a s → ring_prime_ideal_condition F (EquivariantPeriodMap F (φ - is_algebraic_of_mem_adjoin_1 a s₀)) d →
      ring_prime_ideal_condition F (EquivariantPeriodMap F φ) (d + finrank_adjoin_le_card_of_galois_labels F (field_range_le_of_ratios_generate W a (Fin.cons s₀ fun _ => s)) * (n + m).choose m)

def place_uniformity_bound : Prop := ∀ m, valuation_condition_by_degree m → valuation_extension_condition_215 m

def place_compatibility_condition_1 : Prop := valuation_condition_by_degree 0 ∧ ∀ m, valuation_extension_condition_215 m → valuation_condition_by_degree (m + 1)

def Lift : Prop := ∀ (M σ : Type) [Field M], (∃ (E : Type) (_ : Field E) (_ : Algebra M E) (W : σ → E), GeneralPosition_1 M W) ∧
  ∀ (E : Type) [Field E] [Algebra M E] (W W' : σ → E), GeneralPosition_1 M W → GeneralPosition_1 M W' → ∃ τ : E ≃ₐ[M] E, ∀ p, τ (W p) = W' p

def WittPolynomialWitness_1 : Prop := ∀ (F M σ τ : Type) [Field F] [Field M] [Algebra F M] [Fintype σ] [Fintype τ] (z : σ → M)
  (y : τ → M), AlgebraicIndependent F z → (∀ i, IsAlgebraic (adjoin F (range y)) (z i)) →
    Fintype.card σ ≤ Fintype.card τ

def Sub_100 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M],
  ((⊤ : IntermediateField F M).FG → ∃ (m : ℕ) (x : Fin m → M), Equ_100 F x) ∧
    ∀ (m : ℕ) (x y : Fin m → M), Equ_100 F x → AlgebraicIndependent F y → Equ_100 F y

def is_valuation_independent : Prop := field_tower_principle fun F M E _ _ _ _ _ _ _ => ∀ (σ τ : Type) (x : σ → M) (W : τ → E), Equ_100 F x → GeneralPosition_1 M W →
  Equ_100 (adjoin F (range W)) fun i => algebraMap M E (x i)

def CompatibleScaleExtensions : Prop := field_tower_principle fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (m : ℕ) (W : Fin m × ι → E) (a : ι → M)
  (A : Fin m → Finset ι) (j : Fin m), GeneralPosition_1 M W → IsAlgebraic (adjoin F (field_range_le_of_ratios_generate W a A '' {.inr j}ᶜ)) (field_range_le_of_ratios_generate W a A (.inr j)) →
    ∀ i ∈ A j, IsAlgebraic (adjoin F (field_range_le_of_ratios_generate W a A '' {.inr j}ᶜ)) (algebraMap M E (a i))

def IndependentTriple : Prop := field_tower_principle fun F M E _ _ _ _ _ _ _ => ∀ (m : ℕ) (x : Fin m → M) (W : Fin m × M → E)
  (A : Fin m → Finset M), Equ_100 F x → GeneralPosition_1 M W → (∀ j, projective_measure_condition F (A j)) →
    AlgebraicIndependent (adjoin F (range W)) fun j => field_range_le_of_ratios_generate W id A (.inr j)

def Indep : Prop := field_tower_principle fun F M E _ _ _ _ _ _ _ => ∀ (m : ℕ) (x : Fin m → M) (W : Fin m × M → E)
  (A : Fin m → Finset M), Equ_100 F x → GeneralPosition_1 M W → (∀ j, projective_measure_condition F (A j)) → Equ_100 F (field_range_le_of_ratios_generate W id A)

def valuation_extension_hypothesis : Prop := field_tower_principle fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (m : ℕ) (W : Fin m × ι → E) (a : ι → M)
  (A : Fin m → Finset ι) (σ : Equiv.Perm (Fin m)), GeneralPosition_1 M W → finrank_adjoin_le_card_of_galois_labels F (field_range_le_of_ratios_generate W a (A ∘ σ)) = finrank_adjoin_le_card_of_galois_labels F (field_range_le_of_ratios_generate W a A)

def dedekind_ideal_inequality_condition : Prop := field_tower_principle fun F M E _ _ _ _ _ _ _ => ∀ (N : IntermediateField F E),
  (∀ S : Set E, S ⊆ N → adjoin M S = ⊤ → FiniteDimensional N E → BaseChangeCompatibility N (range (algebraMap M E)) (finrank N E)) ∧
    ∀ (S : Set M) (d : ℕ), BaseChangeCompatibility N (Submodule.span N (algebraMap M E '' S) : Set E) d → BaseChangeCompatibility F S d

def intermediate_field_place_condition_2 : Prop := ∀ m n : ℕ, ∃ α : Fin ((n + m).choose m) → Fin m →₀ ℕ, Function.Injective α ∧ ∀ i, ∑ j, α i j ≤ n

def wit_100 : Prop := field_tower_principle fun F M E _ _ _ _ _ _ _ => ∀ (m : ℕ) (W : Fin m × M → E) (A : Finset M), GeneralPosition_1 M W →
  projective_measure_condition F A → Equ_100 F (field_range_le_of_ratios_generate W id fun _ => A) → ∃ c : ℕ, ∀ n : ℕ,
    BaseChangeCompatibility F (EquivariantPeriodMap F ((n + c) • is_algebraic_of_mem_adjoin_1 id A)) (finrank_adjoin_le_card_of_galois_labels F (field_range_le_of_ratios_generate W id fun _ => A) * (n + m).choose m)

def projective_valuation_matrix_condition : Prop := ∀ (F E ι : Type) [Field F] [Field E] [Algebra F E] (a w : ι → E) (s : Finset ι)
  (v : Valuation E ℝ≥0), AlgebraicIndependent F w → (∀ i j, Transcendental F (a i) → IsAlgebraic F⟮a i⟯ (a j)) →
    real_valuation_condition_2 (adjoin F (range w)) v → 1 ⊔ v (∑ i ∈ s, w i * a i) = size (fun i => v (a i)) s

def place_normalization_property : Prop := field_tower_principle fun F M E _ _ _ _ _ _ _ => ∀ (r : ℕ) (x : Fin (r + 1) → M) (S : Set E) (z : Fin r → E),
  Equ_100 F x → AlgebraicIndependent (adjoin F S) z → (∀ j, z j ∈ adjoin M S) → ∀ u u' : M,
    Transcendental (adjoin F (S ∪ range z)) (algebraMap M E u) →
      IsAlgebraic (adjoin F (S ∪ range z))⟮algebraMap M E u⟯ (algebraMap M E u')

def field_tower_coordinate_size_identity : Prop := field_tower_principle fun F M E _ _ _ _ _ _ _ => ∀ (r : ℕ) (x : Fin (r + 1) → M) (W : Fin (r + 1) × M → E)
  (A : Fin (r + 1) → Finset M) (v : Valuation E ℝ≥0), Equ_100 F x → AlgebraicIndependent F (field_range_le_of_ratios_generate W id A) →
    real_valuation_condition_2 (adjoin F (field_range_le_of_ratios_generate W id A '' {.inr 0}ᶜ)) v →
      1 ⊔ v (field_range_le_of_ratios_generate W id A (.inr 0)) = size (fun a => v (algebraMap M E a)) (A 0)

def weighted_log_sum_degree_identity : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t → ∀ (N : IterateUpperBound L t),
  ∀ y ∈ N.1, Transcendental L y → finrank L⟮t⟯ N.1 * mul_volume_ball_le_lintegral_of_circle_average (fun b : AbsoluteValueExtensionPoint L t => Real.log (1 ⊔ b.1 y : ℝ≥0)) =
    L⟮y⟯.relfinrank (N.1.restrictScalars L)

def relfinrank_eq_fixing_subgroup_relindex : Prop := ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [CharZero F] [IsAlgClosed Ω]
  (A B : IntermediateField F Ω), A ≤ B → Algebra.IsAlgebraic A Ω →
    A.relfinrank B = B.fixingSubgroup.relIndex A.fixingSubgroup

def place_degree_bound_1 : Prop := ∀ (G Γ : Type) [Group G] [Group Γ] (ρ : G →* Γ) (H S : Subgroup G), H ≤ S → S.map ρ = ⊤ →
  H.relIndex S = (H.map ρ).index * (H ⊓ ρ.ker).relIndex (S ⊓ ρ.ker)

def matrix_row_condition : Prop := field_tower_principle fun F L Ω _ _ _ _ _ _ _ => IsAlgClosed Ω → ∀ y : Ω, Transcendental L y →
  Algebra.IsAlgebraic L⟮y⟯ Ω → ∀ σ : L ≃ₐ[F] L, ∃ τ : Ω ≃ₐ[F] Ω, τ y = y ∧
    ∀ l, τ (algebraMap L Ω l) = algebraMap L Ω (σ l)

def sta_100 : Prop := field_tower_principle fun F E Ω _ _ _ _ _ _ _ => CharZero F → IsAlgClosed Ω → Algebra.IsAlgebraic E Ω →
  ∃ c : ℕ, ∀ y : E, Transcendental F y → Algebra.IsAlgebraic F⟮y⟯ E → finrank F⟮y⟯ E =
    c * (algebraicClosure F Ω)⟮algebraMap E Ω y⟯.relfinrank (adjoin (algebraicClosure F Ω) (range (algebraMap E Ω)))

def characteristic_radius_condition : Prop := field_tower_principle fun F E Ω _ _ _ _ _ _ _ => CharZero F → IsAlgClosed Ω → Algebra.IsAlgebraic E Ω →
  ∀ t : E, Transcendental F t → FiniteDimensional F⟮t⟯ E → TrivialPolynomialReduction (algebraicClosure F Ω) (algebraMap E Ω t) ∧
    ∀ y : E, Transcendental F y → FiniteDimensional F⟮y⟯ E → (finrank F⟮y⟯ E : ℝ) = finrank F⟮t⟯ E *
      mul_volume_ball_le_lintegral_of_circle_average fun b : AbsoluteValueExtensionPoint (algebraicClosure F Ω) (algebraMap E Ω t) => Real.log (1 ⊔ b.1 (algebraMap E Ω y) : ℝ≥0)

def FiberDegreeBounds : Prop := field_tower_principle fun F M E _ _ _ _ _ _ _ => CharZero F → ∀ (r : ℕ) (x : Fin (r + 1) → M)
  (W : Fin (r + 1) × M → E) (A : Fin r → Finset M), Equ_100 F x → GeneralPosition_1 M W → (∀ j, projective_measure_condition F (A j)) →
    ∃ (η : Finset M → ℝ) (γ : ℝ), finset_weight_condition F η ∧ 0 < γ ∧ ∀ B, projective_measure_condition F B → (finrank_adjoin_le_card_of_galois_labels F (field_range_le_of_ratios_generate W id (Fin.cons B A)) : ℝ) = γ * η B

def SubspaceDegree : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [CharZero F] (r : ℕ) (x : Fin (r + 1) → M),
  Equ_100 F x → ∃ I : (Fin (r + 1) → Finset M) → ℕ, MixedIndexAxioms F I

end w_arith.ValuativeSubspaces.dedekind_arithmetic_condition
