module
public import P.FgAdjoinAndIsTranscendenceBasis_M38282

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open Module IntermediateField Finset

def semilinear_degree_transfer {R : Type} [CommRing R] [Algebra ℚ R] (δ : R → R) (f : R) : PowerSeries R :=
  PowerSeries.mk fun m => ((m.factorial : ℚ)⁻¹) • (fun g => δ g + f * g)^[m] 1

def polynomial_differential_1 {E M : Type} [CommRing E] [Fintype M] (D : M → E → E) (p : MvPolynomial M E) : MvPolynomial M E :=
  ∑ i, MvPolynomial.X i * ∑ β ∈ p.support, MvPolynomial.monomial β (D i (p.coeff β))

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {ι : Type} [DecidableEq ι]

structure GermEmbedding (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)) : Type 1 where
  E : Type
  [field : Field E]
  [charZero : CharZero E]
  [algebra : Algebra k E]
  [algebra' : Algebra P.L E]
  [tower_1 : IsScalarTower k P.L E]
  y : K →ₐ[k] E
  independent : ∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → LinearIndependent P.L (y ∘ f)
  adjoin_eq : adjoin P.L (Set.range y) = ⊤
  pd : 𝓑.sta_100 ⊕ ι → Derivation k E E
  pd_algebra_map : ∀ j c, pd j (algebraMap P.L E c) = algebraMap P.L E (P.pd j c)
  partial_y_eq_zero : ∀ j f, pd j (y f) = 0

attribute [instance] GermEmbedding.field GermEmbedding.charZero GermEmbedding.algebra GermEmbedding.algebra' GermEmbedding.tower_1

variable {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)} (Y : GermEmbedding P)

def GermEmbedding.exists_bounded_homogeneous_reduction (p : 𝓑.sta_100 ⊕ ι) : Y.E := Y.y 𝓑.t - algebraMap P.L Y.E (P.x p 𝓑.t)

def GermEmbedding.kernel (p : 𝓑.sta_100 ⊕ ι) : Y.E := (∑ l, P.x p (𝓑.dual l) • Y.y (𝓑.ω l)) / Y.exists_bounded_homogeneous_reduction p

def derivation_embedding_entry (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)) (i : ι) (j : 𝓑.sta_100) : P.L :=
  ∑ a, exi_110 P (.inr i) a * exists_integral_curve_on_compact P a (P.x (.inl j) 𝓑.t)

def GermEmbedding.coordinate_pow_mem_of_homogeneous_system (i : ι) (n : ℕ) : Y.E :=
  ((n.factorial : ℚ)⁻¹) • (Y.pd (.inr i))^[n] (Y.kernel (.inr i) - ∑ j, derivation_embedding_entry P i j • Y.kernel (.inl j))

def GermEmbedding.indexed_polynomial_series {M : Type} [Fintype M] (p : M → ι) : PowerSeries (MvPolynomial M Y.E) :=
  semilinear_degree_transfer (polynomial_differential_1 fun i g => ∑ j, derivation_embedding_entry P (p i) j • Y.pd (.inl j) g)
    (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.coordinate_pow_mem_of_homogeneous_system (p i) 0))

structure MarkedSubalgebraFamily : Type 1 where
  Λ : Type
  O : Λ → Subalgebra P.L Y.E
  pt : 𝓑.sta_100 ⊕ ι ↪ Λ
  inf : Λ
  coordinate_map_ne_zero : ∀ p, pt p ≠ inf
  const : ∀ f, (∀ l, f ∈ O l) → ∃ c, algebraMap P.L Y.E c = f
  der_100 : ∀ j l, ∀ f ∈ O l, Y.pd j f ∈ O l
  adjoin_mem : ∀ p l, l ≠ pt p → l ≠ inf → Y.kernel p ∈ O l
  kernel_sub_inv_mem : ∀ p, Y.kernel p - (Y.exists_bounded_homogeneous_reduction p)⁻¹ ∈ O (pt p)
  sum_mem_iff_reduction_eq_zero : ∀ r : 𝓑.sta_100 ⊕ ι →₀ P.L, (r.sum fun p c => c • Y.kernel p) ∈ O inf ↔ (r.sum fun p c => c • exi_110 P p) = 0
  inf_split : ∀ (r : 𝓑.sta_100 ⊕ ι →₀ P.L) (h : Y.E), (∀ l, l ≠ inf → h ∈ O l) →
    (r.sum fun p c => c • Y.kernel p) + h ∈ O inf → ∃ c, algebraMap P.L Y.E c = h
  exists_etale_chart_auxiliary : ∀ p, O (pt p) →ₐ[P.L] PowerSeries P.L
  homogeneous_reduction_ne_zero_1 : ∀ p, Y.exists_bounded_homogeneous_reduction p ≠ 0
  coord_mem_local_ring : ∀ p, Y.exists_bounded_homogeneous_reduction p ∈ O (pt p)
  inv_mem : ∀ p p', p ≠ p' → (Y.exists_bounded_homogeneous_reduction p')⁻¹ ∈ O (pt p)
  lagrange_basis_coeff_mem : ∀ p l, Y.y (𝓑.ω l) ∈ O (pt p)
  prime_series_eq_x : ∀ p, exists_etale_chart_auxiliary p ⟨_, coord_mem_local_ring p⟩ = PowerSeries.X
  power_series_coeff_eq : ∀ p l n, PowerSeries.coeff n (exists_etale_chart_auxiliary p ⟨_, lagrange_basis_coeff_mem p l⟩) =
    ((n.factorial : ℚ)⁻¹) • P.x p (𝓑.D^[n] (𝓑.ω l))
  div_mem : ∀ p f, PowerSeries.constantCoeff (exists_etale_chart_auxiliary p f) = 0 → (f : Y.E) / Y.exists_bounded_homogeneous_reduction p ∈ O (pt p)

open Classical in
def MarkedSubalgebraFamily.coeff {Y : GermEmbedding P} (𝒪 : MarkedSubalgebraFamily Y) (p : 𝓑.sta_100 ⊕ ι) (n : ℕ) (f : Y.E) : P.L :=
  if h : f ∈ 𝒪.O (𝒪.pt p) then PowerSeries.coeff n (𝒪.exists_etale_chart_auxiliary p ⟨f, h⟩) else 0

def GermEmbedding.indexed_field_coefficient (l : ι) (n : ℕ) (i : ι) : Y.E :=
  Y.coordinate_pow_mem_of_homogeneous_system l n - if l = i then (Y.exists_bounded_homogeneous_reduction (.inr i))⁻¹ ^ (n + 1) else 0

structure DifferentialMatrixModel (e : ℕ) where
  O : Subalgebra P.L Y.E
  mat : O →ₐ[P.L] Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) P.L
  der_100 : ∀ j, ∀ f ∈ O, Y.pd j f ∈ O
  matrix_entry_eq : ∀ j (f : O), mat ⟨_, der_100 j f f.2⟩ = (mat f).map (P.pd j)
  adjoin_mem : ∀ p, Y.kernel p ∈ O
  adjoin_matrix_mem : ∀ p a b, mat ⟨_, adjoin_mem p⟩ a b ∈ P.fg_adjoin_and_is_transcendence_basis {p}
  matrix_eq_1 : ∀ p, (mat ⟨_, adjoin_mem p⟩).trace = ((e : P.L) - P.x p 𝓑.t)⁻¹

open Classical in
def DifferentialMatrixModel.exists_local_integral_matrix {Y : GermEmbedding P} {e : ℕ} (Φ : DifferentialMatrixModel Y e) (f : Y.E) : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) P.L :=
  if h : f ∈ Φ.O then Φ.mat ⟨f, h⟩ else 0

def GermEmbedding.weighted_moment_condition {M : Type} [Fintype M] (p : M → ι) (κ : PowerSeries (MvPolynomial M P.L))
    (γ : M → ℕ → PowerSeries (MvPolynomial M P.L)) : Prop :=
  (∀ l n, PowerSeries.X ^ (n + 1) ∣ γ l n) ∧ ∀ m β, (PowerSeries.coeff m (Y.indexed_polynomial_series p)).coeff β =
    algebraMap P.L Y.E ((PowerSeries.coeff m κ).coeff β) +
      ∑ l, ∑ n ∈ range m, (PowerSeries.coeff m (γ l n)).coeff β • Y.coordinate_pow_mem_of_homogeneous_system (p l) n
end Defs

def ResidueActionInvariance : Prop := ∀ (R : Type) [CommRing R] [Algebra ℚ R] (δ : Derivation ℚ R R),
  (∀ f g, semilinear_degree_transfer δ (f + g) = semilinear_degree_transfer δ f * semilinear_degree_transfer δ g) ∧ (∀ f, δ f = 0 → semilinear_degree_transfer δ f = parameter_series f) ∧
  (∀ f z m, δ z = f * z → z * PowerSeries.coeff m (semilinear_degree_transfer δ f) = ((m.factorial : ℚ)⁻¹) • δ^[m] z) ∧
  ∀ (R₀ ι : Type) [CommRing R₀] [Algebra ℚ R₀] [Fintype ι] [DecidableEq ι] (δ₀ : Derivation ℚ R₀ R₀)
    (Φ : R →+* Matrix ι ι R₀), (∀ g, Φ (δ g) = (Φ g).map δ₀) → ∀ f,
      (Matrix.of fun a b => PowerSeries.mk fun m => Φ (PowerSeries.coeff m (semilinear_degree_transfer δ f)) a b).det =
        semilinear_degree_transfer δ₀ (Φ f).trace

def derivation_series_base_change : Prop := ∀ (E M : Type) [CommRing E] [Algebra ℚ E] [Fintype M] (D : M → Derivation ℚ E E),
  (∃ δ : Derivation ℚ (MvPolynomial M E) (MvPolynomial M E), ∀ p, δ p = polynomial_differential_1 (fun i => D i) p) ∧
  ∀ (E' : Type) [CommRing E'] [Algebra ℚ E'] (D' : M → Derivation ℚ E' E') (φ : E →+* E'),
    (∀ i g, D' i (φ g) = φ (D i g)) → ∀ f m,
      PowerSeries.coeff m (semilinear_degree_transfer (polynomial_differential_1 fun i => D' i) (MvPolynomial.map φ f)) =
        MvPolynomial.map φ (PowerSeries.coeff m (semilinear_degree_transfer (polynomial_differential_1 fun i => D i) f))

def field_of_definition_condition_1 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : Med_100 k K) (ι : Type)
  [DecidableEq ι] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)) (Y : GermEmbedding P), Nonempty (MarkedSubalgebraFamily Y)

def ideal_norm_condition_7 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : Med_100 k K) (ι : Type)
  [DecidableEq ι] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)) (Y : GermEmbedding P) (e : ℕ), Nonempty (DifferentialMatrixModel Y e)

def extension_polynomial_condition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : Med_100 k K)
  (ι : Type) [DecidableEq ι] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)) (Y : GermEmbedding P) (𝒪 : MarkedSubalgebraFamily Y),
    (∀ l n i, Y.indexed_field_coefficient l n i ∈ 𝒪.O (𝒪.pt (.inr i))) ∧
    (∀ l n v, v ∉ Set.range 𝒪.pt → Y.coordinate_pow_mem_of_homogeneous_system l n ∈ 𝒪.O v) ∧
    (∀ l j, Y.coordinate_pow_mem_of_homogeneous_system l 0 + derivation_embedding_entry P l j • (Y.exists_bounded_homogeneous_reduction (.inl j))⁻¹ ∈ 𝒪.O (𝒪.pt (.inl j))) ∧
    ∀ (I : Finset ι) (m : ℕ) (f : Y.E), (∀ v, v ∉ Set.range 𝒪.pt → f ∈ 𝒪.O v) →
      (∀ j, Y.exists_bounded_homogeneous_reduction (.inl j) * f ∈ 𝒪.O (𝒪.pt (.inl j))) → (∀ i ∉ I, f ∈ 𝒪.O (𝒪.pt (.inr i))) →
      (∀ i ∈ I, Y.exists_bounded_homogeneous_reduction (.inr i) ^ m * f ∈ 𝒪.O (𝒪.pt (.inr i))) → ∃ c : P.L, f = algebraMap P.L Y.E c +
        ∑ i ∈ I, ∑ n ∈ range m, 𝒪.coeff (.inr i) (m - 1 - n) (Y.exists_bounded_homogeneous_reduction (.inr i) ^ m * f) • Y.coordinate_pow_mem_of_homogeneous_system i n

def indexed_series_parameter_factorization : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : Med_100 k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)) (Y : GermEmbedding P) (𝒪 : MarkedSubalgebraFamily Y) (p : M ↪ ι),
    (∀ m β v, (∀ j, v ≠ 𝒪.pt (.inl j)) → (∀ i, v ≠ 𝒪.pt (.inr (p i))) →
      (PowerSeries.coeff m (Y.indexed_polynomial_series p)).coeff β ∈ 𝒪.O v) ∧
    (∀ m β j, Y.exists_bounded_homogeneous_reduction (.inl j) * (PowerSeries.coeff m (Y.indexed_polynomial_series p)).coeff β ∈ 𝒪.O (𝒪.pt (.inl j))) ∧
    ∀ i, ∃ χ : PowerSeries (MvPolynomial M Y.E), (∀ m β, (PowerSeries.coeff m χ).coeff β ∈ 𝒪.O (𝒪.pt (.inr (p i)))) ∧
      Y.indexed_polynomial_series p = parameter_series (MvPolynomial.X i * MvPolynomial.C (Y.exists_bounded_homogeneous_reduction (.inr (p i)))⁻¹) * χ

def power_series_congruence_witness_spec : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : Med_100 k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)) (Y : GermEmbedding P) (𝒪 : MarkedSubalgebraFamily Y) (p : M ↪ ι),
    ∃ κ γ χ, Y.weighted_moment_condition p κ γ ∧ PowerSeriesCongruences MvPolynomial.X
      (fun l n i j => MvPolynomial.C (𝒪.coeff (.inr (p i)) j (Y.indexed_field_coefficient (p l) n (p i)))) κ γ χ

def field_polynomial_specialization : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : Med_100 k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)) (Y : GermEmbedding P) (e : ℕ) (Φ : DifferentialMatrixModel Y e)
  (p : M ↪ ι) (κ : PowerSeries (MvPolynomial M P.L)) (γ : M → ℕ → PowerSeries (MvPolynomial M P.L)),
    Y.weighted_moment_condition p κ γ → ∀ n : ℕ, PowerSeries.X ^ n ∣ PowerSeries.C (MvPolynomial.C (exists_local_derivation P e)) *
        (κ • (1 : Matrix _ _ _) + ∑ l, ∑ j ∈ range n,
          γ l j • (Φ.exists_local_integral_matrix (Y.coordinate_pow_mem_of_homogeneous_system (p l) j)).map fun a => PowerSeries.C (MvPolynomial.C a)).det -
      parameter_series (∑ i, MvPolynomial.C ((e : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹ * MvPolynomial.X i) * deformation_series P p (exists_local_derivation P e)

def intermediate_field_polynomial_condition_98 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : Med_100 k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)) (Y : GermEmbedding P)
  (p : M ↪ ι),
    (∀ 𝒪 : MarkedSubalgebraFamily Y, ∃ Γ, ∀ S, LogDerivativeFiltration P p Γ S → ∀ (l : M) (n : ℕ) (i : M) (j : ℕ),
      𝒪.coeff (.inr (p i)) j (Y.indexed_field_coefficient (p l) n (p i)) ∈ S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 3) ∧
    ∀ (e : ℕ) (Φ : DifferentialMatrixModel Y e), ∃ Γ, ∀ S, LogDerivativeFiltration P p Γ S → ∀ (l : M) (n : ℕ) a b,
      Φ.exists_local_integral_matrix (Y.coordinate_pow_mem_of_homogeneous_system (p l) n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 3

def intermediate_field_evaluation_condition_1 : Prop := det_derivation_eq_trace_mul_det → ResidueActionInvariance
def mv_polynomial_extension_condition : Prop := reduced_period_basis_and_differential_laws → absolute_value_valuation_compatibility_13 → extension_polynomial_condition
def intermediate_field_polynomial_relation_7 : Prop := ResidueActionInvariance → derivation_series_base_change → extension_polynomial_condition → indexed_series_parameter_factorization
def intermediate_polynomial_condition_28 : Prop := extension_polynomial_condition → indexed_series_parameter_factorization → power_series_congruence_witness_spec
def intermediate_field_polynomial_condition_2 : Prop := ResidueActionInvariance → derivation_series_base_change → field_polynomial_specialization
def relative_polynomial_height_condition : Prop :=
  invariant_set_absolute_valuation_condition → field_of_definition_condition_1 → ideal_norm_condition_7 → power_series_congruence_witness_spec → field_polynomial_specialization → intermediate_field_polynomial_condition_98 → derivation_embedding_coefficient_membership

end Corollaries_1.Curves_1
