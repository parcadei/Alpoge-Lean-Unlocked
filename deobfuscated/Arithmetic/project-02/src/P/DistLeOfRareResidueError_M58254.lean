import P.IffExistsBoundedBlockData_M40530
import P.FinrankAdjoinLeCardOfGaloisLabels_M69993
import P.ValuationFieldIdentity_M24245
import P.FgAdjoinAndIsTranscendenceBasis_M22873

noncomputable section
namespace w_arith.UniformTestBounds
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L]

def gen (R : Subring K) (s : Set L) : Subring L := Subring.closure (algebraMap K L '' R ∪ s)

instance (R : Subring K) (s : Set L) : Algebra R (gen R s) := (((algebraMap K L).comp R.subtype).codRestrict (gen R s)
  fun a => Subring.subset_closure (.inl ⟨a, a.2, rfl⟩)).toAlgebra

def generated_measure_inclusion {R : Subring K} {s t : Set L} (h : gen R s ≤ gen R t) : gen R s →ₐ[R] gen R t :=
  { Subring.inclusion h with commutes' := fun _ => rfl }

def preserves_product_and_polynomial_of_approx (R : Subring K) (φ : L) : Subring L := (integralClosure (gen R {φ}) L).toSubring

def subring_element_condition (C : Subring L) (x : L) : Prop := x ≠ 0 ∧ x ∈ C ∧ x⁻¹ ∈ C

def UniformSectionFrameBounds (W : ValuationSubring K) (U : ValuationSubring L) : Prop := ∀ a, algebraMap K L a ∈ U ↔ a ∈ W

variable (K) in
def TranslatedFrame (U : ValuationSubring L) (x : L) : Prop := x ∈ U ∧ ∀ a : K, 1 ≤ U.valuation (x - algebraMap K L a)

def exists_bounded_galois_extension (S : Set L) : ValuationSubring L := if h : ∃ U : ValuationSubring L, (U : Set L) = S then h.choose else ⊤

variable (W : ValuationSubring K)

variable (L) in
@[ext] structure ValuationExtensionWithFrame : Type where
  V : ValuationSubring L
  above : UniformSectionFrameBounds W V
  exi_138 : ∃ x, TranslatedFrame K V x

namespace ValuationExtensionWithFrame
variable {W} (V : ValuationExtensionWithFrame L W)

abbrev extended_coordinate_values : Type := ResidueField V.V

def exists_adjoin_lift : W →+* V.V := ((algebraMap K L).comp W.subtype).codRestrict V.V fun a => (V.above a).2 a.2

instance : IsLocalHom V.exists_adjoin_lift := ⟨fun a h => by
  obtain ⟨u, hu⟩ := h.exists_right_inv
  have e : algebraMap K L a * u = 1 := congrArg Subtype.val hu
  have a0 : (a : K) ≠ 0 := fun z => by simp [z] at e
  have : algebraMap K L (a : K)⁻¹ ∈ V.V := by rw [map_inv₀, ← eq_inv_of_mul_eq_one_right e]; exact u.2
  exact .of_mul_eq_one ⟨_, (V.above _).1 this⟩ (Subtype.ext (mul_inv_cancel₀ a0))⟩

instance : Algebra (ResidueField W) V.extended_coordinate_values := (ResidueField.map V.exists_adjoin_lift).toAlgebra

def dist_le_of_rare_residue_error (x : L) : V.extended_coordinate_values := if h : x ∈ V.V then residue V.V ⟨x, h⟩ else 0

def g : ℤ := prime_matrix_condition_of_siegel_geometry (ResidueField W) V.extended_coordinate_values

end ValuationExtensionWithFrame

variable (L) in
abbrev PolynomialIdentityWitness : Type := Σ V : ValuationExtensionWithFrame L W, PadicComplexValuation (ResidueField W) V.extended_coordinate_values

def exists_bounded_irreducible_cover (f : L) : Set (ValuationExtensionWithFrame L W) := {V | TranslatedFrame K V.V f}

def exists_etale_factorization_1 (Q : PadicComplexValuation K L) : ValuationSubring L := exists_bounded_galois_extension {x | Q.1 x ≤ 1 ∧ Q.ev x ∈ W}

def exists_column_choice_for_det_product (f : L) (U : ValuationSubring L) : Subring L := Subring.closure {x | ∃ φ ∈ ({f, f⁻¹} : Set L), φ ∈ U ∧
  ∃ s ∈ preserves_product_and_polynomial_of_approx W.toSubring φ, U.valuation s = 1 ∧ s * x ∈ preserves_product_and_polynomial_of_approx W.toSubring φ}

variable {W}

def PolynomialIdentityWitness.ring (b : PolynomialIdentityWitness L W) : ValuationSubring L := exists_bounded_galois_extension {x | x ∈ b.1.V ∧ b.2.1 (b.1.dist_le_of_rare_residue_error x) ≤ 1}

def PolynomialIdentityWitness.exists_column_choice_for_det_product (b : PolynomialIdentityWitness L W) (f : L) : Subring L := UniformTestBounds.exists_column_choice_for_det_product W f b.ring

variable (W) in
structure TranscendentalPlaceData (f : L) {m : ℕ} (Q : Fin m → PadicComplexValuation K L) : Type where
  N : Finset (PolynomialIdentityWitness L W)
  sum_abs_log_finite_places_le : Fin m → PolynomialIdentityWitness L W
  tr : Transcendental K f
  on : ∀ b ∈ N, b.1 ∈ exists_bounded_irreducible_cover W f
  coordinate_mem : ∀ j, (sum_abs_log_finite_places_le j).1 ∈ exists_bounded_irreducible_cover W f
  pair : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ b'.exists_column_choice_for_det_product f = b.exists_column_choice_for_det_product f
  off : ∀ j, sum_abs_log_finite_places_le j ∉ N
  inj : Function.Injective sum_abs_log_finite_places_le
  centre : ∀ j, (sum_abs_log_finite_places_le j).exists_column_choice_for_det_product f = exists_column_choice_for_det_product W f (exists_etale_factorization_1 W (Q j))
  count : 2 * (prime_matrix_condition_of_siegel_geometry K L : ℤ) - 2 ≤ ∑ᶠ V ∈ exists_bounded_irreducible_cover W f, (2 * V.g - 2) + N.card

namespace TranscendentalPlaceData
variable {f : L} {m : ℕ} {Q : Fin m → PadicComplexValuation K L} (ν : TranscendentalPlaceData W f Q)

def filtration_data_of_injective_cast (V : ValuationExtensionWithFrame L W) : ℤ := (ν.N.filter fun b => b.1 = V).card

def exi_118 (V : ValuationExtensionWithFrame L W) : ℤ := ν.filtration_data_of_injective_cast V + (Finset.univ.filter fun j => (ν.sum_abs_log_finite_places_le j).1 = V).card

def ValuationPatchCover : Prop := ∀ V ∈ exists_bounded_irreducible_cover W f, 0 < 2 * V.g - 2 + ν.exi_118 V

def IsMeromorphicUnitAtCusp : Prop := (∀ b, b ∈ ν.N ∨ b ∈ Set.range ν.sum_abs_log_finite_places_le → ∃ a : K, W.valuation a = 1 ∧
  b.2.valuation_pow_degree_le_of_total_degree_le (b.1.dist_le_of_rare_residue_error (f - algebraMap K L a)) = 1) ∧ ∀ b : PolynomialIdentityWitness L W, b.1 ∈ exists_bounded_irreducible_cover W f → |b.2.valuation_pow_degree_le_of_total_degree_le (b.1.dist_le_of_rare_residue_error f)| ≤ 1

end TranscendentalPlaceData

variable (W) in
structure ResidueDerivationData_1 (f : L) : Type where
  t : Subring L → L
  D : Isr_100 K L
  E : ∀ V : ValuationExtensionWithFrame L W, Isr_100 (ResidueField W) V.extended_coordinate_values
  unit : ∀ b : PolynomialIdentityWitness L W, b.1 ∈ exists_bounded_irreducible_cover W f → b.1.V.valuation (t (b.exists_column_choice_for_det_product f)) = 1
  tangent_finrank_eq_trdeg_of_adjoin_eq_top : ∀ Q, D Q = -Q.valuation_pow_degree_le_of_total_degree_le (t (exists_column_choice_for_det_product W f (exists_etale_factorization_1 W Q)))
  closed : ∀ b : PolynomialIdentityWitness L W, b.1 ∈ exists_bounded_irreducible_cover W f → E b.1 b.2 = -b.2.valuation_pow_degree_le_of_total_degree_le (b.1.dist_le_of_rare_residue_error (t (b.exists_column_choice_for_det_product f)))

def ResidueDerivationData_1.extension_values_compatible {f : L} (c : ResidueDerivationData_1 W f) (y : ∀ V : ValuationExtensionWithFrame L W, V.extended_coordinate_values) : Prop := (∀ V ∈ exists_bounded_irreducible_cover W f, y V ∈ galois_double_theta_translate (c.E V)) ∧
  ∀ b b' : PolynomialIdentityWitness L W, b.1 ∈ exists_bounded_irreducible_cover W f → b'.1 ∈ exists_bounded_irreducible_cover W f → b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f →
    b.2.ev (y b.1 / b.1.dist_le_of_rare_residue_error (c.t (b.exists_column_choice_for_det_product f))) = b'.2.ev (y b'.1 / b'.1.dist_le_of_rare_residue_error (c.t (b'.exists_column_choice_for_det_product f)))

def deriv_coordinate_ratio (G : K[X][Y]) : K[X][Y] := G.sum fun n a => monomial n (derivative a)

def fde_100 (G : K[X][Y]) : K[X][Y] := deriv_coordinate_ratio (deriv_coordinate_ratio G) * derivative (derivative G) - deriv_coordinate_ratio (derivative G) ^ 2

variable (K L) in
structure AnalyticLocalSection (m : ℕ) : Type where
  φ : L
  z : L
  G : K[X][Y]
  h : K[X][Y]
  sum_abs_log_finite_places_le : Option (Fin m)

namespace AnalyticLocalSection
variable {m : ℕ} (c : AnalyticLocalSection K L m) (R : Subring K) (Q : Fin m → PadicComplexValuation K L)

def val (p : K[X][Y]) : L := aevalAeval c.φ c.z p

abbrev ring : Subring L := gen R {c.φ, c.z, (c.val c.h)⁻¹}

def alg_hom_eq_of_separable_pow : L := c.sum_abs_log_finite_places_le.elim 1 fun j => c.φ - algebraMap K L ((Q j).ev c.φ)

def log_abs_eq_neg_weight_mul_ord (d : Derivation K L L) : L := d c.φ / (c.val (derivative c.G) * c.alg_hom_eq_of_separable_pow Q)

structure Num_100 : Prop where
  tr : Transcendental K c.φ
  monic : c.G.Monic
  degree : c.G.natDegree = finrank K⟮c.φ⟯ L
  root : c.val c.G = 0
  top : K⟮c.φ, c.z⟯ = ⊤
  coeff : ∀ i j, (c.G.coeff i).coeff j ∈ R ∧ (c.h.coeff i).coeff j ∈ R
  ne : c.val c.h ≠ 0
  nodal : ∃ p ∈ ({deriv_coordinate_ratio c.G, derivative c.G, fde_100 c.G} : Set K[X][Y]), subring_element_condition (c.ring R) (c.val p)
  off : ∀ j, c.sum_abs_log_finite_places_le ≠ some j → 1 < (Q j).1 c.φ ∨ (Q j).1 (c.val c.h) < 1
  point : ∀ j, c.sum_abs_log_finite_places_le = some j → subring_element_condition (c.ring R) (c.val (derivative c.G)) ∧
    (∀ y ∈ ({c.φ, c.z, (c.val c.h)⁻¹} : Set L), (Q j).1 y ≤ 1 ∧ (Q j).ev y ∈ R) ∧
    (c.z - algebraMap K L ((Q j).ev c.z)) / c.alg_hom_eq_of_separable_pow Q ∈ c.ring R

def FiberwisePrimePresentation : Prop := ∃ α ∈ c.ring R, ∃ β ∈ c.ring R, α * c.val (deriv_coordinate_ratio c.G) + β * c.val (derivative c.G) = 1

end AnalyticLocalSection

def bounded_adjoin_representation (R : Subring K) {n : ℕ} (e : Fin n → L) (y : L) : Prop := ∃ a : Fin n → K, (∀ i, a i ∈ R) ∧ y = ∑ i, a i • e i

def polynomial_valuation_condition_at_pair (φ y : L) (p : K[X]) : Prop := (Algebra.trace K⟮φ⟯ L y : L) = aeval φ p

variable (K L) in
structure ApproximateRootTranslations (m : ℕ) : Type where
  n : ℕ
  e : Fin n → L
  f : L
  η : L
  exists_curve_derivation_bound : Bool → Finset (AnalyticLocalSection K L m)

namespace ApproximateRootTranslations
variable {m : ℕ} (Δ : ApproximateRootTranslations K L m) (R : Subring K) (Q : Fin m → PadicComplexValuation K L)

def φ (b : Bool) : L := if b then Δ.f⁻¹ else Δ.f

def u (b : Bool) : L := if b then Δ.η * Δ.f ^ 2 else Δ.η

abbrev ring (b : Bool) : Subring L := gen R (Set.range fun i => Δ.e i / Δ.u b)

structure Num_100 (d : Derivation K L L) (k : ℕ) : Prop where
  tr : Transcendental K Δ.f
  indep : LinearIndependent K Δ.e
  span : ∀ C, frame_valuation_condition_1 d C → Submodule.span K (Set.range Δ.e) = galois_double_theta_translate (k • (C + ∑ j, field_range_le_of_ratios_generate (Q j)))
  mem : ∀ b, bounded_adjoin_representation R Δ.e (Δ.u b) ∧ Δ.φ b ∈ Δ.ring R b
  integral : ∀ b i, Δ.e i / Δ.u b ∈ preserves_product_and_polynomial_of_approx R (Δ.φ b)
  normal : ∀ b, preserves_product_and_polynomial_of_approx (⊤ : Subring K) (Δ.φ b) ≤ Δ.ring ⊤ b
  exists_chart_for_parameter_fiber : ∀ b, ∀ c ∈ Δ.exists_curve_derivation_bound b, c.φ = Δ.φ b ∧ c.Num_100 R Q ∧ c.z ∈ Δ.ring R b ∧ (∀ i, Δ.e i / Δ.u b ∈ c.ring R) ∧
    subring_element_condition (c.ring R) (Δ.u b / c.log_abs_eq_neg_weight_mul_ord Q d ^ k)
  cover : ∀ b, ∃ β : AnalyticLocalSection K L m → L, (∀ c, β c ∈ Δ.ring R b) ∧ ∑ c ∈ Δ.exists_curve_derivation_bound b, β c * c.val c.h = 1
  discr : ∀ b, ∃ (β : Fin (finrank K⟮Δ.φ b⟯ L) → L) (p : Matrix _ _ K[X]) (i : ℕ), (∀ a, β a ∈ Δ.ring R b) ∧
    (∀ a a', polynomial_valuation_condition_at_pair (Δ.φ b) (β a * β a') (p a a')) ∧ subring_element_condition R (p.det.coeff i)
  dual : ∃ (γ : Fin Δ.n → L) (p : Fin Δ.n → Fin Δ.n → K[X]) (i : Fin Δ.n → ℕ), (∀ a, γ a ∈ Δ.ring R false) ∧
    (∀ a a', polynomial_valuation_condition_at_pair Δ.f (Δ.e a / Δ.η * γ a') (p a a')) ∧ subring_element_condition R (Matrix.of fun a a' => (p a a').coeff (i a')).det

end ApproximateRootTranslations

def hypersurface_of_finite_trdeg {F ι : Type} [Field F] (ρ : ι → F) (j : ι) : Subring F :=
  Subring.closure (Set.range (Rat.cast : ℚ → F) ∪ Set.range fun i => ρ i / ρ j)

structure PolynomialReconstructionConditions {m : ℕ} (Q : Fin m → PadicComplexValuation K L) (d : Derivation K L L) (k : ℕ) : Type where
  n : ℕ
  ρ : Fin n → K
  J : Finset (Fin n)
  Δ : Fin n → ApproximateRootTranslations K L m
  r : Fin n → K
  ne : ∀ j ∈ J, ρ j ≠ 0 ∧ r j ≠ 0
  cover : ∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → ∃ j ∈ J, hypersurface_of_finite_trdeg ρ j ≤ W.toSubring
  good : ∀ j ∈ J, (Δ j).Num_100 (hypersurface_of_finite_trdeg ρ j) Q d k
  glue : ∀ j ∈ J, ∀ j' ∈ J, r j' / r j ∈ hypersurface_of_finite_trdeg ρ j ∧
    (∀ i, bounded_adjoin_representation (hypersurface_of_finite_trdeg ρ j) (Δ j).e ((r j' / r j) • (Δ j').e i)) ∧
      ∀ b, bounded_adjoin_representation (hypersurface_of_finite_trdeg ρ j) (Δ j).e ((r j' / r j) • (Δ j').u b)

end w_arith.UniformTestBounds
