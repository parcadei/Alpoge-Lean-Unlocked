module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.curve_open_pair_data

open MvPolynomial

variable {ι : Type*} {B : Type*} [CommRing B]

abbrev polynomial_algebra_2 (ι : Type*) (B : Type*) [CommRing B] := AddMonoidAlgebra B (ι → ℤ)

def exponent_to_int (ι : Type*) : (ι →₀ ℕ) →+ (ι → ℤ) where
  toFun e i := e i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

def polynomial_ring_hom (ι : Type*) (B : Type*) [CommRing B] : MvPolynomial ι B →+* polynomial_algebra_2 ι B :=
  AddMonoidAlgebra.mapDomainRingHom B (exponent_to_int ι)

def supported_on_variables (J : Finset ι) (f : polynomial_algebra_2 ι B) : Prop :=
  ∀ a ∈ f.coeff.support, ∀ i ∉ J, 0 ≤ a i

def is_homogeneous_degree [Fintype ι] (m : ℤ) (f : polynomial_algebra_2 ι B) : Prop :=
  ∀ a ∈ f.coeff.support, ∑ i, a i = m

structure FixedSupportCoefficients {κ : Type*} (n : ℕ) (c : Finset ι → κ → polynomial_algebra_2 ι B) : Prop where
  card_eq : ∀ J, c J ≠ 0 → J.card = n
  supported_on_of_depends_on : ∀ J l, supported_on_variables J (c J l)

def weighted_coefficient_condition [Fintype ι] {κ : Type*} (μ : κ → ℤ)
    (c : Finset ι → κ → polynomial_algebra_2 ι B) : Prop :=
  ∀ J l, is_homogeneous_degree (μ l) (c J l)

def alternating_face_sum [LinearOrder ι] {M : Type*} [AddCommGroup M] (c : Finset ι → M) (J : Finset ι) : M :=
  ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • c (J.erase j)

structure GradedFreeComplex (ι : Type*) (B : Type*) [CommRing B] where
  rank : ℕ → ℕ
  twist : (j : ℕ) → Fin (rank j) → ℤ
  diff : (j : ℕ) → Matrix (Fin (rank j)) (Fin (rank (j + 1))) (MvPolynomial ι B)
  homogeneous : ∀ j k l, diff j k l ≠ 0 →
    ∃ n : ℕ, (n : ℤ) = twist (j + 1) l - twist j k ∧ (diff j k l).IsHomogeneous n
  diff_mul_diff : ∀ j, diff j * diff (j + 1) = 0

namespace GradedFreeComplex

variable (C : GradedFreeComplex ι B)

def graded_boundary (j : ℕ) (c : Finset ι → Fin (C.rank (j + 1)) → polynomial_algebra_2 ι B) :
    Finset ι → Fin (C.rank j) → polynomial_algebra_2 ι B :=
  fun J => ((C.diff j).map (polynomial_ring_hom ι B)).mulVec (c J)

def polynomial_bound_of_radial_contraction (j : ℕ) (m : ℤ) : Fin (C.rank j) → ℤ := fun l => m - C.twist j l

def local_sq_error_cutoff_estimate (j : ℕ) (d : ℤ) : Submodule B (Fin (C.rank j) → MvPolynomial ι B) :=
  Submodule.pi Set.univ fun l =>
    if 0 ≤ d - C.twist j l then homogeneousSubmodule ι B (d - C.twist j l).toNat else ⊥

def stable_under_base_changed_endomorphism {B' : Type*} [CommRing B'] (φ : B →+* B') : GradedFreeComplex ι B' where
  rank := C.rank
  twist := C.twist
  diff j := (C.diff j).map (MvPolynomial.map φ)
  homogeneous j k l h := by
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l (fun h0 => h (by simp [h0]))
    exact ⟨n, hn, hh.map φ⟩
  diff_mul_diff j := by
    rw [← Matrix.map_mul, C.diff_mul_diff, Matrix.map_zero _ (map_zero _)]

def signed_degree_admissible (j : ℕ) (d₀ : ℤ) : Prop :=
  ∀ d, d₀ ≤ d → ∀ v ∈ C.local_sq_error_cutoff_estimate (j + 1) d, (C.diff j).mulVec v = 0 →
    ∃ u, (C.diff (j + 1)).mulVec u = v

abbrev eventually_filtration_succ_eq (d : ℤ) : Type _ :=
  C.local_sq_error_cutoff_estimate 0 d ⧸ (LinearMap.range ((Matrix.mulVecLin (C.diff 0)).restrictScalars B)).comap
    (C.local_sq_error_cutoff_estimate 0 d).subtype

variable [Fintype ι] [LinearOrder ι]

def integer_degree_condition (q n : ℕ) (m : ℤ) : Prop :=
  ∀ (c : Finset ι → Fin (C.rank q) → polynomial_algebra_2 ι B)
    (e : Finset ι → Fin (C.rank (q + 1)) → polynomial_algebra_2 ι B),
    FixedSupportCoefficients n c → weighted_coefficient_condition (C.polynomial_bound_of_radial_contraction q m) c → FixedSupportCoefficients (n + 1) e →
      alternating_face_sum c = C.graded_boundary q e →
      ∃ (b : Finset ι → Fin (C.rank q) → polynomial_algebra_2 ι B)
        (f : Finset ι → Fin (C.rank (q + 1)) → polynomial_algebra_2 ι B),
        FixedSupportCoefficients (n - 1) b ∧ weighted_coefficient_condition (C.polynomial_bound_of_radial_contraction q m) b ∧
        FixedSupportCoefficients n f ∧ weighted_coefficient_condition (C.polynomial_bound_of_radial_contraction (q + 1) m) f ∧
        c = alternating_face_sum b + C.graded_boundary q f

end GradedFreeComplex

open Classical in
def selected_integer_index (i₀ : ι) (a : ι → ℤ) : ι :=
  if h : ∃ i, 0 ≤ a i then h.choose else i₀

def vertex_coefficient_transform [Fintype ι] [LinearOrder ι] {κ : Type*} (vertex : (ι → ℤ) → ι)
    (c : Finset ι → κ → polynomial_algebra_2 ι B) : Finset ι → κ → polynomial_algebra_2 ι B :=
  fun K l => AddMonoidAlgebra.ofCoeff <|
    Finsupp.onFinset (Finset.univ.biUnion fun i => (c (insert i K) l).coeff.support)
      (fun a => if vertex a ∈ K then 0 else
        (-1 : ℤ) ^ (K.filter (· < vertex a)).card • (c (insert (vertex a) K) l).coeff a)
      (by
        intro a ha
        by_cases wed_100 : vertex a ∈ K
        · simp [wed_100] at ha
        · simp only [wed_100, ↓reduceIte] at ha
          exact Finset.mem_biUnion.2 ⟨vertex a, Finset.mem_univ _,
            Finsupp.mem_support_iff.2 fun h0 => ha (by simp [h0])⟩)

end w_arith.AbelianHeights_1.curve_open_pair_data
