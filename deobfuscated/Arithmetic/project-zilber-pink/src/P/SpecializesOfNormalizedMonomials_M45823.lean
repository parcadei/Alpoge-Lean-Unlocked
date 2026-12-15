import P.IsIntegralOfPrimeLocalTests_M87807
import P.IsDependentOverSetMono_M79974
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PolynomialMethods.M.PolynomialAlgebras
open MvPolynomial Set Function finite_scale_index.exists_large_orbit_image_subset
variable {k R κ : Type} [Field k] [CommRing R] [Algebra k R] {O : Subring k}

section
open AckermannBounds_1 NumberFieldPolynomials_5
open Fintype (card)
variable {B b : ℕ} (o : ContainsSpecialLinear_1 B)
variable (O b) in
def bounded_block_product_decomposition : Prop := ∀ (σ ν : Type) [Fintype σ] [Fintype ν] (M : ν → MvPolynomial σ O), card σ ≤ b → card ν ≤ b →
  (∀ l, ZeroFreePolydisc b (map O.subtype (M l))) → ∀ (x : ν → MvPolynomial σ k) (c : MvPolynomial σ O),
    ∑ l, map O.subtype (M l) * x l = map O.subtype c → ∃ y : ν → _, ∑ l, M l * y l = c
include o
theorem specializes_of_normalized_monomials (j : ℕ) {i : ℕ} (h : i ≤ 16384 := by omega) : exists_uniform_valuation_bound_of_is_algebraic^[i] (A j B) ≤ A (j + 1) B :=
  (special_linear_small_rank (exi_138 o) h).trans (iterate_bound_add.trans (by rw [add_comm])).le
theorem zero_free_polydisc_option_of_coeff {q : Polynomial (MvPolynomial κ k)} (d : q.natDegree ≤ B) (p : ∀ i, ZeroFreePolydisc B (q.coeff i)) :
    ZeroFreePolydisc (A 1 B) ((optionEquivLeft k κ).symm q) := by
  have c := fun a => optionEquivLeft_coeff_some_coeff_none k κ a ((optionEquivLeft k κ).symm q)
  simp only [AlgEquiv.apply_symm_apply] at c
  refine ⟨Finset.sup_le fun a u => ?_, fun a => c a ▸ is_dependent_over_set_mono_1 ((p _).2 _) (polynomial_sum_range_bound le_rfl)⟩
  have n := (c a).trans_ne (mem_support_iff.1 u)
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) fun _ _ _ => rfl]
  exact ad (j := 0) o ((Polynomial.le_natDegree_of_ne_zero fun z => n (by rw [z, coeff_zero_mem_weight_filtration])).trans d)
    ((le_totalDegree (mem_support_iff.2 n)).trans (p _).1)
variable [Fintype κ] (n : card κ ≤ B)
include n
theorem period_mul_vec_eq_zero {q : Polynomial (MvPolynomial κ k)} (d : q.natDegree ≤ B) (p : ∀ i, ZeroFreePolydisc B (q.coeff i)) (i : ℕ) :
    ZeroFreePolydisc (A 1 B) (q.derivative.coeff i) := by
  rw [Polynomial.coeff_derivative]
  by_cases l : i + 1 ≤ B
  · rw [show (i + 1 : MvPolynomial κ k) = C (((i + 1 : ℕ) : ℤ) : k) by simp]
    exact closed_projective_embedding_mono (zero_free_polydisc_mul_1 n (p _) (germ_bound_const (exists_int_eq_coordinate (by rw [Nat.abs_cast]; exact Int.ofNat_le.2 l) (by omega)))
      (algebraic_relation_of_cofinite_specializations (j := 0) o (by omega))) (specializes_of_normalized_monomials o 0)
  · have z := Polynomial.coeff_eq_zero_of_natDegree_lt (d.trans_lt (not_le.1 l))
    rw [z, zero_mul, ← z]
    exact closed_projective_embedding_mono (p _) (polynomial_sum_range_bound le_rfl)
theorem bounded_linear_binomial (z : κ → R) {c : κ → ℤ} (h : ∀ i, |c i| ≤ B) : ∃ P : MvPolynomial κ k, ZeroFreePolydisc (A 1 B) P ∧ ∑ i, c i • z i = aeval z P :=
  have l : 1 ≤ B := algebraic_relation_of_cofinite_specializations (j := 0) o (by omega)
  ⟨∑ i, monomial (Finsupp.single i 1) (c i : k), closed_projective_embedding_mono (monomial_sum_bound n fun i _ => ⟨(totalDegree_monomial_le _ _).trans (by simpa using l),
    weighted_bounds_monomial_coeff (exists_int_eq_coordinate (h i) l) _⟩) (specializes_of_normalized_monomials o 0), by simp [aeval_monomial]⟩
theorem exists_polynomial_lift_specializing [IsAlgClosed k] {μ : MvPolynomial κ k} (p : ZeroFreePolydisc B μ) (h : Irreducible μ) (al : ∀ c, is_dependent_over_set B c → c ∈ O)
    (l : A 8 B ≤ b) (row : bounded_block_product_decomposition O b) : ∃ ν : MvPolynomial κ O, map O.subtype ν = μ ∧
      (∀ (F : Type) [Field F] (φ : O →+* F), Irreducible (map φ ν)) ∧ ∀ f, μ ∣ map O.subtype f → ν ∣ f := by
  classical
  obtain ⟨ν, e⟩ := lift fun d => al _ (p.2 d)
  have ist_100 : ∀ j, 2 ≤ A j B := fun j => algebraic_relation_of_cofinite_specializations o (by omega)
  have def_101 : 1 ≤ B := one_le_two.trans (ist_100 0)
  refine ⟨ν, e, fun F _ φ => ?_, fun f ⟨c, u⟩ => ?_⟩
  · obtain ⟨T, hT⟩ : ∃ T : Finset (κ →₀ ℕ), ∀ d, d ∈ T ↔ d.degree < μ.totalDegree :=
      ⟨_, fun _ => (Finsupp.finite_of_degree_lt _).mem_toFinset⟩
    obtain ⟨U, hU⟩ : ∃ U : Finset (κ →₀ ℕ), ∀ d, d ∈ U ↔ d.degree ≤ 2 * μ.totalDegree :=
      ⟨_, fun _ => (Finsupp.finite_of_degree_le _).mem_toFinset⟩
    obtain ⟨c, u⟩ := exists_block_bezout T h hT U fun d => (hU d).2
    have t : card T ≤ A 2 B := (Fintype.card_coe T).trans_le ((card_le_of_degree_le T fun d m => ((hT d).1 m).le.trans p.1).trans
      (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic o (ad (j := 0) o le_rfl (algebraic_relation_of_cofinite_specializations o (by omega))) (polynomial_sum_range_bound n)))
    have t' : card (T ⊕ T) ≤ A 3 B := Fintype.card_sum.trans_le (ad o t t)
    obtain ⟨c', u'⟩ := row _ U (fun d => block_sum_equiv T ν d.1) ((up t').trans l) ((up ((Fintype.card_coe U).trans_le
      ((card_le_of_degree_le U fun d => (hU d).1).trans (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic o (ad o (exists_bounded_conjugate_cocharacter (j := 0) o (ist_100 0) p.1) (algebraic_relation_of_cofinite_specializations o (by omega))) (polynomial_sum_range_bound n))))).trans l)
      (fun d => by
        have a : ZeroFreePolydisc (A 5 B) (∑ p : T × T with p.1.1 + p.2.1 = d.1, X (.inl p.1) * X (.inr p.2) : MvPolynomial (T ⊕ T) k) :=
          closed_projective_embedding_mono (monomial_sum_bound (R := A 4 B) (up ((Finset.card_le_univ _).trans ((Fintype.card_prod _ _).trans_le (exists_bounded_conjugate_cocharacter o t t))))
            fun _ _ => closed_projective_embedding_mono (zero_free_polydisc_mul_1 t' (zero_free_polydisc_variable (algebraic_relation_of_cofinite_specializations o (by omega)) _) (zero_free_polydisc_variable (algebraic_relation_of_cofinite_specializations o (by omega)) _) (ist_100 3)) (specializes_of_normalized_monomials o 3)) (specializes_of_normalized_monomials o 4)
        have a' : ZeroFreePolydisc (A 5 B) (C (-1 * μ.coeff d.1) : MvPolynomial (T ⊕ T) k) := germ_bound_const (is_dependent_over_set_mono_1 (dependent_mul (by
          simpa using exists_int_eq_coordinate (K := k) (R := B) (c := -1) (by simpa using def_101) def_101) (p.2 _) (ist_100 0))
          (up (specializes_of_normalized_monomials o 0)))
        rw [map_block_sum, e, block_sum_equiv]
        exact ⟨(totalDegree_add _ _).trans ((up (max_le a.1 a'.1)).trans l), fun m => by
          rw [coeff_add_3]; exact is_dependent_over_set_mono_1 (dependent_add_1 (a.2 m) (a'.2 m) (ist_100 5)) ((up (specializes_of_normalized_monomials o 5)).trans l)⟩) c 1
      (by simpa only [map_block_sum, e, map_one, mul_comm] using u)
    exact irreducible_map_of_block_bezout T h hT U e (fun d => al _ (dependent_inv (p.2 d))) u' φ
  · obtain ⟨y, v⟩ := row κ Unit (fun _ => ν) ((polynomial_sum_range_bound n).trans l) ((algebraic_relation_of_cofinite_specializations o (by simp)).trans l)
      (fun _ => e ▸ closed_projective_embedding_mono p ((polynomial_sum_range_bound le_rfl).trans l)) (fun _ => c) f (by simpa [e] using u.symm)
    exact ⟨y (), by simpa using v.symm⟩
end
end PolynomialMethods.M.PolynomialAlgebras
