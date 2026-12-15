import P.IndexedWittLift_M88134
import P.WeightSingle_M81211
import P.ExistsUniformTraceBound_M44118
import P.TruncateEqIffCoeffEq_M14500
import Q.ArithmeticAction_M31110
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section projective_valuation_matrix_condition
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem truncate_map_congr {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ}
    {x y : WittVector p A} (h : WittVector.truncate n x = WittVector.truncate n y) :
    WittVector.truncate n (WittVector.map f x) = WittVector.truncate n (WittVector.map f y) := by
  rw [MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq] at h ⊢
  intro j hj
  rw [WittVector.map_coeff, WittVector.map_coeff, h j hj]

theorem universal_polynomial_evaluation {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z : WittCoordinateLift p ι
    S) (l : ι) :
    WittVector.truncate n (WittVector.map (ev K (fun _ : ι => n) z : Pol_101 K (fun _ : ι => n) →+* S)
      (exists_universal_support_polynomial p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) := by
  refine MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  show ev K (fun _ : ι => n) z ((exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff j) = _
  rw [show (exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff j = X (⟨(l, j), hj⟩ : RelationTerm fun _ : ι => n) from
      dif_pos hj]
  exact ev_variable z _

theorem witt_map_compatibility {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : WittCoordinateLift p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep z : Pol_101 K dep →+* S) (WittVector.map (C : K →+* Pol_101 K dep) c) =
      WittVector.map (algebraMap K S) c := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact aeval_C _ _

theorem witt_coefficient_condition_map_const {ι : Type} {dep : ι → ℕ} (Φ : MultivariatePolynomial_2.Mri_100 (Pol_101 K dep)) (hΦ : ∀ c : K, C c ∈
    Φ.F 0) (m : ℕ)
    (c : WittVector p K) : MultivariatePolynomial_2.witt_coefficient_condition Φ 0 m (WittVector.map (C : K →+* Pol_101 K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

theorem witt_coefficient_condition_linear_combination {ι κ : Type} [Fintype κ] {dep : ι → ℕ} (Φ : MultivariatePolynomial_2.Mri_100 (Pol_101 K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) {γ : ℤ} {m : ℕ} (c : κ → WittVector p K) (w : κ → WittVector p (Pol_101
        K dep))
    (hw : ∀ b, MultivariatePolynomial_2.witt_coefficient_condition Φ γ m (w b)) : MultivariatePolynomial_2.witt_coefficient_condition Φ γ m (∑ b, WittVector.map (C : K →+* Pol_101 K dep) (c b)
        * w b) :=
  MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun b _ => ((witt_coefficient_condition_map_const Φ hΦ m (c b)).mul (hw b)).ideal_morphism_transport (zero_add γ)

theorem witt_coefficient_eval {ι ι' : Type} {h_loc_2562 : ι' → ℕ} (Φ : MultivariatePolynomial_2.Mri_100 (Pol_101 K h_loc_2562)) {γ : ℤ} {m :
    ℕ}
    (z : WittCoordinateLift p ι (Pol_101 K h_loc_2562)) (l : ι) (h : MultivariatePolynomial_2.witt_coefficient_condition Φ γ m (z l)) :
    MultivariatePolynomial_2.witt_coefficient_condition Φ γ m (WittVector.map (ev K (fun _ : ι => m + 1) z : Pol_101 K (fun _ : ι => m + 1) →+* Pol_101 K
        h_loc_2562)
      (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l)) := fun j hj => by
  rw [MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.1 (universal_polynomial_evaluation (m + 1) z l) j (Nat.lt_succ_of_le hj)]
  exact h j hj

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem witt_condition_universal_polynomial (m : ℕ) (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m (exists_universal_support_polynomial p (fun _ : ι => m + 1)
        K l) :=
  (witt_coeff_universal_support (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).ideal_morphism_transport (by simp)

omit [Fact p.Prime] in
theorem universal_polynomial_weight_bound (m : ℕ) (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v : RelationTerm (fun _ : ι => m + 1) => -(weighted_monomial_index p (m + 1) Finset.univ v :
        ℤ)) (-1) m
      (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l) := by
  intro j hj
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [show (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l).coeff j = X (⟨(l, j), hj'⟩ : RelationTerm fun _ : ι => m + 1)
      from dif_pos hj']
  have h := MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (R := K) (fun v : RelationTerm (fun _ : ι => m + 1) => -(weighted_monomial_index p (m + 1)
      Finset.univ v : ℤ))
    ⟨(l, j), hj'⟩
  have hw : (-(weighted_monomial_index (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ ⟨(l, j), hj'⟩ : ℤ)) = -1 * (p
      : ℤ) ^ j := by
    simp [weighted_monomial_index]
  rwa [hw] at h

theorem mem_weight_filtration_of_bound_1 {m : ℕ} {P : Pol_101 K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x) (hx : (x : ℝ) * p / (p :
        ℝ) ^ (m + 1) ≤ γ) :
    P ∈ weight_filtration_1 p (fun _ : ι => m + 1) K 1 γ := by
  have h := MultivariatePolynomials_1.mem_weight_filtration_2 (p := p) (fun _ => le_rfl) hP
  simp only [MultivariatePolynomials_1.univ_coefficient_eq_one] at h
  exact mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h a ha).trans hx

theorem witt_coeff_mem_filtration {m : ℕ} {z : WittVector p (Pol_101 K fun _ : ι => m + 1)} {c : ℕ}
    (hz : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (c : ℤ) m z) {l : ℕ} (hl :
        l < m + 1) :
    z.coeff l ∈ weight_filtration_1 p (fun _ : ι => m + 1) K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :=
  mem_weight_filtration_of_bound_1 (hz l (Nat.le_of_lt_succ hl)) (le_of_eq (by push_cast; ring))

theorem relation_weight_filtration_bound {m : ℕ} {z : WittVector p (Pol_101 K fun _ : ι => m + 1)}
    (hu : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m z)
    (hd : MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v : RelationTerm (fun _ : ι => m + 1) => -(weighted_monomial_index p (m + 1) Finset.univ v :
        ℤ)) (-1) m z)
    {l : ℕ} (hl : l < m + 1) :
    z.coeff l ∈ weighted_polynomial_subspace p (fun _ : ι => m + 1) K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := hu l (Nat.le_of_lt_succ hl)
  have h2 := hd l (Nat.le_of_lt_succ hl)
  rw [show (1 : ℤ) * (p : ℤ) ^ l = ((p ^ l : ℕ) : ℤ) by push_cast; ring] at h1
  rw [show (-1 : ℤ) * (p : ℤ) ^ l = -((p ^ l : ℕ) : ℤ) by push_cast; ring] at h2
  have h_loc_21736 := MultivariatePolynomial_2.mem_weighted_filtration_iff.1 h1
  have h2' := MultivariatePolynomial_2.mem_neg_filtration_iff.1 h2
  refine mem_weighted_polynomial_subspace_iff.2 fun a ha => ?_
  have hw : Finsupp.weight (weighted_monomial_index p (m + 1) Finset.univ) a = p ^ l := le_antisymm (h_loc_21736 a ha) (h2' a
      ha)
  have h3 := weight_mul_prime_eq (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ =>
      le_rfl) Finset.univ a
  simp only [MultivariatePolynomials_1.univ_coefficient_eq_one, hw] at h3
  push_cast at h3
  rw [eq_div_iff (by positivity), pow_succ]
  linear_combination (-1 : ℝ) * h3

end projective_valuation_matrix_condition
end ExplicitBounds_1.EffectiveSubspace_1
