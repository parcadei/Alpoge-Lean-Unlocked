module
public import P.IndexedWittLift_M62305
public import P.WeightSingle_M81211
public import P.ExistsUniformTraceBound_M44118
public import P.TruncateEqIffCoeffEq_M14500
public import Q.ArithmeticAction_M31110

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith

section projective_valuation_matrix_condition
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem truncate_map_congr {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ}
    {x y : WittVector p A} (h : WittVector.truncate n x = WittVector.truncate n y) :
    WittVector.truncate n (WittVector.map f x) = WittVector.truncate n (WittVector.map f y) := by
  rw [MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq] at h ⊢
  intro j hj
  rw [WittVector.map_coeff, WittVector.map_coeff, h j hj]

private theorem universal_polynomial_evaluation {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z : WittCoordinateLift p ι S) (l : ι) :
    WittVector.truncate n (WittVector.map (ev K (fun _ : ι => n) z : Pol_101 K (fun _ : ι => n) →+* S)
      (exists_universal_support_polynomial p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) := by
  refine MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  show ev K (fun _ : ι => n) z ((exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff j) = _
  rw [show (exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff j = X (⟨(l, j), hj⟩ : RelationTerm fun _ : ι => n) from dif_pos hj]
  exact ev_variable z _

private theorem witt_map_compatibility {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : WittCoordinateLift p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep z : Pol_101 K dep →+* S) (WittVector.map (C : K →+* Pol_101 K dep) c) =
      WittVector.map (algebraMap K S) c := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact aeval_C _ _

private theorem witt_coefficient_condition_map_const {ι : Type} {dep : ι → ℕ} (Φ : MultivariatePolynomial_2.Mri_100 (Pol_101 K dep)) (hΦ : ∀ c : K, C c ∈ Φ.F 0) (m : ℕ)
    (c : WittVector p K) : MultivariatePolynomial_2.witt_coefficient_condition Φ 0 m (WittVector.map (C : K →+* Pol_101 K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

private theorem witt_coefficient_condition_linear_combination {ι κ : Type} [Fintype κ] {dep : ι → ℕ} (Φ : MultivariatePolynomial_2.Mri_100 (Pol_101 K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) {γ : ℤ} {m : ℕ} (c : κ → WittVector p K) (w : κ → WittVector p (Pol_101 K dep))
    (hw : ∀ b, MultivariatePolynomial_2.witt_coefficient_condition Φ γ m (w b)) : MultivariatePolynomial_2.witt_coefficient_condition Φ γ m (∑ b, WittVector.map (C : K →+* Pol_101 K dep) (c b) * w b) :=
  MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun b _ => ((witt_coefficient_condition_map_const Φ hΦ m (c b)).mul (hw b)).ideal_morphism_transport (zero_add γ)

private theorem witt_coefficient_eval {ι ι' : Type} {h_loc_2562 : ι' → ℕ} (Φ : MultivariatePolynomial_2.Mri_100 (Pol_101 K h_loc_2562)) {γ : ℤ} {m : ℕ}
    (z : WittCoordinateLift p ι (Pol_101 K h_loc_2562)) (l : ι) (h : MultivariatePolynomial_2.witt_coefficient_condition Φ γ m (z l)) :
    MultivariatePolynomial_2.witt_coefficient_condition Φ γ m (WittVector.map (ev K (fun _ : ι => m + 1) z : Pol_101 K (fun _ : ι => m + 1) →+* Pol_101 K h_loc_2562)
      (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l)) := fun j hj => by
  rw [MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.1 (universal_polynomial_evaluation (m + 1) z l) j (Nat.lt_succ_of_le hj)]
  exact h j hj

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem witt_condition_universal_polynomial (m : ℕ) (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l) :=
  (witt_coeff_universal_support (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).ideal_morphism_transport (by simp)

private theorem universal_polynomial_weight_bound (m : ℕ) (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v : RelationTerm (fun _ : ι => m + 1) => -(weighted_monomial_index p (m + 1) Finset.univ v : ℤ)) (-1) m
      (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l) := by
  intro j hj
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [show (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l).coeff j = X (⟨(l, j), hj'⟩ : RelationTerm fun _ : ι => m + 1) from dif_pos hj']
  have h := MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (R := K) (fun v : RelationTerm (fun _ : ι => m + 1) => -(weighted_monomial_index p (m + 1) Finset.univ v : ℤ))
    ⟨(l, j), hj'⟩
  have hw : (-(weighted_monomial_index (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ ⟨(l, j), hj'⟩ : ℤ)) = -1 * (p : ℤ) ^ j := by
    simp [weighted_monomial_index]
  rwa [hw] at h

private theorem mem_weight_filtration_of_bound_1 {m : ℕ} {P : Pol_101 K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x) (hx : (x : ℝ) * p / (p : ℝ) ^ (m + 1) ≤ γ) :
    P ∈ weight_filtration_1 p (fun _ : ι => m + 1) K 1 γ := by
  have h := MultivariatePolynomials_1.mem_weight_filtration_2 (p := p) (fun _ => le_rfl) hP
  simp only [MultivariatePolynomials_1.univ_coefficient_eq_one] at h
  exact mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h a ha).trans hx

private theorem witt_coeff_mem_filtration {m : ℕ} {z : WittVector p (Pol_101 K fun _ : ι => m + 1)} {c : ℕ}
    (hz : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (c : ℤ) m z) {l : ℕ} (hl : l < m + 1) :
    z.coeff l ∈ weight_filtration_1 p (fun _ : ι => m + 1) K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :=
  mem_weight_filtration_of_bound_1 (hz l (Nat.le_of_lt_succ hl)) (le_of_eq (by push_cast; ring))

private theorem relation_weight_filtration_bound {m : ℕ} {z : WittVector p (Pol_101 K fun _ : ι => m + 1)}
    (hu : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m z)
    (hd : MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v : RelationTerm (fun _ : ι => m + 1) => -(weighted_monomial_index p (m + 1) Finset.univ v : ℤ)) (-1) m z)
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
  have hw : Finsupp.weight (weighted_monomial_index p (m + 1) Finset.univ) a = p ^ l := le_antisymm (h_loc_21736 a ha) (h2' a ha)
  have h3 := weight_mul_prime_eq (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ => le_rfl) Finset.univ a
  simp only [MultivariatePolynomials_1.univ_coefficient_eq_one, hw] at h3
  push_cast at h3
  rw [eq_div_iff (by positivity), pow_succ]
  linear_combination (-1 : ℝ) * h3

private theorem witt_polynomial_evaluation_bound {ι' : Type} [Fintype ι'] [DecidableEq ι'] {m : ℕ}
    (z : WittCoordinateLift p ι (Pol_101 K fun _ : ι' => m + 1)) (c : ℕ)
    (hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι' => m + 1) K (m + 1) Finset.univ) (c : ℤ) m (z l))
    {Q : Pol_101 K fun _ : ι => m + 1} {γ : ℝ} (hQ : Q ∈ weight_filtration_1 p (fun _ : ι => m + 1) K 1 γ) :
    ev K (fun _ : ι => m + 1) z Q ∈ weight_filtration_1 p (fun _ : ι' => m + 1) K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem : ev K (fun _ : ι => m + 1) z Q ∈
      (witt_coefficient_filtration p (fun _ : ι' => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * ⌊γ * (p : ℝ) ^ m⌋) := by
    show aeval (fun v : RelationTerm (fun _ : ι => m + 1) => (z v.1.1).coeff v.1.2) Q ∈ _
    refine MultivariatePolynomial_2.Mri_100.aeval_mem_complexity_filtration _ MultivariatePolynomials_1.polynomial_filtration_monotone_2 (fun c' => MultivariatePolynomials_1.algebra_map_mem_witt_filtration_zero c')
      (fun v : RelationTerm (fun _ : ι => m + 1) => (c : ℤ) * (weighted_monomial_index p (m + 1) Finset.univ v : ℤ)) _ _ Q
      (fun v _ => ?_) (fun a ha => ?_)
    · have h := hz v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      have hw : (weighted_monomial_index p (m + 1) Finset.univ v : ℤ) = (p : ℤ) ^ v.1.2 := by simp [weighted_monomial_index]
      rw [hw]
      exact h
    · have h1 := weight_mul_prime_eq (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ => le_rfl) Finset.univ a
      simp only [MultivariatePolynomials_1.univ_coefficient_eq_one] at h1
      have h2 : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ γ := mem_iff_support_weight_le.1 hQ a ha
      have h3 : (Finsupp.weight (weighted_monomial_index p (m + 1) Finset.univ) a : ℝ) ≤ γ * (p : ℝ) ^ m := by
        have h4 : (Finsupp.weight (weighted_monomial_index p (m + 1) Finset.univ) a : ℝ) * p ≤ γ * (p : ℝ) ^ m * p := by
          rw [h1, mul_assoc, ← pow_succ]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
        exact le_of_mul_le_mul_right h4 hp
      have h5 : (Finsupp.weight (weighted_monomial_index p (m + 1) Finset.univ) a : ℤ) ≤ ⌊γ * (p : ℝ) ^ m⌋ :=
        Int.le_floor.2 (by exact_mod_cast h3)
      have abv_100 : Finsupp.weight (fun v : RelationTerm (fun _ : ι => m + 1) => (c : ℤ) * (weighted_monomial_index p (m + 1) Finset.univ v : ℤ)) a =
          (c : ℤ) * (Finsupp.weight (weighted_monomial_index p (m + 1) Finset.univ) a : ℤ) := by
        simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Nat.cast_sum, mul_left_comm]
      rw [abv_100]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
  refine mem_weight_filtration_of_bound_1 hmem ?_
  have hf := Int.floor_le (γ * (p : ℝ) ^ m)
  push_cast
  calc (c : ℝ) * ⌊γ * (p : ℝ) ^ m⌋ * p / (p : ℝ) ^ (m + 1) ≤ c * (γ * (p : ℝ) ^ m) * p / (p : ℝ) ^ (m + 1) := by
        gcongr
    _ = c * γ := by field_simp; ring
end projective_valuation_matrix_condition

section h_arg_4097
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K]

private theorem truncate_witt_chain {S : Type} [CommRing S] [Algebra K S] (m N : ℕ) (e : Fin N → ℕ)
    (ChainMatrixConditions : Matrix (Fin N) (Fin N) (WittVector p K)) (z : WittCoordinateLift p (Fin (N + 1)) S) (j : Fin N) :
    WittVector.truncate (m + 1)
        (WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : Pol_101 K (fun _ : Fin (N + 1) => m + 1) →+* S)
          (WittVector.map (ev K (fun _ : Fin N => m + 1) (witt_monomial_lift p K m N e) :
              Pol_101 K (fun _ : Fin N => m + 1) →+* Pol_101 K (fun _ : Fin (N + 1) => m + 1))
            (matrix_witt_coordinates p K m N ChainMatrixConditions j))) =
      WittVector.truncate (m + 1) (∑ k, WittVector.map (algebraMap K S) (ChainMatrixConditions j k) * (z 0 ^ e k * z k.succ)) := by
  have hu : ∀ k, WittVector.truncate (m + 1)
      (WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : Pol_101 K (fun _ : Fin (N + 1) => m + 1) →+* S)
        (WittVector.map (ev K (fun _ : Fin N => m + 1) (witt_monomial_lift p K m N e) :
            Pol_101 K (fun _ : Fin N => m + 1) →+* Pol_101 K (fun _ : Fin (N + 1) => m + 1))
          (exists_universal_support_polynomial p (fun _ : Fin N => m + 1) K k))) = WittVector.truncate (m + 1) (z 0 ^ e k * z k.succ) := by
    intro k
    rw [truncate_map_congr _ (universal_polynomial_evaluation (m + 1) (witt_monomial_lift p K m N e) k)]
    simp only [witt_monomial_lift, map_mul, map_pow, universal_polynomial_evaluation]
  have hsum : WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : Pol_101 K (fun _ : Fin (N + 1) => m + 1) →+* S)
        (WittVector.map (ev K (fun _ : Fin N => m + 1) (witt_monomial_lift p K m N e) :
            Pol_101 K (fun _ : Fin N => m + 1) →+* Pol_101 K (fun _ : Fin (N + 1) => m + 1))
          (matrix_witt_coordinates p K m N ChainMatrixConditions j)) =
      ∑ k, WittVector.map (algebraMap K S) (ChainMatrixConditions j k) *
        WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : Pol_101 K (fun _ : Fin (N + 1) => m + 1) →+* S)
          (WittVector.map (ev K (fun _ : Fin N => m + 1) (witt_monomial_lift p K m N e) :
              Pol_101 K (fun _ : Fin N => m + 1) →+* Pol_101 K (fun _ : Fin (N + 1) => m + 1))
            (exists_universal_support_polynomial p (fun _ : Fin N => m + 1) K k)) := by
    simp only [matrix_witt_coordinates, map_sum, map_mul, witt_map_compatibility, MvPolynomial.algebraMap_eq]
  rw [hsum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, hu k]

variable {p}

private theorem witt_chain_weight_bound {m N : ℕ} (r : ℕ) (e : Fin N → ℕ) (he : ∀ k, e k ≤ r)
    (ChainMatrixConditions : Matrix (Fin N) (Fin N) (WittVector p K)) (l : Fin N) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : Fin (N + 1) => m + 1) K (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (WittCoordinateLift.map (ev K (fun _ : Fin N => m + 1) (witt_monomial_lift p K m N e) :
          Pol_101 K (fun _ : Fin N => m + 1) →+* Pol_101 K (fun _ : Fin (N + 1) => m + 1)) (matrix_witt_coordinates p K m N ChainMatrixConditions) l) := by
  show MultivariatePolynomial_2.witt_coefficient_condition _ _ m (WittVector.map _ (∑ k, _))
  rw [map_sum]
  refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun k _ => ?_
  rw [map_mul, witt_map_compatibility, MvPolynomial.algebraMap_eq]
  refine (MultivariatePolynomial_2.witt_coefficient_condition.mul (witt_coefficient_condition_map_const _ (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) m (ChainMatrixConditions l k)) ?_).ideal_morphism_transport (zero_add _)
  refine witt_coefficient_eval _ (witt_monomial_lift p K m N e) k ?_
  have h := ((witt_condition_universal_polynomial (p := p) (K := K) m (0 : Fin (N + 1))).pow (e k)).mul (witt_condition_universal_polynomial (p := p) (K := K) m k.succ)
  refine (h.mono MultivariatePolynomials_1.polynomial_filtration_monotone_2 ?_)
  have := he k
  push_cast
  omega
end h_arg_4097

section H1
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

theorem weight_filtration_transfer {K : Type} [Field K] (m : ℕ) (e : Fin N → ℕ) (he : ∀ k, e k ≤ kappa5_1 N t)
    (ChainMatrixConditions : Matrix (Fin N) (Fin N) (WittVector p K)) {Q : Pol_101 K fun _ : Fin N => m + 1} {γ : ℝ}
    (hQ : Q ∈ weight_filtration_1 p (fun _ : Fin N => m + 1) K 1 γ) :
    ev K (fun _ : Fin N => m + 1) (witt_monomial_lift p K m N e) (ev K (fun _ : Fin N => m + 1) (matrix_witt_coordinates p K m N ChainMatrixConditions) Q) ∈
      weight_filtration_1 p (fun _ : Fin (N + 1) => m + 1) K 1 ((kappa5_1 N t + 1) * γ) := by
  rw [map_coordinate_eval (ev K (fun _ : Fin N => m + 1) (witt_monomial_lift p K m N e)) (matrix_witt_coordinates p K m N ChainMatrixConditions) Q]
  have h := witt_polynomial_evaluation_bound _ (kappa5_1 N t + 1) (witt_chain_weight_bound (kappa5_1 N t) e he ChainMatrixConditions) hQ
  push_cast at h
  exact h

private theorem is_unit_mapped_det (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (dif_105 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (f : Fin q) :
    IsUnit ((B f).map (σ i)).det := by
  have h : ((B f).map (σ i)).det = σ i (B f).det := ((σ i).map_det (B f)).symm
  rw [h]
  exact WittVector.isUnit_of_coeff_zero_ne_zero _ (dif_105 i f)

theorem witt_image_det_coeff_zero_ne_zero (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (dif_105 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (f : Fin q) :
    (witt_matrix_image p N q d σ B i f).det.coeff 0 ≠ 0 := by
  intro h0
  have h := congrArg (fun x : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p) => x.coeff 0)
    (Matrix.det_nonsing_inv_mul_det _ (is_unit_mapped_det p N q d σ B dif_105 i f))
  simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h
  unfold witt_matrix_image at h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h

private theorem auxiliary_coefficient_filtration (M : ℤ) (i : Fin d) (g : fin_prod_bounded_multiindex N q (kappa5_1 N t))
    (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (k : Fin (N + 1)) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t + 1)
      Finset.univ) 1 (kappa10_1 N q t) (indexed_witt_lift_3 p N q d t M i g a k) := by
  refine Fin.cases ?_ (fun k => ?_) k
  · simp only [indexed_witt_lift_3, Fin.cases_zero]
    exact witt_condition_universal_polynomial _ _
  · simp only [indexed_witt_lift_3, Fin.cases_succ]
    exact witt_coefficient_condition_linear_combination _ (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) _ _ fun b => witt_condition_universal_polynomial _ _

theorem indexed_lift_coeff_mem (M : ℤ) (i : Fin d) (g : fin_prod_bounded_multiindex N q (kappa5_1 N t))
    (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (k : Fin (N + 1)) {l : ℕ} (hl : l < kappa10_1 N q t + 1) :
    (indexed_witt_lift_3 p N q d t M i g a k).coeff l ∈ weight_filtration_1 p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1)
      (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (kappa10_1 N q t + 1)) := by
  have h := witt_coeff_mem_filtration (c := 1) (auxiliary_coefficient_filtration p N q d t M i g a k) hl
  rwa [Nat.cast_one, one_mul] at h

theorem coeff_mem_weight_filtration_2 (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (j : Fin N) {l : ℕ}
    (hl : l < kappa10_1 N q t + 1) :
    (polynomial_witt_coordinate_lift p N q d t (kappa10_1 N q t + 1) i a j).coeff l ∈
      weight_filtration_1 p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (kappa10_1 N q t + 1)) := by
  have h := witt_coeff_mem_filtration (c := 1)
    (witt_coefficient_condition_linear_combination _ (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) a _ fun b => witt_condition_universal_polynomial (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ι := polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d) _ (polynomial_index_family_1.y b j, i)) hl
  rwa [Nat.cast_one, one_mul] at h

theorem witt_image_coeff_bound (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : fin_prod_bounded_multiindex N q (kappa5_1 N t))
    (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (j : Fin N) {l : ℕ} (hl : l < kappa10_1 N q t + 1) :
    (witt_coordinate_lift_of_maps p N q d t σ B M i g a j).coeff l ∈
      weighted_polynomial_subspace p (fun _ : polynomial_entry_index N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (kappa10_1 N q t + 1)) :=
  relation_weight_filtration_bound
    (witt_coefficient_condition_linear_combination _ (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) _ _ fun k =>
      witt_coefficient_condition_linear_combination _ (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) a _ fun b => witt_condition_universal_polynomial (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ι := polynomial_entry_index N q d (kappa5_1 N t) × Fin d) _ _)
    (witt_coefficient_condition_linear_combination _ (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) _ _ fun k =>
      witt_coefficient_condition_linear_combination _ (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) a _ fun b => universal_polynomial_weight_bound (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ι := polynomial_entry_index N q d (kappa5_1 N t) × Fin d) _ _) hl

theorem witt_transform_weight_bound (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : fin_prod_bounded_multiindex N q (kappa5_1 N t))
    (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (j : Fin N) {l : ℕ} (hl : l < kappa10_1 N q t + 1) :
    (matrix_witt_coordinate_lift p N q d t σ B M i g a j).coeff l ∈
      weight_filtration_1 p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1
        ((kappa5_1 N t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (kappa10_1 N q t + 1))) := by
  have hX : X (⟨(j, l), hl⟩ : RelationTerm fun _ : Fin N => kappa10_1 N q t + 1) ∈
      weight_filtration_1 p (fun _ : Fin N => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (kappa10_1 N q t + 1)) := by
    have h := MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (R := PrimeLocalAnalysis.padic_matrix_set_transform p)
      (fun v : RelationTerm (fun _ : Fin N => kappa10_1 N q t + 1) => (weighted_monomial_index p (kappa10_1 N q t + 1) Finset.univ v : ℤ)) ⟨(j, l), hl⟩
    have hw : (weighted_monomial_index (dep := fun _ : Fin N => kappa10_1 N q t + 1) p (kappa10_1 N q t + 1) Finset.univ ⟨(j, l), hl⟩ : ℤ) =
        (p : ℤ) ^ l := by
      simp [weighted_monomial_index]
    rw [hw] at h
    exact mem_weight_filtration_of_bound_1 (x := (p : ℤ) ^ l) h (le_of_eq (by push_cast; ring))
  have h1 := weight_filtration_transfer p N t (kappa10_1 N q t) (fun k => (g.2 k : ℕ)) (fun k => Nat.lt_succ_iff.mp (g.2 k).2)
    (witt_matrix_image p N q d σ B i g.1) hX
  have h2 := witt_polynomial_evaluation_bound _ 1 (auxiliary_coefficient_filtration p N q d t M i g a) h1
  rw [Nat.cast_one, one_mul] at h2
  have he : (matrix_witt_coordinate_lift p N q d t σ B M i g a j).coeff l =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin (N + 1) => kappa10_1 N q t + 1) (indexed_witt_lift_3 p N q d t M i g a)
        (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => kappa10_1 N q t + 1)
          (witt_monomial_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t) N fun k => (g.2 k : ℕ))
          (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => kappa10_1 N q t + 1)
            (matrix_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t) N (witt_matrix_image p N q d σ B i g.1)) (X ⟨(j, l), hl⟩))) := by
    have hx : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => kappa10_1 N q t + 1)
        (matrix_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t) N (witt_matrix_image p N q d σ B i g.1)) (X ⟨(j, l), hl⟩) =
        (matrix_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t) N (witt_matrix_image p N q d σ B i g.1) j).coeff l := ev_variable _ _
    rw [hx]
    simp only [matrix_witt_coordinate_lift, WittCoordinateLift.map, WittVector.map_coeff]
    rfl
  rw [he]
  exact h2

private theorem auxiliary_evaluation_identity {A : Type} [CommRing A] {N n : ℕ} (c : Fin N → A) (β : Fin N → Fin N → A)
    (mem_prime_ideal_iff_dvd analytic_polynomial_indices u : A) (e : Fin N → ℕ) (a : Fin n → A) (y : Fin n → Fin N → A) (y' : Fin N → Fin n → A) (j : Fin N)
    (hm : mem_prime_ideal_iff_dvd * analytic_polynomial_indices = 1) (h_loc_17461 : ∀ l, ∑ k, c k * β k l = if j = l then 1 else 0) :
    ∑ b, a b * y b j = ∑ k, c k * (u ^ e k * ∑ b, mem_prime_ideal_iff_dvd * a b * y' k b) +
      ∑ k, c k * mem_prime_ideal_iff_dvd * ∑ b, a b * (analytic_polynomial_indices * ∑ l, β k l * y b l - u ^ e k * y' k b) := by
  have h1 : ∀ k, c k * (u ^ e k * ∑ b, mem_prime_ideal_iff_dvd * a b * y' k b) +
      c k * mem_prime_ideal_iff_dvd * ∑ b, a b * (analytic_polynomial_indices * ∑ l, β k l * y b l - u ^ e k * y' k b) =
      ∑ b, a b * ∑ l, c k * β k l * y b l := by
    intro k
    have h2 : ∀ b, c k * (u ^ e k * (mem_prime_ideal_iff_dvd * a b * y' k b)) +
        c k * mem_prime_ideal_iff_dvd * (a b * (analytic_polynomial_indices * ∑ l, β k l * y b l - u ^ e k * y' k b)) = a b * ∑ l, c k * β k l * y b l := by
      intro b
      have hs : ∑ l, c k * β k l * y b l = c k * ∑ l, β k l * y b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      linear_combination (c k * a b * ∑ l, β k l * y b l) * hm
    have e1 : c k * (u ^ e k * ∑ b, mem_prime_ideal_iff_dvd * a b * y' k b) = ∑ b, c k * (u ^ e k * (mem_prime_ideal_iff_dvd * a b * y' k b)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    have e2 : c k * mem_prime_ideal_iff_dvd * ∑ b, a b * (analytic_polynomial_indices * ∑ l, β k l * y b l - u ^ e k * y' k b) =
        ∑ b, c k * mem_prime_ideal_iff_dvd * (a b * (analytic_polynomial_indices * ∑ l, β k l * y b l - u ^ e k * y' k b)) := by
      rw [Finset.mul_sum]
    rw [e1, e2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => h2 b
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  have h3 : ∀ l, ∑ k, c k * β k l * y b l = (if j = l then 1 else 0) * y b l := by
    intro l
    rw [← Finset.sum_mul, h_loc_17461 l]
  simp only [h3, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem indexed_polynomial_identity (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : fin_prod_bounded_multiindex N q (kappa5_1 N t)) (k : Fin N) (b : Fin (N - 1)) :
    witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1) (shifted_entry_index N q d t g k b, i) =
      (M : WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1)) ^ kappa5_1 N t *
          ∑ l, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p)
              fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (σ i (B g.1 k l)) *
            exists_universal_support_polynomial p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_family_1.y b l, i) -
        exists_universal_support_polynomial p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_family_1.u g, i) ^ (g.2 k : ℕ) *
          exists_universal_support_polynomial p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_family_1.y' g k b, i) := by
  simp only [witt_matrix_entry, matrix_entry_polynomial_1, matrix_constraint_polynomials, shifted_entry_index, indexed_auxiliary_polynomial_2, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
    eval₂_sum, RingHom.comp_apply]
  simp only [map_intCast]

private theorem truncate_witt_action (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : fin_prod_bounded_multiindex N q (kappa5_1 N t))
    (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (j : Fin N) :
    WittVector.truncate (kappa10_1 N q t + 1) (matrix_witt_coordinate_lift p N q d t σ B M i g a j) =
      WittVector.truncate (kappa10_1 N q t + 1) (∑ k, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (witt_matrix_image p N q d σ B i g.1 j k) *
        (exists_universal_support_polynomial p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_family_1.u g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (witt_integer p N t M) * WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (a b) * exists_universal_support_polynomial p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_family_1.y' g k b, i))) := by
  have h := truncate_witt_chain p (kappa10_1 N q t) N (fun k => (g.2 k : ℕ)) (witt_matrix_image p N q d σ B i g.1)
    (indexed_witt_lift_3 p N q d t M i g a) j
  have e1 : matrix_witt_coordinate_lift p N q d t σ B M i g a j =
      WittVector.map (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin (N + 1) => kappa10_1 N q t + 1) (indexed_witt_lift_3 p N q d t M i g a) :
          Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin (N + 1) => kappa10_1 N q t + 1) →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1)
        (WittVector.map (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => kappa10_1 N q t + 1)
            (witt_monomial_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t) N fun k => (g.2 k : ℕ)) :
            Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => kappa10_1 N q t + 1) →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin (N + 1) => kappa10_1 N q t + 1))
          (matrix_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t) N (witt_matrix_image p N q d σ B i g.1) j)) := by
    simp only [matrix_witt_coordinate_lift, WittCoordinateLift.map, AlgHom.toRingHom_eq_coe]
  have e2 : ∑ k, WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1)) (witt_matrix_image p N q d σ B i g.1 j k) *
      (indexed_witt_lift_3 p N q d t M i g a 0 ^ (g.2 k : ℕ) * indexed_witt_lift_3 p N q d t M i g a k.succ) = ∑ k, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (witt_matrix_image p N q d σ B i g.1 j k) *
        (exists_universal_support_polynomial p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_family_1.u g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (witt_integer p N t M) * WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (a b) * exists_universal_support_polynomial p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_family_1.y' g k b, i)) := by
    simp only [indexed_witt_lift_3, Fin.cases_zero, Fin.cases_succ, MvPolynomial.algebraMap_eq, map_mul]
  rw [e1, h, e2]

private theorem witt_pair_relation (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : fin_prod_bounded_multiindex N q (kappa5_1 N t)) (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (j : Fin N) :
    WittVector.truncate (kappa10_1 N q t + 1) (witt_matrix_term p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i g a j) =
      WittVector.truncate (kappa10_1 N q t + 1) (∑ k, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (witt_matrix_image p N q d σ B i g.1 j k) * WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (witt_integer p N t M) *
        ∑ b, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (a b) * ((M : WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1)) ^ kappa5_1 N t *
          ∑ l, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (σ i (B g.1 k l)) * exists_universal_support_polynomial p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_family_1.y b l, i) -
            exists_universal_support_polynomial p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_family_1.u g, i) ^ (g.2 k : ℕ) * exists_universal_support_polynomial p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_family_1.y' g k b, i))) := by
  have h_loc_17384 : WittVector.truncate (kappa10_1 N q t + 1) (witt_matrix_term p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i g a j) =
      WittVector.truncate (kappa10_1 N q t + 1)
        (∑ k, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (witt_matrix_image p N q d σ B i g.1 j k * witt_integer p N t M) *
          ∑ b, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (a b) * witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1) (shifted_entry_index N q d t g k b, i)) := by
    simp only [witt_matrix_term, witt_coordinate_lift_of_maps, WittCoordinateLift.map, AlgHom.toRingHom_eq_coe, map_sum, map_mul, witt_map_compatibility,
      MvPolynomial.algebraMap_eq, universal_polynomial_evaluation]
  have spe_100 : (∑ k, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (witt_matrix_image p N q d σ B i g.1 j k * witt_integer p N t M) *
      ∑ b, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (a b) * witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1) (shifted_entry_index N q d t g k b, i)) = ∑ k, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (witt_matrix_image p N q d σ B i g.1 j k) * WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (witt_integer p N t M) *
        ∑ b, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (a b) * ((M : WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1)) ^ kappa5_1 N t *
          ∑ l, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (σ i (B g.1 k l)) * exists_universal_support_polynomial p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_family_1.y b l, i) -
            exists_universal_support_polynomial p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_family_1.u g, i) ^ (g.2 k : ℕ) * exists_universal_support_polynomial p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_family_1.y' g k b, i)) := by
    simp only [map_mul, indexed_polynomial_identity]
  rw [h_loc_17384, spe_100]

theorem witt_pair_of_coprime (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N)
    (hM : ¬ (p : ℤ) ∣ M) (dif_105 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (g : fin_prod_bounded_multiindex N q (kappa5_1 N t))
    (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (j : Fin N) :
    WittVector.truncate (kappa10_1 N q t + 1) (polynomial_witt_coordinate_lift p N q d t (kappa10_1 N q t + 1) i a j) =
      WittVector.truncate (kappa10_1 N q t + 1)
        ((matrix_witt_coordinate_lift p N q d t σ B M i g a + witt_matrix_term p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i g a) j) := by
  have first_period_eq : (M : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)).coeff 0 ≠ 0 := by
    have h : (M : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)).coeff 0 = (M : PrimeLocalAnalysis.padic_matrix_set_transform p) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := PrimeLocalAnalysis.padic_matrix_set_transform p)) M
    rw [h]
    exact fun h0 => hM ((CharP.intCast_eq_zero_iff (PrimeLocalAnalysis.padic_matrix_set_transform p) p M).1 h0)
  have hm : WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (witt_integer p N t M) * (M : WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1)) ^ kappa5_1 N t = 1 := by
    have h1 : witt_integer p N t M * (M : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) ^ kappa5_1 N t = 1 :=
      Ring.inverse_mul_cancel _ ((WittVector.isUnit_of_coeff_zero_ne_zero _ first_period_eq).pow _)
    have h2 := congrArg (WittVector.map (p := p) (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1)) h1
    rwa [map_mul, map_pow, map_intCast, map_one] at h2
  have h_loc_17461 : ∀ l, ∑ k, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (witt_matrix_image p N q d σ B i g.1 j k) * WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (σ i (B g.1 k l)) = if j = l then 1 else 0 := by
    intro l
    have hinv : witt_matrix_image p N q d σ B i g.1 * (B g.1).map (σ i) = 1 :=
      Matrix.nonsing_inv_mul _ (is_unit_mapped_det p N q d σ B dif_105 i g.1)
    have h := congrArg (fun A => WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (A j l)) hinv
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, map_sum, map_mul] at h
    rw [h]
    split_ifs <;> simp
  have key : polynomial_witt_coordinate_lift p N q d t (kappa10_1 N q t + 1) i a j = (∑ k, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (witt_matrix_image p N q d σ B i g.1 j k) *
        (exists_universal_support_polynomial p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_family_1.u g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (witt_integer p N t M) * WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (a b) * exists_universal_support_polynomial p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_family_1.y' g k b, i))) + (∑ k, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (witt_matrix_image p N q d σ B i g.1 j k) * WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (witt_integer p N t M) *
        ∑ b, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (a b) * ((M : WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1)) ^ kappa5_1 N t *
          ∑ l, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (σ i (B g.1 k l)) * exists_universal_support_polynomial p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_family_1.y b l, i) -
            exists_universal_support_polynomial p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_family_1.u g, i) ^ (g.2 k : ℕ) * exists_universal_support_polynomial p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_family_1.y' g k b, i))) := by
    simp only [polynomial_witt_coordinate_lift]
    exact auxiliary_evaluation_identity (fun k => WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (witt_matrix_image p N q d σ B i g.1 j k)) (fun k l => WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (σ i (B g.1 k l)))
      (WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (witt_integer p N t M)) ((M : WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1)) ^ kappa5_1 N t) (exists_universal_support_polynomial p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_family_1.u g, i)) (fun k => (g.2 k : ℕ))
      (fun b => WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (a b)) (fun b l => exists_universal_support_polynomial p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_family_1.y b l, i)) (fun k b => exists_universal_support_polynomial p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_family_1.y' g k b, i)) j hm h_loc_17461
  rw [key, Pi.add_apply, map_add, map_add, truncate_witt_action, witt_pair_relation]

private theorem witt_map_evaluation {K : Type} [Field K] {ι ι' κ : Type} [Fintype κ] (dep : ι → ℕ) (h_loc_2562 : ι' → ℕ)
    (z : WittCoordinateLift p ι (Pol_101 K h_loc_2562)) (c : κ → WittVector p K) (w : κ → WittVector p (Pol_101 K dep)) :
    WittVector.map (ev K dep z : Pol_101 K dep →+* Pol_101 K h_loc_2562) (∑ b, WittVector.map (C : K →+* Pol_101 K dep) (c b) * w b) =
      ∑ b, WittVector.map (C : K →+* Pol_101 K h_loc_2562) (c b) * WittVector.map (ev K dep z : Pol_101 K dep →+* Pol_101 K h_loc_2562) (w b) := by
  simp only [map_sum, map_mul, witt_map_compatibility, MvPolynomial.algebraMap_eq]

private theorem witt_pair_component_bound (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : fin_prod_bounded_multiindex N q (kappa5_1 N t)) (k : Fin N) (b : Fin (N - 1)) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t + 1)
      Finset.univ) ((kappa5_1 N t + 1 : ℕ) : ℤ) (kappa10_1 N q t)
      (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1) (shifted_entry_index N q d t g k b, i)) := by
  rw [indexed_polynomial_identity, sub_eq_add_neg]
  have hM' : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
      (kappa10_1 N q t + 1) Finset.univ) 0 (kappa10_1 N q t)
      (M : WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1)) := by
    rw [← map_intCast (WittVector.map (p := p) (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p)
      fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1)) M]
    exact witt_coefficient_condition_map_const _ (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) _ _
  have h1 := (hM'.pow (kappa5_1 N t)).mul (witt_coefficient_condition_linear_combination _ (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c)
    (fun l => σ i (B g.1 k l)) _ fun l => witt_condition_universal_polynomial (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ι := polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d) (kappa10_1 N q t) (polynomial_index_family_1.y b l, i))
  have h2 := ((witt_condition_universal_polynomial (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ι := polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d) (kappa10_1 N q t) (polynomial_index_family_1.u g, i)).pow (g.2 k : ℕ)).mul
    (witt_condition_universal_polynomial (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ι := polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d) (kappa10_1 N q t) (polynomial_index_family_1.y' g k b, i))
  have hg : (g.2 k : ℕ) ≤ kappa5_1 N t := Nat.lt_succ_iff.mp (g.2 k).2
  refine (h1.mono MultivariatePolynomials_1.polynomial_filtration_monotone_2 ?_).add (h2.mono MultivariatePolynomials_1.polynomial_filtration_monotone_2 ?_).exi_106
  · push_cast
    omega
  · push_cast
    omega

theorem witt_pair_lift_identity (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : fin_prod_bounded_multiindex N q (kappa5_1 N t)) (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (j : Fin N) {l : ℕ}
    (hl : l < kappa10_1 N q t + 1) :
    (witt_matrix_term p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i g a j).coeff l ∈
      weight_filtration_1 p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1
        ((kappa5_1 N t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (kappa10_1 N q t + 1))) := by
  have hz : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
      (kappa10_1 N q t + 1) Finset.univ) ((kappa5_1 N t + 1 : ℕ) : ℤ) (kappa10_1 N q t)
      (witt_matrix_term p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i g a j) := by
    simp only [witt_matrix_term, witt_coordinate_lift_of_maps, WittCoordinateLift.map, AlgHom.toRingHom_eq_coe, witt_map_evaluation]
    exact witt_coefficient_condition_linear_combination _ (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) _ _ fun k =>
      witt_coefficient_condition_linear_combination _ (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) a _ fun b =>
        witt_coefficient_eval _ _ _ (witt_pair_component_bound p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i g k b)
  have h := witt_coeff_mem_filtration hz hl
  push_cast at h
  exact h
end H1

end w_arith.Roth_1.Subspace_1
