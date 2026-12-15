import P.MatrixFamilyWittCoordinateLift_M05012
import P.WeightSingle_M81211
import P.ExistsUniformTraceBound_M44118
import P.TruncateEqIffCoeffEq_M14500
import Q.ArithmeticAction_M31110

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith

section projective_valuation_matrix_condition
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem universal_polynomial_evaluation {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z : WittCoordinateLift p ι S)
    (l : ι) :
    WittVector.truncate n (WittVector.map (ev K (fun _ : ι => n) z : Pol_101 K (fun _ : ι => n) →+* S)
      (exists_universal_support_polynomial p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) := by
  refine MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  show ev K (fun _ : ι => n) z ((exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff j) = _
  rw [show (exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff j =
      X (⟨(l, j), hj⟩ : RelationTerm fun _ : ι => n) from dif_pos hj]
  exact ev_variable z _

private theorem witt_map_compatibility {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : WittCoordinateLift p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep z : Pol_101 K dep →+* S) (WittVector.map (C : K →+* Pol_101 K dep) c) =
      WittVector.map (algebraMap K S) c := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact aeval_C _ _

private theorem witt_coefficient_condition_map_const {ι : Type} {dep : ι → ℕ} (Φ : MultivariatePolynomial_2.Mri_100 (Pol_101 K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) (m : ℕ)
    (c : WittVector p K) : MultivariatePolynomial_2.witt_coefficient_condition Φ 0 m (WittVector.map (C : K →+* Pol_101 K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

private theorem witt_coefficient_condition_linear_combination {ι κ : Type} [Fintype κ] {dep : ι → ℕ} (Φ : MultivariatePolynomial_2.Mri_100 (Pol_101 K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) {γ : ℤ} {m : ℕ} (c : κ → WittVector p K)
    (w : κ → WittVector p (Pol_101 K dep))
    (hw : ∀ b, MultivariatePolynomial_2.witt_coefficient_condition Φ γ m (w b)) : MultivariatePolynomial_2.witt_coefficient_condition Φ γ m
        (∑ b, WittVector.map (C : K →+* Pol_101 K dep) (c b) * w b) :=
  MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun b _ => ((witt_coefficient_condition_map_const Φ hΦ m (c b)).mul (hw b)).ideal_morphism_transport (zero_add γ)

private theorem witt_coefficient_eval {ι ι' : Type} {h_loc_2562 : ι' → ℕ} (Φ : MultivariatePolynomial_2.Mri_100 (Pol_101 K h_loc_2562))
    {γ : ℤ} {m : ℕ}
    (z : WittCoordinateLift p ι (Pol_101 K h_loc_2562)) (l : ι) (h : MultivariatePolynomial_2.witt_coefficient_condition Φ γ m (z l)) :
    MultivariatePolynomial_2.witt_coefficient_condition Φ γ m (WittVector.map (ev K (fun _ : ι => m + 1) z :
        Pol_101 K (fun _ : ι => m + 1) →+* Pol_101 K h_loc_2562)
      (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l)) := fun j hj => by
  rw [MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.1 (universal_polynomial_evaluation (m + 1) z l) j (Nat.lt_succ_of_le hj)]
  exact h j hj

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem witt_condition_universal_polynomial (m : ℕ) (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l) :=
  (witt_coeff_universal_support (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).ideal_morphism_transport (by simp)

private theorem universal_polynomial_weight_bound (m : ℕ) (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v : RelationTerm (fun _ : ι => m + 1) =>
        -(weighted_monomial_index p (m + 1) Finset.univ v : ℤ)) (-1) m
      (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l) := by
  intro j hj
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [show (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l).coeff j =
      X (⟨(l, j), hj'⟩ : RelationTerm fun _ : ι => m + 1) from dif_pos hj']
  have h := MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (R := K) (fun v : RelationTerm (fun _ : ι => m + 1) =>
      -(weighted_monomial_index p (m + 1) Finset.univ v : ℤ))
    ⟨(l, j), hj'⟩
  have hw : (-(weighted_monomial_index (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ ⟨(l, j), hj'⟩ : ℤ)) =
      -1 * (p : ℤ) ^ j := by
    simp [weighted_monomial_index]
  rwa [hw] at h

private theorem mem_weight_filtration_of_bound_1 {m : ℕ} {P : Pol_101 K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x)
    (hx : (x : ℝ) * p / (p : ℝ) ^ (m + 1) ≤ γ) :
    P ∈ weight_filtration_1 p (fun _ : ι => m + 1) K 1 γ := by
  have h := MultivariatePolynomials_1.mem_weight_filtration_2 (p := p) (fun _ => le_rfl) hP
  simp only [MultivariatePolynomials_1.univ_coefficient_eq_one] at h
  exact mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h a ha).trans hx

private theorem witt_coeff_mem_filtration {m : ℕ} {z : WittVector p (Pol_101 K fun _ : ι => m + 1)} {c : ℕ}
    (hz : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (c : ℤ) m z) {l : ℕ}
    (hl : l < m + 1) :
    z.coeff l ∈ weight_filtration_1 p (fun _ : ι => m + 1) K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :=
  mem_weight_filtration_of_bound_1 (hz l (Nat.le_of_lt_succ hl)) (le_of_eq (by push_cast; ring))

private theorem relation_weight_filtration_bound {m : ℕ} {z : WittVector p (Pol_101 K fun _ : ι => m + 1)}
    (hu : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m z)
    (hd : MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v : RelationTerm (fun _ : ι => m + 1) =>
        -(weighted_monomial_index p (m + 1) Finset.univ v : ℤ)) (-1) m z)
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
  have hw : Finsupp.weight (weighted_monomial_index p (m + 1) Finset.univ) a = p ^ l :=
      le_antisymm (h_loc_21736 a ha) (h2' a ha)
  have h3 := weight_mul_prime_eq (p := p) (dep := fun _ : ι => m + 1) (n := m + 1)
      (fun _ => le_rfl) Finset.univ a
  simp only [MultivariatePolynomials_1.univ_coefficient_eq_one, hw] at h3
  push_cast at h3
  rw [eq_div_iff (by positivity), pow_succ]
  linear_combination (-1 : ℝ) * h3

end projective_valuation_matrix_condition

section Points
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

private theorem is_unit_mapped_det (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (dif_105 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d)
    (f : Fin q) :
    IsUnit ((B f).map (σ i)).det := by
  have h : ((B f).map (σ i)).det = σ i (B f).det := ((σ i).map_det (B f)).symm
  rw [h]
  exact WittVector.isUnit_of_coeff_zero_ne_zero _ (dif_105 i f)

theorem mapped_witt_det_constant_ne_zero (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (dif_105 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d)
    (f : Fin q) :
    (map_matrix_witt p N q d σ B i f).det.coeff 0 ≠ 0 := by
  intro h0
  have h := congrArg (fun x : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p) => x.coeff 0)
    (Matrix.det_nonsing_inv_mul_det _ (is_unit_mapped_det p N q d σ B dif_105 i f))
  simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h
  unfold map_matrix_witt at h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h

private theorem packing_polynomial_specialization (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (k : Fin N) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1)
      Finset.univ) 1 (packing_count N q t) (indexed_witt_lift p N q d t M i g a k) :=
  witt_coefficient_condition_linear_combination _ (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) _ _ fun b => witt_condition_universal_polynomial _ _

theorem scaled_auxiliary_coeff_mem_filtration (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (k : Fin N) {l : ℕ} (hl : l < packing_count N q t + 1) :
    (indexed_witt_lift p N q d t M i g a k).coeff l ∈ weight_filtration_1 p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
      (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (packing_count N q t + 1)) := by
  have h := witt_coeff_mem_filtration (c := 1) (packing_polynomial_specialization p N q d t M i g a k) hl
  rwa [Nat.cast_one, one_mul] at h

theorem matrix_coeff_mem_weight_filtration {K : Type} [Field K] {m : ℕ}
    (ChainMatrixConditions : Matrix (Fin N) (Fin N) (WittVector p K)) (k : Fin N) {l : ℕ}
    (hl : l < m + 1) :
    (matrix_witt_coordinates p K m N ChainMatrixConditions k).coeff l ∈ weight_filtration_1 p (fun _ : Fin N => m + 1) K 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1)) := by
  have h := witt_coeff_mem_filtration (c := 1)
    (witt_coefficient_condition_linear_combination _ (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) (ChainMatrixConditions k) _ fun b =>
        witt_condition_universal_polynomial (p := p) (K := K) m b) hl
  rwa [Nat.cast_one, one_mul] at h

theorem auxiliary_coeff_mem_weight_filtration (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (j : Fin N) {l : ℕ}
    (hl : l < packing_count N q t + 1) :
    (auxiliary_witt_lift p N q d (packing_count N q t + 1) i a j).coeff l ∈
      weight_filtration_1 p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (packing_count N q t + 1)) := by
  have h := witt_coeff_mem_filtration (c := 1)
    (witt_coefficient_condition_linear_combination _ (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) a _ fun b =>
        witt_condition_universal_polynomial (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ι := auxiliary_variable_index_1 N q d × Fin d) _ (auxiliary_variable_index_1.y b j, i)) hl
  rwa [Nat.cast_one, one_mul] at h

theorem packed_matrix_coeff_bound (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (j : Fin N) {l : ℕ} (hl : l < packing_count N q t + 1) :
    (twisted_witt_lift p N q d t σ B M i g a j).coeff l ∈
      weighted_polynomial_subspace p (fun _ : polynomial_block_index_type N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (packing_count N q t + 1)) :=
  relation_weight_filtration_bound
    (witt_coefficient_condition_linear_combination _ (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) _ _ fun k =>
      witt_coefficient_condition_linear_combination _ (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) a _ fun b =>
          witt_condition_universal_polynomial (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ι := polynomial_block_index_type N q d × Fin d) _ _)
    (witt_coefficient_condition_linear_combination _ (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) _ _ fun k =>
      witt_coefficient_condition_linear_combination _ (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) a _ fun b =>
          universal_polynomial_weight_bound (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ι := polynomial_block_index_type N q d × Fin d) _ _) hl

private theorem witt_map_evaluation {K : Type} [Field K] {ι ι' κ : Type} [Fintype κ] (dep : ι → ℕ)
    (h_loc_2562 : ι' → ℕ)
    (z : WittCoordinateLift p ι (Pol_101 K h_loc_2562)) (c : κ → WittVector p K) (w : κ → WittVector p (Pol_101 K dep)) :
    WittVector.map (ev K dep z : Pol_101 K dep →+* Pol_101 K h_loc_2562)
        (∑ b, WittVector.map (C : K →+* Pol_101 K dep) (c b) * w b) =
      ∑ b, WittVector.map (C : K →+* Pol_101 K h_loc_2562) (c b) * WittVector.map
          (ev K dep z : Pol_101 K dep →+* Pol_101 K h_loc_2562) (w b) := by
  simp only [map_sum, map_mul, witt_map_compatibility, MvPolynomial.algebraMap_eq]

theorem packed_vector_coeff_bound (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (j : Fin N) {l : ℕ} (hl : l < packing_count N q t + 1) :
    (matrix_family_witt_coordinate_lift p N q d t σ B M i g a j).coeff l ∈
      weight_filtration_1 p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1
        ((lie_representation_prod N q t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (packing_count N q t + 1))) := by
  have hz : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
      (packing_count N q t + 1) Finset.univ)
      ((lie_representation_prod N q t + 1 : ℕ) : ℤ) (packing_count N q t) (matrix_family_witt_coordinate_lift p N q d t σ B M i g a j) := by
    simp only [matrix_family_witt_coordinate_lift, matrix_witt_coordinates, WittCoordinateLift.map, AlgHom.toRingHom_eq_coe, witt_map_evaluation]
    exact witt_coefficient_condition_linear_combination _ (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) _ _ fun k => witt_coefficient_eval _ _ _
      ((((witt_condition_universal_polynomial _ _).pow _).mul (packing_polynomial_specialization p N q d t M i g a k)).ideal_morphism_transport
          (by push_cast; ring))
  have h := witt_coeff_mem_filtration hz hl
  push_cast at h
  exact h

private theorem auxiliary_evaluation_identity {A : Type} [CommRing A] {N n : ℕ} (c : Fin N → A)
    (β : Fin N → Fin N → A)
    (mem_prime_ideal_iff_dvd analytic_polynomial_indices : A) (u : Fin N → A) (a : Fin n → A) (y : Fin n → Fin N → A) (y' : Fin N → Fin n → A)
    (j : Fin N)
    (hm : mem_prime_ideal_iff_dvd * analytic_polynomial_indices = 1) (h_loc_17461 : ∀ l, ∑ k, c k * β k l = if j = l then 1 else 0) :
    ∑ b, a b * y b j = ∑ k, c k * (u k * ∑ b, mem_prime_ideal_iff_dvd * a b * y' k b) +
      ∑ k, c k * mem_prime_ideal_iff_dvd * ∑ b, a b * (analytic_polynomial_indices * ∑ l, β k l * y b l - u k * y' k b) := by
  have h1 : ∀ k, c k * (u k * ∑ b, mem_prime_ideal_iff_dvd * a b * y' k b) +
      c k * mem_prime_ideal_iff_dvd * ∑ b, a b * (analytic_polynomial_indices * ∑ l, β k l * y b l - u k * y' k b) =
      ∑ b, a b * ∑ l, c k * β k l * y b l := by
    intro k
    have h2 : ∀ b, c k * (u k * (mem_prime_ideal_iff_dvd * a b * y' k b)) +
        c k * mem_prime_ideal_iff_dvd * (a b * (analytic_polynomial_indices * ∑ l, β k l * y b l - u k * y' k b)) = a b * ∑ l,
            c k * β k l * y b l := by
      intro b
      have hs : ∑ l, c k * β k l * y b l = c k * ∑ l, β k l * y b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      linear_combination (c k * a b * ∑ l, β k l * y b l) * hm
    have e1 : c k * (u k * ∑ b, mem_prime_ideal_iff_dvd * a b * y' k b) = ∑ b, c k * (u k * (mem_prime_ideal_iff_dvd * a b * y' k b)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    have e2 : c k * mem_prime_ideal_iff_dvd * ∑ b, a b * (analytic_polynomial_indices * ∑ l, β k l * y b l - u k * y' k b) =
        ∑ b, c k * mem_prime_ideal_iff_dvd * (a b * (analytic_polynomial_indices * ∑ l, β k l * y b l - u k * y' k b)) := by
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

private theorem auxiliary_coordinate_index_identity (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (k : Fin N) (b : Fin (N - 1)) :
    matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1) (polynomial_matrix_index N q d g k b, i) =
      (M : WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)) ^ lie_representation_prod N q t *
          ∑ l, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p)
              fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (σ i (B g k l)) *
            exists_universal_support_polynomial p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (auxiliary_variable_index_1.y b l, i) -
        exists_universal_support_polynomial p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
                (auxiliary_variable_index_1.u g k, i) ^ lie_representation_prod N q t *
          exists_universal_support_polynomial p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (auxiliary_variable_index_1.y' g k b, i) := by
  simp only [matrix_entry_witt_lift, auxiliary_matrix_entry_polynomial, auxiliary_matrix_equations, polynomial_matrix_index, auxiliary_matrix_polynomial, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
    eval₂_sum, RingHom.comp_apply]
  simp only [map_intCast]

private theorem packed_witt_truncate_eq (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (j : Fin N) :
    WittVector.truncate (packing_count N q t + 1) (matrix_family_witt_coordinate_lift p N q d t σ B M i g a j) =
      WittVector.truncate (packing_count N q t + 1) (∑ k,
          WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d =>
              packing_count N q t + 1) (map_matrix_witt p N q d σ B i g j k) *
        (exists_universal_support_polynomial p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (auxiliary_variable_index_1.u g k, i) ^ lie_representation_prod N q t *
          ∑ b, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ :
              auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (integer_witt_vector p N q t M) * WittVector.map
                      (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d =>
                          packing_count N q t + 1) (a b) * exists_universal_support_polynomial p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
                              (PrimeLocalAnalysis.padic_matrix_set_transform p) (auxiliary_variable_index_1.y' g k b, i))) := by
  simp only [matrix_family_witt_coordinate_lift, matrix_witt_coordinates, WittCoordinateLift.map, AlgHom.toRingHom_eq_coe, witt_map_evaluation]
  simp only [map_sum (WittVector.truncate _), map_mul (WittVector.truncate _), universal_polynomial_evaluation,
      indexed_witt_lift,
    map_mul (WittVector.map _)]

private theorem witt_minor_evaluation (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (j : Fin N) :
    WittVector.truncate (packing_count N q t + 1) (witt_tail p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i g a j) =
      WittVector.truncate (packing_count N q t + 1) (∑ k,
          WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d =>
              packing_count N q t + 1) (map_matrix_witt p N q d σ B i g j k) * WittVector.map
                  (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d =>
                      packing_count N q t + 1) (integer_witt_vector p N q t M) *
        ∑ b, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d =>
            packing_count N q t + 1) (a b) * ((M : WittVector p
                (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)) ^ lie_representation_prod N q t *
          ∑ l, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ :
              auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (σ i (B g k l)) * exists_universal_support_polynomial p
                      (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (auxiliary_variable_index_1.y b l, i) -
            exists_universal_support_polynomial p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
                    (auxiliary_variable_index_1.u g k, i) ^ lie_representation_prod N q t * exists_universal_support_polynomial p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
                        (PrimeLocalAnalysis.padic_matrix_set_transform p) (auxiliary_variable_index_1.y' g k b, i))) := by
  have h_loc_17384 : WittVector.truncate (packing_count N q t + 1) (witt_tail p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i g a j) =
      WittVector.truncate (packing_count N q t + 1)
        (∑ k, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d =>
            packing_count N q t + 1) (map_matrix_witt p N q d σ B i g j k * integer_witt_vector p N q t M) *
          ∑ b, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ :
              auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (a b) * matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂
                      (packing_count N q t + 1) (polynomial_matrix_index N q d g k b, i)) := by
    simp only [witt_tail, twisted_witt_lift, WittCoordinateLift.map, AlgHom.toRingHom_eq_coe, map_sum, map_mul, witt_map_compatibility,
      MvPolynomial.algebraMap_eq, universal_polynomial_evaluation]
  have spe_100 : (∑ k, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ :
      auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (map_matrix_witt p N q d σ B i g j k * integer_witt_vector p N q t M) *
      ∑ b, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d =>
          packing_count N q t + 1) (a b) * matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1)
              (polynomial_matrix_index N q d g k b, i)) = ∑ k,
                  WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ :
                      auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
                              (map_matrix_witt p N q d σ B i g j k) * WittVector.map
                              (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d =>
                                  packing_count N q t + 1) (integer_witt_vector p N q t M) *
        ∑ b, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d =>
            packing_count N q t + 1) (a b) * ((M : WittVector p
                (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)) ^ lie_representation_prod N q t *
          ∑ l, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ :
              auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (σ i (B g k l)) * exists_universal_support_polynomial p
                      (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (auxiliary_variable_index_1.y b l, i) -
            exists_universal_support_polynomial p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
                    (auxiliary_variable_index_1.u g k, i) ^ lie_representation_prod N q t * exists_universal_support_polynomial p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
                        (PrimeLocalAnalysis.padic_matrix_set_transform p) (auxiliary_variable_index_1.y' g k b, i)) := by
    simp only [map_mul, auxiliary_coordinate_index_identity]
  rw [h_loc_17384, spe_100]

theorem exists_nondegenerate_witt_packing (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N)
    (hM : ¬ (p : ℤ) ∣ M) (dif_105 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (j : Fin N) :
    WittVector.truncate (packing_count N q t + 1) (auxiliary_witt_lift p N q d (packing_count N q t + 1) i a j) =
      WittVector.truncate (packing_count N q t + 1)
        ((matrix_family_witt_coordinate_lift p N q d t σ B M i g a + witt_tail p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i g a) j) := by
  have first_period_eq : (M : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)).coeff 0 ≠ 0 := by
    have h : (M : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)).coeff 0 = (M : PrimeLocalAnalysis.padic_matrix_set_transform p) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := PrimeLocalAnalysis.padic_matrix_set_transform p)) M
    rw [h]
    exact fun h0 => hM ((CharP.intCast_eq_zero_iff (PrimeLocalAnalysis.padic_matrix_set_transform p) p M).1 h0)
  have hm : WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d =>
      packing_count N q t + 1) (integer_witt_vector p N q t M) * (M : WittVector p
          (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)) ^ lie_representation_prod N q t = 1 := by
    have h1 : integer_witt_vector p N q t M * (M : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) ^ lie_representation_prod N q t = 1 :=
      Ring.inverse_mul_cancel _ ((WittVector.isUnit_of_coeff_zero_ne_zero _ first_period_eq).pow _)
    have h2 := congrArg (WittVector.map (p := p)
        (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)) h1
    rwa [map_mul, map_pow, map_intCast, map_one] at h2
  have h_loc_17461 : ∀ l, ∑ k, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ :
      auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (map_matrix_witt p N q d σ B i g j k) * WittVector.map
              (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
                  (σ i (B g k l)) = if j = l then 1 else 0 := by
    intro l
    have hinv : map_matrix_witt p N q d σ B i g * (B g).map (σ i) = 1 :=
      Matrix.nonsing_inv_mul _ (is_unit_mapped_det p N q d σ B dif_105 i g)
    have h := congrArg (fun A => WittVector.map
        (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
            (A j l)) hinv
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, map_sum, map_mul] at h
    rw [h]
    split_ifs <;> simp
  have key : auxiliary_witt_lift p N q d (packing_count N q t + 1) i a j =
      (∑ k, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d =>
          packing_count N q t + 1) (map_matrix_witt p N q d σ B i g j k) *
        (exists_universal_support_polynomial p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (auxiliary_variable_index_1.u g k, i) ^ lie_representation_prod N q t *
          ∑ b, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ :
              auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (integer_witt_vector p N q t M) * WittVector.map
                      (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d =>
                          packing_count N q t + 1) (a b) * exists_universal_support_polynomial p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
                              (PrimeLocalAnalysis.padic_matrix_set_transform p) (auxiliary_variable_index_1.y' g k b, i))) +
                                  (∑ k, WittVector.map
                                      (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ :
                                          auxiliary_variable_index_1 N q d × Fin d =>
                                                  packing_count N q t + 1)
                                                      (map_matrix_witt p N q d σ B i g j k) * WittVector.map
                                                      (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ :
                                                          auxiliary_variable_index_1 N q d × Fin d =>
                                                                  packing_count N q t + 1) (integer_witt_vector p N q t M) *
        ∑ b, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d =>
            packing_count N q t + 1) (a b) * ((M : WittVector p
                (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)) ^ lie_representation_prod N q t *
          ∑ l, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ :
              auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (σ i (B g k l)) * exists_universal_support_polynomial p
                      (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (auxiliary_variable_index_1.y b l, i) -
            exists_universal_support_polynomial p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
                    (auxiliary_variable_index_1.u g k, i) ^ lie_representation_prod N q t * exists_universal_support_polynomial p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
                        (PrimeLocalAnalysis.padic_matrix_set_transform p) (auxiliary_variable_index_1.y' g k b, i))) := by
    simp only [auxiliary_witt_lift]
    exact auxiliary_evaluation_identity (fun k => WittVector.map
        (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)
            (map_matrix_witt p N q d σ B i g j k)) (fun k l =>
                WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ :
                    auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (σ i (B g k l)))
      (WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d =>
          packing_count N q t + 1) (integer_witt_vector p N q t M)) ((M :
              WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)) ^ lie_representation_prod N q
                  t) (fun k => exists_universal_support_polynomial p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
                      (auxiliary_variable_index_1.u g k, i) ^ lie_representation_prod N q t)
      (fun b => WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ :
          auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (a b))
                  (fun b l => exists_universal_support_polynomial p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
                      (auxiliary_variable_index_1.y b l, i)) (fun k b =>
                          exists_universal_support_polynomial p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
                                  (auxiliary_variable_index_1.y' g k b, i)) j hm h_loc_17461
  rw [key, Pi.add_apply, map_add, map_add, packed_witt_truncate_eq, witt_minor_evaluation]

private theorem witt_minor_entry_eq (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (k : Fin N) (b : Fin (N - 1)) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t + 1)
      Finset.univ) ((lie_representation_prod N q t + 1 : ℕ) : ℤ) (packing_count N q t)
      (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1) (polynomial_matrix_index N q d g k b, i)) := by
  rw [auxiliary_coordinate_index_identity, sub_eq_add_neg]
  have hM' : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
      (packing_count N q t + 1) Finset.univ) 0 (packing_count N q t)
      (M : WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)) := by
    rw [← map_intCast (WittVector.map (p := p) (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p)
      fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1)) M]
    exact witt_coefficient_condition_map_const _ (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) _ _
  have h1 := (hM'.pow (lie_representation_prod N q t)).mul (witt_coefficient_condition_linear_combination _ (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c)
    (fun l => σ i (B g k l)) _ fun l => witt_condition_universal_polynomial (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p)
        (ι := auxiliary_variable_index_1 N q d × Fin d) (packing_count N q t) (auxiliary_variable_index_1.y b l, i))
  have h2 := ((witt_condition_universal_polynomial (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ι := auxiliary_variable_index_1 N q d × Fin d) (packing_count N q t)
      (auxiliary_variable_index_1.u g k, i)).pow (lie_representation_prod N q t)).mul
    (witt_condition_universal_polynomial (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ι := auxiliary_variable_index_1 N q d × Fin d) (packing_count N q t)
        (auxiliary_variable_index_1.y' g k b, i))
  refine (h1.mono MultivariatePolynomials_1.polynomial_filtration_monotone_2 ?_).add (h2.mono MultivariatePolynomials_1.polynomial_filtration_monotone_2 ?_).exi_106
  · push_cast
    omega
  · push_cast
    omega

theorem witt_minor_specialization (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (j : Fin N) {l : ℕ}
    (hl : l < packing_count N q t + 1) :
    (witt_tail p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i g a j).coeff l ∈
      weight_filtration_1 p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1
        ((lie_representation_prod N q t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (packing_count N q t + 1))) := by
  have hz : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
      (packing_count N q t + 1) Finset.univ) ((lie_representation_prod N q t + 1 : ℕ) : ℤ) (packing_count N q t)
      (witt_tail p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i g a j) := by
    simp only [witt_tail, twisted_witt_lift, WittCoordinateLift.map, AlgHom.toRingHom_eq_coe, witt_map_evaluation]
    exact witt_coefficient_condition_linear_combination _ (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) _ _ fun k =>
      witt_coefficient_condition_linear_combination _ (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) a _ fun b =>
        witt_coefficient_eval _ _ _ (witt_minor_entry_eq p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i g k b)
  have h := witt_coeff_mem_filtration hz hl
  push_cast at h
  exact h
end Points

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
