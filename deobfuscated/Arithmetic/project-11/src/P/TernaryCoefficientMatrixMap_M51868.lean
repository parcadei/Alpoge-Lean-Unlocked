import Mathlib

noncomputable section

namespace ExplicitBounds_1

open Polynomial Module

section
variable {R : Type} [CommRing R]

def polynomial_of_vector_2 {n : ℕ} (v : Fin n → R) : R[X] :=
  ∑ j : Fin n, Polynomial.monomial (j : ℕ) (v j)

theorem coeff_of_vector {n : ℕ} (v : Fin n → R) (i : ℕ) :
    (polynomial_of_vector_2 v).coeff i = if h : i < n then v ⟨i, h⟩ else 0 := by
  simp only [polynomial_of_vector_2, finsetSum_coeff, coeff_monomial]
  split_ifs with h
  · simpa [Fin.ext_iff, eq_comm] using Finset.sum_ite_eq Finset.univ (⟨i, h⟩ : Fin n) v
  · exact Finset.sum_eq_zero fun j _ ↦ by simp only [ite_eq_right_iff]; omega

theorem of_vector_coeff {n : ℕ} {p : R[X]} (hp : ∀ i, n ≤ i → p.coeff i = 0) :
    polynomial_of_vector_2 (fun j : Fin n => p.coeff j) = p := by
  ext i
  rw [coeff_of_vector]
  split_ifs with h
  · rfl
  · exact (hp i (not_lt.1 h)).symm

theorem coeff_mul_eq_zero_of_degree_bound {p q : R[X]} {a b : ℕ} (hp : ∀ i, a ≤ i → p.coeff i = 0)
    (hq : q.natDegree ≤ b) (i : ℕ) (hi : a + b ≤ i) : (p * q).coeff i = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h : a ≤ x.1
  · rw [hp _ h, zero_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (p := q) (n := x.2) (by omega), mul_zero]

def shifted_polynomial_family (e D : ℕ) (δ φ : R[X]) : Fin (e + D) → R[X] :=
  Fin.addCases (fun j : Fin e => X ^ (j : ℕ) * δ) (fun j : Fin D => X ^ (j : ℕ) * φ)

def ternary_coefficient_matrix_1 (e D : ℕ) (δ φ : R[X]) : Matrix (Fin (e + D)) (Fin (e + D)) R :=
  Matrix.of fun i j => (shifted_polynomial_family e D δ φ j).coeff i

theorem ternary_coefficient_matrix_map {S : Type} [CommRing S] (f : R →+* S) (e D : ℕ) (δ φ : R[X]) :
    (ternary_coefficient_matrix_1 e D δ φ).map f = ternary_coefficient_matrix_1 e D (δ.map f) (φ.map f) := by
  ext i j
  induction j using Fin.addCases <;>
    simp [ternary_coefficient_matrix_1, shifted_polynomial_family, ← coeff_map, Polynomial.map_mul]

theorem polynomial_combination_split (e D : ℕ) (δ φ : R[X]) (c : Fin (e + D) → R) :
    ∑ j, c j • shifted_polynomial_family e D δ φ j =
      polynomial_of_vector_2 (fun j : Fin e => c (Fin.castAdd D j)) * δ +
        polynomial_of_vector_2 (fun j : Fin D => c (Fin.natAdd e j)) * φ := by
  simp only [Fin.sum_univ_add, shifted_polynomial_family, Fin.addCases_left, Fin.addCases_right,
    polynomial_of_vector_2, Finset.sum_mul, ← C_mul_X_pow_eq_monomial, smul_eq_C_mul, mul_assoc]

theorem coefficient_matrix_mul_vec (e D : ℕ) (δ φ : R[X]) (c : Fin (e + D) → R) (i : Fin (e + D)) :
    (ternary_coefficient_matrix_1 e D δ φ).mulVec c i = (∑ j, c j • shifted_polynomial_family e D δ φ j).coeff i := by
  simp [Matrix.mulVec, dotProduct, ternary_coefficient_matrix_1, finsetSum_coeff, mul_comm]

theorem shifted_family_coeff_eq_zero {e D : ℕ} {δ φ : R[X]} (hδ : δ.natDegree ≤ D)
    (hφ : φ.natDegree ≤ e) (j : Fin (e + D)) {i : ℕ} (hi : e + D ≤ i) :
    (shifted_polynomial_family e D δ φ j).coeff i = 0 := by
  induction j using Fin.addCases <;>
  · simp only [shifted_polynomial_family, Fin.addCases_left, Fin.addCases_right, coeff_X_pow_mul']
    split_ifs
    exacts [coeff_eq_zero_of_natDegree_lt (by omega), rfl]

private theorem polynomial_of_vector_split {e D : ℕ} {δ φ : R[X]}
    (hδ : δ.natDegree ≤ D) (hφ : φ.natDegree ≤ e) (c : Fin (e + D) → R) :
    (ternary_coefficient_matrix_1 e D δ φ).mulVec c = 0 ↔
      polynomial_of_vector_2 (fun j : Fin e => c (Fin.castAdd D j)) * δ +
        polynomial_of_vector_2 (fun j : Fin D => c (Fin.natAdd e j)) * φ = 0 := by
  rw [← polynomial_combination_split]
  refine ⟨fun hc ↦ ?_, fun hc ↦ funext fun i ↦ by simp [coefficient_matrix_mul_vec, hc]⟩
  ext i
  rw [coeff_zero]
  by_cases hi : i < e + D
  · simpa [coefficient_matrix_mul_vec] using congrFun hc ⟨i, hi⟩
  · simp [finsetSum_coeff, shifted_family_coeff_eq_zero hδ hφ _ (not_lt.1 hi)]

private theorem coeff_eq_zero_of_mem_degree_lt {k i : ℕ} {p : R[X]} (hp : p ∈ degreeLT R k)
    (hi : k ≤ i) : p.coeff i = 0 :=
  coeff_eq_zero_of_degree_lt ((mem_degreeLT.1 hp).trans_le (by exact_mod_cast hi))

private def coefficient_linear_map_2 (n : ℕ) : R[X] →ₗ[R] Fin n → R :=
  LinearMap.pi fun j ↦ lcoeff R j

end

section
variable {K : Type} [Field K]

theorem degree_add_rank_le_of_dvd {e D : ℕ} {δ φ h : K[X]} (hδ : δ.natDegree ≤ D) (prime_bound_le : δ ≠ 0)
    (hφ : φ.natDegree ≤ e) (h1 : h ∣ δ) (h2 : h ∣ φ) :
    h.natDegree + (ternary_coefficient_matrix_1 e D δ φ).rank ≤ e + D := by
  obtain ⟨δ', rfl⟩ := h1
  obtain ⟨φ', rfl⟩ := h2
  have log_height_linear_family : h ≠ 0 := left_ne_zero_of_mul prime_bound_le
  have parameter_le : δ' ≠ 0 := right_ne_zero_of_mul prime_bound_le
  set k := h.natDegree
  have h_ne_93 : k + δ'.natDegree ≤ D := (natDegree_mul log_height_linear_family parameter_le).symm.le.trans hδ
  have hu : ∀ w ∈ degreeLT K k, ∀ i, e ≤ i → (w * φ').coeff i = 0 := by
    intro w hw i hi
    rcases eq_or_ne φ' 0 with rfl | h_arg_9936
    · simp
    · have := (natDegree_mul log_height_linear_family h_arg_9936).symm.le.trans hφ
      exact coeff_mul_eq_zero_of_degree_bound (fun _ ↦ coeff_eq_zero_of_mem_degree_lt hw) le_rfl i (by omega)
  have wed_100 : ∀ w ∈ degreeLT K k, ∀ i, D ≤ i → (w * -δ').coeff i = 0 := fun w hw i hi ↦
    coeff_mul_eq_zero_of_degree_bound (fun _ ↦ coeff_eq_zero_of_mem_degree_lt hw) (natDegree_neg δ').le i
      (by omega)
  let Ψ : degreeLT K k →ₗ[K] Fin (e + D) → K :=
    LinearMap.pi (Fin.addCases
      (fun j : Fin e ↦ lcoeff K j ∘ₗ LinearMap.mulRight K φ' ∘ₗ (degreeLT K k).subtype)
      (fun j : Fin D ↦ lcoeff K j ∘ₗ LinearMap.mulRight K (-δ') ∘ₗ (degreeLT K k).subtype))
  have exists_det_difference_representation :
      LinearMap.range Ψ ≤ LinearMap.ker (ternary_coefficient_matrix_1 e D (h * δ') (h * φ')).mulVecLin := by
    rintro _ ⟨⟨w, hw⟩, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, polynomial_of_vector_split hδ hφ]
    simp only [Ψ, LinearMap.pi_apply, Fin.addCases_left, Fin.addCases_right, LinearMap.comp_apply,
      lcoeff_apply, LinearMap.mulRight_apply, Submodule.subtype_apply]
    rw [of_vector_coeff (hu w hw), of_vector_coeff (wed_100 w hw)]
    ring
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨w, hw⟩ hw0
    have : w * -δ' = 0 := by
      ext i
      rcases lt_or_ge i D with hi | hi
      · rw [coeff_zero]
        have := congrFun hw0 (Fin.natAdd e ⟨i, hi⟩)
        simpa only [Ψ, LinearMap.pi_apply, Fin.addCases_right, LinearMap.comp_apply, lcoeff_apply,
          LinearMap.mulRight_apply, Submodule.subtype_apply, Pi.zero_apply, mul_neg, coeff_neg,
          neg_eq_zero] using this
      · exact wed_100 w hw i hi
    simpa [parameter_le, Subtype.ext_iff] using this
  have hle := (LinearMap.finrank_range_of_inj hinj).symm.trans_le (Submodule.finrank_mono exists_det_difference_representation)
  have hrn :=
    LinearMap.finrank_range_add_finrank_ker (ternary_coefficient_matrix_1 e D (h * δ') (h * φ')).mulVecLin
  rw [(degreeLTEquiv K k).finrank_eq, finrank_fin_fun] at hle
  rw [finrank_fin_fun] at hrn
  rw [Matrix.rank]
  omega

theorem le_gcd_degree_add_rank [DecidableEq K] {e D : ℕ} {δ φ : K[X]} (hδ : δ.natDegree = D)
    (prime_bound_le : δ ≠ 0) (hφ : φ.natDegree ≤ e) :
    e + D ≤ (gcd φ δ).natDegree + (ternary_coefficient_matrix_1 e D δ φ).rank := by
  set g := gcd φ δ
  have hg0 : g ≠ 0 := fun h ↦ prime_bound_le ((gcd_eq_zero_iff _ _).1 h).2
  have hcop : IsCoprime (φ / g) (δ / g) := isCoprime_div_gcd_div_gcd prime_bound_le
  have h_le_5167 : g * (δ / g) = δ := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_right φ δ)
  have hφg : g * (φ / g) = φ := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_left φ δ)
  have parameter_le : δ / g ≠ 0 := fun h ↦ prime_bound_le (by rw [← h_le_5167, h, mul_zero])
  set s := (δ / g).natDegree
  have hgs : g.natDegree + s = D := by rw [← natDegree_mul hg0 parameter_le, h_le_5167, hδ]
  let Θ :
      LinearMap.ker (ternary_coefficient_matrix_1 e D δ φ).mulVecLin × degreeLT K s →ₗ[K] Fin D → K :=
    (LinearMap.funLeft K K (Fin.natAdd e) ∘ₗ Submodule.subtype _).coprod
      (coefficient_linear_map_2 D ∘ₗ (degreeLT K s).subtype)
  have hΘ : Function.Injective Θ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨c, hc⟩, ⟨r, hr⟩⟩ hx
    have wed_100 : polynomial_of_vector_2 (fun j : Fin D => c (Fin.natAdd e j)) = -r := by
      rw [← of_vector_coeff (n := D) (p := -r) fun i hi ↦ by
        rw [coeff_neg, coeff_eq_zero_of_mem_degree_lt hr (by omega), neg_zero]]
      refine congrArg polynomial_of_vector_2 (funext fun j ↦ ?_)
      simpa [Θ, coefficient_linear_map_2, eq_neg_iff_add_eq_zero] using congrFun hx j
    have hu := (polynomial_of_vector_split hδ.le hφ c).1 hc
    rw [wed_100] at hu
    set u := polynomial_of_vector_2 (fun j : Fin e => c (Fin.castAdd D j))
    have hr0 : r = 0 := by
      have hdvd : δ / g ∣ r * (φ / g) := ⟨u, mul_left_cancel₀ hg0 <| by
        linear_combination r * hφg - u * h_le_5167 - hu⟩
      by_contra eva_108
      have := natDegree_le_of_dvd (hcop.symm.dvd_of_dvd_mul_right hdvd) eva_108
      have := (natDegree_lt_iff_degree_lt eva_108).2 (mem_degreeLT.1 hr)
      omega
    subst hr0
    have hu0 : u = 0 := by simpa [prime_bound_le] using hu
    have hc0 : c = 0 := by
      funext j
      induction j using Fin.addCases with
      | left j => simpa [u, coeff_of_vector] using congrArg (coeff · j) hu0
      | right j => simpa [coeff_of_vector] using congrArg (coeff · j) wed_100
    subst hc0
    rfl
  have hle := LinearMap.finrank_le_finrank_of_injective hΘ
  have hrn := LinearMap.finrank_range_add_finrank_ker (ternary_coefficient_matrix_1 e D δ φ).mulVecLin
  rw [finrank_prod, finrank_fin_fun, (degreeLTEquiv K s).finrank_eq, finrank_fin_fun] at hle
  rw [finrank_fin_fun] at hrn
  rw [Matrix.rank]
  omega

end

end ExplicitBounds_1
