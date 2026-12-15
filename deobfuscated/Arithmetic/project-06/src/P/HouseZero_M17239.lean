import P.ExistsHomogeneousExtension_M82947
import P.FgAdjoinAndIsTranscendenceBasis_M04365
import P.FgAdjoinAndIsTranscendenceBasis_M11848

noncomputable section
namespace w_arith.D
open NumberField Polynomial Ari_102
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section Derivative
variable {R : Type} [CommRing R]

def binary_polynomial_operator (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) : (MvPolynomial (Fin 2) R)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def binary_polynomial_transform_1 (G : (MvPolynomial (Fin 2) R)[X]) (α β : R) (lam : MvPolynomial (Fin 2) R) :
    (MvPolynomial (Fin 2) R)[X] :=
  C (MvPolynomial.C α) * binary_polynomial_operator 0 G + C (MvPolynomial.C β) * binary_polynomial_operator 1 G + C lam * derivative G

theorem specialization_eq_bivariate_coeffs {K : Type} [Field K] (G : (OrthogonalTripotentDecomposition K)[X]) (α β : K) (lam : OrthogonalTripotentDecomposition K) : binary_polynomial_transform_1 G α β lam = specialize_bivariate_coeffs_2 G α β lam :=
  rfl

theorem coeff_partial_derivative_4 (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) (j : ℕ) :
    (binary_polynomial_operator i G).coeff j = MvPolynomial.pderiv i (G.coeff j) := by
  rw [binary_polynomial_operator, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, map_zero]

theorem coeff_directional_derivative_2 (G : (MvPolynomial (Fin 2) R)[X]) (α β : R) (lam : MvPolynomial (Fin 2) R) (j : ℕ) :
    (binary_polynomial_transform_1 G α β lam).coeff j = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff j) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff j) + lam * (G.coeff (j + 1) * ((j : MvPolynomial (Fin 2) R) + 1)) := by
  simp only [binary_polynomial_transform_1, Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_partial_derivative_4, Polynomial.coeff_derivative]

theorem map_polynomial_substitution_2 {S : Type} [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) (α β : R)
    (lam : MvPolynomial (Fin 2) R) :
    (binary_polynomial_transform_1 G α β lam).map (MvPolynomial.map f) =
      binary_polynomial_transform_1 (G.map (MvPolynomial.map f)) (f α) (f β) (MvPolynomial.map f lam) := by
  ext1 j
  simp only [Polynomial.coeff_map, coeff_directional_derivative_2, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.pderiv_map,
    map_natCast, map_one]

private theorem derivative_coeff_homogeneous_1 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : WeightedMonicPolynomial a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [Polynomial.coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · have hc : ((i : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((i : R) + 1) := by simp
    rw [hc]
    have := (hG.hom (i + 1) hi).mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : R) + 1))
    rw [add_zero, show N - (i + 1) = N - 1 - i by omega, Nat.mul_sub] at this
    exact this
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

private theorem derivative_coeff_eq_zero_of_le {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : WeightedMonicPolynomial a N G) {i : ℕ}
    (hi : N ≤ i) : (derivative G).coeff i = 0 := by
  rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]

theorem directional_coeff_eq_zero {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : WeightedMonicPolynomial a N G) {α β : R}
    {lam : MvPolynomial (Fin 2) R} {i : ℕ} (hi : N ≤ i) : (binary_polynomial_transform_1 G α β lam).coeff i = 0 := by
  have hc0 : G.coeff (i + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)
  have hp : ∀ k : Fin 2, MvPolynomial.pderiv k (G.coeff i) = 0 := by
    intro k
    rcases eq_or_lt_of_le hi with h | h
    · rw [← h, ← hG.deg, hG.monic.coeff_natDegree]
      exact Derivation.map_one_eq_zero _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h), map_zero]
  rw [coeff_directional_derivative_2, hp 0, hp 1, hc0]
  simp

private theorem is_homogeneous_of_degree_eq {φ : MvPolynomial (Fin 2) R} {m n : ℕ} (h : φ.IsHomogeneous m) (e : m = n) :
    φ.IsHomogeneous n :=
  e ▸ h

theorem transformed_coeff_homogeneous {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : WeightedMonicPolynomial a N G) (ha : 1 ≤ a)
    {lam : MvPolynomial (Fin 2) R} (homogeneous_pred : lam.IsHomogeneous (a - 1)) (α β : R) (i : ℕ) :
    ((binary_polynomial_transform_1 G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  rw [coeff_directional_derivative_2]
  by_cases hi : i < N
  · obtain ⟨q, rfl⟩ : ∃ q, N = i + 1 + q := ⟨N - i - 1, by omega⟩
    have e1 : a * (i + 1 + q - i) = a * i + a + a * q - a * i := by
      rw [show i + 1 + q - i = q + 1 by omega]
      ring_nf
      omega
    have e2 : a * (i + 1 + q) = a * i + a + a * q := by ring
    have spe_100 : a * (i + 1 + q - (i + 1)) = a * q := by rw [show i + 1 + q - (i + 1) = q by omega]
    have h_ne_zero_631 := hG.hom i (by omega)
    have continuous_matrix_eq := hG.hom (i + 1) (by omega)
    rw [spe_100] at continuous_matrix_eq
    rw [e1] at h_ne_zero_631
    have hc : ((i : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((i : R) + 1) := by simp
    rw [hc, e2]
    generalize a * i = x at *
    generalize a * q = y at *
    have t1 := is_homogeneous_of_degree_eq ((MvPolynomial.isHomogeneous_C _ α).mul (h_ne_zero_631.pderiv (i := 0)))
      (show 0 + (x + a + y - x - 1) = x + a + y - 1 - x by omega)
    have t2 := is_homogeneous_of_degree_eq ((MvPolynomial.isHomogeneous_C _ β).mul (h_ne_zero_631.pderiv (i := 1)))
      (show 0 + (x + a + y - x - 1) = x + a + y - 1 - x by omega)
    have matrix_submodule_bound_combined := is_homogeneous_of_degree_eq (homogeneous_pred.mul (continuous_matrix_eq.mul (MvPolynomial.isHomogeneous_C _ ((i : R) + 1))))
      (show a - 1 + (y + 0) = x + a + y - 1 - x by omega)
    exact (t1.add t2).add matrix_submodule_bound_combined
  · rw [← coeff_directional_derivative_2, directional_coeff_eq_zero hG (not_lt.1 hi)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem weighted_monic_of_singular_chart {K : Type} [Field K] {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) : WeightedMonicPolynomial a N G :=
  ⟨hG.monic, hG.deg, hG.hom⟩

theorem resultant_derivative_homogeneous {K : Type} [Field K] {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) :
    (exists_residue_specialization G (derivative G)).IsHomogeneous (N * (a * (N - 1))) :=
  residue_specialization_homogeneous hG (derivative_coeff_homogeneous_1 (weighted_monic_of_singular_chart hG))
    (fun i hi => derivative_coeff_eq_zero_of_le (weighted_monic_of_singular_chart hG) (by have := Nat.lt_of_mul_lt_mul_left hi; omega))

theorem specialized_resultant_homogeneous {K : Type} [Field K] {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) (ha : 1 ≤ a)
    {lam : OrthogonalTripotentDecomposition K} (homogeneous_pred : lam.IsHomogeneous (a - 1)) (α β : K) :
    (exists_residue_specialization G (specialize_bivariate_coeffs_2 G α β lam)).IsHomogeneous (N * (a * N - 1)) := by
  rw [← specialization_eq_bivariate_coeffs]
  refine residue_specialization_homogeneous hG (transformed_coeff_homogeneous (weighted_monic_of_singular_chart hG) ha homogeneous_pred α β) (fun i hi => ?_)
  refine directional_coeff_eq_zero (weighted_monic_of_singular_chart hG) ?_
  by_contra h
  have h1 := Nat.mul_le_mul_left a (show i + 1 ≤ N by omega)
  rw [Nat.mul_add, mul_one] at h1
  generalize a * i = x at *
  generalize a * N = y at *
  omega

end Derivative

section CommonModulusApproximation_1
variable {F : Type} [Field F] [NumberField F]

private theorem house_zero_3 : house (0 : F) = 0 := by simp [house]

private theorem house_sum_le_2 {ι : Type} (s : Finset ι) (f : ι → F) : house (∑ i ∈ s, f i) ≤ ∑ i ∈ s, house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [house_zero_3]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (house_add_le _ _).trans (add_le_add_right ih _)

private theorem house_nat_cast_le_1 (n : ℕ) : house (n : F) ≤ n := by
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).2 fun φ => ?_
  have : (canonicalEmbedding F (n : F)) φ = (n : ℂ) := by simp
  rw [this, Complex.norm_natCast]

private theorem house_le_exp_of_height_bound {x : F} {b : ℝ} (h : Real.log (max 1 (house x)) ≤ b) : house x ≤ Real.exp b := by
  calc house x ≤ max 1 (house x) := le_max_right _ _
    _ = Real.exp (Real.log (max 1 (house x))) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp b := Real.exp_le_exp.2 h

theorem log_house_mul_le (x y : F) :
    Real.log (max 1 (house (x * y))) ≤ Real.log (max 1 (house x)) + Real.log (max 1 (house y)) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact (house_mul_le x y).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem log_house_sum_le {ι : Type} (s : Finset ι) (f : ι → F) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, Real.log (max 1 (house (f i))) ≤ b) :
    Real.log (max 1 (house (∑ i ∈ s, f i))) ≤ b + s.card := by
  have h1 : house (∑ i ∈ s, f i) ≤ s.card * Real.exp b := by
    refine (house_sum_le_2 s f).trans ?_
    calc ∑ i ∈ s, house (f i) ≤ ∑ _i ∈ s, Real.exp b := Finset.sum_le_sum fun i hi => house_le_exp_of_height_bound (h i hi)
      _ = s.card * Real.exp b := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : max 1 (house (∑ i ∈ s, f i)) ≤ (s.card + 1) * Real.exp b := by
    have := Real.one_le_exp hb
    refine max_le ?_ ?_ <;> nlinarith [Real.exp_pos b]
  calc Real.log (max 1 (house (∑ i ∈ s, f i))) ≤ Real.log ((s.card + 1) * Real.exp b) :=
        Real.log_le_log (by positivity) h2
    _ = Real.log (s.card + 1) + b := by rw [Real.log_mul (by positivity) (Real.exp_pos b).ne', Real.log_exp]
    _ ≤ b + s.card := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < s.card + 1 by positivity)
        linarith

theorem log_house_add_le {x y : F} {b : ℝ} (hb : 0 ≤ b) (hx : Real.log (max 1 (house x)) ≤ b)
    (hy : Real.log (max 1 (house y)) ≤ b) : Real.log (max 1 (house (x + y))) ≤ b + 2 := by
  have := log_house_sum_le (Finset.univ : Finset (Fin 2)) ![x, y] hb (fun i _ => by fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two] using this

theorem log_house_nat_cast_le (n : ℕ) : Real.log (max 1 (house (n : F))) ≤ n := by
  have h := house_nat_cast_le_1 (F := F) n
  calc Real.log (max 1 (house (n : F))) ≤ Real.log (max 1 (n : ℝ)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl h)
    _ ≤ max 1 (n : ℝ) - 1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
    _ ≤ n := by rcases le_total (1 : ℝ) n with h' | h' <;> simp [h']

private theorem card_support_le_of_homogeneous {R : Type} [CommRing R] {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) :
    P.support.card ≤ n + 1 := by
  have hsub : P.support ⊆ (Finset.range (n + 1)).image (fun j => Finsupp.single 0 (n - j) + Finsupp.single 1 j) := by
    intro m hm
    have h := support_exponents_add_eq_degree hP hm
    rw [Finset.mem_image]
    refine ⟨m 1, Finset.mem_range.2 (by omega), ?_⟩
    ext i
    fin_cases i <;> simp <;> omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

theorem support_degree_le_product {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : WeightedMonicPolynomial a N G) (i : ℕ) {m : Fin 2 →₀ ℕ} (hm : m ∈ (G.coeff i).support) : m 0 + m 1 ≤ a * N := by
  by_cases hi : i ≤ N
  · rw [support_exponents_add_eq_degree (hG.hom i hi) hm]
    exact Nat.mul_le_mul_left a (Nat.sub_le N i)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hm
    simp at hm

theorem transformed_coeff_log_bound {a N : ℕ} {rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : WeightedMonicPolynomial a N rational_matrix_algebra_extension_condition) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (combine_polynomial_atlases : ∀ i m, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ)
    (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((derivative rational_matrix_algebra_extension_condition).coeff i).coeff m : 𝓞 F) : F))) ≤ Λ + N := by
  have hc : ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1) = MvPolynomial.C ((i : 𝓞 F) + 1) := by simp
  rw [Polynomial.coeff_derivative, hc, mul_comm, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · have h1 := log_house_mul_le ((i : F) + 1) (((rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff m : 𝓞 F) : F)
    have h3 : Real.log (max 1 (house ((i : F) + 1))) ≤ N := by
      have := log_house_nat_cast_le (F := F) (i + 1)
      push_cast at this
      exact this.trans (by exact_mod_cast hi)
    push_cast
    linarith [combine_polynomial_atlases (i + 1) m]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    have h0 : Real.log (max 1 (house ((0 : 𝓞 F) : F))) = 0 := by simp [house_zero_3]
    simp only [MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
    rw [h0]
    positivity

theorem log_max_one_house_zero : Real.log (max 1 (house ((0 : 𝓞 F) : F))) = 0 := by simp [house_zero_3]

theorem log_house_mul_le_add (x y : 𝓞 F) : Real.log (max 1 (house ((x * y : 𝓞 F) : F))) ≤
    Real.log (max 1 (house ((x : 𝓞 F) : F))) + Real.log (max 1 (house ((y : 𝓞 F) : F))) := by
  have h : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := map_mul (algebraMap (𝓞 F) F) x y
  rw [h]
  exact log_house_mul_le _ _

theorem log_house_add_le_1 {x y : 𝓞 F} {b : ℝ} (hb : 0 ≤ b) (hx : Real.log (max 1 (house ((x : 𝓞 F) : F))) ≤ b)
    (hy : Real.log (max 1 (house ((y : 𝓞 F) : F))) ≤ b) : Real.log (max 1 (house ((x + y : 𝓞 F) : F))) ≤ b + 2 := by
  have h : ((x + y : 𝓞 F) : F) = (x : F) + (y : F) := map_add (algebraMap (𝓞 F) F) x y
  rw [h]
  exact log_house_add_le hb hx hy

theorem log_house_sum_le_1 {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, Real.log (max 1 (house ((f i : 𝓞 F) : F))) ≤ b) :
    Real.log (max 1 (house ((∑ i ∈ s, f i : 𝓞 F) : F))) ≤ b + s.card := by
  have h' : ((∑ i ∈ s, f i : 𝓞 F) : F) = ∑ i ∈ s, ((f i : 𝓞 F) : F) := map_sum (algebraMap (𝓞 F) F) f s
  rw [h']
  exact log_house_sum_le s _ hb h

theorem log_house_nat_succ_le (n : ℕ) : Real.log (max 1 (house (((n : 𝓞 F) + 1 : 𝓞 F) : F))) ≤ n + 1 := by
  have h : (((n : 𝓞 F) + 1 : 𝓞 F) : F) = ((n + 1 : ℕ) : F) := by
    rw [← Nat.cast_succ]
    exact map_natCast (algebraMap (𝓞 F) F) (n + 1)
  rw [h]
  exact_mod_cast log_house_nat_cast_le (F := F) (n + 1)

theorem homogeneous_coefficient_height_bound {a N : ℕ} {rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : WeightedMonicPolynomial a N rational_matrix_algebra_extension_condition) (ha : 1 ≤ a)
    {α β : 𝓞 F} {lam : MvPolynomial (Fin 2) (𝓞 F)} (homogeneous_pred : lam.IsHomogeneous (a - 1)) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (combine_polynomial_atlases : ∀ i m, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ)
    (hα : Real.log (max 1 (house ((α : 𝓞 F) : F))) ≤ Λ) (hβ : Real.log (max 1 (house ((β : 𝓞 F) : F))) ≤ Λ)
    (hl : ∀ m, Real.log (max 1 (house ((lam.coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((binary_polynomial_transform_1 rational_matrix_algebra_extension_condition α β lam).coeff i).coeff m : 𝓞 F) : F))) ≤
      2 * Λ + (a * N + N + a + 4 : ℕ) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have ha' : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  set b : ℝ := 2 * Λ + ((a : ℝ) * N + N + a) with hb
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := by positivity
  have haN : 0 ≤ (a : ℝ) * N := by positivity
  have hT : ∀ (k : Fin 2) (γ : 𝓞 F), Real.log (max 1 (house ((γ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house (((MvPolynomial.C γ * MvPolynomial.pderiv k (rational_matrix_algebra_extension_condition.coeff i)).coeff m : 𝓞 F) : F))) ≤ b := by
    intro k γ hγ
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv]
    by_cases hc : (rational_matrix_algebra_extension_condition.coeff i).coeff (m + Finsupp.single k 1) = 0
    · rw [hc, zero_mul, mul_zero, log_max_one_house_zero]
      exact analytic_polynomial_condition_of_special_linear
    · have hmem : m + Finsupp.single k 1 ∈ (rational_matrix_algebra_extension_condition.coeff i).support := MvPolynomial.mem_support_iff.2 hc
      have exists_weighted_homogeneous_monic_relation := support_degree_le_product hG i hmem
      have uniform_intermediate_valuation_condition_1 : m k + 1 ≤ a * N := by
        fin_cases k <;> simp at exists_weighted_homogeneous_monic_relation ⊢ <;> omega
      have h1 := log_house_mul_le_add γ ((rational_matrix_algebra_extension_condition.coeff i).coeff (m + Finsupp.single k 1) * ((m k : 𝓞 F) + 1))
      have h2 := log_house_mul_le_add ((rational_matrix_algebra_extension_condition.coeff i).coeff (m + Finsupp.single k 1)) ((m k : 𝓞 F) + 1)
      have h3 := log_house_nat_succ_le (F := F) (m k)
      have h4 : ((m k : ℕ) : ℝ) + 1 ≤ (a : ℝ) * N := by exact_mod_cast uniform_intermediate_valuation_condition_1
      linarith [combine_polynomial_atlases i (m + Finsupp.single k 1)]
  have hL : Real.log (max 1 (house (((lam * (rational_matrix_algebra_extension_condition.coeff (i + 1) * ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1))).coeff m :
      𝓞 F) : F))) ≤ b + 2 := by
    have hc : ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1) = MvPolynomial.C ((i : 𝓞 F) + 1) := by simp
    rw [hc]
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff lam, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hcard : (lam.support.card : ℝ) ≤ a := by
      have := card_support_le_of_homogeneous homogeneous_pred
      exact_mod_cast (show lam.support.card ≤ a by omega)
    have hs := log_house_sum_le_1 lam.support
      (fun v => (MvPolynomial.monomial v (lam.coeff v) * (rational_matrix_algebra_extension_condition.coeff (i + 1) * MvPolynomial.C ((i : 𝓞 F) + 1))).coeff m)
      (b := 2 * Λ + N) (by positivity) (fun v _ => ?_)
    · linarith
    rw [MvPolynomial.coeff_monomial_mul']
    split_ifs with wed_100
    · rw [mul_comm (rational_matrix_algebra_extension_condition.coeff (i + 1)), MvPolynomial.coeff_C_mul]
      by_cases hi : i + 1 ≤ N
      · have h1 := log_house_mul_le_add (lam.coeff v) (((i : 𝓞 F) + 1) * (rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff (m - v))
        have h2 := log_house_mul_le_add ((i : 𝓞 F) + 1) ((rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff (m - v))
        have h3 := log_house_nat_succ_le (F := F) i
        have h4 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
        linarith [hl v, combine_polynomial_atlases (i + 1) (m - v)]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
        simp only [MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
        rw [log_max_one_house_zero]
        positivity
    · rw [log_max_one_house_zero]
      positivity
  rw [coeff_directional_derivative_2, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
  have h12 := log_house_add_le_1 analytic_polynomial_condition_of_special_linear (hT 0 α hα) (hT 1 β hβ)
  have h_loc_14675 := log_house_add_le_1 (by positivity) h12 hL
  have hcast : ((a * N + N + a + 4 : ℕ) : ℝ) = (a : ℝ) * N + N + a + 4 := by push_cast; ring
  rw [hcast]
  linarith

end CommonModulusApproximation_1

section Main

private theorem homogeneous_of_map_homogeneous {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) {φ : MvPolynomial (Fin 2) R} {n : ℕ} (h : (MvPolynomial.map f φ).IsHomogeneous n) :
    φ.IsHomogeneous n := fun d hd => h (by rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff f hf])

private theorem witt_polynomial_map_eq_map {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (padic_matrix_set_transform p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    witt_polynomial_map σ G = G.map (MvPolynomial.map (witt_constant_coeff_1.comp σ)) := by
  rw [witt_polynomial_map, Polynomial.map_map]
  congr 1
  ext <;> simp

def scaled_pred_sum (a N : ℕ) : ℕ := N * (a * N - 1) + N * (a * (N - 1))

def recursive_degree_estimate_1 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (2 * scaled_pred_sum a N + 2) * (cr a N d * (a * N + N + a + 6) + 2 * scaled_pred_sum a N + 3)

theorem recursive_degree_bound_spec_2 {cr : ℕ → ℕ → ℕ → ℕ} (hrk : rank_le_specialized_rank_away_from_exception) (is_unit_of_matrix_base_change : bivariate_resultant_map) (log_height_le_of_size_bound : ternary_growth_condition cr) :
    generator_bound_condition (recursive_degree_estimate_1 cr) := by
  intro a N d F _ _ hd rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326 Λ hΛ hne_107 h_mem_428 hei_103 combine_polynomial_atlases h_loc_20484 h_loc_17461 nonvanishing_on_closed_ball_of_frequently
  classical
  have h_inj_60 : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  obtain ⟨e, he⟩ : ∃ e, N * (a * N - 1) = e := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, N * (a * (N - 1)) = D := ⟨_, rfl⟩
  have hS : scaled_pred_sum a N = e + D := by rw [scaled_pred_sum, he, hD]
  have h_loc_21149 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (bivariate_resultant_1 rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition)) =
      exists_residue_specialization (rational_matrix_algebra_extension_condition.map (MvPolynomial.map f)) (derivative (rational_matrix_algebra_extension_condition.map (MvPolynomial.map f))) := by
    intro K _ f
    rw [is_unit_of_matrix_base_change (𝓞 F) K f rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition) hne_107.monic, Polynomial.derivative_map]
    rfl
  have h_loc_18251 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (bivariate_resultant_1 rational_matrix_algebra_extension_condition (binary_polynomial_transform_1 rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326)) =
      exists_residue_specialization (rational_matrix_algebra_extension_condition.map (MvPolynomial.map f)) (specialize_bivariate_coeffs_2 (rational_matrix_algebra_extension_condition.map (MvPolynomial.map f)) (f α₁) (f β₁) (MvPolynomial.map f h_arg_5326)) := by
    intro K _ f
    rw [is_unit_of_matrix_base_change (𝓞 F) K f rational_matrix_algebra_extension_condition _ hne_107.monic, map_polynomial_substitution_2]
    rfl
  have h_loc_1869 := h_loc_21149 F (algebraMap (𝓞 F) F)
  have h_loc_21889 := h_loc_18251 F (algebraMap (𝓞 F) F)
  have h_loc_24721 := resultant_derivative_homogeneous h_mem_428.form
  have h_loc_20106 := specialized_resultant_homogeneous h_mem_428.form h_mem_428.a1 h_mem_428.homogeneous_pred (α₁ : F) (β₁ : F)
  rw [hD] at h_loc_24721
  rw [he] at h_loc_20106
  have h_loc_10769 : (bivariate_resultant_1 rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition)).IsHomogeneous D := homogeneous_of_map_homogeneous h_inj_60 (by rw [h_loc_1869]; exact h_loc_24721)
  have h_loc_21768 : (bivariate_resultant_1 rational_matrix_algebra_extension_condition (binary_polynomial_transform_1 rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326)).IsHomogeneous e :=
    homogeneous_of_map_homogeneous h_inj_60 (by rw [h_loc_21889]; exact h_loc_20106)
  have h_loc_317 : h_arg_5326.IsHomogeneous (a - 1) := homogeneous_of_map_homogeneous h_inj_60 h_mem_428.homogeneous_pred
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hB0 : (0 : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hBN : (N : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ a * N + N + a + 4 by omega)
  set L : ℝ := 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ) with hL
  have h_lt_325 : 0 ≤ L := by positivity
  have h_loc_11858 : ∀ i m, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ L := fun i m => by
    have := combine_polynomial_atlases i m
    linarith
  have h_loc_15832 := log_height_le_of_size_bound a N d F hd rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition) L h_lt_325 hne_107
    ((Polynomial.natDegree_derivative_le rational_matrix_algebra_extension_condition).trans (by rw [hne_107.deg]; omega))
    (fun i => (derivative_coeff_homogeneous_1 hne_107 i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left a (Nat.sub_le N 1))))
    h_loc_11858 (fun i m => by have := transformed_coeff_log_bound hne_107 hΛ combine_polynomial_atlases i m; linarith)
  have h_loc_15388 := log_height_le_of_size_bound a N d F hd rational_matrix_algebra_extension_condition (binary_polynomial_transform_1 rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326) L h_lt_325 hne_107
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => directional_coeff_eq_zero hne_107 hi.le)
    (fun i => (transformed_coeff_homogeneous hne_107 h_mem_428.a1 h_loc_317 α₁ β₁ i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    h_loc_11858 (fun i m => by have := homogeneous_coefficient_height_bound hne_107 h_mem_428.a1 h_loc_317 hΛ combine_polynomial_atlases h_loc_20484 h_loc_17461 nonvanishing_on_closed_ball_of_frequently i m; linarith)
  set l : ℝ := (cr a N d : ℝ) * (1 + L) with hl
  have hlo_200 : 0 ≤ l := by positivity
  have hentry : ∀ P : MvPolynomial (Fin 2) (𝓞 F), ∀ n, P.IsHomogeneous n →
      (∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ l) →
      ∀ k, Real.log (max 1 (house (((atlas_endomorphism P).coeff k : 𝓞 F) : F))) ≤ l := by
    intro P n hP hb k
    obtain ⟨m, hm⟩ := exists_coeff_of_homogeneous hP k
    rw [hm]
    exact hb m
  set A := ternary_coefficient_matrix_1 e D (atlas_endomorphism (bivariate_resultant_1 rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition))) (atlas_endomorphism (bivariate_resultant_1 rational_matrix_algebra_extension_condition (binary_polynomial_transform_1 rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326)))
    with hA
  have h_loc_23078 : ∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [hA, ternary_coefficient_matrix_1, Matrix.of_apply, shifted_polynomial_family, Fin.addCases_left]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ h_loc_10769 h_loc_15832 _
      · rw [log_max_one_house_zero]
        exact hlo_200
    | right j =>
      simp only [hA, ternary_coefficient_matrix_1, Matrix.of_apply, shifted_polynomial_family, Fin.addCases_right]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ h_loc_21768 h_loc_15388 _
      · rw [log_max_one_house_zero]
        exact hlo_200
  obtain ⟨E₁, h_loc_9427, h_arg_12153, h_arg_13301⟩ := hrk d F hd (e + D) (e + D) A l hlo_200 h_loc_23078
  set A₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => (atlas_endomorphism (bivariate_resultant_1 rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition))).coeff D
    with hA₀
  obtain ⟨E₂, h_loc_11752, h_arg_10870, h_arg_3016⟩ := hrk d F hd 1 1 A₀ l hlo_200 (fun _ _ => hentry _ _ h_loc_10769 h_loc_15832 D)
  refine ⟨E₁ * E₂, mul_ne_zero h_loc_9427 h_loc_11752, ?_, ?_⟩
  ·
    have hw : (1 : ℝ) ≤ 1 + Λ := by linarith
    have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have first_period_eq : (0 : ℝ) ≤ ((e + D : ℕ) : ℝ) := Nat.cast_nonneg _
    have h_loc_9209 : (0 : ℝ) ≤ (cr a N d : ℝ) := Nat.cast_nonneg _
    set C : ℝ := (cr a N d : ℝ) * (((a * N + N + a + 4 : ℕ) : ℝ) + 2) with hC
    have analytic_geometry : 0 ≤ C := by positivity
    have h_loc_11375 : l ≤ C * (1 + Λ) := by
      have h1 : (1 : ℝ) + L ≤ (((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ) := by
        rw [hL]
        nlinarith
      calc l = (cr a N d : ℝ) * (1 + L) := rfl
        _ ≤ (cr a N d : ℝ) * ((((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ)) :=
          mul_le_mul_of_nonneg_left h1 h_loc_9209
        _ = C * (1 + Λ) := by rw [hC]; ring
    have h_loc_12726 : Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) ≤ (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1 by positivity)
      nlinarith
    have h_loc_5194 : Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤ (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by positivity)
      push_cast at this ⊢
      nlinarith
    have h1 : derivation_finset_prod E₁ ≤ (d : ℝ) * (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ)) *
        ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      h_arg_12153.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have h2 : derivation_finset_prod E₂ ≤ (d : ℝ) * (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      h_arg_10870.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have hG : ((recursive_degree_estimate_1 cr a N d : ℕ) : ℝ) = (d : ℝ) * (2 * ((e + D : ℕ) : ℝ) + 2) *
        ((cr a N d : ℝ) * (((a * N + N + a + 4 : ℕ) : ℝ) + 2) + 2 * ((e + D : ℕ) : ℝ) + 3) := by
      simp only [recursive_degree_estimate_1, hS]
      push_cast
      ring
    calc derivation_finset_prod (E₁ * E₂) ≤ derivation_finset_prod E₁ + derivation_finset_prod E₂ := translated_modular_norm.integer_height_mul_le _ _
      _ ≤ _ := add_le_add h1 h2
      _ = ((recursive_degree_estimate_1 cr a N d : ℕ) : ℝ) * (1 + Λ) := by
        rw [hG, hC]
        push_cast
        ring
  ·
    intro p _ σ h_loc_19534 _ h h_le_3732 h_loc_110
    set φp : 𝓞 F →+* padic_matrix_set_transform p := witt_constant_coeff_1.comp σ with h_loc_3449
    have h_loc_5437 : ((E₁ : ℤ) : padic_matrix_set_transform p) ≠ 0 := by
      intro h0
      rw [CharP.intCast_eq_zero_iff (padic_matrix_set_transform p) p] at h0
      exact h_loc_19534 (dvd_mul_of_dvd_left h0 _)
    have h_loc_13730 : ((E₂ : ℤ) : padic_matrix_set_transform p) ≠ 0 := by
      intro h0
      rw [CharP.intCast_eq_zero_iff (padic_matrix_set_transform p) p] at h0
      exact h_loc_19534 (dvd_mul_of_dvd_right h0 _)
    have h_loc_10644 := witt_polynomial_map_eq_map σ rational_matrix_algebra_extension_condition
    have h_loc_22085 : MvPolynomial.map φp (bivariate_resultant_1 rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition)) =
        exists_residue_specialization (witt_polynomial_map σ rational_matrix_algebra_extension_condition) (derivative (witt_polynomial_map σ rational_matrix_algebra_extension_condition)) := by
      rw [h_loc_10644]
      exact h_loc_21149 (padic_matrix_set_transform p) φp
    have h_loc_22151 : MvPolynomial.map φp (bivariate_resultant_1 rational_matrix_algebra_extension_condition (binary_polynomial_transform_1 rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326)) = exists_residue_specialization (witt_polynomial_map σ rational_matrix_algebra_extension_condition)
        (specialize_bivariate_coeffs_2 (witt_polynomial_map σ rational_matrix_algebra_extension_condition) (witt_constant_coeff_1 (σ α₁)) (witt_constant_coeff_1 (σ β₁)) (h_arg_5326.map (witt_constant_coeff_1.comp σ))) := by
      rw [h_loc_10644]
      exact h_loc_18251 (padic_matrix_set_transform p) φp
    rw [← h_loc_22085] at h_le_3732
    rw [← h_loc_22151] at h_loc_110
    have h_loc_7962 := h_loc_10769.map φp
    have h_loc_15294 := h_loc_21768.map φp
    have h_ne_zero_190 : algebraMap (𝓞 F) F ((atlas_endomorphism (bivariate_resultant_1 rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition))).coeff D) ≠ 0 := by
      rw [← Polynomial.coeff_map, map_atlas_endomorphism, h_loc_1869, ← eval_zero_one_eq_top_coeff h_loc_24721]
      exact hei_103
    have h_ne_zero_990 : MvPolynomial.eval ![0, 1] (MvPolynomial.map φp (bivariate_resultant_1 rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition))) ≠ 0 := by
      rw [eval_zero_one_eq_top_coeff h_loc_7962, ← map_atlas_endomorphism, Polynomial.coeff_map]
      intro h0
      have hr := h_arg_3016 (padic_matrix_set_transform p) φp h_loc_13730
      have hz : A₀.map φp = 0 := by
        ext i j
        simp [hA₀, h0]
      rw [hz, Matrix.rank_zero] at hr
      have hunit : IsUnit (A₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        exact isUnit_iff_ne_zero.2 (by simpa [hA₀] using h_ne_zero_190)
      rw [Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have val_151 := total_degree_le_specialized_degree h_loc_7962 h_ne_zero_990 h_le_3732
    have h_ne_zero_960 : atlas_endomorphism (MvPolynomial.map φp (bivariate_resultant_1 rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition))) ≠ 0 := by
      intro h0
      apply h_ne_zero_990
      rw [eval_zero_one_eq_top_coeff h_loc_7962, h0, Polynomial.coeff_zero]
    have hD1 := degree_add_rank_le_of_dvd (e := e) ((nat_degree_atlas_endomorphism_le _).trans h_loc_7962.totalDegree_le) h_ne_zero_960
      ((nat_degree_atlas_endomorphism_le _).trans h_loc_15294.totalDegree_le) (map_dvd atlas_endomorphism h_le_3732) (map_dvd atlas_endomorphism h_loc_110)
    have h_loc_15843 : A.map φp = ternary_coefficient_matrix_1 e D (atlas_endomorphism (MvPolynomial.map φp (bivariate_resultant_1 rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition))))
        (atlas_endomorphism (MvPolynomial.map φp (bivariate_resultant_1 rational_matrix_algebra_extension_condition (binary_polynomial_transform_1 rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326)))) := by
      rw [hA, ternary_coefficient_matrix_map, map_atlas_endomorphism, map_atlas_endomorphism]
    have hAF : A.map (algebraMap (𝓞 F) F) = ternary_coefficient_matrix_1 e D
        (atlas_endomorphism (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))))
        (atlas_endomorphism (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (specialize_bivariate_coeffs_2 (map_integral_polynomial rational_matrix_algebra_extension_condition) (α₁ : F) (β₁ : F) (h_arg_5326.map (algebraMap (𝓞 F) F))))) := by
      rw [hA, ternary_coefficient_matrix_map, map_atlas_endomorphism, map_atlas_endomorphism, h_loc_1869, h_loc_21889]
    have hcF : (atlas_endomorphism (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition)))).coeff D ≠ 0 := by
      rw [← eval_zero_one_eq_top_coeff h_loc_24721]
      exact hei_103
    have h_loc_19958 : (atlas_endomorphism (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition)))).natDegree = D :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ((nat_degree_atlas_endomorphism_le _).trans h_loc_24721.totalDegree_le) hcF
    have h_ne_zero_188 : atlas_endomorphism (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hcF
      exact hcF rfl
    have analytic_norm_bound_eq := le_gcd_degree_add_rank (e := e) h_loc_19958 h_ne_zero_188 ((nat_degree_atlas_endomorphism_le _).trans h_loc_20106.totalDegree_le)
    have hC := gcd_endomorphism_degree_bound h_loc_24721 h_loc_20106 h_mem_428.R h_ne_zero_188
    have hrank := h_arg_13301 (padic_matrix_set_transform p) φp h_loc_5437
    rw [h_loc_15843, hAF] at hrank
    omega

end Main

end w_arith.D
