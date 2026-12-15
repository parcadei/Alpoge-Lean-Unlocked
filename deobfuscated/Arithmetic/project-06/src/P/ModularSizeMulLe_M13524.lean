import P.ExistsValuationAdaptedCoordinates_M37040
import P.HouseZero_M17239
import P.FgAdjoinAndIsTranscendenceBasis_M44545
import P.FgAdjoinAndIsTranscendenceBasis_M48609
import P.MapNormAdjoinRoot_M33800

noncomputable section
namespace w_arith.IntegralPoints_1.integral_point_valuation_reduction
open NumberField Polynomial Ari_102
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)
open w_arith.translated_modular_norm (lie_hom_of_commutator)

section Ring
variable {R : Type} [CommRing R]

def bivariate_polynomial_transform_1 (l : ℕ) (G : R[X][X]) : R[X][X] := (l : R[X][X]) * derivative G - D.house_transform_le_1 G

theorem map_prime_local_construction {S : Type} [CommRing S] (f : R →+* S) {G : R[X][X]} (hG : G.Monic) (H : R[X][X]) :
    (isi_100 G H).map f = isi_100 (G.map (mapRingHom f)) (H.map (mapRingHom f)) := by
  have h := D.map_norm_adjoin_root_1 (mapRingHom f) hG H
  rw [coe_mapRingHom] at h
  exact h

theorem rank_one_bounds_map {S : Type} [CommRing S] [Nontrivial S] (f : R →+* S) {a N : ℕ} {G : R[X][X]}
    (hG : ValuativeRankOneBounds a N G) : ValuativeRankOneBounds a N (G.map (mapRingHom f)) :=
  ⟨hG.monic.map _, by rw [hG.monic.natDegree_map, hG.deg], fun i => by
    rw [coeff_map, coe_mapRingHom]; exact natDegree_map_le.trans (hG.wt i)⟩

theorem map_map_ring_hom_comp {S T : Type} [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) (G : R[X][X]) :
    (G.map (mapRingHom f)).map (mapRingHom g) = G.map (mapRingHom (g.comp f)) := by
  rw [Polynomial.map_map, mapRingHom_comp]

theorem map_derivative_difference {S : Type} [CommRing S] (f : R →+* S) (l : ℕ) (G : R[X][X]) :
    (bivariate_polynomial_transform_1 l G).map (mapRingHom f) =
      (l : S[X][X]) * derivative (G.map (mapRingHom f)) - D.house_transform_le_1 (G.map (mapRingHom f)) := by
  rw [bivariate_polynomial_transform_1, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast, derivative_map, D.map_house_transform]

theorem nat_degree_coeff_derivative_le {a N : ℕ} {G : R[X][X]} (hG : ValuativeRankOneBounds a N G) (i : ℕ) :
    ((derivative G).coeff i).natDegree ≤ a * (N - i) := by
  rw [coeff_derivative]
  have hc : ((i : R[X]) + 1) = C ((i : R) + 1) := by simp
  rw [hc]
  exact (natDegree_mul_C_le _ _).trans ((hG.wt (i + 1)).trans (Nat.mul_le_mul_left a (by omega)))

theorem nat_degree_transform_coeff_le {a N : ℕ} {G : R[X][X]} (hG : ValuativeRankOneBounds a N G) (i : ℕ) :
    ((D.house_transform_le_1 G).coeff i).natDegree ≤ a * (N - i) := by
  rw [D.coeff_derivative_transform_1]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hG.wt i))

theorem transformed_coeff_degree_le {a N : ℕ} {G : R[X][X]} (hG : ValuativeRankOneBounds a N G) (l i : ℕ) :
    ((bivariate_polynomial_transform_1 l G).coeff i).natDegree ≤ a * (N - i) := by
  rw [bivariate_polynomial_transform_1, coeff_sub, ← map_natCast (C : R[X] →+* R[X][X]) l, coeff_C_mul]
  refine (natDegree_sub_le _ _).trans (max_le ?_ (nat_degree_transform_coeff_le hG i))
  rw [← map_natCast (C : R →+* R[X]) l]
  exact (natDegree_C_mul_le _ _).trans (nat_degree_coeff_derivative_le hG i)

theorem transformed_degree_le {a N : ℕ} {G : R[X][X]} (hG : ValuativeRankOneBounds a N G) (l : ℕ) :
    (bivariate_polynomial_transform_1 l G).natDegree ≤ N := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · rw [← map_natCast (C : R[X] →+* R[X][X]) l]
    exact (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le _).trans (by rw [hG.deg]; omega))
  · exact (D.bivariate_polynomial_bounds.house_transform_le_1 (A := N) (T := a * N) ⟨hG.deg.le, fun i => (hG.wt i).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))⟩).1

theorem weighted_sum_eq_scaled_eval {K : Type} [Field K] (ψ : R →+* K) (P : R[X]) {n : ℕ} (hP : P.natDegree ≤ n) (m : ℕ)
    (x w : R) (hw : ψ w ≠ 0) :
    ψ (∑ j ∈ Finset.range (n + 1), P.coeff j * x ^ j * w ^ (m * (n - j))) =
      ψ w ^ (m * n) * (P.map ψ).eval (ψ x / ψ w ^ m) := by
  rw [eval_eq_sum_range' (n := n + 1) (lt_of_le_of_lt (natDegree_map_le.trans hP) (Nat.lt_succ_self n)),
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [coeff_map, map_mul, map_mul, map_pow, map_pow, div_pow, ← pow_mul]
  have hsplit : ψ w ^ (m * n) = ψ w ^ (m * (n - j)) * ψ w ^ (m * j) := by
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hj']
  rw [hsplit]
  have h_lt_729 : ψ w ^ (m * j) ≠ 0 := pow_ne_zero _ hw
  field_simp

theorem map_eval_2 {S σ : Type} [CommRing S] (φ : R →+* S) (g : σ → R) (P : MvPolynomial σ R) :
    φ (MvPolynomial.eval g P) = MvPolynomial.eval (φ ∘ g) (MvPolynomial.map φ P) := by
  rw [MvPolynomial.eval_map]
  show φ (MvPolynomial.eval₂ (RingHom.id R) g P) = _
  rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id]

end Ring

section CommonModulusApproximation_1
variable {F : Type} [Field F] [NumberField F]

theorem house_le_exp {v : 𝓞 F} {b : ℝ} (h : lie_hom_of_commutator v ≤ b) : house (v : F) ≤ Real.exp b := by
  calc house (v : F) ≤ max 1 (house (v : F)) := le_max_right _ _
    _ = Real.exp (lie_hom_of_commutator v) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp b := Real.exp_le_exp.2 h

theorem generator_bound_of_house_le {v : 𝓞 F} {b : ℝ} (hb : 0 ≤ b) (h : house (v : F) ≤ Real.exp b) : lie_hom_of_commutator v ≤ b := by
  unfold translated_modular_norm.lie_hom_of_commutator
  rw [Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hb) h

theorem modular_size_mul_le (x y : 𝓞 F) : lie_hom_of_commutator (x * y) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y := D.log_house_mul_le_add x y

theorem translated_modular_norm_one : lie_hom_of_commutator (1 : 𝓞 F) = 0 := by
  unfold translated_modular_norm.lie_hom_of_commutator
  have h : ((1 : 𝓞 F) : F) = ((1 : ℤ) : F) := by simp
  rw [h, house_intCast]
  simp

theorem height_pow_le_mul (x : 𝓞 F) (k : ℕ) : lie_hom_of_commutator (x ^ k) ≤ k * lie_hom_of_commutator x := by
  induction k with
  | zero => rw [pow_zero, translated_modular_norm_one]; simp
  | succ k ih =>
    rw [pow_succ]
    push_cast
    linarith [modular_size_mul_le (x ^ k) x]

theorem bivariate_bound_of_normalized_inverse {G : (𝓞 F)[X][X]} {Λ : ℝ} (h : has_normalized_inverse_data G Λ) : D.bivariate_polynomial_bound G (Real.exp Λ) :=
  fun e => house_le_exp (h e.1 e.2)

theorem normalized_inverse_of_polynomial_bound_1 {G : (𝓞 F)[X][X]} {Λ : ℝ} (hΛ : 0 ≤ Λ) (h : D.bivariate_polynomial_bound G (Real.exp Λ)) : has_normalized_inverse_data G Λ :=
  fun i j => generator_bound_of_house_le hΛ (h (i, j))

theorem bivariate_bound_nat_mul {P : (𝓞 F)[X][X]} {B : ℝ} (n : ℕ) (hP : D.bivariate_polynomial_bound P B) :
    D.bivariate_polynomial_bound ((n : (𝓞 F)[X][X]) * P) (n * B) := by
  rintro ⟨i, j⟩
  have hc : D.projective_coefficient ((n : (𝓞 F)[X][X]) * P) (i, j) = (n : 𝓞 F) * D.projective_coefficient P (i, j) := by
    unfold D.projective_coefficient
    rw [← map_natCast (C : (𝓞 F)[X] →+* (𝓞 F)[X][X]) n, coeff_C_mul, ← map_natCast (C : 𝓞 F →+* (𝓞 F)[X]) n,
      coeff_C_mul]
  rw [hc]
  have h1 : (((n : 𝓞 F) * D.projective_coefficient P (i, j) : 𝓞 F) : F) = ((n : ℤ) : F) * ((D.projective_coefficient P (i, j) : 𝓞 F) : F) := by
    push_cast; rfl
  rw [h1]
  refine (house_mul_le _ _).trans ?_
  rw [house_intCast, show ((|(n : ℤ)| : ℤ) : ℝ) = (n : ℝ) by simp]
  exact mul_le_mul_of_nonneg_left (hP (i, j)) (Nat.cast_nonneg n)

theorem exists_adapted_coordinates_and_inverse_data {a N l : ℕ} {G : (𝓞 F)[X][X]} {Λ : ℝ} (hG : ValuativeRankOneBounds a N G) (hB : has_normalized_inverse_data G Λ)
    (hl : Real.log (l + 1) ≤ Λ) (ha : 1 ≤ a) (hN : 2 ≤ N) :
    has_normalized_inverse_data (bivariate_polynomial_transform_1 l G) (2 * Λ + exists_valuation_adapted_coordinates a N 1) ∧ has_normalized_inverse_data (derivative G) (2 * Λ + exists_valuation_adapted_coordinates a N 1) ∧
      has_normalized_inverse_data G (2 * Λ + exists_valuation_adapted_coordinates a N 1) := by
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (by have := (Nat.cast_nonneg l : (0 : ℝ) ≤ l); linarith)).trans hl
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hb : exists_valuation_adapted_coordinates a N 1 = 30 * a * N ^ 2 := by simp [exists_valuation_adapted_coordinates]
  have h_le_2509 : (N : ℝ) ≤ exists_valuation_adapted_coordinates a N 1 := by rw [hb]; nlinarith
  have h_loc_24828 : ((a * N : ℕ) : ℝ) ≤ exists_valuation_adapted_coordinates a N 1 := by push_cast; rw [hb]; nlinarith
  have analytic_polynomial_condition_of_special_linear : 0 ≤ exists_valuation_adapted_coordinates a N 1 := by rw [hb]; positivity
  have hbe : exists_valuation_adapted_coordinates a N 1 ≤ Real.exp (exists_valuation_adapted_coordinates a N 1) := by linarith [Real.add_one_le_exp (exists_valuation_adapted_coordinates a N 1)]
  have number_field_polynomial_4 : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have h_loc_1640 : (l : ℝ) + 1 ≤ Real.exp Λ := by
    have := Real.exp_le_exp.2 hl
    rwa [Real.exp_log (by positivity)] at this
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (2 * Λ + exists_valuation_adapted_coordinates a N 1) = Real.exp Λ * Real.exp Λ * Real.exp (exists_valuation_adapted_coordinates a N 1) := by
    rw [two_mul, Real.exp_add, Real.exp_add]
  have h_loc_20888 : 0 ≤ 2 * Λ + exists_valuation_adapted_coordinates a N 1 := by linarith
  have hC := bivariate_bound_of_normalized_inverse hB
  have height_bound_scaled_monomial : D.bivariate_polynomial_bounds N (a * N) G :=
    ⟨hG.deg.le, fun i => (hG.wt i).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))⟩
  have h_loc_4808 := D.bivariate_polynomial_bound.derivative_coeff_bound height_bound_scaled_monomial hC
  have h_loc_24193 := D.bivariate_polynomial_bound.house_transform_le_1 height_bound_scaled_monomial hC
  have hH := (bivariate_bound_nat_mul l h_loc_4808).fg_adjoin_and_is_transcendence_basis h_loc_24193
  have h_loc_3752 : 1 ≤ Real.exp (exists_valuation_adapted_coordinates a N 1) := Real.one_le_exp analytic_polynomial_condition_of_special_linear
  have h_loc_1940 : 0 ≤ Real.exp Λ := (Real.exp_pos Λ).le
  refine ⟨normalized_inverse_of_polynomial_bound_1 h_loc_20888 (hH.mono ?_), normalized_inverse_of_polynomial_bound_1 h_loc_20888 (h_loc_4808.mono ?_), normalized_inverse_of_polynomial_bound_1 h_loc_20888 (hC.mono ?_)⟩
  · rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
    have h1 : (l : ℝ) * (N * Real.exp Λ) + ((a * N : ℕ) : ℝ) * Real.exp Λ ≤ ((l : ℝ) + 1) * exists_valuation_adapted_coordinates a N 1 * Real.exp Λ := by
      have hlo_200 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      nlinarith [mul_le_mul_of_nonneg_left h_le_2509 hlo_200]
    have h2 : ((l : ℝ) + 1) * exists_valuation_adapted_coordinates a N 1 * Real.exp Λ ≤ Real.exp Λ * Real.exp (exists_valuation_adapted_coordinates a N 1) * Real.exp Λ := by
      gcongr
    linarith
  · rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
    have : (N : ℝ) ≤ Real.exp Λ * Real.exp (exists_valuation_adapted_coordinates a N 1) := by nlinarith
    nlinarith
  · rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
    nlinarith

end CommonModulusApproximation_1

section Reduction
variable {F : Type} [Field F] [NumberField F]

theorem witt_constant_coeff_ne_zero {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (padic_matrix_set_transform p)) (u : 𝓞 F)
    (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ u) : D.witt_constant_coeff_1 (σ u) ≠ 0 := by
  intro h0
  apply hp
  obtain ⟨v, wed_100⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {u}))
  have h1 : (((Ideal.absNorm (Ideal.span {u}) : ℕ)) : padic_matrix_set_transform p) = 0 := by
    have := congrArg (D.witt_constant_coeff_1.comp σ) wed_100
    rw [map_mul, map_natCast] at this
    rw [← this]
    simp [h0]
  rw [Ideal.absNorm_span_singleton, CharP.cast_eq_zero_iff (padic_matrix_set_transform p) p] at h1
  exact Int.natCast_dvd.2 h1

end Reduction

theorem fac_100 {c e Λ L residue_subspace_relation : ℝ} (hc : 4 ≤ c) (he : 1 ≤ e) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L)
    (h_loc_14464 : residue_subspace_relation = (30 * c) ^ 4 * (1 + (2 * Λ + 30 * c))) :
    50 * e * (c + 1) ^ 2 * (1 + residue_subspace_relation) + (30 * c * e) ^ 10 * (1 + Λ) + e * L + e * L + e * Λ +
      e * (residue_subspace_relation + c * L + (c + 1)) ≤ (30 * c * e) ^ 12 * (1 + Λ) + 30 * c * e * L := by
  have hb1 : 30 * c ≤ 30 * c * e := by nlinarith
  have h_loc_19195 : e ≤ 30 * c * e := by nlinarith
  have hc1 : c + 1 ≤ 30 * c * e := by nlinarith
  have h_le_1170 : 120 ≤ 30 * c * e := by nlinarith
  have h_le_5997 : 0 ≤ residue_subspace_relation := by rw [h_loc_14464]; exact mul_nonneg (by positivity) (by linarith)
  have h_loc_24011 : e * L + e * L + e * (c * L) ≤ 30 * c * e * L := by
    have : 0 ≤ e * L := mul_nonneg (by linarith) hL
    nlinarith
  set b := 30 * c * e with hb
  set T := 1 + Λ with hT
  have pol_110 : 1 ≤ T := by linarith
  have analytic_polynomial_condition_of_special_linear : 0 < b := by linarith
  have h4 : (30 * c) ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ (by linarith) hb1 4
  have combine_arithmetic_bounds : 1 + (2 * Λ + 30 * c) ≤ 3 * b * T := by nlinarith
  have h_le_3785 : residue_subspace_relation ≤ 3 * b ^ 5 * T := by
    rw [h_loc_14464]
    calc (30 * c) ^ 4 * (1 + (2 * Λ + 30 * c)) ≤ b ^ 4 * (3 * b * T) :=
          mul_le_mul h4 combine_arithmetic_bounds (by linarith) (by positivity)
      _ = 3 * b ^ 5 * T := by ring
  have h_le_8493 : 1 ≤ b ^ 5 := one_le_pow₀ (by linarith)
  have h_le_1121 : b ≤ b ^ 5 * T := by
    have : b ≤ b ^ 5 := by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ b) (show 1 ≤ 5 by norm_num)
    nlinarith
  have h_le_3883 : 0 < b ^ 8 := pow_pos analytic_polynomial_condition_of_special_linear 8
  have h_le_2351 : 0 < b ^ 6 := pow_pos analytic_polynomial_condition_of_special_linear 6
  have eip_100 : b ^ 8 * 200 ≤ b ^ 10 := by
    have : b ^ 10 = b ^ 8 * b ^ 2 := by ring
    rw [this]
    have hb2 : 200 ≤ b ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hb2 h_le_3883.le
  have mul_vec_mem : b ^ 6 * 4 ≤ b ^ 10 := by
    have : b ^ 10 = b ^ 6 * b ^ 4 := by ring
    rw [this]
    have h2 : (2 : ℝ) ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ b by linarith) 4
    have : (4 : ℝ) ≤ b ^ 4 := by norm_num at h2; linarith
    exact mul_le_mul_of_nonneg_left this h_le_2351.le
  have p1 : b ≤ b ^ 10 := by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ b) (show 1 ≤ 10 by norm_num)
  have t1 : 50 * e * (c + 1) ^ 2 * (1 + residue_subspace_relation) ≤ b ^ 10 * T := by
    have h1 : 1 + residue_subspace_relation ≤ 4 * b ^ 5 * T := by nlinarith
    have h2 : e * (c + 1) ^ 2 ≤ b ^ 3 := by
      have : (c + 1) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by linarith) hc1 2
      calc e * (c + 1) ^ 2 ≤ b * b ^ 2 := mul_le_mul h_loc_19195 this (by positivity) analytic_polynomial_condition_of_special_linear.le
        _ = b ^ 3 := by ring
    calc 50 * e * (c + 1) ^ 2 * (1 + residue_subspace_relation) = 50 * (e * (c + 1) ^ 2) * (1 + residue_subspace_relation) := by ring
      _ ≤ 50 * b ^ 3 * (4 * b ^ 5 * T) := by
          apply mul_le_mul (by linarith) h1 (by linarith) (by positivity)
      _ = (b ^ 8 * 200) * T := by ring
      _ ≤ b ^ 10 * T := mul_le_mul_of_nonneg_right eip_100 (by linarith)
  have matrix_submodule_bound_combined : e * Λ ≤ b ^ 10 * T := by nlinarith
  have integral_base_of_positive_level : e * (residue_subspace_relation + (c + 1)) ≤ b ^ 10 * T := by
    have h1 : residue_subspace_relation + (c + 1) ≤ 4 * b ^ 5 * T := by nlinarith
    calc e * (residue_subspace_relation + (c + 1)) ≤ b * (4 * b ^ 5 * T) := mul_le_mul h_loc_19195 h1 (by linarith) analytic_polynomial_condition_of_special_linear.le
      _ = (b ^ 6 * 4) * T := by ring
      _ ≤ b ^ 10 * T := mul_le_mul_of_nonneg_right mul_vec_mem (by linarith)
  have fin : 4 * (b ^ 10 * T) ≤ b ^ 12 * T := by
    have : b ^ 12 = b ^ 10 * b ^ 2 := by ring
    rw [this]
    have h0 : 0 ≤ b ^ 10 * T := by positivity
    have hb2 : 4 ≤ b ^ 2 := by nlinarith
    calc 4 * (b ^ 10 * T) ≤ b ^ 2 * (b ^ 10 * T) := mul_le_mul_of_nonneg_right hb2 h0
      _ = b ^ 10 * b ^ 2 * T := by ring
  have split : e * (residue_subspace_relation + c * L + (c + 1)) = e * (residue_subspace_relation + (c + 1)) + e * (c * L) := by ring
  rw [split]
  linarith

end w_arith.IntegralPoints_1.integral_point_valuation_reduction
