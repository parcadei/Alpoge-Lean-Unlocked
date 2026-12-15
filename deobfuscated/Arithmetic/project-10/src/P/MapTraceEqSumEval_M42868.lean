module
public import P.AuxiliaryCondition_M10469

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc.LagrangeInterpolation
open Polynomial

section Lagrange
variable {R : Type*} [CommRing R]

def shifted_polynomial_2 (n : ℕ) (G : R[X]) (c : R) : R[X] :=
  ∑ j ∈ Finset.range n, C (G.coeff j) * ∑ i ∈ Finset.range j, X ^ i * C c ^ (j - 1 - i)

theorem sub_mul_divided_difference {n : ℕ} {G : R[X]} (hn : G.natDegree < n) (c : R) :
    (X - C c) * shifted_polynomial_2 n G c = G - C (G.eval c) := by
  have h1 := G.as_sum_range' n hn
  have h2 := eval_eq_sum_range' hn c
  unfold shifted_polynomial_2
  rw [Finset.mul_sum]
  calc ∑ j ∈ Finset.range n, (X - C c) * (C (G.coeff j) * ∑ i ∈ Finset.range j, X ^ i * C c ^ (j - 1 - i))
      = ∑ j ∈ Finset.range n, (monomial j (G.coeff j) - C (G.coeff j * c ^ j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have := geom_sum₂_mul (X : R[X]) (C c) j
        rw [← C_mul_X_pow_eq_monomial, C_mul, C_pow]
        linear_combination C (G.coeff j) * this
    _ = G - C (G.eval c) := by
        rw [Finset.sum_sub_distrib, ← h1, h2, map_sum]

theorem coeff_divided_difference (n : ℕ) (G : R[X]) (c : R) (k : ℕ) :
    (shifted_polynomial_2 n G c).coeff k = ∑ j ∈ Finset.range n, if k < j then G.coeff j * c ^ (j - 1 - k) else 0 := by
  unfold shifted_polynomial_2
  rw [finset_sum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ∀ i, (X ^ i * C c ^ (j - 1 - i) : R[X]).coeff k = if k = i then c ^ (j - 1 - i) else 0 := by
    intro i
    rw [← C_pow, mul_comm, coeff_C_mul_X_pow]
  rw [coeff_C_mul, finset_sum_coeff]
  simp only [h, Finset.sum_ite_eq, Finset.mem_range, mul_ite, mul_zero]

theorem prod_erase_eq_divided_difference [IsDomain R] {E : Type*} [Fintype E] [DecidableEq E] (c : E → R)
    (σ : E) {n : ℕ} (hn : (∏ τ, (X - C (c τ))).natDegree < n) :
    ∏ τ ∈ Finset.univ.erase σ, (X - C (c τ)) = shifted_polynomial_2 n (∏ τ, (X - C (c τ))) (c σ) := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero (c σ))
  rw [Finset.mul_prod_erase _ (fun τ => X - C (c τ)) (Finset.mem_univ σ), sub_mul_divided_difference hn, eval_prod,
    Finset.prod_eq_zero (f := fun τ => eval (c σ) (X - C (c τ))) (Finset.mem_univ σ) (by simp), C_0, sub_zero]

theorem coeff_mul_prod_erase [IsDomain R] {E : Type*} [Fintype E] [DecidableEq E] (c a : E → R) {n : ℕ}
    (hn : (∏ τ, (X - C (c τ))).natDegree < n) (k : ℕ) :
    (∑ σ, C (a σ) * ∏ τ ∈ Finset.univ.erase σ, (X - C (c τ))).coeff k =
      ∑ j ∈ Finset.range n,
        if k < j then (∏ τ, (X - C (c τ))).coeff j * ∑ σ, a σ * c σ ^ (j - 1 - k) else 0 := by
  have hq : ∀ σ, ∏ τ ∈ Finset.univ.erase σ, (X - C (c τ)) = shifted_polynomial_2 n (∏ τ, (X - C (c τ))) (c σ) :=
    fun σ => prod_erase_eq_divided_difference c σ hn
  simp only [finset_sum_coeff, coeff_C_mul, hq, coeff_divided_difference, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : k < j
  · simp only [h, ↓reduceIte]
    exact Finset.sum_congr rfl fun σ _ => by ring
  · simp only [h, ↓reduceIte, mul_zero, Finset.sum_const_zero]

theorem eval_derivative_prod_linear_1 {E : Type*} [Fintype E] [DecidableEq E] (c : E → R) (σ : E) :
    (derivative (∏ τ, (X - C (c τ)))).eval (c σ) = ∏ τ ∈ Finset.univ.erase σ, (c σ - c τ) := by
  rw [← Finset.mul_prod_erase _ (fun τ => X - C (c τ)) (Finset.mem_univ σ), derivative_mul]
  simp [eval_prod]

theorem eval_div_x_comp_mul_eq_one {S : Type*} [CommRing S] (φ : R →+* S) (g a : R[X]) {u : R}
    (hu : u * g.coeff 0 = 1) {x : S} (hx : g.eval₂ φ (a.eval₂ φ x) = 0) :
    (C (-u) * (divX g).comp a).eval₂ φ x * a.eval₂ φ x = 1 := by
  have h := congrArg (eval₂ φ (a.eval₂ φ x)) (divX_mul_X_add g)
  rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, hx] at h
  have hu' : φ u * φ (g.coeff 0) = 1 := by rw [← map_mul, hu, map_one]
  rw [eval₂_mul, eval₂_C, eval₂_comp, map_neg]
  linear_combination (-φ u) * h + hu'

theorem coeff_eq_coeff_min_degree_succ {P : R[X]} {d : ℕ} (h : P.natDegree ≤ d) (k : ℕ) :
    P.coeff k = P.coeff (min k (d + 1)) := by
  rcases le_or_gt k (d + 1) with hk | hk
  · rw [min_eq_left hk]
  · rw [min_eq_right hk.le, coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

end Lagrange

theorem derivative_eval_eq_prod_sub {B S E : Type*} [CommRing B] [CommRing S] [Fintype E] [DecidableEq E]
    (χ : B →+* S) {G : B[X]} {c : E → S} (hG : G.map χ = ∏ τ, (X - C (c τ))) (σ : E) :
    (derivative G).eval₂ χ (c σ) = ∏ τ ∈ Finset.univ.erase σ, (c σ - c τ) := by
  rw [← eval_map, ← derivative_map, hG, eval_derivative_prod_linear_1]

theorem prod_sub_ne_zero_of_injective {S E : Type*} [CommRing S] [IsDomain S] [Fintype E] [DecidableEq E] {c : E → S}
    (hc : Function.Injective c) (σ : E) : ∏ τ ∈ Finset.univ.erase σ, (c σ - c τ) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hτ => sub_ne_zero.2 (hc.ne (Finset.ne_of_mem_erase hτ).symm)

theorem constant_coeff_ne_zero_of_roots_ne_zero {B S ι : Type*} [CommRing B] [CommRing S] [IsDomain S] [Fintype ι] (χ : B →+* S)
    {g : B[X]} {r : ι → S} (hg : g.map χ = ∏ i, (X - C (r i))) (hr : ∀ i, r i ≠ 0) : χ (g.coeff 0) ≠ 0 := by
  rw [← coeff_map, hg, coeff_zero_eq_eval_zero, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hr i

section h_arg_7431
variable (hS : polynomial_saturation_condition_2) {B : Type} [CommRing B]

open Classical in
def quotient_poly_trace (m a : B[X]) : B := if hm : m.Monic then (hS B m a hm).choose else 0

open Classical in
def modular_polynomial_transform_1 (m a : B[X]) : B[X] := if hm : m.Monic then (hS B m a hm).choose_spec.choose else 0

theorem map_trace_eq_sum_eval {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] [IsDomain R] (χ : B →+* R)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) :
    χ (quotient_poly_trace hS m a) = ∑ i, a.eval₂ χ (ρ i) ∧ (modular_polynomial_transform_1 hS m a).map χ = ∏ i, (X - C (a.eval₂ χ (ρ i))) := by
  unfold quotient_poly_trace modular_polynomial_transform_1
  rw [dif_pos hm, dif_pos hm]
  exact (hS B m a hm).choose_spec.choose_spec.2.1 R χ ι ρ hρ hm'

theorem coprime_of_unit_constant {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] (χ : B →+* R)
    (h : IsUnit (χ ((modular_polynomial_transform_1 hS m a).coeff 0))) : IsCoprime (m.map χ) (a.map χ) := by
  unfold modular_polynomial_transform_1 at h
  rw [dif_pos hm] at h
  exact (hS B m a hm).choose_spec.choose_spec.2.2 R χ h

end h_arg_7431

section The_100
variable (hS : polynomial_saturation_condition_2) {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : PolynomialListBounds B η ζ)

def indexed_polynomial (i : ζ) : B[X] := modular_polynomial_transform_1 hS (𝒞.prime_ideal_matrix_lift i) (𝒞.θ i)

def matrix_entry_polynomial (i : ζ) : B[X] := (derivative (indexed_polynomial hS 𝒞 i)).comp (𝒞.θ i)

variable (k₂ : ℕ)

def matrix_polynomial_value : B :=
  𝒞.D * 𝒞.vp * 𝒞.β * (modular_polynomial_transform_1 hS 𝒞.W (derivative 𝒞.W)).coeff 0 *
    (∏ i, (modular_polynomial_transform_1 hS (𝒞.prime_ideal_matrix_lift i) (derivative (𝒞.prime_ideal_matrix_lift i))).coeff 0) *
    (∏ i, (modular_polynomial_transform_1 hS (𝒞.prime_ideal_matrix_lift i) (matrix_entry_polynomial hS 𝒞 i)).coeff 0) *
    (∏ i, (modular_polynomial_transform_1 hS (𝒞.prime_ideal_matrix_lift i) (𝒞.e' i)).coeff 0) * quotient_poly_trace hS 𝒞.W (𝒞.e ^ k₂)

theorem matrix_polynomial_divisibility :
    𝒞.D ∣ matrix_polynomial_value hS 𝒞 k₂ ∧ 𝒞.vp ∣ matrix_polynomial_value hS 𝒞 k₂ ∧ 𝒞.β ∣ matrix_polynomial_value hS 𝒞 k₂ ∧
      (modular_polynomial_transform_1 hS 𝒞.W (derivative 𝒞.W)).coeff 0 ∣ matrix_polynomial_value hS 𝒞 k₂ ∧
      (∀ i, (modular_polynomial_transform_1 hS (𝒞.prime_ideal_matrix_lift i) (derivative (𝒞.prime_ideal_matrix_lift i))).coeff 0 ∣ matrix_polynomial_value hS 𝒞 k₂) ∧
      (∀ i, (modular_polynomial_transform_1 hS (𝒞.prime_ideal_matrix_lift i) (matrix_entry_polynomial hS 𝒞 i)).coeff 0 ∣ matrix_polynomial_value hS 𝒞 k₂) ∧
      (∀ i, (modular_polynomial_transform_1 hS (𝒞.prime_ideal_matrix_lift i) (𝒞.e' i)).coeff 0 ∣ matrix_polynomial_value hS 𝒞 k₂) ∧
      quotient_poly_trace hS 𝒞.W (𝒞.e ^ k₂) ∣ matrix_polynomial_value hS 𝒞 k₂ := by
  unfold matrix_polynomial_value
  refine ⟨?_, ?_, ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, dvd_mul_left _ _⟩
  · exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _).mul_right _
  · exact (((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _
  · exact ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _

variable {hS 𝒞 k₂} in
theorem separable_specialization_2 (hW : 𝒞.W.Monic) (h_le_8158 : ∀ i, (𝒞.prime_ideal_matrix_lift i).Monic) {R : Type} [CommRing R] (χ : B →+* R)
    (hu : IsUnit (χ (matrix_polynomial_value hS 𝒞 k₂))) :
    IsUnit (χ 𝒞.D) ∧ IsUnit (χ 𝒞.vp) ∧ (𝒞.W.map χ).Separable ∧ ∀ i, ((𝒞.prime_ideal_matrix_lift i).map χ).Separable := by
  obtain ⟨h1, h2, -, h4, h5, -, -, -⟩ := matrix_polynomial_divisibility hS 𝒞 k₂
  have hd : ∀ x, x ∣ matrix_polynomial_value hS 𝒞 k₂ → IsUnit (χ x) := fun x hx => isUnit_of_dvd_unit (map_dvd χ hx) hu
  refine ⟨hd _ h1, hd _ h2, ?_, fun i => ?_⟩
  · rw [separable_def, derivative_map]
    exact coprime_of_unit_constant hS hW _ χ (hd _ h4)
  · rw [separable_def, derivative_map]
    exact coprime_of_unit_constant hS (h_le_8158 i) _ χ (hd _ (h5 i))

variable {hS 𝒞 k₂} in
theorem splitting_of_monic (hW : 𝒞.W.Monic) (h_le_8158 : ∀ i, (𝒞.prime_ideal_matrix_lift i).Monic) {R : Type} [CommRing R] [IsDomain R]
    {χ : B →+* R} {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (S : 𝒞.WeightFiltrationSplitting χ A E) (hg : S.GeneralPosition_1 k₂) : χ (matrix_polynomial_value hS 𝒞 k₂) ≠ 0 := by
  classical
  obtain ⟨fueter_polya_count, exists_uniform_exponent_for_matrix_coefficients, finite_family_bound_17, measure_threshold_1, ge, h_arg_11564⟩ := hg
  have h4 : χ ((modular_polynomial_transform_1 hS 𝒞.W (derivative 𝒞.W)).coeff 0) ≠ 0 :=
    constant_coeff_ne_zero_of_roots_ne_zero χ (map_trace_eq_sum_eval hS hW _ χ S.inj.1 S.weighted_monomial_mem.1).2 fun a => by
      rw [derivative_eval_eq_prod_sub χ S.weighted_monomial_mem.1 a]
      exact prod_sub_ne_zero_of_injective S.inj.1 a
  have h5 : ∀ i, χ ((modular_polynomial_transform_1 hS (𝒞.prime_ideal_matrix_lift i) (derivative (𝒞.prime_ideal_matrix_lift i))).coeff 0) ≠ 0 := fun i =>
    constant_coeff_ne_zero_of_roots_ne_zero χ (map_trace_eq_sum_eval hS (h_le_8158 i) _ χ (S.inj.2 i) (S.weighted_monomial_mem.2 i)).2 fun σ => by
      rw [derivative_eval_eq_prod_sub χ (S.weighted_monomial_mem.2 i) σ]
      exact prod_sub_ne_zero_of_injective (S.inj.2 i) σ
  have abv_100 : ∀ i, χ ((modular_polynomial_transform_1 hS (𝒞.prime_ideal_matrix_lift i) (matrix_entry_polynomial hS 𝒞 i)).coeff 0) ≠ 0 := fun i =>
    constant_coeff_ne_zero_of_roots_ne_zero χ (map_trace_eq_sum_eval hS (h_le_8158 i) _ χ (S.inj.2 i) (S.weighted_monomial_mem.2 i)).2 fun σ => by
      have hd := derivative_eval_eq_prod_sub χ (map_trace_eq_sum_eval hS (h_le_8158 i) (𝒞.θ i) χ (S.inj.2 i) (S.weighted_monomial_mem.2 i)).2 σ
      rw [matrix_entry_polynomial, eval₂_comp]
      exact hd ▸ prod_sub_ne_zero_of_injective (measure_threshold_1 i) σ
  have h7 : ∀ i, χ ((modular_polynomial_transform_1 hS (𝒞.prime_ideal_matrix_lift i) (𝒞.e' i)).coeff 0) ≠ 0 := fun i =>
    constant_coeff_ne_zero_of_roots_ne_zero χ (map_trace_eq_sum_eval hS (h_le_8158 i) _ χ (S.inj.2 i) (S.weighted_monomial_mem.2 i)).2 (ge i)
  have h_loc_9582 : χ (quotient_poly_trace hS 𝒞.W (𝒞.e ^ k₂)) ≠ 0 := by
    rw [(map_trace_eq_sum_eval hS hW _ χ S.inj.1 S.weighted_monomial_mem.1).1]
    simpa only [eval₂_pow] using h_arg_11564
  simp only [matrix_polynomial_value, map_mul, map_prod]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero fueter_polya_count exists_uniform_exponent_for_matrix_coefficients) finite_family_bound_17) h4)
    (Finset.prod_ne_zero_iff.2 fun i _ => h5 i)) (Finset.prod_ne_zero_iff.2 fun i _ => abv_100 i))
    (Finset.prod_ne_zero_iff.2 fun i _ => h7 i)) h_loc_9582

abbrev polynomial_matrix_index_1 : Type := Localization.Away (matrix_polynomial_value hS 𝒞 k₂)

def polynomial_matrix_at (x : B) : polynomial_matrix_index_1 hS 𝒞 k₂ := Ring.inverse (algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂) x)

def lifted_polynomial (m a : B[X]) : (polynomial_matrix_index_1 hS 𝒞 k₂)[X] :=
  C (-polynomial_matrix_at hS 𝒞 k₂ ((modular_polynomial_transform_1 hS m a).coeff 0)) *
    (divX ((modular_polynomial_transform_1 hS m a).map (algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂)))).comp (a.map (algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂)))

variable (k₁ : ℕ)

def indexed_matrix_polynomial_1 (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) : (polynomial_matrix_index_1 hS 𝒞 k₂)[X] :=
  𝒞.e.map (algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂)) *
    j.elim
      ![1, C (algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂) 𝒞.vp),
        C (polynomial_matrix_at hS 𝒞 k₂ 𝒞.β * polynomial_matrix_at hS 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * polynomial_matrix_at hS 𝒞 k₂ 𝒞.D) *
          𝒞.be.map (algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂))]
      (Sum.elim (fun l => C (polynomial_matrix_at hS 𝒞 k₂ 𝒞.D) * (𝒞.y l).map (algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂))) fun v =>
        ![((𝒞.θ v.2).comp (𝒞.exists_rational_intertwiner_of_weight_vanishing v.2)).map (algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂)),
          C (algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂) 𝒞.vp) *
            (lifted_polynomial hS 𝒞 k₂ (𝒞.prime_ideal_matrix_lift v.2) (matrix_entry_polynomial hS 𝒞 v.2)).comp
              ((𝒞.exists_rational_intertwiner_of_weight_vanishing v.2).map (algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂))),
          C (algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂) 𝒞.vp) *
            ((lifted_polynomial hS 𝒞 k₂ (𝒞.prime_ideal_matrix_lift v.2) (𝒞.e' v.2)).comp ((𝒞.exists_rational_intertwiner_of_weight_vanishing v.2).map (algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂))) *
              (lifted_polynomial hS 𝒞 k₂ (𝒞.prime_ideal_matrix_lift v.2) (matrix_entry_polynomial hS 𝒞 v.2)).comp
                ((𝒞.exists_rational_intertwiner_of_weight_vanishing v.2).map (algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂))))] v.1)

def root_certificate_of_splitting {R : Type} [CommRing R] {χ : B →+* R} (φ : polynomial_matrix_index_1 hS 𝒞 k₂ →+* R) {A : Type} {E : ζ → Type}
    [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.WeightFiltrationSplitting χ A E) : RootEnumerationCertificate R η ζ A E where
  s := S.s
  exists_rational_intertwiner_of_weight_vanishing i σ := (𝒞.θ i).eval₂ χ (S.ρ i σ)
  ep' i σ := (𝒞.e' i).eval₂ χ (S.ρ i σ)
  z i σ := φ (polynomial_matrix_at hS 𝒞 k₂ 𝒞.D) * (𝒞.adjoint_conjugate_bracket_coordinates i).eval₂ χ (S.ρ i σ)
  f670928 a := 𝒞.e.eval₂ χ (S.Θ a)
  be a := φ (polynomial_matrix_at hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  le_pow_of_exponent_le a := φ (polynomial_matrix_at hS 𝒞 k₂ 𝒞.β * polynomial_matrix_at hS 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * polynomial_matrix_at hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  y j a := φ (polynomial_matrix_at hS 𝒞 k₂ 𝒞.D) * (𝒞.y j).eval₂ χ (S.Θ a)
  ia i a := χ 𝒞.vp * (lifted_polynomial hS 𝒞 k₂ (𝒞.prime_ideal_matrix_lift i) (matrix_entry_polynomial hS 𝒞 i)).eval₂ φ (S.ρ i (S.s i a))
  ib i a := χ 𝒞.vp * ((lifted_polynomial hS 𝒞 k₂ (𝒞.prime_ideal_matrix_lift i) (𝒞.e' i)).eval₂ φ (S.ρ i (S.s i a)) *
    (lifted_polynomial hS 𝒞 k₂ (𝒞.prime_ideal_matrix_lift i) (matrix_entry_polynomial hS 𝒞 i)).eval₂ φ (S.ρ i (S.s i a)))
  vp := χ 𝒞.vp
  β := χ 𝒞.β
  integral_field_realization_norm_of_coords := χ 𝒞.vp * φ (polynomial_matrix_at hS 𝒞 k₂ (quotient_poly_trace hS 𝒞.W (𝒞.e ^ k₂)))

abbrev polynomial_matrix_index_sum (η ζ : Type) (d e : ℕ) : Type :=
  Unit ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) × Fin (e + 2)) ⊕
    ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) → Fin e)

def update_polynomial_matrix_index (i : ζ) (u : polynomial_matrix_index_1 hS 𝒞 k₂) (a : B[X]) (k : ℕ) : polynomial_matrix_index_1 hS 𝒞 k₂ :=
  ∑ j ∈ Finset.range ((indexed_polynomial hS 𝒞 i).natDegree + 1),
    if k < j then algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂) ((indexed_polynomial hS 𝒞 i).coeff j) *
      (u * algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂) (quotient_poly_trace hS (𝒞.prime_ideal_matrix_lift i) (a * 𝒞.θ i ^ (j - 1 - k)))) else 0

def matrix_polynomial_index : polynomial_matrix_index_sum η ζ (∑ i, (𝒞.prime_ideal_matrix_lift i).natDegree) 𝒞.W.natDegree → polynomial_matrix_index_1 hS 𝒞 k₂ :=
  Sum.elim (fun _ => algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂) 𝒞.vp * polynomial_matrix_at hS 𝒞 k₂ (quotient_poly_trace hS 𝒞.W (𝒞.e ^ k₂))) <|
  Sum.elim (fun x => algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂) ((indexed_polynomial hS 𝒞 x.1).coeff x.2)) <|
  Sum.elim (fun x => update_polynomial_matrix_index hS 𝒞 k₂ x.1 1 (𝒞.e' x.1) x.2) <|
  Sum.elim (fun x => update_polynomial_matrix_index hS 𝒞 k₂ x.1 (polynomial_matrix_at hS 𝒞 k₂ 𝒞.D) (𝒞.e' x.1 * 𝒞.adjoint_conjugate_bracket_coordinates x.1) x.2) <|
  Sum.elim (fun x => (modular_polynomial_transform_1 hS (𝒞.W.map (algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂))) (indexed_matrix_polynomial_1 hS 𝒞 k₂ k₁ x.1)).coeff x.2)
    fun μ => quotient_poly_trace hS (𝒞.W.map (algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂))) (∏ j, indexed_matrix_polynomial_1 hS 𝒞 k₂ k₁ j ^ (μ j : ℕ))

section Point
variable {hS 𝒞 k₂} {R : Type} [CommRing R] [IsDomain R] {χ : B →+* R} {φ : polynomial_matrix_index_1 hS 𝒞 k₂ →+* R}
  (hφ : φ.comp (algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂)) = χ)
include hφ

theorem map_algebra_map_eq_character (x : B) : φ (algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂) x) = χ x := by
  rw [← hφ, RingHom.comp_apply]

theorem matrix_character_mul_eq_one {x : B} (hx : x ∣ matrix_polynomial_value hS 𝒞 k₂) : φ (polynomial_matrix_at hS 𝒞 k₂ x) * χ x = 1 := by
  have hu : IsUnit (algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂) x) :=
    isUnit_of_dvd_unit (map_dvd _ hx) (IsLocalization.Away.algebraMap_isUnit _)
  rw [← map_algebra_map_eq_character hφ, ← map_mul, polynomial_matrix_at, Ring.inverse_mul_cancel _ hu, map_one]

theorem matrix_polynomial_eval_root {m : B[X]} (hm : m.Monic) (a : B[X]) (hd : (modular_polynomial_transform_1 hS m a).coeff 0 ∣ matrix_polynomial_value hS 𝒞 k₂)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) (σ : ι) :
    (lifted_polynomial hS 𝒞 k₂ m a).eval₂ φ (ρ σ) * a.eval₂ χ (ρ σ) = 1 := by
  have hx : IsUnit (algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂) ((modular_polynomial_transform_1 hS m a).coeff 0)) :=
    isUnit_of_dvd_unit (map_dvd _ hd) (IsLocalization.Away.algebraMap_isUnit _)
  have hz : eval₂ χ (a.eval₂ χ (ρ σ)) (modular_polynomial_transform_1 hS m a) = 0 := by
    rw [← eval_map, (map_trace_eq_sum_eval hS hm a χ hρ hm').2, eval_prod]
    exact Finset.prod_eq_zero (f := fun τ => eval (a.eval₂ χ (ρ σ)) (X - C (a.eval₂ χ (ρ τ))))
      (Finset.mem_univ σ) (by simp)
  have key := eval_div_x_comp_mul_eq_one φ ((modular_polynomial_transform_1 hS m a).map (algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂)))
    (a.map (algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂))) (u := polynomial_matrix_at hS 𝒞 k₂ ((modular_polynomial_transform_1 hS m a).coeff 0))
    (by rw [coeff_map, polynomial_matrix_at, Ring.inverse_mul_cancel _ hx]) (x := ρ σ)
    (by rw [eval₂_map, eval₂_map, hφ, hz])
  rw [eval₂_map, hφ] at key
  exact key


theorem root_certificate_size_bounds {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.WeightFiltrationSplitting χ A E) :
    S.AuxiliarySizeBounds (root_certificate_of_splitting hS 𝒞 k₂ k₁ φ S) := by
  have hD := matrix_character_mul_eq_one hφ (matrix_polynomial_divisibility hS 𝒞 k₂).1
  refine ⟨rfl, rfl, rfl, fun i σ => ⟨rfl, rfl, ?_⟩, fun a => ⟨rfl, ?_, fun j => ?_⟩⟩ <;>
    simp only [root_certificate_of_splitting] <;> rw [← mul_assoc, mul_comm (χ 𝒞.D), hD, one_mul]

theorem root_certificate_derivative_apply (h_le_8158 : ∀ i, (𝒞.prime_ideal_matrix_lift i).Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (S : 𝒞.WeightFiltrationSplitting χ A E) (i : ζ) (σ : E i) :
    (root_certificate_of_splitting hS 𝒞 k₂ k₁ φ S).g' i σ = (matrix_entry_polynomial hS 𝒞 i).eval₂ χ (S.ρ i σ) := by
  have hd := derivative_eval_eq_prod_sub χ (map_trace_eq_sum_eval hS (h_le_8158 i) (𝒞.θ i) χ (S.inj.2 i) (S.weighted_monomial_mem.2 i)).2 σ
  rw [matrix_entry_polynomial, eval₂_comp]
  exact hd.symm

theorem root_certificate_affine_relations_1 (hW : 𝒞.W.Monic) (h_le_8158 : ∀ i, (𝒞.prime_ideal_matrix_lift i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.WeightFiltrationSplitting χ A E) : (root_certificate_of_splitting hS 𝒞 k₂ k₁ φ S).AffineRelationSystem k₁ k₂ := by
  obtain ⟨hD, wed_100, hβ, -, -, hθ, he, trace_bound_of_entry_bounds⟩ := matrix_polynomial_divisibility hS 𝒞 k₂
  have hD' := matrix_character_mul_eq_one hφ hD
  have hv' := matrix_character_mul_eq_one hφ wed_100
  have hβ' := matrix_character_mul_eq_one hφ hβ
  have h_loc_1143 := matrix_character_mul_eq_one hφ trace_bound_of_entry_bounds
  have h_loc_4643 : (φ (polynomial_matrix_at hS 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1) = 1 := by rw [hv', one_pow]
  have shifted_commutator_sandwich_eq_zero : ∀ {w u y : R}, u * y = 1 → w * u * y = w := fun h => by rw [mul_assoc, h, mul_one]
  have mul_106 : ∀ {w u v x y : R}, u * x = 1 → v * y = 1 → w * (u * v) * (x * y) = w := fun {w u v x y} h1 h2 => by
    linear_combination (w * v * y) * h1 + w * h2
  refine ⟨fun i a => ⟨?_, ?_⟩, fun a => ?_, ?_⟩
  · rw [root_certificate_derivative_apply k₁ hφ h_le_8158]
    exact shifted_commutator_sandwich_eq_zero (matrix_polynomial_eval_root hφ (h_le_8158 i) _ (hθ i) (S.inj.2 i) (S.weighted_monomial_mem.2 i) (S.s i a))
  · rw [root_certificate_derivative_apply k₁ hφ h_le_8158]
    exact mul_106 (matrix_polynomial_eval_root hφ (h_le_8158 i) _ (he i) (S.inj.2 i) (S.weighted_monomial_mem.2 i) (S.s i a))
      (matrix_polynomial_eval_root hφ (h_le_8158 i) _ (hθ i) (S.inj.2 i) (S.weighted_monomial_mem.2 i) (S.s i a))
  · simp only [root_certificate_of_splitting, map_mul, map_pow]
    linear_combination (φ (polynomial_matrix_at hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a) *
      (φ (polynomial_matrix_at hS 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1)) * hβ' + (φ (polynomial_matrix_at hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)) * h_loc_4643
  · have hs : ∑ a, (root_certificate_of_splitting hS 𝒞 k₂ k₁ φ S).f670928 a ^ k₂ = χ (quotient_poly_trace hS 𝒞.W (𝒞.e ^ k₂)) := by
      rw [(map_trace_eq_sum_eval hS hW _ χ S.inj.1 S.weighted_monomial_mem.1).1]
      simp only [root_certificate_of_splitting, eval₂_pow]
    rw [hs]
    exact shifted_commutator_sandwich_eq_zero h_loc_1143

theorem analytic_jet_coordinates_apply {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.WeightFiltrationSplitting χ A E)
    (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (a : A) :
    (root_certificate_of_splitting hS 𝒞 k₂ k₁ φ S).analytic_jet_coordinates j a = (indexed_matrix_polynomial_1 hS 𝒞 k₂ k₁ j).eval₂ φ (S.Θ a) := by
  have h' := map_algebra_map_eq_character hφ
  rcases j with f | l | ⟨f, i⟩
  · fin_cases f <;>
      simp [RootEnumerationCertificate.analytic_jet_coordinates, indexed_matrix_polynomial_1, root_certificate_of_splitting, eval₂_map, eval₂_mul, eval₂_pow, eval₂_C, hφ, h', -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff] <;> ring
  · simp [RootEnumerationCertificate.analytic_jet_coordinates, indexed_matrix_polynomial_1, root_certificate_of_splitting, eval₂_map, hφ, h']
  · fin_cases f <;> simp [RootEnumerationCertificate.analytic_jet_coordinates, indexed_matrix_polynomial_1, root_certificate_of_splitting, eval₂_map, eval₂_comp, hφ, h', S.exists_rational_intertwiner_of_weight_vanishing]

theorem map_coeff_eq_coeff_prod_roots (h_le_8158 : ∀ i, (𝒞.prime_ideal_matrix_lift i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] (S : 𝒞.WeightFiltrationSplitting χ A E) (i : ζ) (k : ℕ) :
    φ (algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂) ((indexed_polynomial hS 𝒞 i).coeff k)) =
      (∏ σ, (X - C ((root_certificate_of_splitting hS 𝒞 k₂ k₁ φ S).exists_rational_intertwiner_of_weight_vanishing i σ))).coeff k := by
  rw [map_algebra_map_eq_character hφ, ← coeff_map]
  exact congrArg (coeff · k) (map_trace_eq_sum_eval hS (h_le_8158 i) (𝒞.θ i) χ (S.inj.2 i) (S.weighted_monomial_mem.2 i)).2

theorem splitting_weighted_eval (h_le_8158 : ∀ i, (𝒞.prime_ideal_matrix_lift i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.WeightFiltrationSplitting χ A E) (i : ζ) (u : polynomial_matrix_index_1 hS 𝒞 k₂) (a : B[X])
    (b : E i → R) (hb : ∀ σ, b σ = φ u * a.eval₂ χ (S.ρ i σ)) (k : ℕ) :
    φ (update_polynomial_matrix_index hS 𝒞 k₂ i u a k) = ((root_certificate_of_splitting hS 𝒞 k₂ k₁ φ S).polynomial_growth_and_local_extension i b).coeff k := by
  have h' := map_algebra_map_eq_character hφ
  have hG : (indexed_polynomial hS 𝒞 i).map χ = ∏ τ, (X - C ((root_certificate_of_splitting hS 𝒞 k₂ k₁ φ S).exists_rational_intertwiner_of_weight_vanishing i τ)) :=
    (map_trace_eq_sum_eval hS (h_le_8158 i) (𝒞.θ i) χ (S.inj.2 i) (S.weighted_monomial_mem.2 i)).2
  have hn : (∏ τ, (X - C ((root_certificate_of_splitting hS 𝒞 k₂ k₁ φ S).exists_rational_intertwiner_of_weight_vanishing i τ))).natDegree <
      (indexed_polynomial hS 𝒞 i).natDegree + 1 := by
    rw [← hG]
    exact Nat.lt_succ_of_le natDegree_map_le
  rw [RootEnumerationCertificate.polynomial_growth_and_local_extension, coeff_mul_prod_erase _ _ hn, update_polynomial_matrix_index, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : k < j
  · simp only [h, ↓reduceIte, map_mul, h', ← hG, coeff_map, Finset.mul_sum, hb,
      (map_trace_eq_sum_eval hS (h_le_8158 i) (a * 𝒞.θ i ^ (j - 1 - k)) χ (S.inj.2 i) (S.weighted_monomial_mem.2 i)).1]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [root_certificate_of_splitting, eval₂_mul, eval₂_pow]
    ring
  · simp only [h, ↓reduceIte, map_zero]

theorem map_eq_prod_linear {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.WeightFiltrationSplitting χ A E) :
    (𝒞.W.map (algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂))).map φ = ∏ a, (X - C (S.Θ a)) := by
  rw [map_map, hφ, S.weighted_monomial_mem.1]

theorem map_modular_transform_coeff (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.WeightFiltrationSplitting χ A E) (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (k : ℕ) :
    φ ((modular_polynomial_transform_1 hS (𝒞.W.map (algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂))) (indexed_matrix_polynomial_1 hS 𝒞 k₂ k₁ j)).coeff k) =
      (∏ a, (X - C ((root_certificate_of_splitting hS 𝒞 k₂ k₁ φ S).analytic_jet_coordinates j a))).coeff k := by
  rw [← coeff_map, (map_trace_eq_sum_eval hS (hW.map _) (indexed_matrix_polynomial_1 hS 𝒞 k₂ k₁ j) φ S.inj.1 (map_eq_prod_linear hφ S)).2]
  simp only [analytic_jet_coordinates_apply k₁ hφ S]

theorem map_quotient_trace_prod (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.WeightFiltrationSplitting χ A E) (μ : Fin 3 ⊕ η ⊕ Fin 3 × ζ → ℕ) :
    φ (quotient_poly_trace hS (𝒞.W.map (algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂))) (∏ j, indexed_matrix_polynomial_1 hS 𝒞 k₂ k₁ j ^ μ j)) =
      ∑ a, ∏ j, (root_certificate_of_splitting hS 𝒞 k₂ k₁ φ S).analytic_jet_coordinates j a ^ μ j := by
  rw [(map_trace_eq_sum_eval hS (hW.map _) _ φ S.inj.1 (map_eq_prod_linear hφ S)).1]
  simp only [eval₂_finset_prod, eval₂_pow, analytic_jet_coordinates_apply k₁ hφ S]

omit hφ in
theorem nat_degree_prod_linear_2 {ι : Type} (t : Finset ι) (c : ι → R) : (∏ i ∈ t, (X - C (c i))).natDegree = t.card := by
  rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

theorem range_specialization_eq_root_certificate (hW : 𝒞.W.Monic) (h_le_8158 : ∀ i, (𝒞.prime_ideal_matrix_lift i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.WeightFiltrationSplitting χ A E) :
    Set.range (fun x => φ (matrix_polynomial_index hS 𝒞 k₂ k₁ x)) = (root_certificate_of_splitting hS 𝒞 k₂ k₁ φ S).filtered_piece_le_homogeneous_image := by
  have isa_101 : Fintype.card A = 𝒞.W.natDegree := by
    rw [← hW.natDegree_map χ, S.weighted_monomial_mem.1, nat_degree_prod_linear_2, Finset.card_univ]
  have block_matrix_complexity_bound : ∀ i, Fintype.card (E i) ≤ ∑ i, (𝒞.prime_ideal_matrix_lift i).natDegree := fun i => by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => (𝒞.prime_ideal_matrix_lift i).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
    rw [← (h_le_8158 i).natDegree_map χ, S.weighted_monomial_mem.2 i, nat_degree_prod_linear_2, Finset.card_univ]
  have inst_normalized_inverse_data_linear : ∀ i b, ((root_certificate_of_splitting hS 𝒞 k₂ k₁ φ S).polynomial_growth_and_local_extension i b).natDegree ≤ ∑ i, (𝒞.prime_ideal_matrix_lift i).natDegree := fun i b =>
    natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_C_mul_le _ _).trans
      ((nat_degree_prod_linear_2 _ _).trans_le ((Finset.card_le_univ _).trans (block_matrix_complexity_bound i)))
  have h0 : φ (algebraMap B (polynomial_matrix_index_1 hS 𝒞 k₂) 𝒞.vp * polynomial_matrix_at hS 𝒞 k₂ (quotient_poly_trace hS 𝒞.W (𝒞.e ^ k₂))) =
      (root_certificate_of_splitting hS 𝒞 k₂ k₁ φ S).integral_field_realization_norm_of_coords := by
    rw [map_mul, map_algebra_map_eq_character hφ]
    rfl
  have h1 := map_coeff_eq_coeff_prod_roots k₁ hφ h_le_8158 S
  have h2 := fun i => splitting_weighted_eval k₁ hφ h_le_8158 S i 1 (𝒞.e' i) ((root_certificate_of_splitting hS 𝒞 k₂ k₁ φ S).ep' i) fun σ => by
    rw [map_one, one_mul]
    rfl
  have h3 := fun i => splitting_weighted_eval k₁ hφ h_le_8158 S i (polynomial_matrix_at hS 𝒞 k₂ 𝒞.D) (𝒞.e' i * 𝒞.adjoint_conjugate_bracket_coordinates i)
    ((root_certificate_of_splitting hS 𝒞 k₂ k₁ φ S).ep' i * (root_certificate_of_splitting hS 𝒞 k₂ k₁ φ S).z i) fun σ => by
      rw [eval₂_mul, mul_left_comm]
      rfl
  have h4 := map_modular_transform_coeff k₁ hφ hW S
  have h5 := map_quotient_trace_prod k₁ hφ hW S
  have lt : ∀ k d : ℕ, min k (d + 1) < d + 2 := fun k d => by omega
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨j, k⟩ | μ, rfl⟩
    · exact .inl h0
    · exact .inr (.inl ⟨i, k, .inl (h1 i k)⟩)
    · exact .inr (.inl ⟨i, k, .inr (.inl (h2 i k))⟩)
    · exact .inr (.inl ⟨i, k, .inr (.inr (h3 i k))⟩)
    · exact .inr (.inr (.inl ⟨j, k, h4 j k⟩))
    · exact .inr (.inr (.inr ⟨fun j => μ j, fun j => (μ j).2.trans_eq isa_101.symm, h5 _⟩))
  · rintro _ (rfl | ⟨i, k, rfl | rfl | rfl⟩ | ⟨j, k, rfl⟩ | ⟨μ, hμ, rfl⟩)
    · exact ⟨.inl (), h0⟩
    · exact ⟨.inr (.inl (i, ⟨_, lt k _⟩)),
        (h1 i _).trans (coeff_eq_coeff_min_degree_succ ((nat_degree_prod_linear_2 _ _).trans_le (block_matrix_complexity_bound i)) k).symm⟩
    · exact ⟨.inr (.inr (.inl (i, ⟨_, lt k _⟩))), (h2 i _).trans (coeff_eq_coeff_min_degree_succ (inst_normalized_inverse_data_linear i _) k).symm⟩
    · exact ⟨.inr (.inr (.inr (.inl (i, ⟨_, lt k _⟩)))), (h3 i _).trans (coeff_eq_coeff_min_degree_succ (inst_normalized_inverse_data_linear i _) k).symm⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inl (j, ⟨_, lt k _⟩))))),
        (h4 j _).trans (coeff_eq_coeff_min_degree_succ ((nat_degree_prod_linear_2 _ _).trans_le isa_101.le) k).symm⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inr fun j => ⟨μ j, (hμ j).trans_eq isa_101⟩)))), h5 μ⟩

end Point
end The_100
end w_arith.exists_symplectic_action_with_shift.Loc.LagrangeInterpolation

namespace w_arith.exists_symplectic_action_with_shift.Loc
open LagrangeInterpolation

theorem finite_polynomial_condition_10 : auxiliary_condition_10 := by
  classical
  intro hS B η ζ _ _ _ 𝒞 k₁ k₂ hW h_le_8158
  obtain ⟨⟨_, N, rfl⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers (matrix_polynomial_value hS 𝒞 k₂))
    (matrix_polynomial_index hS 𝒞 k₂ k₁)
  choose b hb using hb
  let ε := (Fintype.equivFin (polynomial_matrix_index_sum η ζ (∑ i, (𝒞.prime_ideal_matrix_lift i).natDegree) 𝒞.W.natDegree)).symm
  refine ⟨matrix_polynomial_value hS 𝒞 k₂, _, N, b ∘ ε, fun R _ _ χ => ⟨separable_specialization_2 hW h_le_8158 χ, fun A E _ _ _ S =>
    ⟨splitting_of_monic hW h_le_8158 S, fun hu => ?_⟩⟩⟩
  have hφ := IsLocalization.Away.lift_comp (S := polynomial_matrix_index_1 hS 𝒞 k₂) (matrix_polynomial_value hS 𝒞 k₂) hu
  refine ⟨_, (fun x => IsLocalization.Away.lift (matrix_polynomial_value hS 𝒞 k₂) hu (matrix_polynomial_index hS 𝒞 k₂ k₁ x)) ∘ ε, root_certificate_size_bounds k₁ hφ S,
    root_certificate_affine_relations_1 k₁ hφ hW h_le_8158 S, fun a => ?_, (ε.surjective.range_comp _).trans (range_specialization_eq_root_certificate k₁ hφ hW h_le_8158 S)⟩
  rw [Function.comp_apply, Function.comp_apply, ← map_algebra_map_eq_character hφ (b (ε a)), hb, Algebra.smul_def, map_mul,
    map_algebra_map_eq_character hφ, map_pow]

end w_arith.exists_symplectic_action_with_shift.Loc
