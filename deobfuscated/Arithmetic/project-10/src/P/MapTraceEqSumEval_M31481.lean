module
public import P.MapTraceEqSumEval_M42868
public import P.FgAdjoinAndIsTranscendenceBasis_M43165
public import P.Bounded_M83086

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc.PolynomialMatrix_7
open Polynomial
open LagrangeInterpolation (coeff_mul_prod_erase eval_div_x_comp_mul_eq_one coeff_eq_coeff_min_degree_succ derivative_eval_eq_prod_sub
  prod_sub_ne_zero_of_injective constant_coeff_ne_zero_of_roots_ne_zero nat_degree_prod_linear_2)

section h_arg_7431
variable {B : Type} [CommRing B]

open Classical in
def quotient_poly_trace (m a : B[X]) : B := if hm : m.Monic then (monomial_mul_matrix hm a).trace else 0

open Classical in
def modular_polynomial_transform_1 (m a : B[X]) : B[X] := if hm : m.Monic then (monomial_mul_matrix hm a).charpoly else 0

theorem map_trace_eq_sum_eval {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] [IsDomain R] (χ : B →+* R)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) :
    χ (quotient_poly_trace m a) = ∑ i, a.eval₂ χ (ρ i) ∧ (modular_polynomial_transform_1 m a).map χ = ∏ i, (X - C (a.eval₂ χ (ρ i))) := by
  rw [quotient_poly_trace, modular_polynomial_transform_1, dif_pos hm, dif_pos hm]
  exact trace_mul_matrix_eq_sum_eval hm a χ ρ hρ hm'

theorem coprime_of_unit_constant {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] (χ : B →+* R)
    (h : IsUnit (χ ((modular_polynomial_transform_1 m a).coeff 0))) : IsCoprime (m.map χ) (a.map χ) := by
  rw [modular_polynomial_transform_1, dif_pos hm] at h
  exact coprime_map_of_unit_constant a (dvd_charpoly_comp hm a) χ h

theorem bifiltration_polynomial_transform (Φ : RingBifiltration B) {m a : B[X]} (hm : m.Monic) {b : ℕ} (h₁ : Φ.map_pow_and_aeval_of_map_mul_right.F b m) (h₂ : Φ.map_pow_and_aeval_of_map_mul_right.F b a) :
    Φ.F (RingBifiltration.degree_threshold_1 b) (quotient_poly_trace m a) ∧ Φ.map_pow_and_aeval_of_map_mul_right.F (RingBifiltration.degree_threshold_1 b) (modular_polynomial_transform_1 m a) := by
  rw [quotient_poly_trace, modular_polynomial_transform_1, dif_pos hm, dif_pos hm]
  exact ⟨Φ.witt_character_coeff_bound hm h₁ h₂, Φ.charpoly_mul_matrix_filtration hm h₁ h₂⟩

end h_arg_7431

section The_100
variable {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : PolynomialListBounds B η ζ)

def indexed_polynomial (i : ζ) : B[X] := modular_polynomial_transform_1 (𝒞.prime_ideal_matrix_lift i) (𝒞.θ i)

def matrix_entry_polynomial (i : ζ) : B[X] := (derivative (indexed_polynomial 𝒞 i)).comp (𝒞.θ i)

variable (k₂ : ℕ)

def matrix_polynomial_value : B :=
  𝒞.D * 𝒞.vp * 𝒞.β * (modular_polynomial_transform_1 𝒞.W (derivative 𝒞.W)).coeff 0 *
    (∏ i, (modular_polynomial_transform_1 (𝒞.prime_ideal_matrix_lift i) (derivative (𝒞.prime_ideal_matrix_lift i))).coeff 0) *
    (∏ i, (modular_polynomial_transform_1 (𝒞.prime_ideal_matrix_lift i) (matrix_entry_polynomial 𝒞 i)).coeff 0) *
    (∏ i, (modular_polynomial_transform_1 (𝒞.prime_ideal_matrix_lift i) (𝒞.e' i)).coeff 0) * quotient_poly_trace 𝒞.W (𝒞.e ^ k₂)

theorem matrix_polynomial_divisibility :
    𝒞.D ∣ matrix_polynomial_value 𝒞 k₂ ∧ 𝒞.vp ∣ matrix_polynomial_value 𝒞 k₂ ∧ 𝒞.β ∣ matrix_polynomial_value 𝒞 k₂ ∧
      (modular_polynomial_transform_1 𝒞.W (derivative 𝒞.W)).coeff 0 ∣ matrix_polynomial_value 𝒞 k₂ ∧
      (∀ i, (modular_polynomial_transform_1 (𝒞.prime_ideal_matrix_lift i) (derivative (𝒞.prime_ideal_matrix_lift i))).coeff 0 ∣ matrix_polynomial_value 𝒞 k₂) ∧
      (∀ i, (modular_polynomial_transform_1 (𝒞.prime_ideal_matrix_lift i) (matrix_entry_polynomial 𝒞 i)).coeff 0 ∣ matrix_polynomial_value 𝒞 k₂) ∧
      (∀ i, (modular_polynomial_transform_1 (𝒞.prime_ideal_matrix_lift i) (𝒞.e' i)).coeff 0 ∣ matrix_polynomial_value 𝒞 k₂) ∧
      quotient_poly_trace 𝒞.W (𝒞.e ^ k₂) ∣ matrix_polynomial_value 𝒞 k₂ := by
  unfold matrix_polynomial_value
  refine ⟨?_, ?_, ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, dvd_mul_left _ _⟩
  · exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _).mul_right _
  · exact (((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _
  · exact ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _

variable {𝒞 k₂} in
theorem separable_specialization_2 (hW : 𝒞.W.Monic) (h_le_8158 : ∀ i, (𝒞.prime_ideal_matrix_lift i).Monic) {R : Type} [CommRing R] (χ : B →+* R)
    (hu : IsUnit (χ (matrix_polynomial_value 𝒞 k₂))) :
    IsUnit (χ 𝒞.D) ∧ IsUnit (χ 𝒞.vp) ∧ (𝒞.W.map χ).Separable ∧ ∀ i, ((𝒞.prime_ideal_matrix_lift i).map χ).Separable := by
  obtain ⟨h1, h2, -, h4, h5, -, -, -⟩ := matrix_polynomial_divisibility 𝒞 k₂
  have hd : ∀ x, x ∣ matrix_polynomial_value 𝒞 k₂ → IsUnit (χ x) := fun x hx => isUnit_of_dvd_unit (map_dvd χ hx) hu
  refine ⟨hd _ h1, hd _ h2, ?_, fun i => ?_⟩
  · rw [separable_def, derivative_map]
    exact coprime_of_unit_constant hW _ χ (hd _ h4)
  · rw [separable_def, derivative_map]
    exact coprime_of_unit_constant (h_le_8158 i) _ χ (hd _ (h5 i))

variable {𝒞 k₂} in
theorem splitting_of_monic (hW : 𝒞.W.Monic) (h_le_8158 : ∀ i, (𝒞.prime_ideal_matrix_lift i).Monic) {R : Type} [CommRing R] [IsDomain R]
    {χ : B →+* R} {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (S : 𝒞.WeightFiltrationSplitting χ A E) (hg : S.GeneralPosition_1 k₂) : χ (matrix_polynomial_value 𝒞 k₂) ≠ 0 := by
  classical
  obtain ⟨fueter_polya_count, exists_uniform_exponent_for_matrix_coefficients, finite_family_bound_17, measure_threshold_1, ge, h_arg_11564⟩ := hg
  have h4 : χ ((modular_polynomial_transform_1 𝒞.W (derivative 𝒞.W)).coeff 0) ≠ 0 :=
    constant_coeff_ne_zero_of_roots_ne_zero χ (map_trace_eq_sum_eval hW _ χ S.inj.1 S.weighted_monomial_mem.1).2 fun a => by
      rw [derivative_eval_eq_prod_sub χ S.weighted_monomial_mem.1 a]
      exact prod_sub_ne_zero_of_injective S.inj.1 a
  have h5 : ∀ i, χ ((modular_polynomial_transform_1 (𝒞.prime_ideal_matrix_lift i) (derivative (𝒞.prime_ideal_matrix_lift i))).coeff 0) ≠ 0 := fun i =>
    constant_coeff_ne_zero_of_roots_ne_zero χ (map_trace_eq_sum_eval (h_le_8158 i) _ χ (S.inj.2 i) (S.weighted_monomial_mem.2 i)).2 fun σ => by
      rw [derivative_eval_eq_prod_sub χ (S.weighted_monomial_mem.2 i) σ]
      exact prod_sub_ne_zero_of_injective (S.inj.2 i) σ
  have abv_100 : ∀ i, χ ((modular_polynomial_transform_1 (𝒞.prime_ideal_matrix_lift i) (matrix_entry_polynomial 𝒞 i)).coeff 0) ≠ 0 := fun i =>
    constant_coeff_ne_zero_of_roots_ne_zero χ (map_trace_eq_sum_eval (h_le_8158 i) _ χ (S.inj.2 i) (S.weighted_monomial_mem.2 i)).2 fun σ => by
      have hd := derivative_eval_eq_prod_sub χ (map_trace_eq_sum_eval (h_le_8158 i) (𝒞.θ i) χ (S.inj.2 i) (S.weighted_monomial_mem.2 i)).2 σ
      rw [matrix_entry_polynomial, eval₂_comp]
      exact hd ▸ prod_sub_ne_zero_of_injective (measure_threshold_1 i) σ
  have h7 : ∀ i, χ ((modular_polynomial_transform_1 (𝒞.prime_ideal_matrix_lift i) (𝒞.e' i)).coeff 0) ≠ 0 := fun i =>
    constant_coeff_ne_zero_of_roots_ne_zero χ (map_trace_eq_sum_eval (h_le_8158 i) _ χ (S.inj.2 i) (S.weighted_monomial_mem.2 i)).2 (ge i)
  have h_loc_9582 : χ (quotient_poly_trace 𝒞.W (𝒞.e ^ k₂)) ≠ 0 := by
    rw [(map_trace_eq_sum_eval hW _ χ S.inj.1 S.weighted_monomial_mem.1).1]
    simpa only [eval₂_pow] using h_arg_11564
  simp only [matrix_polynomial_value, map_mul, map_prod]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero fueter_polya_count exists_uniform_exponent_for_matrix_coefficients) finite_family_bound_17) h4)
    (Finset.prod_ne_zero_iff.2 fun i _ => h5 i)) (Finset.prod_ne_zero_iff.2 fun i _ => abv_100 i))
    (Finset.prod_ne_zero_iff.2 fun i _ => h7 i)) h_loc_9582

abbrev polynomial_matrix_index_1 : Type := Localization.Away (matrix_polynomial_value 𝒞 k₂)

def polynomial_matrix_at (x : B) : polynomial_matrix_index_1 𝒞 k₂ := Ring.inverse (algebraMap B (polynomial_matrix_index_1 𝒞 k₂) x)

def lifted_polynomial (m a : B[X]) : (polynomial_matrix_index_1 𝒞 k₂)[X] :=
  C (-polynomial_matrix_at 𝒞 k₂ ((modular_polynomial_transform_1 m a).coeff 0)) *
    (divX ((modular_polynomial_transform_1 m a).map (algebraMap B (polynomial_matrix_index_1 𝒞 k₂)))).comp (a.map (algebraMap B (polynomial_matrix_index_1 𝒞 k₂)))

variable (k₁ : ℕ)

def indexed_matrix_polynomial_1 (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) : (polynomial_matrix_index_1 𝒞 k₂)[X] :=
  𝒞.e.map (algebraMap B (polynomial_matrix_index_1 𝒞 k₂)) *
    j.elim
      ![1, C (algebraMap B (polynomial_matrix_index_1 𝒞 k₂) 𝒞.vp),
        C (polynomial_matrix_at 𝒞 k₂ 𝒞.β * polynomial_matrix_at 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * polynomial_matrix_at 𝒞 k₂ 𝒞.D) *
          𝒞.be.map (algebraMap B (polynomial_matrix_index_1 𝒞 k₂))]
      (Sum.elim (fun l => C (polynomial_matrix_at 𝒞 k₂ 𝒞.D) * (𝒞.y l).map (algebraMap B (polynomial_matrix_index_1 𝒞 k₂))) fun v =>
        ![((𝒞.θ v.2).comp (𝒞.exists_rational_intertwiner_of_weight_vanishing v.2)).map (algebraMap B (polynomial_matrix_index_1 𝒞 k₂)),
          C (algebraMap B (polynomial_matrix_index_1 𝒞 k₂) 𝒞.vp) *
            (lifted_polynomial 𝒞 k₂ (𝒞.prime_ideal_matrix_lift v.2) (matrix_entry_polynomial 𝒞 v.2)).comp
              ((𝒞.exists_rational_intertwiner_of_weight_vanishing v.2).map (algebraMap B (polynomial_matrix_index_1 𝒞 k₂))),
          C (algebraMap B (polynomial_matrix_index_1 𝒞 k₂) 𝒞.vp) *
            ((lifted_polynomial 𝒞 k₂ (𝒞.prime_ideal_matrix_lift v.2) (𝒞.e' v.2)).comp ((𝒞.exists_rational_intertwiner_of_weight_vanishing v.2).map (algebraMap B (polynomial_matrix_index_1 𝒞 k₂))) *
              (lifted_polynomial 𝒞 k₂ (𝒞.prime_ideal_matrix_lift v.2) (matrix_entry_polynomial 𝒞 v.2)).comp
                ((𝒞.exists_rational_intertwiner_of_weight_vanishing v.2).map (algebraMap B (polynomial_matrix_index_1 𝒞 k₂))))] v.1)

def root_certificate_of_splitting {R : Type} [CommRing R] {χ : B →+* R} (φ : polynomial_matrix_index_1 𝒞 k₂ →+* R) {A : Type} {E : ζ → Type}
    [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.WeightFiltrationSplitting χ A E) : RootEnumerationCertificate R η ζ A E where
  s := S.s
  exists_rational_intertwiner_of_weight_vanishing i σ := (𝒞.θ i).eval₂ χ (S.ρ i σ)
  ep' i σ := (𝒞.e' i).eval₂ χ (S.ρ i σ)
  z i σ := φ (polynomial_matrix_at 𝒞 k₂ 𝒞.D) * (𝒞.adjoint_conjugate_bracket_coordinates i).eval₂ χ (S.ρ i σ)
  f670928 a := 𝒞.e.eval₂ χ (S.Θ a)
  be a := φ (polynomial_matrix_at 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  le_pow_of_exponent_le a := φ (polynomial_matrix_at 𝒞 k₂ 𝒞.β * polynomial_matrix_at 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * polynomial_matrix_at 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  y j a := φ (polynomial_matrix_at 𝒞 k₂ 𝒞.D) * (𝒞.y j).eval₂ χ (S.Θ a)
  ia i a := χ 𝒞.vp * (lifted_polynomial 𝒞 k₂ (𝒞.prime_ideal_matrix_lift i) (matrix_entry_polynomial 𝒞 i)).eval₂ φ (S.ρ i (S.s i a))
  ib i a := χ 𝒞.vp * ((lifted_polynomial 𝒞 k₂ (𝒞.prime_ideal_matrix_lift i) (𝒞.e' i)).eval₂ φ (S.ρ i (S.s i a)) *
    (lifted_polynomial 𝒞 k₂ (𝒞.prime_ideal_matrix_lift i) (matrix_entry_polynomial 𝒞 i)).eval₂ φ (S.ρ i (S.s i a)))
  vp := χ 𝒞.vp
  β := χ 𝒞.β
  integral_field_realization_norm_of_coords := χ 𝒞.vp * φ (polynomial_matrix_at 𝒞 k₂ (quotient_poly_trace 𝒞.W (𝒞.e ^ k₂)))

abbrev polynomial_matrix_index_sum (η ζ : Type) (d e : ℕ) : Type :=
  Unit ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) × Fin (e + 2)) ⊕
    ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) → Fin e)

def update_polynomial_matrix_index (i : ζ) (u : polynomial_matrix_index_1 𝒞 k₂) (a : B[X]) (k : ℕ) : polynomial_matrix_index_1 𝒞 k₂ :=
  ∑ j ∈ Finset.range ((indexed_polynomial 𝒞 i).natDegree + 1),
    if k < j then algebraMap B (polynomial_matrix_index_1 𝒞 k₂) ((indexed_polynomial 𝒞 i).coeff j) *
      (u * algebraMap B (polynomial_matrix_index_1 𝒞 k₂) (quotient_poly_trace (𝒞.prime_ideal_matrix_lift i) (a * 𝒞.θ i ^ (j - 1 - k)))) else 0

def matrix_polynomial_index : polynomial_matrix_index_sum η ζ (∑ i, (𝒞.prime_ideal_matrix_lift i).natDegree) 𝒞.W.natDegree → polynomial_matrix_index_1 𝒞 k₂ :=
  Sum.elim (fun _ => algebraMap B (polynomial_matrix_index_1 𝒞 k₂) 𝒞.vp * polynomial_matrix_at 𝒞 k₂ (quotient_poly_trace 𝒞.W (𝒞.e ^ k₂))) <|
  Sum.elim (fun x => algebraMap B (polynomial_matrix_index_1 𝒞 k₂) ((indexed_polynomial 𝒞 x.1).coeff x.2)) <|
  Sum.elim (fun x => update_polynomial_matrix_index 𝒞 k₂ x.1 1 (𝒞.e' x.1) x.2) <|
  Sum.elim (fun x => update_polynomial_matrix_index 𝒞 k₂ x.1 (polynomial_matrix_at 𝒞 k₂ 𝒞.D) (𝒞.e' x.1 * 𝒞.adjoint_conjugate_bracket_coordinates x.1) x.2) <|
  Sum.elim (fun x => (modular_polynomial_transform_1 (𝒞.W.map (algebraMap B (polynomial_matrix_index_1 𝒞 k₂))) (indexed_matrix_polynomial_1 𝒞 k₂ k₁ x.1)).coeff x.2)
    fun μ => quotient_poly_trace (𝒞.W.map (algebraMap B (polynomial_matrix_index_1 𝒞 k₂))) (∏ j, indexed_matrix_polynomial_1 𝒞 k₂ k₁ j ^ (μ j : ℕ))

section Point
variable {𝒞 k₂} {R : Type} [CommRing R] [IsDomain R] {χ : B →+* R} {φ : polynomial_matrix_index_1 𝒞 k₂ →+* R}
  (hφ : φ.comp (algebraMap B (polynomial_matrix_index_1 𝒞 k₂)) = χ)
include hφ

theorem map_algebra_map_eq_character (x : B) : φ (algebraMap B (polynomial_matrix_index_1 𝒞 k₂) x) = χ x := by
  rw [← hφ, RingHom.comp_apply]

theorem matrix_character_mul_eq_one {x : B} (hx : x ∣ matrix_polynomial_value 𝒞 k₂) : φ (polynomial_matrix_at 𝒞 k₂ x) * χ x = 1 := by
  have hu : IsUnit (algebraMap B (polynomial_matrix_index_1 𝒞 k₂) x) :=
    isUnit_of_dvd_unit (map_dvd _ hx) (IsLocalization.Away.algebraMap_isUnit _)
  rw [← map_algebra_map_eq_character hφ, ← map_mul, polynomial_matrix_at, Ring.inverse_mul_cancel _ hu, map_one]

theorem matrix_polynomial_eval_root {m : B[X]} (hm : m.Monic) (a : B[X]) (hd : (modular_polynomial_transform_1 m a).coeff 0 ∣ matrix_polynomial_value 𝒞 k₂)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) (σ : ι) :
    (lifted_polynomial 𝒞 k₂ m a).eval₂ φ (ρ σ) * a.eval₂ χ (ρ σ) = 1 := by
  have hx : IsUnit (algebraMap B (polynomial_matrix_index_1 𝒞 k₂) ((modular_polynomial_transform_1 m a).coeff 0)) :=
    isUnit_of_dvd_unit (map_dvd _ hd) (IsLocalization.Away.algebraMap_isUnit _)
  have hz : eval₂ χ (a.eval₂ χ (ρ σ)) (modular_polynomial_transform_1 m a) = 0 := by
    rw [← eval_map, (map_trace_eq_sum_eval hm a χ hρ hm').2, eval_prod]
    exact Finset.prod_eq_zero (f := fun τ => eval (a.eval₂ χ (ρ σ)) (X - C (a.eval₂ χ (ρ τ))))
      (Finset.mem_univ σ) (by simp)
  have key := eval_div_x_comp_mul_eq_one φ ((modular_polynomial_transform_1 m a).map (algebraMap B (polynomial_matrix_index_1 𝒞 k₂)))
    (a.map (algebraMap B (polynomial_matrix_index_1 𝒞 k₂))) (u := polynomial_matrix_at 𝒞 k₂ ((modular_polynomial_transform_1 m a).coeff 0))
    (by rw [coeff_map, polynomial_matrix_at, Ring.inverse_mul_cancel _ hx]) (x := ρ σ)
    (by rw [eval₂_map, eval₂_map, hφ, hz])
  rw [eval₂_map, hφ] at key
  exact key


theorem root_certificate_size_bounds {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.WeightFiltrationSplitting χ A E) :
    S.AuxiliarySizeBounds (root_certificate_of_splitting 𝒞 k₂ k₁ φ S) := by
  have hD := matrix_character_mul_eq_one hφ (matrix_polynomial_divisibility 𝒞 k₂).1
  refine ⟨rfl, rfl, rfl, fun i σ => ⟨rfl, rfl, ?_⟩, fun a => ⟨rfl, ?_, fun j => ?_⟩⟩ <;>
    simp only [root_certificate_of_splitting] <;> rw [← mul_assoc, mul_comm (χ 𝒞.D), hD, one_mul]

theorem root_certificate_derivative_apply (h_le_8158 : ∀ i, (𝒞.prime_ideal_matrix_lift i).Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (S : 𝒞.WeightFiltrationSplitting χ A E) (i : ζ) (σ : E i) :
    (root_certificate_of_splitting 𝒞 k₂ k₁ φ S).g' i σ = (matrix_entry_polynomial 𝒞 i).eval₂ χ (S.ρ i σ) := by
  have hd := derivative_eval_eq_prod_sub χ (map_trace_eq_sum_eval (h_le_8158 i) (𝒞.θ i) χ (S.inj.2 i) (S.weighted_monomial_mem.2 i)).2 σ
  rw [matrix_entry_polynomial, eval₂_comp]
  exact hd.symm

theorem root_certificate_affine_relations_1 (hW : 𝒞.W.Monic) (h_le_8158 : ∀ i, (𝒞.prime_ideal_matrix_lift i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.WeightFiltrationSplitting χ A E) : (root_certificate_of_splitting 𝒞 k₂ k₁ φ S).AffineRelationSystem k₁ k₂ := by
  obtain ⟨hD, wed_100, hβ, -, -, hθ, he, trace_bound_of_entry_bounds⟩ := matrix_polynomial_divisibility 𝒞 k₂
  have hD' := matrix_character_mul_eq_one hφ hD
  have hv' := matrix_character_mul_eq_one hφ wed_100
  have hβ' := matrix_character_mul_eq_one hφ hβ
  have h_loc_1143 := matrix_character_mul_eq_one hφ trace_bound_of_entry_bounds
  have h_loc_4643 : (φ (polynomial_matrix_at 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1) = 1 := by rw [hv', one_pow]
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
    linear_combination (φ (polynomial_matrix_at 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a) *
      (φ (polynomial_matrix_at 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1)) * hβ' + (φ (polynomial_matrix_at 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)) * h_loc_4643
  · have hs : ∑ a, (root_certificate_of_splitting 𝒞 k₂ k₁ φ S).f670928 a ^ k₂ = χ (quotient_poly_trace 𝒞.W (𝒞.e ^ k₂)) := by
      rw [(map_trace_eq_sum_eval hW _ χ S.inj.1 S.weighted_monomial_mem.1).1]
      simp only [root_certificate_of_splitting, eval₂_pow]
    rw [hs]
    exact shifted_commutator_sandwich_eq_zero h_loc_1143

theorem analytic_jet_coordinates_apply {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.WeightFiltrationSplitting χ A E)
    (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (a : A) :
    (root_certificate_of_splitting 𝒞 k₂ k₁ φ S).analytic_jet_coordinates j a = (indexed_matrix_polynomial_1 𝒞 k₂ k₁ j).eval₂ φ (S.Θ a) := by
  have h' := map_algebra_map_eq_character hφ
  rcases j with f | l | ⟨f, i⟩
  · fin_cases f <;>
      simp [RootEnumerationCertificate.analytic_jet_coordinates, indexed_matrix_polynomial_1, root_certificate_of_splitting, eval₂_map, eval₂_mul, eval₂_pow, eval₂_C, hφ, h', -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff] <;> ring
  · simp [RootEnumerationCertificate.analytic_jet_coordinates, indexed_matrix_polynomial_1, root_certificate_of_splitting, eval₂_map, hφ, h']
  · fin_cases f <;> simp [RootEnumerationCertificate.analytic_jet_coordinates, indexed_matrix_polynomial_1, root_certificate_of_splitting, eval₂_map, eval₂_comp, hφ, h', S.exists_rational_intertwiner_of_weight_vanishing]

theorem map_coeff_eq_coeff_prod_roots (h_le_8158 : ∀ i, (𝒞.prime_ideal_matrix_lift i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] (S : 𝒞.WeightFiltrationSplitting χ A E) (i : ζ) (k : ℕ) :
    φ (algebraMap B (polynomial_matrix_index_1 𝒞 k₂) ((indexed_polynomial 𝒞 i).coeff k)) =
      (∏ σ, (X - C ((root_certificate_of_splitting 𝒞 k₂ k₁ φ S).exists_rational_intertwiner_of_weight_vanishing i σ))).coeff k := by
  rw [map_algebra_map_eq_character hφ, ← coeff_map]
  exact congrArg (coeff · k) (map_trace_eq_sum_eval (h_le_8158 i) (𝒞.θ i) χ (S.inj.2 i) (S.weighted_monomial_mem.2 i)).2

theorem splitting_weighted_eval (h_le_8158 : ∀ i, (𝒞.prime_ideal_matrix_lift i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.WeightFiltrationSplitting χ A E) (i : ζ) (u : polynomial_matrix_index_1 𝒞 k₂) (a : B[X])
    (b : E i → R) (hb : ∀ σ, b σ = φ u * a.eval₂ χ (S.ρ i σ)) (k : ℕ) :
    φ (update_polynomial_matrix_index 𝒞 k₂ i u a k) = ((root_certificate_of_splitting 𝒞 k₂ k₁ φ S).polynomial_growth_and_local_extension i b).coeff k := by
  have h' := map_algebra_map_eq_character hφ
  have hG : (indexed_polynomial 𝒞 i).map χ = ∏ τ, (X - C ((root_certificate_of_splitting 𝒞 k₂ k₁ φ S).exists_rational_intertwiner_of_weight_vanishing i τ)) :=
    (map_trace_eq_sum_eval (h_le_8158 i) (𝒞.θ i) χ (S.inj.2 i) (S.weighted_monomial_mem.2 i)).2
  have hn : (∏ τ, (X - C ((root_certificate_of_splitting 𝒞 k₂ k₁ φ S).exists_rational_intertwiner_of_weight_vanishing i τ))).natDegree <
      (indexed_polynomial 𝒞 i).natDegree + 1 := by
    rw [← hG]
    exact Nat.lt_succ_of_le natDegree_map_le
  rw [RootEnumerationCertificate.polynomial_growth_and_local_extension, coeff_mul_prod_erase _ _ hn, update_polynomial_matrix_index, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : k < j
  · simp only [h, ↓reduceIte, map_mul, h', ← hG, coeff_map, Finset.mul_sum, hb,
      (map_trace_eq_sum_eval (h_le_8158 i) (a * 𝒞.θ i ^ (j - 1 - k)) χ (S.inj.2 i) (S.weighted_monomial_mem.2 i)).1]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [root_certificate_of_splitting, eval₂_mul, eval₂_pow]
    ring
  · simp only [h, ↓reduceIte, map_zero]

theorem map_eq_prod_linear {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.WeightFiltrationSplitting χ A E) :
    (𝒞.W.map (algebraMap B (polynomial_matrix_index_1 𝒞 k₂))).map φ = ∏ a, (X - C (S.Θ a)) := by
  rw [map_map, hφ, S.weighted_monomial_mem.1]

theorem map_modular_transform_coeff (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.WeightFiltrationSplitting χ A E) (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (k : ℕ) :
    φ ((modular_polynomial_transform_1 (𝒞.W.map (algebraMap B (polynomial_matrix_index_1 𝒞 k₂))) (indexed_matrix_polynomial_1 𝒞 k₂ k₁ j)).coeff k) =
      (∏ a, (X - C ((root_certificate_of_splitting 𝒞 k₂ k₁ φ S).analytic_jet_coordinates j a))).coeff k := by
  rw [← coeff_map, (map_trace_eq_sum_eval (hW.map _) (indexed_matrix_polynomial_1 𝒞 k₂ k₁ j) φ S.inj.1 (map_eq_prod_linear hφ S)).2]
  simp only [analytic_jet_coordinates_apply k₁ hφ S]

theorem map_quotient_trace_prod (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.WeightFiltrationSplitting χ A E) (μ : Fin 3 ⊕ η ⊕ Fin 3 × ζ → ℕ) :
    φ (quotient_poly_trace (𝒞.W.map (algebraMap B (polynomial_matrix_index_1 𝒞 k₂))) (∏ j, indexed_matrix_polynomial_1 𝒞 k₂ k₁ j ^ μ j)) =
      ∑ a, ∏ j, (root_certificate_of_splitting 𝒞 k₂ k₁ φ S).analytic_jet_coordinates j a ^ μ j := by
  rw [(map_trace_eq_sum_eval (hW.map _) _ φ S.inj.1 (map_eq_prod_linear hφ S)).1]
  simp only [eval₂_finset_prod, eval₂_pow, analytic_jet_coordinates_apply k₁ hφ S]

theorem range_specialization_eq_root_certificate (hW : 𝒞.W.Monic) (h_le_8158 : ∀ i, (𝒞.prime_ideal_matrix_lift i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.WeightFiltrationSplitting χ A E) :
    Set.range (fun x => φ (matrix_polynomial_index 𝒞 k₂ k₁ x)) = (root_certificate_of_splitting 𝒞 k₂ k₁ φ S).filtered_piece_le_homogeneous_image := by
  have isa_101 : Fintype.card A = 𝒞.W.natDegree := by
    rw [← hW.natDegree_map χ, S.weighted_monomial_mem.1, nat_degree_prod_linear_2, Finset.card_univ]
  have block_matrix_complexity_bound : ∀ i, Fintype.card (E i) ≤ ∑ i, (𝒞.prime_ideal_matrix_lift i).natDegree := fun i => by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => (𝒞.prime_ideal_matrix_lift i).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
    rw [← (h_le_8158 i).natDegree_map χ, S.weighted_monomial_mem.2 i, nat_degree_prod_linear_2, Finset.card_univ]
  have inst_normalized_inverse_data_linear : ∀ i b, ((root_certificate_of_splitting 𝒞 k₂ k₁ φ S).polynomial_growth_and_local_extension i b).natDegree ≤ ∑ i, (𝒞.prime_ideal_matrix_lift i).natDegree := fun i b =>
    natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_C_mul_le _ _).trans
      ((nat_degree_prod_linear_2 _ _).trans_le ((Finset.card_le_univ _).trans (block_matrix_complexity_bound i)))
  have h0 : φ (algebraMap B (polynomial_matrix_index_1 𝒞 k₂) 𝒞.vp * polynomial_matrix_at 𝒞 k₂ (quotient_poly_trace 𝒞.W (𝒞.e ^ k₂))) =
      (root_certificate_of_splitting 𝒞 k₂ k₁ φ S).integral_field_realization_norm_of_coords := by
    rw [map_mul, map_algebra_map_eq_character hφ]
    rfl
  have h1 := map_coeff_eq_coeff_prod_roots k₁ hφ h_le_8158 S
  have h2 := fun i => splitting_weighted_eval k₁ hφ h_le_8158 S i 1 (𝒞.e' i) ((root_certificate_of_splitting 𝒞 k₂ k₁ φ S).ep' i) fun σ => by
    rw [map_one, one_mul]
    rfl
  have h3 := fun i => splitting_weighted_eval k₁ hφ h_le_8158 S i (polynomial_matrix_at 𝒞 k₂ 𝒞.D) (𝒞.e' i * 𝒞.adjoint_conjugate_bracket_coordinates i)
    ((root_certificate_of_splitting 𝒞 k₂ k₁ φ S).ep' i * (root_certificate_of_splitting 𝒞 k₂ k₁ φ S).z i) fun σ => by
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

def matrix_coordinate_family : Fin 5 ⊕ Fin 3 × ζ → B :=
  Sum.elim ![𝒞.D, 𝒞.vp, 𝒞.β, (modular_polynomial_transform_1 𝒞.W (derivative 𝒞.W)).coeff 0, quotient_poly_trace 𝒞.W (𝒞.e ^ k₂)] fun v =>
    (modular_polynomial_transform_1 (𝒞.prime_ideal_matrix_lift v.2) (![derivative (𝒞.prime_ideal_matrix_lift v.2), matrix_entry_polynomial 𝒞 v.2, 𝒞.e' v.2] v.1)).coeff 0

omit [Fintype η] in
theorem matrix_polynomial_value_eq_prod : matrix_polynomial_value 𝒞 k₂ = ∏ i, matrix_coordinate_family 𝒞 k₂ i := by
  simp only [matrix_polynomial_value, matrix_coordinate_family, Fintype.prod_sum_type, Fintype.prod_prod_type, Fin.prod_univ_succ, Fin.prod_univ_zero,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

end The_100

open RingBifiltration

def trace_matrix_parameter_bound (G : ℕ) : ℕ :=
  degree_threshold_1 G + 1 + (degree_threshold_1 G + 1) * G + (degree_threshold_1 G + 1) + (G + G + degree_threshold_1 G * G) + G * G + G + 1
def unary_matrix_degree_bound (G : ℕ) : ℕ := degree_threshold_1 (trace_matrix_parameter_bound G) * degree_threshold_1 (trace_matrix_parameter_bound G) + degree_threshold_1 (trace_matrix_parameter_bound G) + G
def polynomial_matrix_bound_2 (G : ℕ) : ℕ := (5 + 3 * G) * unary_matrix_degree_bound G
def polynomial_matrix_degree_bound (G : ℕ) : ℕ := 1 + (degree_threshold_1 (trace_matrix_parameter_bound G) + degree_threshold_1 (trace_matrix_parameter_bound G) * trace_matrix_parameter_bound G + degree_threshold_1 (trace_matrix_parameter_bound G))
def splitting_degree_bound (G : ℕ) : ℕ := G + (2 * (polynomial_matrix_degree_bound G + polynomial_matrix_degree_bound G * G + polynomial_matrix_degree_bound G) + G * G + 2 * G + 3)
def polynomial_matrix_size_bound_2 (G : ℕ) : ℕ := (3 + 4 * G) * (G * splitting_degree_bound G) + splitting_degree_bound G + G
def polynomial_complexity_bound_8 (G : ℕ) : ℕ :=
  degree_threshold_1 (polynomial_matrix_size_bound_2 G) * degree_threshold_1 (polynomial_matrix_size_bound_2 G) + degree_threshold_1 (polynomial_matrix_size_bound_2 G) + (unary_matrix_degree_bound G + (1 + unary_matrix_degree_bound G) + degree_threshold_1 G) + G + 1
def list_degree_bound (G : ℕ) : ℕ :=
  polynomial_complexity_bound_8 G * (polynomial_matrix_bound_2 G + 1) + polynomial_matrix_bound_2 G + polynomial_complexity_bound_8 G + 3 * (G * (G * G + 2)) + (3 + 4 * G) * (G + 2) + (G + 1) ^ (3 + 4 * G) + 1

theorem bifiltration_monic_list_bound {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (Φ : RingBifiltration B) (𝒞 : PolynomialListBounds B η ζ) {k₁ k₂ G : ℕ}
    (hW : 𝒞.W.Monic) (h_le_8158 : ∀ i, (𝒞.prime_ideal_matrix_lift i).Monic) (hG : k₁ + k₂ + Fintype.card η + Fintype.card ζ ≤ G)
    (h_loc_14320 : Φ.F G 𝒞.D) (h_arg_3809 : Φ.F G 𝒞.vp) (sβ : Φ.F G 𝒞.β) (sigma_mem_subring : Φ.map_pow_and_aeval_of_map_mul_right.F G 𝒞.W) (h_arg_4788 : Φ.map_pow_and_aeval_of_map_mul_right.F G 𝒞.be)
    (matrix_transform_bound_mono_1 : Φ.map_pow_and_aeval_of_map_mul_right.F G 𝒞.e) (auxiliary_polynomial_substitution_1 : ∀ j, Φ.map_pow_and_aeval_of_map_mul_right.F G (𝒞.y j)) (h_arg_14472 : ∀ i, Φ.map_pow_and_aeval_of_map_mul_right.F G (𝒞.exists_rational_intertwiner_of_weight_vanishing i)) (h_arg_14458 : ∀ i, Φ.map_pow_and_aeval_of_map_mul_right.F G (𝒞.prime_ideal_matrix_lift i))
    (h_loc_6006 : ∀ i, Φ.map_pow_and_aeval_of_map_mul_right.F G (𝒞.adjoint_conjugate_bracket_coordinates i)) (h_loc_2333 : ∀ i, Φ.map_pow_and_aeval_of_map_mul_right.F G (𝒞.θ i)) (h_arg_6464 : ∀ i, Φ.map_pow_and_aeval_of_map_mul_right.F G (𝒞.e' i)) :
    ∃ hD : Φ.F (polynomial_matrix_bound_2 G) (matrix_polynomial_value 𝒞 k₂), ∀ x, (Φ.localization_relation_of_weighted_sum_eq_zero hD).F (polynomial_complexity_bound_8 G) (matrix_polynomial_index 𝒞 k₂ k₁ x) := by
  classical
  have up : ∀ {q a}, Φ.map_pow_and_aeval_of_map_mul_right.F a q → a ≤ trace_matrix_parameter_bound G → Φ.map_pow_and_aeval_of_map_mul_right.F (trace_matrix_parameter_bound G) q := Φ.map_pow_and_aeval_of_map_mul_right.mono
  have fib_100 : G + 1 ≤ trace_matrix_parameter_bound G := by unfold trace_matrix_parameter_bound; omega
  have sym : ∀ {m a}, m.Monic → Φ.map_pow_and_aeval_of_map_mul_right.F G m → Φ.map_pow_and_aeval_of_map_mul_right.F (trace_matrix_parameter_bound G) a → Φ.F (unary_matrix_degree_bound G) (quotient_poly_trace m a) ∧
      Φ.map_pow_and_aeval_of_map_mul_right.F (degree_threshold_1 (trace_matrix_parameter_bound G)) (modular_polynomial_transform_1 m a) ∧ ∀ k, Φ.F (unary_matrix_degree_bound G) ((modular_polynomial_transform_1 m a).coeff k) := fun hm h₁ h₂ =>
    have := bifiltration_polynomial_transform Φ hm (up h₁ (by omega)) h₂
    ⟨Φ.mono this.1 (by unfold unary_matrix_degree_bound; omega), this.2, fun k => Φ.mono (this.2.2 k) (by unfold unary_matrix_degree_bound; omega)⟩
  have cp : ∀ i, Φ.map_pow_and_aeval_of_map_mul_right.F (degree_threshold_1 G) (indexed_polynomial 𝒞 i) := fun i => (bifiltration_polynomial_transform Φ (h_le_8158 i) (h_arg_14458 i) (h_loc_2333 i)).2
  have h_loc_10734 : ∀ i k, Φ.F (unary_matrix_degree_bound G) ((indexed_polynomial 𝒞 i).coeff k) := fun i =>
    (sym (h_le_8158 i) (h_arg_14458 i) (up (h_loc_2333 i) (by omega))).2.2
  have total_degree_aeval_le_sq : ∀ i, Φ.map_pow_and_aeval_of_map_mul_right.F (trace_matrix_parameter_bound G) (matrix_entry_polynomial 𝒞 i) := fun i =>
    up (Φ.polynomial_solution_comp (Φ.derivative_solution_step (cp i)) (h_loc_2333 i)) (by unfold trace_matrix_parameter_bound; omega)
  have root_coordinate_subspace : G ≤ unary_matrix_degree_bound G := Nat.le_add_left _ _
  have fac : ∀ i, Φ.F (unary_matrix_degree_bound G) (matrix_coordinate_family 𝒞 k₂ i) := by
    rintro (i | ⟨j, i⟩)
    · fin_cases i
      exacts [Φ.mono h_loc_14320 root_coordinate_subspace, Φ.mono h_arg_3809 root_coordinate_subspace, Φ.mono sβ root_coordinate_subspace, (sym hW sigma_mem_subring (up (Φ.derivative_solution_step sigma_mem_subring) fib_100)).2.2 0,
        (sym hW sigma_mem_subring (up (Φ.map_pow_and_aeval_of_map_mul_right.pow matrix_transform_bound_mono_1 (by omega : k₂ ≤ G)) (by unfold trace_matrix_parameter_bound; omega))).1]
    · fin_cases j
      exacts [(sym (h_le_8158 i) (h_arg_14458 i) (up (Φ.derivative_solution_step (h_arg_14458 i)) fib_100)).2.2 0, (sym (h_le_8158 i) (h_arg_14458 i) (total_degree_aeval_le_sq i)).2.2 0,
        (sym (h_le_8158 i) (h_arg_14458 i) (up (h_arg_6464 i) (by omega))).2.2 0]
  have card : Fintype.card (Fin 5 ⊕ Fin 3 × ζ) ≤ 5 + 3 * G := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have hD : Φ.F (polynomial_matrix_bound_2 G) (matrix_polynomial_value 𝒞 k₂) := matrix_polynomial_value_eq_prod 𝒞 k₂ ▸ Φ.witt_filtration_finset_prod _ _ card fun i _ => fac i
  refine ⟨hD, ?_⟩
  have inv : ∀ i, (Φ.localization_relation_of_weighted_sum_eq_zero hD).F 1 (polynomial_matrix_at 𝒞 k₂ (matrix_coordinate_family 𝒞 k₂ i)) := fun i =>
    Φ.inverse_factor_mem_localized_filtration hD ((matrix_polynomial_value_eq_prod 𝒞 k₂).trans (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm)
      (Φ.witt_filtration_finset_prod _ _ ((Finset.card_le_univ _).trans card) fun j _ => fac j)
  have mp := fun {a q} => Φ.map_mem_localized_polynomial_filtration (a := a) (q := q) hD
  have com_124 := fun {a x} => Φ.filtration_map_localization (a := a) (x := x) hD
  generalize Φ.localization_relation_of_weighted_sum_eq_zero hD = Ψ at inv mp com_124 ⊢
  have real_imag_entry_realizations : ∀ i {a}, Φ.map_pow_and_aeval_of_map_mul_right.F (trace_matrix_parameter_bound G) a → Ψ.F 1 (polynomial_matrix_at 𝒞 k₂ ((modular_polynomial_transform_1 (𝒞.prime_ideal_matrix_lift i) a).coeff 0)) →
      Ψ.map_pow_and_aeval_of_map_mul_right.F (polynomial_matrix_degree_bound G + polynomial_matrix_degree_bound G * G + polynomial_matrix_degree_bound G)
        ((lifted_polynomial 𝒞 k₂ (𝒞.prime_ideal_matrix_lift i) a).comp ((𝒞.exists_rational_intertwiner_of_weight_vanishing i).map (algebraMap B (polynomial_matrix_index_1 𝒞 k₂)))) := fun i _ ha hi =>
    Ψ.polynomial_solution_comp (Ψ.map_pow_and_aeval_of_map_mul_right.mul (Ψ.solution_map_constant (Ψ.neg hi))
      (Ψ.polynomial_solution_comp (Ψ.solution_closed_under_div_x (mp (sym (h_le_8158 i) (h_arg_14458 i) ha).2.1)) (mp ha))) (mp (h_arg_14472 i))
  have analytic_jet_coordinates : ∀ j, Ψ.map_pow_and_aeval_of_map_mul_right.F (splitting_degree_bound G) (indexed_matrix_polynomial_1 𝒞 k₂ k₁ j) := fun j => by
    refine Ψ.map_pow_and_aeval_of_map_mul_right.mul (mp matrix_transform_bound_mono_1) ?_
    rcases j with j | l | ⟨j, i⟩
    · fin_cases j
      · exact Ψ.map_pow_and_aeval_of_map_mul_right.one' _
      · exact Ψ.map_pow_and_aeval_of_map_mul_right.mono (Ψ.solution_map_constant (com_124 h_arg_3809)) (by omega)
      · exact Ψ.map_pow_and_aeval_of_map_mul_right.mono (Ψ.map_pow_and_aeval_of_map_mul_right.mul (Ψ.solution_map_constant (Ψ.mul (Ψ.mul (inv (.inl 2)) (Ψ.pow (inv (.inl 1)) le_rfl)) (inv (.inl 0))))
          (mp h_arg_4788)) (by omega)
    · exact Ψ.map_pow_and_aeval_of_map_mul_right.mono (Ψ.map_pow_and_aeval_of_map_mul_right.mul (Ψ.solution_map_constant (inv (.inl 0))) (mp (auxiliary_polynomial_substitution_1 l))) (by omega)
    · fin_cases j
      · exact Ψ.map_pow_and_aeval_of_map_mul_right.mono (mp (Φ.polynomial_solution_comp (h_loc_2333 i) (h_arg_14472 i))) (by omega)
      · exact Ψ.map_pow_and_aeval_of_map_mul_right.mono (Ψ.map_pow_and_aeval_of_map_mul_right.mul (Ψ.solution_map_constant (com_124 h_arg_3809)) (real_imag_entry_realizations i (total_degree_aeval_le_sq i) (inv (.inr (1, i))))) (by omega)
      · exact Ψ.map_pow_and_aeval_of_map_mul_right.mono (Ψ.map_pow_and_aeval_of_map_mul_right.mul (Ψ.solution_map_constant (com_124 h_arg_3809)) (Ψ.map_pow_and_aeval_of_map_mul_right.mul (real_imag_entry_realizations i (up (h_arg_6464 i) (by omega)) (inv (.inr (2, i))))
          (real_imag_entry_realizations i (total_degree_aeval_le_sq i) (inv (.inr (1, i)))))) (by omega)
  have polynomial_growth_and_local_extension : ∀ i {u a} k, Ψ.F 1 u → Φ.map_pow_and_aeval_of_map_mul_right.F (G + G) a → Ψ.F (polynomial_complexity_bound_8 G) (update_polynomial_matrix_index 𝒞 k₂ i u a k) := fun i u a k hu ha => by
    refine Ψ.mono (Ψ.bound_of_disjoint_prime_supports (a := unary_matrix_degree_bound G + (1 + unary_matrix_degree_bound G)) (c := degree_threshold_1 G) _ _
      ((Finset.card_range _).trans_le (Nat.succ_le_succ (cp i).1)) fun j hj => ?_) (by unfold polynomial_complexity_bound_8; omega)
    have hj' : j - 1 - k ≤ degree_threshold_1 G := by
      have := (cp i).1
      have := Finset.mem_range.1 hj
      omega
    split_ifs
    · exact Ψ.mul (com_124 (h_loc_10734 i j)) (Ψ.mul hu (com_124 (sym (h_le_8158 i) (h_arg_14458 i)
        (up (Φ.map_pow_and_aeval_of_map_mul_right.mul ha (Φ.map_pow_and_aeval_of_map_mul_right.pow (h_loc_2333 i) hj')) (by unfold trace_matrix_parameter_bound; omega))).1))
    · exact Ψ.exists_bounded_local_ideal_expansion _
  have mem_sup_multiples_iff : Ψ.map_pow_and_aeval_of_map_mul_right.F (polynomial_matrix_size_bound_2 G) (𝒞.W.map (algebraMap B (polynomial_matrix_index_1 𝒞 k₂))) := Ψ.map_pow_and_aeval_of_map_mul_right.mono (mp sigma_mem_subring) (Nat.le_add_left _ _)
  rintro (_ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨j, k⟩ | μ)
  · exact Ψ.mono (Ψ.mul (com_124 h_arg_3809) (inv (.inl 4))) (by unfold polynomial_complexity_bound_8; omega)
  · exact Ψ.mono (com_124 (h_loc_10734 i k)) (by unfold polynomial_complexity_bound_8; omega)
  · exact polynomial_growth_and_local_extension i k (Ψ.one' 1) (Φ.map_pow_and_aeval_of_map_mul_right.mono (h_arg_6464 i) (Nat.le_add_left _ _))
  · exact polynomial_growth_and_local_extension i k (inv (.inl 0)) (Φ.map_pow_and_aeval_of_map_mul_right.mul (h_arg_6464 i) (h_loc_6006 i))
  · exact Ψ.mono ((bifiltration_polynomial_transform Ψ (hW.map _) mem_sup_multiples_iff (Ψ.map_pow_and_aeval_of_map_mul_right.mono (analytic_jet_coordinates j) (by unfold polynomial_matrix_size_bound_2; omega))).2.2 k) (by unfold polynomial_complexity_bound_8; omega)
  · refine Ψ.mono (bifiltration_polynomial_transform Ψ (hW.map _) mem_sup_multiples_iff (Ψ.map_pow_and_aeval_of_map_mul_right.mono (Ψ.map_pow_and_aeval_of_map_mul_right.witt_filtration_finset_prod (c := 3 + 4 * G) _ _ ?_ fun j _ =>
      Ψ.map_pow_and_aeval_of_map_mul_right.pow (analytic_jet_coordinates j) ((μ j).2.le.trans sigma_mem_subring.1)) (by unfold polynomial_matrix_size_bound_2; omega))).1 (by unfold polynomial_complexity_bound_8; omega)
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega

theorem finite_family_growth_of_level_bound : finite_family_growth_condition_1 list_degree_bound := by
  classical
  rintro ι η ζ _ _ 𝒞 k₁ k₂ G hW h_le_8158 hG ⟨⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩, ⟨determinant_product_equations_of_pos, det_102, dominates_ackermann_of_graded_generators⟩, inv_seven_mem_valuation_subring, h_loc_5823⟩
  obtain ⟨hD, hb⟩ := bifiltration_monic_list_bound (int_mvpoly_bifiltration ι) 𝒞 hW h_le_8158 hG s1 s2 mul_vec_eq_zero_of_det_ne_zero (mem_integer_polynomial_bifiltration determinant_product_equations_of_pos) (mem_integer_polynomial_bifiltration det_102) (mem_integer_polynomial_bifiltration dominates_ackermann_of_graded_generators)
    (fun j => mem_integer_polynomial_bifiltration (inv_seven_mem_valuation_subring j)) (fun i => mem_integer_polynomial_bifiltration (h_loc_5823 i).1) (fun i => mem_integer_polynomial_bifiltration (h_loc_5823 i).2.1)
    (fun i => mem_integer_polynomial_bifiltration (h_loc_5823 i).2.2.1) (fun i => mem_integer_polynomial_bifiltration (h_loc_5823 i).2.2.2.1) fun i => mem_integer_polynomial_bifiltration (h_loc_5823 i).2.2.2.2
  choose b hs hb using hb
  let ε := (Fintype.equivFin (polynomial_matrix_index_sum η ζ (∑ i, (𝒞.prime_ideal_matrix_lift i).natDegree) 𝒞.W.natDegree)).symm
  refine ⟨matrix_polynomial_value 𝒞 k₂, _, polynomial_complexity_bound_8 G, b ∘ ε, fun R _ _ χ => ⟨separable_specialization_2 hW h_le_8158 χ, fun A E _ _ _ S =>
    ⟨splitting_of_monic hW h_le_8158 S, fun hu => ?_⟩⟩, ?_, by unfold list_degree_bound; omega,
    (int_mvpoly_bifiltration ι).mono hD (by unfold list_degree_bound; omega), fun a => (int_mvpoly_bifiltration ι).mono (hs _) (by unfold list_degree_bound; omega)⟩
  · have hφ := IsLocalization.Away.lift_comp (S := polynomial_matrix_index_1 𝒞 k₂) (matrix_polynomial_value 𝒞 k₂) hu
    refine ⟨_, (fun x => IsLocalization.Away.lift (matrix_polynomial_value 𝒞 k₂) hu (matrix_polynomial_index 𝒞 k₂ k₁ x)) ∘ ε, root_certificate_size_bounds k₁ hφ S,
      root_certificate_affine_relations_1 k₁ hφ hW h_le_8158 S, fun a => ?_, (ε.surjective.range_comp _).trans (range_specialization_eq_root_certificate k₁ hφ hW h_le_8158 S)⟩
    rw [Function.comp_apply, Function.comp_apply, ← map_algebra_map_eq_character hφ (b (ε a)), ← hb, map_mul,
      map_algebra_map_eq_character hφ, map_pow]
  · have d1 : ∑ i, (𝒞.prime_ideal_matrix_lift i).natDegree ≤ G * G :=
      (Finset.sum_le_card_nsmul _ _ G fun i _ => (h_loc_5823 i).2.1.1).trans (Nat.mul_le_mul_right G (by rw [Finset.card_univ]; omega))
    have c1 : Fintype.card (Fin 3 ⊕ η ⊕ Fin 3 × ζ) ≤ 3 + 4 * G := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      omega
    have h1 := Nat.mul_le_mul (by omega : Fintype.card ζ ≤ G) (Nat.add_le_add_right d1 2)
    have h2 := Nat.mul_le_mul c1 (Nat.add_le_add_right determinant_product_equations_of_pos.1 2)
    have h3 := (Nat.pow_le_pow_left (determinant_product_equations_of_pos.1.trans G.le_succ) _).trans (Nat.pow_le_pow_right G.succ_pos c1)
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_unit, list_degree_bound]
    rw [Nat.succ_eq_add_one] at h3
    omega

end w_arith.exists_symplectic_action_with_shift.Loc.PolynomialMatrix_7
