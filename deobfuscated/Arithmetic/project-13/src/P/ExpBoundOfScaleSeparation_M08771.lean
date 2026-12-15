import P.PoleBoundData_M70210
import P.AuxiliaryPolynomialRelations_M69152

section

open scoped BigOperators
noncomputable section
namespace w_arith.ridout_form_condition
open Finset

private theorem geometric_sum_power_bound (d : ℝ) (hd : 1 ≤ d) (n : ℕ) :
    (d - 1) * ∑ i ∈ range (n + 1), (8 * d) ^ (i + 1) ≤ (d - 7 / 8) * (8 * d) ^ (n + 1) := by
  induction n with
  | zero => simp; nlinarith
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    have hx : 0 ≤ (8 * d) ^ (n + 1) := by positivity
    have ten_101 : (8 * d) ^ (n + 1 + 1) = (8 * d) ^ (n + 1) * (8 * d) := pow_succ _ _
    rw [ten_101]
    nlinarith

private theorem exp_bound_of_scale_separation (d K κ : ℝ) (hd : 1 ≤ d) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (n : ℕ) :
    d * (K + κ) + (d - 1) * ∑ i ∈ range (n + 1), (8 * d) ^ (i + 1) * (K + κ + 1) ≤
      (8 * d) ^ (n + 1) * (K + κ + 1) * (d - 3 / 4) := by
  rw [← sum_mul]
  have hg := geometric_sum_power_bound d hd n
  have hE : 0 ≤ K + κ + 1 := by linarith
  have hx : 8 * d ≤ (8 * d) ^ (n + 1) := le_self_pow₀ (by linarith) (by omega)
  nlinarith [mul_le_mul_of_nonneg_right hg hE, mul_le_mul_of_nonneg_right hx hE]

private theorem polynomial_complexity_dominates_growth (s m κ d q t : ℕ) (hd : 1 ≤ d) (hq : 3 ≤ q) :
    10 * d * (2 * arithmetic_growth_bound q m + 9 * d * q) ≤ combined_polynomial_complexity_bound s m κ d q t := by
  have hr : 1 ≤ marked_ideal_order q t ^ 4 := Nat.one_le_pow _ _ (by unfold marked_ideal_order; positivity)
  have hE : 1 ≤ arithmetic_growth_bound_1 q s (six_mul_shifted_parameter_product s q t) m κ := by unfold arithmetic_growth_bound_1; omega
  have hx : 8 * d ≤ (8 * d) ^ (d + 1) := Nat.le_self_pow (by omega) _
  have hG : d ≤ geometric_stage_bound d q s (six_mul_shifted_parameter_product s q t) m κ (d + 1) := by
    simp only [geometric_stage_bound]; nlinarith
  unfold combined_polynomial_complexity_bound theta_table_size
  set X := arithmetic_degree_bound_4 s (six_mul_shifted_parameter_product s q t) m + lifting_degree_bound q s (six_mul_shifted_parameter_product s q t) m
  set K' := arithmetic_growth_bound q m
  set G := geometric_stage_bound d q s (six_mul_shifted_parameter_product s q t) m κ (d + 1)
  set R := marked_ideal_order q t ^ 4
  have h1 : 2 * K' + 9 * d * q ≤ 10 * q * (K' + X + G) := by nlinarith
  calc 10 * d * (2 * K' + 9 * d * q) ≤ 10 * d * (10 * q * (K' + X + G)) := by gcongr
    _ = 100 * d * q * 1 * (K' + X + G) := by ring
    _ ≤ 100 * d * q * R * (K' + X + G) := by gcongr
    _ = _ := by simp only [X]; ring

private theorem seven_index_weight_evaluation (q t : ℕ) (hq : 3 ≤ q) (h o A J : ℝ)
    (w : SevenIndexConstraint (marked_ideal_order q t) → ℝ)
    (blo_104 : 0 < J) (hh : 0 < h) (ho : 0 ≤ o) :
    0 ≤ family_evaluation q (marked_ideal_order q t) (seven_index_weight q (marked_ideal_order q t) h o A J w) ∧
      family_evaluation q (marked_ideal_order q t) (seven_index_weight q (marked_ideal_order q t) h o A J w) ≤ (h + o) / J := by
  have hr : (0 : ℝ) < marked_ideal_order q t := by unfold marked_ideal_order; push_cast; positivity
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  simp only [family_evaluation, seven_index_weight]
  simp
  refine ⟨?_, ?_⟩
  · exact Or.inl (by positivity)
  have hβ : (marked_ideal_order q t : ℝ) * ((q * h - A + o) / (marked_ideal_order q t * J)) = (q * h - A + o) / J := by
    field_simp
  rw [hβ, ← add_div, div_div, div_le_div_iff₀ (by positivity) blo_104]
  nlinarith [mul_nonneg (mul_nonneg ho blo_104.le) (by linarith : (0 : ℝ) ≤ q - 2)]

theorem finite_polynomial_family_bound : geometric_stage_weight_margin_bound := by
  intro d q t s m κ h o A w hd hq hh ho h_le_1971 _ _ j hj1 h_loc_2026
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have blo_104 : 0 < binary_monomial_value d q m h := by unfold binary_monomial_value; positivity
  obtain ⟨h_loc_4779, hlo_148⟩ := seven_index_weight_evaluation q t hq h o A (binary_monomial_value d q m h) w blo_104 hh ho
  have hk : 10 * (d : ℝ) * (2 * (arithmetic_growth_bound q m : ℝ) + 9 * d * q) ≤ (combined_polynomial_complexity_bound s m κ d q t : ℝ) := by
    exact_mod_cast polynomial_complexity_dominates_growth s m κ d q t hd hq
  simp only [recursive_weight_bound_1, geometric_stage_bound, arithmetic_growth_bound_1]
  push_cast
  set J := binary_monomial_value d q m h with h_loc_2352
  set χ := family_evaluation q (marked_ideal_order q t) (seven_index_weight q (marked_ideal_order q t) h o A J w)
  set K := (lifting_degree_bound q s (six_mul_shifted_parameter_product s q t) m : ℝ)
  set k := (combined_polynomial_complexity_bound s m κ d q t : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  set G := (8 * (d : ℝ)) ^ (i + 1) * (K + κ + 1)
  have hC := exp_bound_of_scale_separation d K κ hd' hK hκ i
  have analytic_geometry : 0 ≤ d * (K + κ) + (d - 1) * ∑ x ∈ range (i + 1),
      (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1) := by
    have : 0 ≤ ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1) :=
      sum_nonneg fun x _ => by positivity
    have : (0 : ℝ) ≤ d - 1 := by linarith
    positivity
  refine ⟨mul_nonneg analytic_geometry h_loc_4779, ?_⟩
  have hG : 8 ≤ G := by
    have h_loc_9582 : 8 * (d : ℝ) ≤ (8 * d) ^ (i + 1) := le_self_pow₀ (by linarith) (by omega)
    have : 1 ≤ K + κ + 1 := by linarith
    nlinarith
  have h_le_4501 : J ≤ h * k := by
    rw [h_loc_2352, binary_monomial_value]
    nlinarith [mul_le_mul_of_nonneg_right hk hh.le]
  have matrix_comparison_of_local_data : 0 < k := by
    have : 0 < 10 * (d : ℝ) * (2 * (arithmetic_growth_bound q m : ℝ) + 9 * d * q) := by
      have : (3 : ℝ) ≤ q := by exact_mod_cast hq
      positivity
    linarith
  have h_loc_12468 : 1 / k ≤ h / J := by
    rw [div_le_div_iff₀ matrix_comparison_of_local_data blo_104]
    linarith
  have hsize : (d * (K + κ) + (d - 1) * ∑ x ∈ range (i + 1),
      (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1)) * χ ≤
      G * (d - 3 / 4) * ((h + o) / J) :=
    mul_le_mul hC hlo_148 h_loc_4779 (by nlinarith)
  have key : G * (d - 3 / 4) * (h + o) + h ≤ G * (d * (h - o)) := by
    nlinarith [mul_le_mul_of_nonneg_left h_le_1971 (by linarith : (0 : ℝ) ≤ G),
        mul_nonneg (by linarith : (0 : ℝ) ≤ G) ho,
      mul_nonneg (by linarith : (0 : ℝ) ≤ G - 2) hh.le]
  calc _ ≤ G * (d - 3 / 4) * ((h + o) / J) + h / J := add_le_add hsize h_loc_12468
    _ = (G * (d - 3 / 4) * (h + o) + h) / J := by ring
    _ ≤ G * (d * (h - o)) / J := div_le_div_of_nonneg_right key blo_104.le
    _ = G * (d * (h - o) / J) := by ring

end w_arith.ridout_form_condition

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.ridout_form_condition
open Ari_102 MvPolynomial
open Ari_102.Pri_101.PrimeSupport_2 (ex)

namespace relation_coeff_weight_filtration

variable {R : Type} [CommRing R]

theorem weighted_log_sum_le_log {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have hs : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, hs]
  have hshift := Finset.sum_range_succ' (fun i => i) (r ^ 2)
  rw [add_zero] at hshift
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2), ← hshift]
  have hg := Finset.sum_range_id_mul_two (r ^ 2 + 1)
  simp only [Nat.add_sub_cancel] at hg
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by
    have : 4 ≤ r ^ 2 := by nlinarith
    nlinarith
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith

end relation_coeff_weight_filtration

end w_arith.ridout_form_condition

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial NumberField w_arith.translated_modular_norm

namespace auxiliary_coefficient_bound_1
variable {F : Type} [Field F] [NumberField F]

theorem modular_size_mul_le (x y : 𝓞 F) : lie_hom_of_commutator (x * y) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
    push_cast
    exact house_mul_le _ _
  unfold lie_hom_of_commutator
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact h.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _)
        (by positivity))

theorem norm_neg_2 (x : 𝓞 F) : lie_hom_of_commutator (-x) = lie_hom_of_commutator x := by
  unfold lie_hom_of_commutator house
  push_cast
  rw [map_neg, norm_neg]

theorem log_height_int_cast (n : ℤ) : lie_hom_of_commutator (n : 𝓞 F) = derivation_finset_prod n := by
  have h : ((n : 𝓞 F) : F) = (n : F) := map_intCast (algebraMap (𝓞 F) F) n
  unfold lie_hom_of_commutator derivation_finset_prod
  rw [h, house_intCast, Int.cast_abs]

theorem translated_modular_norm_one : lie_hom_of_commutator (1 : 𝓞 F) = 0 := by
  have h := log_height_int_cast (F := F) 1
  push_cast at h
  rw [h]
  simp [derivation_finset_prod]

theorem lie_hom_map_zero : lie_hom_of_commutator (0 : 𝓞 F) = 0 := by
  have h := log_height_int_cast (F := F) 0
  push_cast at h
  rw [h]
  simp [derivation_finset_prod]

theorem height_pow_le_mul (x : 𝓞 F) (n : ℕ) : lie_hom_of_commutator (x ^ n) ≤ n * lie_hom_of_commutator x := by
  induction n with
  | zero => simp [translated_modular_norm_one]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [modular_size_mul_le (x ^ n) x]

end auxiliary_coefficient_bound_1

end w_arith.ridout_form_condition

end

end

section

noncomputable section
namespace w_arith.ridout_form_condition

open Ari_102 Polynomial

namespace witt_linear_factorization_1

section DifferentialExactness

variable {R : Type} [CommRing R] {q : ℕ}

theorem binary_exponents_sum_eq_degree {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    {d : Fin 2 →₀ ℕ} (h : G.coeff d ≠ 0) : d 0 + d 1 = q := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hG h

theorem binary_exponent_ext {d e : Fin 2 →₀ ℕ} (hde : d 0 + d 1 = e 0 + e 1) (h1 : d 1 = e 1) :
    d = e := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]; omega
  · simpa using h1

theorem bivariate_specialization_eq_sum (G : MvPolynomial (Fin 2) R) :
    bivariate_specialization G = ∑ d ∈ G.support, Polynomial.C (G.coeff d) * X ^ d 1 := by
  simp [bivariate_specialization, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two,
    Polynomial.algebraMap_eq]

theorem coeff_bivariate_specialization {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (d : Fin 2 →₀ ℕ) (hd : d 0 + d 1 = q) : (bivariate_specialization G).coeff (d 1) = G.coeff d := by
  rw [bivariate_specialization_eq_sum, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single d]
  · simp
  · intro b hb noe_100
    by_cases h1 : d 1 = b 1
    · exact absurd (binary_exponent_ext (by rw [binary_exponents_sum_eq_degree hG
        (MvPolynomial.mem_support_iff.1 hb), hd]) h1.symm) noe_100
    · simp [h1]
  · intro hd'
    simp [MvPolynomial.notMem_support_iff.1 hd']

theorem specialization_coeff_eq_zero {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) {j : ℕ}
    (hj : q < j) : (bivariate_specialization G).coeff j = 0 := by
  rw [bivariate_specialization_eq_sum, finsetSum_coeff]
  refine Finset.sum_eq_zero fun b hb => ?_
  have := binary_exponents_sum_eq_degree hG (MvPolynomial.mem_support_iff.1 hb)
  have eva_108 : j ≠ b 1 := by omega
  simp [coeff_C_mul, coeff_X_pow, eva_108]

theorem coeff_bivariate_specialization_top {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) :
    (bivariate_specialization G).coeff q = eval_bivariate G 0 1 := by
  have h := coeff_bivariate_specialization hG (Finsupp.single 1 q) (by simp)
  simp only [Finsupp.single_eq_same] at h
  rw [h, eval_bivariate, MvPolynomial.eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro b hb noe_100
    have hsum := binary_exponents_sum_eq_degree hG (MvPolynomial.mem_support_iff.1 hb)
    have h0 : b 0 ≠ 0 := fun h0 => noe_100 (binary_exponent_ext (by simp; omega) (by simp; omega))
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro hd'
    simp [MvPolynomial.notMem_support_iff.1 hd']

theorem homogeneous_specialization_injective {G H : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (hH : H.IsHomogeneous q) (h : bivariate_specialization G = bivariate_specialization H) : G = H := by
  ext d
  by_cases hd : d 0 + d 1 = q
  · rw [← coeff_bivariate_specialization hG d hd, ← coeff_bivariate_specialization hH d hd, h]
  · have hne_106 : G.coeff d = 0 := by
      by_contra h'; exact hd (binary_exponents_sum_eq_degree hG h')
    have h_ne_zero_173 : H.coeff d = 0 := by
      by_contra h'; exact hd (binary_exponents_sum_eq_degree hH h')
    rw [hne_106, h_ne_zero_173]

theorem nat_degree_specialization_1 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (h : eval_bivariate G 0 1 ≠ 0) : (bivariate_specialization G).natDegree = q := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rwa [coeff_bivariate_specialization_top hG])
  exact natDegree_le_iff_coeff_eq_zero.2 fun N hN => specialization_coeff_eq_zero hG hN

theorem homogeneous_prod_linear_forms_1 (c : R) (θ : Fin q → R) :
    (MvPolynomial.C c * ∏ v, (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0) :
      MvPolynomial (Fin 2) R).IsHomogeneous q := by
  have hp := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun v => (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0 : MvPolynomial (Fin 2) R))
    (fun _ => 1) fun v _ => (MvPolynomial.isHomogeneous_X R 1).sub
      (MvPolynomial.isHomogeneous_C_mul_X (θ v) 0)
  simpa using (MvPolynomial.isHomogeneous_C (Fin 2) c).mul hp

theorem specialize_prod_linear_forms (c : R) (θ : Fin q → R) :
    bivariate_specialization (MvPolynomial.C c * ∏ v, (MvPolynomial.X 1 - MvPolynomial.C
        (θ v) * MvPolynomial.X 0) :
      MvPolynomial (Fin 2) R) = Polynomial.C c * ∏ v, (X - Polynomial.C (θ v)) := by
  simp [bivariate_specialization, map_prod, Polynomial.algebraMap_eq]

end DifferentialExactness

section Witt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]

theorem mem_span_prime_iff_coeff_zero (z : WittVector p k) :
    z ∈ Ideal.span {(p : WittVector p k)} ↔ z.coeff 0 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [mul_comm, ← WittVector.verschiebung_frobenius, WittVector.verschiebung_coeff_zero]
  · intro h
    by_cases hz : z = 0
    · rw [hz]; exact dvd_zero _
    obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul z hz
    cases m with
    | zero => simp at h; exact absurd h hb
    | succ m => exact (dvd_pow_self _ (Nat.succ_ne_zero m)).mul_right _

theorem exists_witt_lift_of_simple_root (f : (WittVector p k)[X]) (hf : IsUnit f.leadingCoeff) (a : k)
    (ha : (f.map WittVector.constantCoeff).eval a = 0)
    (hd : (f.map WittVector.constantCoeff).derivative.eval a ≠ 0) :
    ∃ ρ : WittVector p k, f.eval ρ = 0 ∧ ρ.coeff 0 = a := by
  have := WittVector.isAdicCompleteIdealSpanP (p := p) (k := k)
  have := IsAdicComplete.henselianRing (WittVector p k) (Ideal.span {(p : WittVector p k)})
  have hφ : ∀ x : WittVector p k, WittVector.constantCoeff x = x.coeff 0 := fun _ => rfl
  have c0 : ∀ (g : (WittVector p k)[X]) (x : WittVector p k),
      (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
    intro g x
    rw [← hφ, ← hφ, eval_map, eval₂_hom]
  obtain ⟨u, hu⟩ := hf
  have h_monic_17 : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  have hgm : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).map WittVector.constantCoeff =
      Polynomial.C (WittVector.constantCoeff (↑u⁻¹ : WittVector p k)) * f.map
          WittVector.constantCoeff := by
    rw [Polynomial.map_mul, Polynomial.map_C]
  have hcu : WittVector.constantCoeff (↑u⁻¹ : WittVector p k) ≠ 0 :=
    (u⁻¹.isUnit.map WittVector.constantCoeff).ne_zero
  obtain ⟨ρ, hρ, h_subset_79⟩ := HenselianRing.is_henselian _ h_monic_17 (WittVector.teichmuller p a) (by
      rw [mem_span_prime_iff_coeff_zero, c0, WittVector.teichmuller_coeff_zero, hgm, eval_mul, eval_C, ha,
          mul_zero])
    (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := k) _ ?_)
      rw [c0, WittVector.teichmuller_coeff_zero, ← derivative_map, hgm, derivative_C_mul, eval_mul,
        eval_C]
      exact mul_ne_zero hcu hd)
  refine ⟨ρ, ?_, ?_⟩
  · have e : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).eval ρ = 0 := hρ
    rw [eval_mul, eval_C] at e
    exact (u⁻¹.isUnit.mul_right_eq_zero).1 e
  · have e := (mem_span_prime_iff_coeff_zero p _).1 h_subset_79
    have hs : (ρ - WittVector.teichmuller p a).coeff 0 = ρ.coeff 0 - a := by
      rw [← hφ, map_sub, hφ, hφ, WittVector.teichmuller_coeff_zero]
    rw [hs, sub_eq_zero] at e
    exact e

end Witt

end witt_linear_factorization_1

open witt_linear_factorization_1

theorem witt_linear_factorization : witt_linear_factorization_1 := by
  intro p _ q G _ hG hg h_loc_24364 u w hΔ hrel
  classical
  set f := bivariate_specialization G with h_arg_5757
  set φ : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p) →+* PrimeLocalAnalysis.padic_matrix_set_transform p := WittVector.constantCoeff
  have hg0 : eval_bivariate G 0 1 ≠ 0 := hg.ne_zero
  have exists_weighted_homogeneous_monic_relation : f.natDegree = q := nat_degree_specialization_1 hG hg0
  have hlead : f.leadingCoeff = eval_bivariate G 0 1 := by
    rw [leadingCoeff, exists_weighted_homogeneous_monic_relation, h_arg_5757, coeff_bivariate_specialization_top hG]
  have eq_zero_of_rat_mul_integral : f ≠ 0 := fun h => hg0 (by rw [← hlead, h, leadingCoeff_zero])
  set fb := f.map φ with hfb
  have hφg : φ (eval_bivariate G 0 1) ≠ 0 := (hg.map φ).ne_zero
  have h_loc_15043 : fb.natDegree = q := by
    rw [hfb, natDegree_map_of_leadingCoeff_ne_zero _ (by rwa [hlead]), exists_weighted_homogeneous_monic_relation]
  have hc : φ h_loc_24364 ≠ 0 := (hΔ.map φ).ne_zero
  have h_loc_16210 : u.map φ * fb + w.map φ * fb.derivative = Polynomial.C (φ h_loc_24364) := by
    rw [hfb, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hrel,
      Polynomial.map_C]
  have hsep : fb.Separable := by
    refine ⟨Polynomial.C (φ h_loc_24364)⁻¹ * u.map φ, Polynomial.C (φ h_loc_24364)⁻¹ * w.map φ, ?_⟩
    calc Polynomial.C (φ h_loc_24364)⁻¹ * u.map φ * fb + Polynomial.C (φ h_loc_24364)⁻¹ * w.map φ * fb.derivative
        = Polynomial.C (φ h_loc_24364)⁻¹ * (u.map φ * fb + w.map φ * fb.derivative) := by ring
      _ = 1 := by rw [h_loc_16210, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
  have hcard : fb.roots.card = q := by
    have := IsAlgClosed.card_aroots_eq_natDegree (A := PrimeLocalAnalysis.padic_matrix_set_transform p) (B := PrimeLocalAnalysis.padic_matrix_set_transform p)
        (p := fb)
    simpa [aroots, h_loc_15043] using this
  set s := fb.roots.toFinset
  have hs : Fintype.card s = q := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots hsep), hcard]
  set e := Fintype.equivFinOfCardEq hs
  set a : Fin q → PrimeLocalAnalysis.padic_matrix_set_transform p := fun v => (e.symm v : PrimeLocalAnalysis.padic_matrix_set_transform p)
  have ha : Function.Injective a := fun v v' h => e.symm.injective (Subtype.ext h)
  have h_ne_zero_363 : fb ≠ 0 := fun h => by simp [h] at h_loc_15043; omega
  have scaled_root_bound : ∀ v, fb.eval (a v) = 0 := fun v =>
    ((mem_roots h_ne_zero_363).1 (Multiset.mem_toFinset.1 (e.symm v).2))
  have has_deriv_at_radial_eval : ∀ v, fb.derivative.eval (a v) ≠ 0 := by
    intro v h
    have := congrArg (eval (a v)) h_loc_16210
    simp only [eval_add, eval_mul, scaled_root_bound v, h, mul_zero, add_zero, eval_C] at this
    exact hc this.symm
  have hL : ∀ v, ∃ ρ : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p), f.eval ρ = 0 ∧ ρ.coeff 0 = a v := fun v =>
    exists_witt_lift_of_simple_root p f (by rw [hlead]; exact hg) (a v) (scaled_root_bound v) (has_deriv_at_radial_eval v)
  choose θ h_le_2273 h_loc_1157 using hL
  have h_ne_zero_1249 : (fun v => (θ v).coeff 0) = a := funext h_loc_1157
  have h_inj_78 : Function.Injective θ := fun v v' h => ha (by rw [← h_loc_1157, ← h_loc_1157, h])
  refine ⟨θ, by rw [h_ne_zero_1249]; exact ha, ?_⟩
  have hnd : (Finset.univ.val.map θ).Nodup := Multiset.Nodup.map h_inj_78 Finset.univ.nodup
  have hle : Finset.univ.val.map θ ≤ f.roots := (Multiset.le_iff_subset hnd).2 fun x hx => by
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.1 hx
    exact (mem_roots eq_zero_of_rat_mul_integral).2 (h_le_2273 v)
  have h_le_7724 : (Finset.univ.val.map θ).card = q := by simp
  have hroots : Finset.univ.val.map θ = f.roots :=
    Multiset.eq_of_le_of_card_le hle (by rw [h_le_7724, ← exists_weighted_homogeneous_monic_relation]; exact card_roots' f)
  have hfac : f = Polynomial.C (eval_bivariate G 0 1) * ∏ v, (X - Polynomial.C (θ v)) := by
    have := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := f) (by rw [← hroots, h_le_7724, exists_weighted_homogeneous_monic_relation])
    rw [← hroots, Multiset.map_map, hlead] at this
    rw [Finset.prod_eq_multiset_prod]
    exact this.symm
  refine homogeneous_specialization_injective hG (homogeneous_prod_linear_forms_1 _ θ) ?_
  rw [specialize_prod_linear_forms, ← h_arg_5757]
  exact hfac

end w_arith.ridout_form_condition

end

end
