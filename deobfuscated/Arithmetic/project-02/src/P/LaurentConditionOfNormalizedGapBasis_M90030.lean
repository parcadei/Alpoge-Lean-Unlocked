import P.ModelLiftingPrinciples_M15797
import P.TorusApproximationOfLinearMaps_M81413
import P.LaurentConditionOfNotMem_M61021
import P.CoeffMemRing_M42369

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition.PolynomialRestriction_3
open w_arith.PolynomialLinearAlgebra_1.Genus_1

variable {R : Type} [CommRing R] {g : ℕ}

private theorem gap_basis_coeff_eq_zero {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {j k : ℕ} (hk : 2 * g ≤ k) (hjk : j < k) :
    ∀ n ≤ -(k : ℤ), (C.f j).coeff n = 0 := by
  intro n hn
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = -(l : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [FinsuppSpan_2.coeff_neg_eq_kronecker_delta hC (FinsuppSpan_2.not_gap_of_two_genus_le hC (by omega))]
  split_ifs with h
  · omega
  · rfl

private theorem laurent_series_condition_add {k : ℕ} {x y : R⸨X⸩} (hx : laurent_series_condition k x) (hy : ∀ n ≤ -(k : ℤ), y.coeff n = 0) :
    laurent_series_condition k (x + y) :=
  ⟨by rw [HahnSeries.coeff_add, hx.1, hy _ le_rfl, add_zero],
   fun n hn => by rw [HahnSeries.coeff_add, hx.2 n hn, hy n hn.le, add_zero]⟩

private theorem laurent_series_condition_map {R' : Type} [CommRing R'] (ρ : R →+* R') {k : ℕ} {x : R⸨X⸩} (hx : laurent_series_condition k x) :
    laurent_series_condition k (x.map ρ) :=
  ⟨by rw [HahnSeries.map_coeff, hx.1, map_one], fun n hn => by rw [HahnSeries.map_coeff, hx.2 n hn, map_zero]⟩

private theorem coprime_twice_succ (g : ℕ) : (2 * g).Coprime (2 * g + 1) := by
  have := (Nat.coprime_mul_right_add_right (2 * g) 1 1).2 (Nat.coprime_one_right _)
  rwa [one_mul] at this

private theorem coprime_four_mul_add_two_succ (g : ℕ) : (4 * g + 2).Coprime (4 * g + 3) := by
  have := (Nat.coprime_mul_right_add_right (4 * g + 2) 1 1).2 (Nat.coprime_one_right _)
  rwa [one_mul, show 4 * g + 2 + 1 = 4 * g + 3 by omega] at this

private theorem coprime_thirteen_mul_add_one (k : ℕ) : k.Coprime (13 * k + 1) :=
  (Nat.coprime_mul_right_add_right k 1 13).2 (Nat.coprime_one_right _)

private theorem odd_neighbors_mul_eq_four_sq_sub_one (hg : 0 < g) : (2 * g - 1) * (2 * g + 1) = 4 * g ^ 2 - 1 := by
  have h1 : 1 ≤ 2 * g := by omega
  have h2 : 1 ≤ 4 * g ^ 2 := by nlinarith
  zify [h1, h2]
  ring

private theorem four_mul_sq_sub_one_pos (hg : 0 < g) : 0 < 4 * g ^ 2 - 1 := by
  have : 4 ≤ 4 * g ^ 2 := by nlinarith
  omega

private theorem genus_quadratic_bound (hg : 0 < g) : (4 * g + 2 - 1) * (4 * g + 3) < 13 * (4 * g ^ 2 - 1) + 1 := by
  have h2 : 1 ≤ 4 * g ^ 2 := by nlinarith
  have h3 : 4 * g + 2 - 1 = 4 * g + 1 := by omega
  rw [h3]
  zify [h2]
  nlinarith

private theorem is_unit_four_mul_add_two (hu : IsUnit (small g : R)) : IsUnit (((4 * g + 2 : ℕ)) : R) := by
  have hd : 4 * g + 2 ∣ small g := Nat.dvd_factorial (by omega) (Nat.le_self_pow (by norm_num) _)
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) hu

theorem laurent_condition_of_normalized_gap_basis_1 {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {a : ℕ} (ha : 2 * g ≤ a) (b : Fin a → R) : laurent_series_condition a (C.fif_100 b) := by
  unfold FixedPairDecomposition.fif_100
  refine laurent_series_condition_add (FinsuppSpan_2.laurent_condition_of_not_mem hC ha) fun n hn => ?_
  rw [HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun h _ => by rw [HahnSeries.coeff_smul, gap_basis_coeff_eq_zero hC ha h.2 n hn, smul_zero]

theorem laurent_condition_of_first_relation (compatibility_condition_11 : finite_polynomial_family) {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) (hg : 0 < g) {t : R}
    (ht : ((2 * g : ℕ) : R) * t = 1) (F₁ : MvPolynomial (Fin 2) R)
    (hF₁ : laurent_polynomial_relation (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) F₁) :
    laurent_series_condition (4 * g ^ 2 - 1) (t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁)) := by
  obtain ⟨-, szp_100⟩ := compatibility_condition_11 R (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) (by omega) (by omega)
    (coprime_twice_succ g) (FinsuppSpan_2.laurent_condition_of_not_mem hC le_rfl) (FinsuppSpan_2.laurent_condition_of_not_mem hC (by omega))
  have := (szp_100 F₁ hF₁).2.1 t ht
  rwa [odd_neighbors_mul_eq_four_sq_sub_one hg] at this

theorem second_relation_consequence (compatibility_condition_11 : finite_polynomial_family) {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) (hg : 0 < g)
    (hu : IsUnit (small g : R)) (b : Fin (4 * g + 2) → ℕ) (b' : Fin (4 * g + 3) → ℕ) (F₂ : MvPolynomial (Fin 2) R)
    (hF₂ : laurent_polynomial_relation (4 * g + 2) (4 * g + 3) (C.fif_100 fun h => (b h : R)) (C.fif_100 fun h => (b' h : R)) F₂)
    {y : R⸨X⸩} (hy : laurent_series_condition (4 * g ^ 2 - 1) y) :
    laurent_series_condition (13 * (4 * g ^ 2 - 1) + 1) (aeval ![C.fif_100 fun h => (b h : R), C.fif_100 fun h => (b' h : R)] (pderiv 1 F₂) +
      y * C.f (12 * (4 * g ^ 2 - 1) + 1)) := by
  obtain ⟨-, szp_100⟩ := compatibility_condition_11 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (coprime_four_mul_add_two_succ g)
    (laurent_condition_of_normalized_gap_basis_1 hC (by omega) fun h => (b h : R)) (laurent_condition_of_normalized_gap_basis_1 hC (by omega) fun h => (b' h : R))
  have h4 := is_unit_four_mul_add_two hu
  have hm := (szp_100 F₂ hF₂).2.1 (↑h4.unit⁻¹ : R) h4.mul_val_inv
  set A := aeval ![C.fif_100 fun h => (b h : R), C.fif_100 fun h => (b' h : R)] (pderiv 1 F₂)
  have hlt := genus_quadratic_bound hg
  have hA : ∀ n ≤ -((13 * (4 * g ^ 2 - 1) + 1 : ℕ) : ℤ), A.coeff n = 0 := by
    intro n hn
    have hA' : A = ((4 * g + 2 : ℕ) : R) • ((↑h4.unit⁻¹ : R) • A) := by rw [smul_smul, h4.mul_val_inv, one_smul]
    have hc : (((4 * g + 2 - 1) * (4 * g + 3) : ℕ) : ℤ) < ((13 * (4 * g ^ 2 - 1) + 1 : ℕ) : ℤ) := by exact_mod_cast hlt
    rw [hA', HahnSeries.coeff_smul, hm.2 n (by omega), smul_zero]
  have hM : 2 * g ≤ 12 * (4 * g ^ 2 - 1) + 1 := by
    have : 4 ≤ 4 * g ^ 2 := by nlinarith
    have : g ≤ g ^ 2 := by nlinarith
    omega
  have height_bound_prod := FinsuppSpan_2.laurent_series_condition_mul hy (FinsuppSpan_2.laurent_condition_of_not_mem hC hM)
  rw [show 4 * g ^ 2 - 1 + (12 * (4 * g ^ 2 - 1) + 1) = 13 * (4 * g ^ 2 - 1) + 1 by ring] at height_bound_prod
  rw [add_comm A]
  exact laurent_series_condition_add height_bound_prod hA

theorem exists_polynomial_system_parameter (compatibility_condition_11 : finite_polynomial_family) {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) (hg : 0 < g) (hu : IsUnit (small g : R))
    {t : R} (ht : ((2 * g : ℕ) : R) * t = 1) (b : Fin (4 * g + 2) → ℕ) (b' : Fin (4 * g + 3) → ℕ) :
    ∃ d, C.integral_decomposition_condition t b b' d := by
  obtain ⟨⟨F₁, hF₁, -⟩, -⟩ := compatibility_condition_11 R (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) (by omega) (by omega)
    (coprime_twice_succ g) (FinsuppSpan_2.laurent_condition_of_not_mem hC le_rfl) (FinsuppSpan_2.laurent_condition_of_not_mem hC (by omega))
  have hy := laurent_condition_of_first_relation compatibility_condition_11 hC hg ht F₁ hF₁
  obtain ⟨⟨F₂, hF₂, -⟩, -⟩ := compatibility_condition_11 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (coprime_four_mul_add_two_succ g)
    (laurent_condition_of_normalized_gap_basis_1 hC (by omega) fun h => (b h : R)) (laurent_condition_of_normalized_gap_basis_1 hC (by omega) fun h => (b' h : R))
  have hw := second_relation_consequence compatibility_condition_11 hC hg hu b b' F₂ hF₂ hy
  obtain ⟨⟨F₃, h_loc_4493, -⟩, -⟩ := compatibility_condition_11 R _ _ _ _ (four_mul_sq_sub_one_pos hg) (by omega) (coprime_thirteen_mul_add_one _) hy hw
  exact ⟨F₃.coeff 0, F₁, F₂, F₃, _, hF₁, hF₂, rfl, h_loc_4493, rfl⟩

theorem polynomial_system_parameter_unique (compatibility_condition_11 : finite_polynomial_family) {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) (hg : 0 < g) (hu : IsUnit (small g : R))
    {t : R} (ht : ((2 * g : ℕ) : R) * t = 1) {b : Fin (4 * g + 2) → ℕ} {b' : Fin (4 * g + 3) → ℕ} {d d' : R}
    (hd : C.integral_decomposition_condition t b b' d) (hd' : C.integral_decomposition_condition t b b' d') : d = d' := by
  obtain ⟨F₁, F₂, F₃, y, h₁, h₂, rfl, h₃, rfl⟩ := hd
  obtain ⟨F₁', F₂', F₃', y', h₁', h₂', rfl, h₃', rfl⟩ := hd'
  obtain ⟨h_arg_1112, -⟩ := compatibility_condition_11 R (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) (by omega) (by omega)
    (coprime_twice_succ g) (FinsuppSpan_2.laurent_condition_of_not_mem hC le_rfl) (FinsuppSpan_2.laurent_condition_of_not_mem hC (by omega))
  obtain rfl := h_arg_1112.unique h₁' h₁
  obtain ⟨h_arg_12930, -⟩ := compatibility_condition_11 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (coprime_four_mul_add_two_succ g)
    (laurent_condition_of_normalized_gap_basis_1 hC (by omega) fun h => (b h : R)) (laurent_condition_of_normalized_gap_basis_1 hC (by omega) fun h => (b' h : R))
  obtain rfl := h_arg_12930.unique h₂' h₂
  have hy := laurent_condition_of_first_relation compatibility_condition_11 hC hg ht F₁' h₁
  obtain ⟨h_arg_10428, -⟩ := compatibility_condition_11 R _ _ _ _ (four_mul_sq_sub_one_pos hg) (by omega) (coprime_thirteen_mul_add_one _) hy
    (second_relation_consequence compatibility_condition_11 hC hg hu b b' F₂' h₂ hy)
  rw [h_arg_10428.unique h₃ h₃']

theorem normalized_gap_basis_relation (compatibility_condition_11 : finite_polynomial_family) {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) (hg : 0 < g) (hu : IsUnit (small g : R))
    {t : R} (ht : ((2 * g : ℕ) : R) * t = 1) {b : Fin (4 * g + 2) → ℕ} {b' : Fin (4 * g + 3) → ℕ} {d : R}
    (hd : C.integral_decomposition_condition t b b' d) {R' : Type} [CommRing R'] (ρ : R →+* R') : (C.map ρ).integral_decomposition_condition (ρ t) b b' (ρ d) := by
  obtain ⟨F₁, F₂, F₃, y, h₁, h₂, rfl, h₃, rfl⟩ := hd
  have hm₁ := FinsuppSpan_2.laurent_condition_of_not_mem hC (j := 2 * g) le_rfl
  have hm₂ := FinsuppSpan_2.laurent_condition_of_not_mem hC (j := 2 * g + 1) (by omega)
  have hb := laurent_condition_of_normalized_gap_basis_1 hC (show 2 * g ≤ 4 * g + 2 by omega) fun h => (b h : R)
  have hb' := laurent_condition_of_normalized_gap_basis_1 hC (show 2 * g ≤ 4 * g + 3 by omega) fun h => (b' h : R)
  obtain ⟨-, h_arg_4613⟩ := compatibility_condition_11 R (2 * g) (2 * g + 1) _ _ (by omega) (by omega) (coprime_twice_succ g) hm₁ hm₂
  obtain ⟨-, h_arg_9080⟩ := compatibility_condition_11 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (coprime_four_mul_add_two_succ g) hb hb'
  have hy := laurent_condition_of_first_relation compatibility_condition_11 hC hg ht F₁ h₁
  have hw := second_relation_consequence compatibility_condition_11 hC hg hu b b' F₂ h₂ hy
  obtain ⟨-, h_arg_13383⟩ := compatibility_condition_11 R _ _ _ _ (four_mul_sq_sub_one_pos hg) (by omega) (coprime_thirteen_mul_add_one _) hy hw
  have pairing_neg_left : ∀ {a : ℕ} (c : Fin a → ℕ), (C.map ρ).fif_100 (fun h => (c h : R')) = (C.fif_100 fun h => (c h : R)).map ρ := by
    intro a c
    rw [← BaseChange.map_series_eq]
    simp only [FixedPairDecomposition.fif_100, map_add, map_sum, BaseChange.map_series_eq, BaseChange.submodule_map_smul, map_natCast]
    rfl
  have hf : ∀ j, (C.map ρ).f j = (C.f j).map ρ := fun _ => rfl
  have h_loc_19086 : ρ t • aeval ![(C.map ρ).f (2 * g), (C.map ρ).f (2 * g + 1)] (pderiv 1 (map ρ F₁)) =
      (t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁)).map ρ := by
    rw [BaseChange.submodule_map_smul, PolynomialHomogenization_1.map_aeval_bivariate, pderiv_map]
    rfl
  have h_loc_23565 : aeval ![(C.map ρ).fif_100 fun h => (b h : R'), (C.map ρ).fif_100 fun h => (b' h : R')] (pderiv 1 (map ρ F₂)) +
      ρ t • aeval ![(C.map ρ).f (2 * g), (C.map ρ).f (2 * g + 1)] (pderiv 1 (map ρ F₁)) *
        (C.map ρ).f (12 * (4 * g ^ 2 - 1) + 1) =
      (aeval ![C.fif_100 fun h => (b h : R), C.fif_100 fun h => (b' h : R)] (pderiv 1 F₂) +
        t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁) * C.f (12 * (4 * g ^ 2 - 1) + 1)).map ρ := by
    rw [h_loc_19086, pairing_neg_left, pairing_neg_left, hf]
    simp only [← BaseChange.map_series_eq, map_add, map_mul]
    congr 1
    rw [show ∀ (P : MvPolynomial (Fin 2) R) (y z : R⸨X⸩), BaseChange.laurent_scalar_extension ρ (aeval ![y, z] P) =
      aeval ![y.map ρ, z.map ρ] (map ρ P) from fun P y z => PolynomialHomogenization_1.map_aeval_bivariate ρ P y z, pderiv_map]
    rfl
  refine ⟨map ρ F₁, map ρ F₂, map ρ F₃, _, ?_, ?_, rfl, ?_, (coeff_map ρ F₃ 0).symm⟩
  · exact (h_arg_4613 F₁ h₁).1 R' ρ _ _ (laurent_series_condition_map ρ hm₁) (laurent_series_condition_map ρ hm₂) fun _ _ => ⟨rfl, rfl⟩
  · rw [pairing_neg_left, pairing_neg_left]
    exact (h_arg_9080 F₂ h₂).1 R' ρ _ _ (laurent_series_condition_map ρ hb) (laurent_series_condition_map ρ hb') fun _ _ => ⟨rfl, rfl⟩
  · rw [h_loc_23565, h_loc_19086]
    exact (h_arg_13383 F₃ h₃).1 R' ρ _ _ (laurent_series_condition_map ρ hy) (laurent_series_condition_map ρ hw) fun _ _ => ⟨rfl, rfl⟩

end w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition.PolynomialRestriction_3
