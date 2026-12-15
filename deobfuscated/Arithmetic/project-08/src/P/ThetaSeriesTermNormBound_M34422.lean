module
public import P.ThetaCoordinatesNeZero_M09210

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 Real Matrix UpperHalfPlane Function.Periodic

namespace PrimeReduction_1

theorem summable_fin_product (g : ℤ → ℝ) (hg0 : ∀ j, 0 ≤ g j) (hg : Summable g) :
    ∀ k : ℕ, Summable fun v : Fin k → ℤ => ∏ i, g (v i)
  | 0 => Summable.of_finite
  | k + 1 => by
    have h := Summable.mul_of_nonneg hg (summable_fin_product g hg0 hg k) (fun j => hg0 j)
      (fun v => Finset.prod_nonneg fun i _ => hg0 (v i))
    refine (Equiv.summable_iff (Fin.consEquiv fun _ : Fin (k + 1) => ℤ)).mp (h.congr fun w => ?_)
    simp [Fin.consEquiv_apply, Fin.prod_univ_succ]

theorem summable_theta_norm {T : ℝ} (hT : 0 < T) :
    Summable fun v : Fin 3 → ℤ => Real.exp (-π * (T * ((v ⬝ᵥ v : ℤ) : ℝ))) := by
  have h1 : Summable fun j : ℤ => Real.exp (-π * (T * (j : ℝ) ^ 2)) := by
    refine (summable_pow_mul_jacobiTheta₂_term_bound 0 hT 0).congr fun j => ?_
    simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
  refine (summable_fin_product _ (fun j => (Real.exp_pos _).le) h1 3).congr fun v => ?_
  rw [← Real.exp_sum]
  congr 1
  simp only [dotProduct]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

noncomputable def theta_series_lattice_term (p : ℕ) (κ : (Fin 3 → ℤ) → ℤ) (τ : ℂ) (x : Fin 3 → ZMod p)
    (v : Fin 3 → ℤ) : ℂ :=
  if (fun i => (v i : ZMod p)) = x then
    κ v * Complex.exp (2 * π * Complex.I * τ * (v ⬝ᵥ v : ℤ) / (48 * p)) else 0

theorem residue_value_product_expansion {p : ℕ} [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (τ : ℍ)
    (x : Fin 3 → ZMod p) : period_coordinate_value κ τ x = ∑' v, theta_series_lattice_term p κ τ x v := rfl

theorem norm_scaled_complex_exponential (p : ℕ) (hp : p ≠ 0) (τ : ℂ) (N : ℤ) :
    ‖Complex.exp (2 * π * Complex.I * τ * (N : ℂ) / (48 * p))‖ =
      Real.exp (-π * (τ.im / (24 * p) * (N : ℝ))) := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have h : 2 * π * Complex.I * τ * (N : ℂ) / (48 * p) =
      (Complex.I * τ) * ((2 * π * N / (48 * p) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [Complex.norm_exp, h, Complex.re_mul_ofReal, Complex.I_mul_re]
  congr 1
  field_simp
  ring

theorem abs_modular_weight_le_one {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : modular_weight_condition_1 n κ) (v : Fin 3 → ℤ) :
    |κ v| ≤ 1 := by
  have h : κ v ^ 2 ≤ 1 := by
    rw [hκ.1 v]
    split_ifs <;> norm_num
  rw [abs_le]
  constructor <;> nlinarith

theorem norm_theta_term_le_prod {p n : ℕ} (hp : p ≠ 0) {κ : (Fin 3 → ℤ) → ℤ} (hκ : modular_weight_condition_1 n κ)
    (τ : ℂ) (x : Fin 3 → ZMod p) (v : Fin 3 → ℤ) :
    ‖theta_series_lattice_term p κ τ x v‖ ≤ Real.exp (-π * (τ.im / (24 * p) * ((v ⬝ᵥ v : ℤ) : ℝ))) := by
  unfold theta_series_lattice_term
  split_ifs
  · rw [norm_mul, norm_scaled_complex_exponential p hp]
    have hk : ‖(κ v : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast abs_modular_weight_le_one hκ v
    calc ‖(κ v : ℂ)‖ * Real.exp (-π * (τ.im / (24 * p) * ((v ⬝ᵥ v : ℤ) : ℝ)))
        ≤ 1 * Real.exp (-π * (τ.im / (24 * p) * ((v ⬝ᵥ v : ℤ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le
      _ = _ := one_mul _
  · simpa using (Real.exp_pos _).le

theorem theta_series_term_norm_bound {p n : ℕ} (hp : p ≠ 0) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : modular_weight_condition_1 n κ) {τ : ℂ} (hτ : 0 < τ.im) (x : Fin 3 → ZMod p) :
    Summable fun v => ‖theta_series_lattice_term p κ τ x v‖ := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  exact Summable.of_nonneg_of_le (fun v => norm_nonneg _) (norm_theta_term_le_prod hp hκ τ x)
    (summable_theta_norm (by positivity))

def residue_degree_eq_finrank_of_surjective (n : ℕ) (v : Fin 3 → ℤ) : ℕ := ((v ⬝ᵥ v - 2 * n) / 48).toNat

theorem int_dot_self_nonneg (v : Fin 3 → ℤ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem dot_self_of_weight_ne_zero {n : ℕ} (hn : n ≤ 19) {κ : (Fin 3 → ℤ) → ℤ} (hκ : modular_weight_condition_1 n κ)
    {v : Fin 3 → ℤ} (wed_100 : κ v ≠ 0) : v ⬝ᵥ v = 48 * (residue_degree_eq_finrank_of_surjective n v : ℤ) + 2 * n := by
  have hsq : κ v ^ 2 ≠ 0 := pow_ne_zero 2 wed_100
  rw [hκ.1 v] at hsq
  split_ifs at hsq with hc
  · obtain ⟨c, hc'⟩ := hc.2.symm.dvd
    have h0 := int_dot_self_nonneg v
    have hc0 : 0 ≤ c := by omega
    unfold residue_degree_eq_finrank_of_surjective
    rw [hc', Int.mul_ediv_cancel_left _ (by norm_num), Int.toNat_of_nonneg hc0]
    omega
  · exact absurd rfl hsq

theorem mem_box_of_dot_self_eq {v : Fin 3 → ℤ} {N : ℤ} (h : v ⬝ᵥ v = N) :
    v ∈ Fintype.piFinset fun _ => Finset.Icc (-N) N := by
  rw [Fintype.mem_piFinset]
  intro i
  have hi : v i * v i ≤ N := h ▸ Finset.single_le_sum (f := fun j => v j * v j)
    (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
  have h1 := Int.le_self_sq (v i)
  have h2 := Int.le_self_sq (-v i)
  rw [Finset.mem_Icc]
  constructor <;> nlinarith

noncomputable def bounded_residue_lifts (p n : ℕ) (x : Fin 3 → ZMod p) (m : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(48 * m + 2 * n : ℤ)) (48 * m + 2 * n)).filter
    fun v => v ⬝ᵥ v = 48 * m + 2 * n ∧ (fun i => (v i : ZMod p)) = x

theorem mem_bounded_residue_lifts {p n : ℕ} {x : Fin 3 → ZMod p} {m : ℕ} {v : Fin 3 → ℤ} :
    v ∈ bounded_residue_lifts p n x m ↔ v ⬝ᵥ v = 48 * m + 2 * n ∧ (fun i => (v i : ZMod p)) = x := by
  unfold bounded_residue_lifts
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_box_of_dot_self_eq h.1, h⟩⟩

theorem exp_div_q_param_eq_power {p : ℕ} (hp : p ≠ 0) (n m : ℕ) (τ : ℂ) :
    Complex.exp (2 * π * Complex.I * τ * ((48 * m + 2 * n : ℤ) : ℂ) / (48 * p)) /
      qParam (24 * p) τ ^ n = qParam p τ ^ m := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  simp only [qParam, ← Complex.exp_nat_mul, ← Complex.exp_sub]
  congr 1
  push_cast
  field_simp
  ring

theorem theta_term_fiber_indicator {p n : ℕ} (hp : p ≠ 0) (hn : n ≤ 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : modular_weight_condition_1 n κ) (τ : ℂ) (x : Fin 3 → ZMod p) (m : ℕ) (v : Fin 3 → ℤ) :
    (residue_degree_eq_finrank_of_surjective n ⁻¹' {m}).indicator (fun v => theta_series_lattice_term p κ τ x v / qParam (24 * p) τ ^ n) v =
      if v ∈ bounded_residue_lifts p n x m then (κ v : ℂ) * qParam p τ ^ m else 0 := by
  by_cases hs : v ∈ bounded_residue_lifts p n x m
  · simp only [hs, ↓reduceIte]
    obtain ⟨h_loc_7661, hx⟩ := mem_bounded_residue_lifts.1 hs
    have exists_weighted_homogeneous_monic_relation : residue_degree_eq_finrank_of_surjective n v = m := by
      unfold residue_degree_eq_finrank_of_surjective
      rw [h_loc_7661]
      omega
    rw [Set.indicator_of_mem (by simpa using exists_weighted_homogeneous_monic_relation)]
    simp only [theta_series_lattice_term, hx, ↓reduceIte]
    rw [h_loc_7661, mul_div_assoc]
    push_cast
    rw [← exp_div_q_param_eq_power hp n m τ]
    push_cast
    rfl
  · simp only [hs, ↓reduceIte]
    by_cases exists_weighted_homogeneous_monic_relation : residue_degree_eq_finrank_of_surjective n v = m
    · rw [Set.indicator_of_mem (by simpa using exists_weighted_homogeneous_monic_relation)]
      by_cases hx : (fun i => (v i : ZMod p)) = x
      · by_cases hk : κ v = 0
        · simp [theta_series_lattice_term, hx, hk]
        · exact absurd (mem_bounded_residue_lifts.2 ⟨by rw [dot_self_of_weight_ne_zero hn hκ hk, exists_weighted_homogeneous_monic_relation], hx⟩) hs
      · simp [theta_series_lattice_term, hx]
    · exact Set.indicator_of_notMem (by simpa using exists_weighted_homogeneous_monic_relation) _

end PrimeReduction_1

open PrimeReduction_1 in
theorem prime_residue_property_3 : period_coordinate_integral_q_expansion := by
  intro p n _ κ _ hn hκ x
  have h_le_1404 : n ≤ 19 := by omega
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine ⟨fun m => ∑ v ∈ bounded_residue_lifts p n x m, κ v, fun τ => ?_, ?_⟩
  · have hF : Summable fun v => ‖theta_series_lattice_term p κ τ x v / qParam (24 * p) τ ^ n‖ := by
      simpa [norm_div] using
        (theta_series_term_norm_bound hp hκ τ.im_pos x).div_const ‖qParam (24 * p) (τ : ℂ) ^ n‖
    have h_mem_195 : HasSum (fun v => theta_series_lattice_term p κ τ x v / qParam (24 * p) τ ^ n)
        (period_coordinate_value κ τ x / qParam (24 * p) τ ^ n) := by
      rw [residue_value_product_expansion]
      exact (summable_norm_iff.mp (theta_series_term_norm_bound hp hκ τ.im_pos x)).hasSum.div_const _
    have hlo_133 : ∀ m, ∑' v : ↑(residue_degree_eq_finrank_of_surjective n ⁻¹' {m}), theta_series_lattice_term p κ τ x v / qParam (24 * p) τ ^ n =
        ((∑ v ∈ bounded_residue_lifts p n x m, κ v : ℤ) : ℂ) * qParam p τ ^ m := by
      intro m
      rw [tsum_subtype (residue_degree_eq_finrank_of_surjective n ⁻¹' {m})
          (fun v => theta_series_lattice_term p κ τ x v / qParam (24 * p) (τ : ℂ) ^ n),
        tsum_congr (theta_term_fiber_indicator hp h_le_1404 hκ τ x m),
        tsum_eq_sum (s := bounded_residue_lifts p n x m) (fun v wed_100 => by simp [wed_100]),
        Finset.sum_ite_mem, Finset.inter_self, ← Finset.sum_mul]
      push_cast
      rfl
    have h_loc_24587 : ∀ m, ∑' v : ↑(residue_degree_eq_finrank_of_surjective n ⁻¹' {m}), ‖theta_series_lattice_term p κ τ x v / qParam (24 * p) τ ^ n‖ =
        ∑ v ∈ bounded_residue_lifts p n x m, ‖(κ v : ℂ) * qParam p τ ^ m‖ := by
      intro m
      rw [tsum_subtype (residue_degree_eq_finrank_of_surjective n ⁻¹' {m})
        (fun v => ‖theta_series_lattice_term p κ τ x v / qParam (24 * p) (τ : ℂ) ^ n‖)]
      rw [tsum_congr fun v => (norm_indicator_eq_indicator_norm _ v).symm]
      rw [tsum_congr fun v => congrArg norm (theta_term_fiber_indicator hp h_le_1404 hκ τ x m v)]
      rw [tsum_eq_sum (s := bounded_residue_lifts p n x m) (fun v wed_100 => by simp [wed_100])]
      exact Finset.sum_congr rfl fun v wed_100 => by simp [wed_100]
    refine ⟨?_, ?_⟩
    · refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
        (hF.hasSum.tsum_fiberwise (residue_degree_eq_finrank_of_surjective n)).summable
      rw [h_loc_24587 m]
      show ‖((∑ v ∈ bounded_residue_lifts p n x m, κ v : ℤ) : ℂ) * _‖ ≤ _
      push_cast
      rw [Finset.sum_mul]
      exact norm_sum_le _ _
    · convert h_mem_195.tsum_fiberwise (residue_degree_eq_finrank_of_surjective n) using 1
      funext m
      rw [hlo_133 m]
  · exact (finsum_cond_eq_sum_of_cond_iff _ fun {v} _ => by
      rw [mem_bounded_residue_lifts]
      simp).symm

end w_arith.Variants_1.is_surjective_mod_prime
