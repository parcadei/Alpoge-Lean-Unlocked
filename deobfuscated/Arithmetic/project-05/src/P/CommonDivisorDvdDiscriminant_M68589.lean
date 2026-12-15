module

public import P.BoundedIntegralPolynomialData_M73293

@[expose] public section

namespace Corollaries_1

open Polynomial

private theorem common_divisor_dvd_discriminant {g : ℤ[X]} (hg : g.Monic) (exists_weighted_homogeneous_monic_relation : 0 < g.natDegree)
    {d k : ℤ} (h₁ : d ∣ g.eval k) (h₂ : d ∣ g.derivative.eval k) : d ∣ g.discr := by
  obtain ⟨a, b, -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant g g.derivative le_rfl
    (natDegree_derivative_le g) (Or.inl exists_weighted_homogeneous_monic_relation.ne')
  have hres := resultant_deriv (natDegree_pos_iff_degree_pos.mp exists_weighted_homogeneous_monic_relation)
  have exi_115 := congrArg (eval k) hab
  simp only [eval_add, eval_mul, eval_C] at exi_115
  have hd : d ∣ resultant g g.derivative g.natDegree (g.natDegree - 1) :=
    exi_115 ▸ dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _)
  rw [hres, hg.leadingCoeff, mul_one] at hd
  exact ((isUnit_neg_one.pow _).dvd_mul_left).mp hd

theorem discriminant_condition_5 : conjugate_bound_condition := by
  intro r f g k y hg exists_weighted_homogeneous_monic_relation _ hfr hgf hfg hfy eq_zero_of_rat_mul_integral p hp hpg h_loc_2611
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h_loc_17156 : ¬ (p : ℤ) ∣ g.derivative.eval k := fun h =>
    h_loc_2611 (common_divisor_dvd_discriminant hg (by omega) hpg h)
  obtain ⟨φ, h_mem_2311, h_loc_21063⟩ :
      ∃ φ ∈ UniqueFactorizationMonoid.factors g, (p : ℤ) ∣ φ.eval k := by
    have h := eval_dvd (x := k) (UniqueFactorizationMonoid.factors_prod hg.ne_zero).symm.dvd
    rw [eval_multiset_prod] at h
    obtain ⟨a, ha, hpa⟩ := hp'.exists_mem_multiset_dvd (hpg.trans h)
    obtain ⟨φ, hφ, rfl⟩ := Multiset.mem_map.mp ha
    exact ⟨φ, hφ, hpa⟩
  have h_irred_23 := UniqueFactorizationMonoid.irreducible_of_factor φ h_mem_2311
  obtain ⟨ψ, rfl⟩ := UniqueFactorizationMonoid.dvd_of_mem_factors h_mem_2311
  have h_loc_4341 : ¬ (p : ℤ) ∣ ψ.eval k := fun h => h_loc_17156 <| by
    rw [derivative_mul, eval_add, eval_mul, eval_mul]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left h_loc_21063 _)
  have hφψ : IsRelPrime φ ψ :=
    h_irred_23.isRelPrime_iff_not_dvd.mpr fun h => h_loc_4341 (h_loc_21063.trans (eval_dvd h))
  have h_loc_6604 : f ≠ 0 := by rintro rfl; simp at eq_zero_of_rat_mul_integral
  obtain ⟨u, h, h_ne_zero_445, rfl⟩ := WfDvdMonoid.max_power_factor h_loc_6604 h_irred_23
  have h_loc_14866 : h ∣ ψ ^ r := by
    rw [mul_pow] at hfg
    exact ((h_irred_23.isRelPrime_iff_not_dvd.mpr h_ne_zero_445).symm.pow_right).dvd_of_dvd_mul_left
      ((dvd_mul_left h _).trans hfg)
  have h_integrable_56 : ψ ∣ h := (hφψ.symm.pow_right (n := u)).dvd_of_dvd_mul_left
    ((dvd_mul_left ψ φ).trans hgf)
  have log_height_linear_family : h ≠ 0 := by rintro rfl; simp at eq_zero_of_rat_mul_integral
  have h_le_170 : φ ≠ 0 := h_irred_23.ne_zero
  have h_ne_zero_999 : ψ ≠ 0 := by rintro rfl; simp at exists_weighted_homogeneous_monic_relation
  have h_lt_199 : 0 < φ.natDegree := by
    by_contra! h0
    have hlc := hg.leadingCoeff
    rw [leadingCoeff_mul, leadingCoeff, Nat.le_zero.mp h0] at hlc
    exact h_irred_23.not_isUnit (by
      rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp h0), isUnit_C]
      exact .of_mul_eq_one _ hlc)
  have hu : 1 ≤ u := by
    by_contra! hu0
    obtain rfl : u = 0 := by omega
    exact h_ne_zero_445 (by simpa using (dvd_mul_right φ ψ).trans hgf)
  have h_loc_3860 := natDegree_le_of_dvd h_integrable_56 log_height_linear_family
  rw [natDegree_mul h_le_170 h_ne_zero_999] at exists_weighted_homogeneous_monic_relation
  rw [natDegree_mul (pow_ne_zero _ h_le_170) log_height_linear_family, natDegree_pow] at hfr
  have nonvanishing_on_closed_ball_of_preconnected : u < r := by nlinarith
  have : Fact p.Prime := ⟨hp⟩
  rw [eval_mul]
  refine dvd_mul_of_dvd_left ?_ _
  by_contra hp2
  rw [eval_mul, eval_pow] at eq_zero_of_rat_mul_integral hfy
  have h_loc_3979 : φ.eval k ≠ 0 := fun h0 => by simp [h0, zero_pow (by omega : u ≠ 0)] at eq_zero_of_rat_mul_integral
  have hhk : h.eval k ≠ 0 := right_ne_zero_of_mul eq_zero_of_rat_mul_integral
  have hy : y ≠ 0 := ne_zero_pow (by omega) (hfy ▸ eq_zero_of_rat_mul_integral)
  have wed_100 : padicValInt p (φ.eval k) = 1 := by
    have h1 := (padicValInt_dvd_iff 1 _).mp (by simpa using h_loc_21063)
    have h2 := mt (padicValInt_dvd_iff 2 _).mpr hp2
    omega
  have h_loc_18591 : padicValInt p (h.eval k) = 0 :=
    padicValInt.eq_zero_of_not_dvd fun hd => h_loc_4341 (hp'.dvd_of_dvd_pow (hd.trans (by
      simpa using eval_dvd (x := k) h_loc_14866)))
  have ten_101 (a : ℤ) (n : ℕ) : padicValInt p (a ^ n) = n * padicValInt p a := by
    simp [padicValInt, Int.natAbs_pow, padicValNat.pow]
  have com_102 := congrArg (padicValInt p) hfy
  rw [padicValInt.mul (pow_ne_zero _ h_loc_3979) hhk, ten_101, ten_101, wed_100, h_loc_18591] at com_102
  obtain h0 | h0 := (padicValInt p y).eq_zero_or_pos
  · rw [h0, mul_zero] at com_102
    omega
  · nlinarith

end Corollaries_1
