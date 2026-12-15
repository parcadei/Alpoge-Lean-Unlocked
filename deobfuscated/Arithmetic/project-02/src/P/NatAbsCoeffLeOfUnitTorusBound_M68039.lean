module
public import P.Bounded_M51105
public import P.LogHeightLeSumLogHeight_M61191

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

private theorem archimedean_card_bound {F : Type} [Field F] [NumberField F] :
    (Multiset.card (AdmissibleAbsValues.archAbsVal (K := F)) : ℝ) = finrank ℚ F := by
  have h := sum_archAbsVal_eq (K := F) fun _ => (1 : ℕ)
  simp only [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one,
    InfinitePlace.sum_mult_eq] at h
  exact_mod_cast h

private theorem absolute_value_int_cast_le_1 {F : Type} [Field F] (v : AbsoluteValue F ℝ) (n : ℤ) :
    v (n : F) ≤ n.natAbs := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using v.apply_nat_le_self m
  · simpa using v.apply_nat_le_self m

private theorem nat_abs_coeff_le_of_unit_torus_bound {g : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hb : Bounded_1 g P)
    (m : σ →₀ ℕ) : (P.coeff m).natAbs ≤ 2 ^ g := by
  classical
  by_cases hm : m ∈ P.support
  · exact (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      hm).trans hb.2
  · rw [MvPolynomial.notMem_support_iff.1 hm]
    simp

theorem log_height_root_le_1 {F : Type} [Field F] [NumberField F] {g : ℕ}
    (μ : MvPolynomial Unit ℤ) (hμ : μ ≠ 0) (hb : Bounded_1 g μ) (θ : F)
    (hθ : aeval (fun _ => θ) μ = 0) :
    logHeight₁ θ ≤ 2 * (g + 1) * finrank ℚ F := by
  classical
  set p : Polynomial ℤ := uniqueAlgEquiv ℤ Unit μ with hp
  have hp0 : p ≠ 0 := fun h =>
    hμ ((uniqueAlgEquiv ℤ Unit).injective (h.trans (map_zero _).symm))
  have hcoeff : ∀ n, p.coeff n = μ.coeff (Finsupp.single () n) :=
    coeff_uniqueAlgEquiv ℤ μ
  set L := p.natDegree
  have hlead : p.coeff L ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hp0
  have h_loc_21703 : L ≤ g := by
    have hmem : Finsupp.single () L ∈ μ.support := by
      rw [MvPolynomial.mem_support_iff, ← hcoeff]
      exact hlead
    have := MvPolynomial.le_totalDegree hmem
    simp only [Finsupp.sum_single_index] at this
    exact this.trans hb.1
  set a : Fin (L + 1) → F := fun i => ((p.coeff i : ℤ) : F) with h_loc_17518
  have ha : a (Fin.last L) ≠ 0 := by
    simpa [h_loc_17518] using hlead
  have hy : ∑ l, a l * θ ^ (l : ℕ) = 0 := by
    have h1 : Polynomial.aeval θ p = 0 := by
      rw [Polynomial.aeval_def, hp, eval₂_const_uniqueAlgEquiv, ← MvPolynomial.aeval_def]
      exact hθ
    rw [Polynomial.aeval_eq_sum_range] at h1
    rw [← h1, Fin.sum_univ_eq_sum_range (fun i => ((p.coeff i : ℤ) : F) * θ ^ i) (L + 1)]
    simp [zsmul_eq_mul]
    rfl
  have scaled_root_bound := w_arith.V.PolynomialFieldExtensions.log_height_root_le a ha θ hy
  have hc : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ one_le_two
  have hu : (fun _ : Unit => (1 : F)) ≠ 0 := fun h => one_ne_zero (congrFun h ())
  have hloc := w_arith.V.PolynomialFieldExtensions.log_height_le_sum_local_bounds (J := Empty) (κ := Empty) a
    (fun _ : Unit => (1 : F)) hu (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) hc
    (fun v _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, map_one, ciSup_const]
      refine ciSup_le fun i => (absolute_value_int_cast_le_1 v _).trans ?_
      rw [hcoeff]
      exact_mod_cast nat_abs_coeff_le_of_unit_torus_bound hb _)
    (fun v wed_100 => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, map_one, ciSup_const]
      exact ciSup_le fun i => (AdmissibleAbsValues.isNonarchimedean v wed_100).apply_intCast_le_one
        (map_zero_le v 1) (map_one v) (map_neg_eq_map v))
  have hu0 : logHeight (fun _ : Unit => (1 : F)) = 0 := by
    simp [logHeight]
  rw [hu0, archimedean_card_bound, Real.log_pow] at hloc
  rw [archimedean_card_bound] at scaled_root_bound
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hloc
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have exh_100 : Real.log ((L : ℝ) + 1) ≤ g := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < L + 1)
    have : (L : ℝ) ≤ g := by exact_mod_cast h_loc_21703
    linarith
  have h_loc_5194 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have e1 := mul_le_mul_of_nonneg_left exh_100 hd
  have e2 : (finrank ℚ F : ℝ) * (g * Real.log 2) ≤ finrank ℚ F * g :=
    mul_le_mul_of_nonneg_left (by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) hd
  nlinarith

end Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
