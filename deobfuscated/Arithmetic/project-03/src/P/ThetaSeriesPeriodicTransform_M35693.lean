import P.SystemLabelCondition_M05691
import P.FiniteMatrixEstimateHolds_M02584
import P.ThetaValueFactorization_M02744

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K w_arith.AbelianHeights_1 MvPolynomial ArithmeticAnalysis

variable {g M : ℕ}

private theorem has_sum_group_by_degree {Λ D : Type} {f : Λ → ℂ} {a : ℂ} (h : HasSum f a) (n : Λ → D) (s : D → Finset Λ)
    (h1 : ∀ d, ∀ v ∈ s d, n v = d) (h2 : ∀ v, v ∉ s (n v) → f v = 0) : HasSum (fun d => ∑ v ∈ s d, f v) a := by
  refine ((Equiv.sigmaFiberEquiv n).hasSum_iff.2 h).sigma fun d => ?_
  refine (hasSum_subtype_iff_indicator (s := {v | n v = d}) (f := f)).2 ?_
  rw [← Finset.sum_congr rfl fun v wed_100 => Set.indicator_of_mem (s := {v | n v = d}) (h1 d v wed_100) f]
  refine hasSum_sum_of_ne_finset_zero fun v wed_100 => Set.indicator_apply_eq_zero.2 fun e => h2 v ?_
  rwa [show n v = d from e]

private theorem ex_pow_mod_square (hM : M ≠ 0) (N : ℤ) :
    ex (2 / M ^ 2) ^ (N % (M : ℤ) ^ 2).toNat = ex (2 * N / M ^ 2) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have h0 : ((M : ℤ) ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have h1 : (((N % (M : ℤ) ^ 2).toNat : ℕ) : ℂ) = N - M ^ 2 * (N / (M : ℤ) ^ 2 : ℤ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg N h0), Int.emod_def]
    push_cast
    rfl
  rw [ex, ← Complex.exp_nat_mul, h1, ← mul_one (Complex.exp _), ← ex_even_int (N / (M : ℤ) ^ 2), ex, ex,
    ← Complex.exp_add]
  congr 1
  field_simp
  ring

private theorem abs_coordinate_le_degree (v : Fin g → ℤ) (i : Fin g) : |v i| ≤ (place_degree_bound v).degree := by
  have h : (v i + v i).natAbs ^ 2 ≤ (place_degree_bound v).degree := Finsupp.le_degree s(i, i) (place_degree_bound v)
  have h2 := (Nat.le_self_pow two_ne_zero _).trans h
  rw [Int.abs_eq_natAbs]
  omega

theorem theta_series_periodic_transform (hM : M ≠ 0) (b : Der_100 g M) : has_fourier_expansion_2 {ξ | Adj_101 (exists_pos_period_on M ξ)}
    (theta_power_series M (ex (2 / M ^ 2)) b) fun ξ => theta_value_at_level M (exists_pos_period_on M ξ) b := by
  intro ξ hξ
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  let c : (Fin g → ℤ) → ℂ := fun x => ex (2 / M ^ 2) ^ ((∑ i, x i * (b.2 i : ℕ)) % (M : ℤ) ^ 2).toNat
  let F : (Fin g → ℤ) → ℂ := fun x =>
    if ∀ i, (M : ℤ) ∣ x i - (b.1 i : ℕ) then c x * prod_units_zpow (place_degree_bound x) ξ else 0
  have wed_100 : ∀ l i, (M : ℂ) * exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l i = v l i := fun l i => by
    simp only [exists_uniform_model_threshold, field_range_le_of_ratios_generate, v]
    push_cast
    field_simp
  have hinj : Function.Injective v := fun l l' h => funext fun i =>
    mul_left_cancel₀ (Nat.cast_ne_zero.2 hM : (M : ℤ) ≠ 0) (add_right_cancel (congrFun h i))
  have h_loc_5629 : ∀ l, complex_relation_coefficient b * term (exists_pos_period_on M ξ) (field_range_le_of_ratios_generate b) l = F (v l) := fun l => by
    have hd : ∀ i, (M : ℤ) ∣ v l i - (b.1 i : ℕ) := fun i => ⟨l i, add_sub_cancel_right _ _⟩
    simp only [F, c, ite_eq_left hd]
    rw [ex_pow_mod_square hM, term, quadratic_form_eq_weighted_sum (wed_100 l), ex_add, mul_left_comm, mul_comm, complex_relation_coefficient,
      ← ex_add]
    congr 2
    simp only [dotProduct, complex_of_rooted_direction_system, field_range_le_of_ratios_generate, v, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    field_simp
    ring
  have h1 : HasSum (F ∘ v) (theta_value_at_level M (exists_pos_period_on M ξ) b) := by
    have h := (summable_weighted_theta_term hξ.2 (field_range_le_of_ratios_generate b) none).of_norm.hasSum.mul_left (complex_relation_coefficient b)
    rw [theta_value_factorization hξ.1, ← glued_value_none hξ.1]
    simpa only [Option.elim_none, one_mul, residue_coordinate_eq, Function.comp_def, ← h_loc_5629] using h
  have h2 : HasSum F (theta_value_at_level M (exists_pos_period_on M ξ) b) := (hinj.hasSum_iff fun x hx => ite_eq_right fun hd => by
    choose l hl using hd
    exact hx ⟨l, funext fun i => (sub_eq_iff_eq_add.1 (hl i)).symm⟩).1 h1
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ {d : Sym2 (Fin g) →₀ ℕ} {x : Fin g → ℤ}, (∀ i j, d s(i, j) = (x i + x j).natAbs ^ 2) →
      place_degree_bound x = d := fun h => Finsupp.ext fun s => Sym2.ind (fun i j => (h i j).symm) s
  have h3 := has_sum_group_by_degree h2 place_degree_bound (fun d => {x ∈ Fintype.piFinset fun _ : Fin g =>
      Finset.Icc (-d.degree : ℤ) d.degree | (∀ i, (M : ℤ) ∣ x i - (b.1 i : ℕ)) ∧
        ∀ i j, d s(i, j) = (x i + x j).natAbs ^ 2})
    (fun d x hx => parabolic_lie_automorphism_exp_of_nilpotent_ad (Finset.mem_filter.1 hx).2.2) fun x hx => ite_eq_right fun hd => hx
      (Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (abs_coordinate_le_degree x i)),
        hd, fun _ _ => rfl⟩)
  convert h3 using 2 with d
  rw [MvPowerSeries.coeff_apply, theta_power_series, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨-, hd, he⟩ := Finset.mem_filter.1 hx
  simp only [F, c, ite_eq_left hd, parabolic_lie_automorphism_exp_of_nilpotent_ad he]

end NumberFieldEmbeddings_1
