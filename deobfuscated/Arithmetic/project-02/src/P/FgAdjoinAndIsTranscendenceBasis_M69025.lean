import P.SumPullbackEqOfBilinearFormEq_M12990

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {R R' : Type} [CommRing R] [CommRing R']

theorem laurent_algebra_map_eq_constant (c : R) : algebraMap R R⸨X⸩ c = HahnSeries.C c := by
  simp [HahnSeries.algebraMap_apply']

theorem algebra_map_mul_eq_smul (c : R) (y : R⸨X⸩) : algebraMap R R⸨X⸩ c * y = c • y := by
  rw [laurent_algebra_map_eq_constant, HahnSeries.C_mul_eq_smul]

theorem laurent_smul_mul (c : R) (y z : R⸨X⸩) : (c • y) * z = c • (y * z) := by
  rw [← algebra_map_mul_eq_smul, ← algebra_map_mul_eq_smul, mul_assoc]

theorem laurent_mul_smul (c : R) (y z : R⸨X⸩) : y * (c • z) = c • (y * z) := by
  rw [← algebra_map_mul_eq_smul, ← algebra_map_mul_eq_smul, mul_left_comm]

theorem coe_smul_1 {A : Subalgebra R R⸨X⸩} (c : R) (y : A) : ((c • y : A) : R⸨X⸩) = c • (y : R⸨X⸩) := by
  rw [Algebra.smul_def, Subalgebra.coe_mul, ← algebra_map_mul_eq_smul]
  rfl

theorem smul_mem_of_projector_data {A : Subalgebra R R⸨X⸩} (c : R) {y : R⸨X⸩} (hy : y ∈ A) : c • y ∈ A :=
  algebra_map_mul_eq_smul c y ▸ A.mul_mem (A.algebraMap_mem c) hy

theorem coe_aeval_intermediate_field {A : Subalgebra R R⸨X⸩} (φ : A) (q : R[X]) : ((aeval φ q : A) : R⸨X⸩) = aeval φ.1 q :=
  (aeval_algHom_apply A.val φ q).symm

def series_subalgebra_linear_map (A : Subalgebra R R⸨X⸩) : A →ₗ[R] R⸨X⸩ where
  toFun y := y
  map_add' _ _ := rfl
  map_smul' := coe_smul_1

theorem aeval_eq_sum_range_1 (φ : R⸨X⸩) {q : R[X]} {n : ℕ} (hn : q.natDegree < n) :
    aeval φ q = ∑ e ∈ Finset.range n, q.coeff e • φ ^ e := by
  rw [aeval_def, eval₂_eq_sum_range' _ hn]
  exact Finset.sum_congr rfl fun e _ => algebra_map_mul_eq_smul _ _

theorem paired_coordinate_expansion {A : Subalgebra R R⸨X⸩} {k : ℕ} (c : PairedCoordinateIndices k → R) (φ f : A) : ((alg_hom_eq_of_separable_pow c φ f : A) : R⸨X⸩) =
    f.1 ^ k - φ.1 ^ (k + 1) + ∑ p : PairedCoordinateIndices k, c p • (φ.1 ^ (p.1.1 : ℕ) * f.1 ^ (p.1.2 : ℕ)) := by
  simp only [alg_hom_eq_of_separable_pow, Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_pow, AddSubmonoidClass.coe_finsetSum,
    coe_smul_1, Subalgebra.coe_mul]

def laurent_order_condition_2 (m : ℤ) (y : R⸨X⸩) : Prop := ∀ n < -m, y.coeff n = 0

namespace laurent_order_condition_2
variable {m m' : ℤ} {y z : R⸨X⸩}

theorem exists_bounded_local_ideal_expansion : laurent_order_condition_2 m (0 : R⸨X⸩) := fun _ _ => rfl

theorem mono (h : laurent_order_condition_2 m y) (hm : m ≤ m') : laurent_order_condition_2 m' y := fun n hn => h n (by omega)

theorem add (hy : laurent_order_condition_2 m y) (hz : laurent_order_condition_2 m z) : laurent_order_condition_2 m (y + z) := fun n hn => by
  rw [HahnSeries.coeff_add, hy n hn, hz n hn, add_zero]

theorem fg_adjoin_and_is_transcendence_basis (hy : laurent_order_condition_2 m y) (hz : laurent_order_condition_2 m z) : laurent_order_condition_2 m (y - z) := fun n hn => by
  rw [HahnSeries.coeff_sub, hy n hn, hz n hn, sub_zero]

theorem smul (c : R) (hy : laurent_order_condition_2 m y) : laurent_order_condition_2 m (c • y) := fun n hn => by
  rw [HahnSeries.coeff_smul, hy n hn, smul_zero]

theorem pol_100 {ι : Type*} {s : Finset ι} {v : ι → R⸨X⸩} (h : ∀ i ∈ s, laurent_order_condition_2 m (v i)) : laurent_order_condition_2 m (∑ i ∈ s, v i) :=
  Finset.sum_induction v (laurent_order_condition_2 m) (fun _ _ => add) exists_bounded_local_ideal_expansion h

theorem mul (hy : laurent_order_condition_2 m y) (hz : laurent_order_condition_2 m' z) : laurent_order_condition_2 (m + m') (y * z) := fun n hn => by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hp
  by_cases h : p.1 < -m
  · exact absurd (hy _ h) h1
  · exact absurd (hz _ (by omega)) h2

theorem laurent_product_coefficients (hy : laurent_order_condition_2 m y) (hz : laurent_order_condition_2 m' z) :
    (y * z).coeff (-(m + m')) = y.coeff (-m) * z.coeff (-m') := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_single (-m, -m') (fun p hp eva_108 => ?_) fun h => ?_
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hp
    by_cases h : p.1 < -m
    · exact absurd (hy _ h) h1
    · by_cases h' : p.2 < -m'
      · exact absurd (hz _ h') h2
      · exact absurd (Prod.ext (by omega) (by omega)) eva_108
  · by_contra eva_108
    exact h (Finset.mem_antidiagonal.2 ⟨left_ne_zero_of_mul eva_108, right_ne_zero_of_mul eva_108, by simp only; omega⟩)

theorem derivation_place_of_computable_pred (hy : laurent_order_condition_2 m y) (h : y.coeff (-m) = 0) : laurent_order_condition_2 (m - 1) y := fun n hn => by
  rcases eq_or_ne n (-m) with rfl | eva_108
  · exact h
  · exact hy n (by omega)

theorem map (ρ : R →+* R') (hy : laurent_order_condition_2 m y) : laurent_order_condition_2 m (y.map ρ) := fun n hn => by
  rw [HahnSeries.map_coeff, hy n hn, map_zero]

end laurent_order_condition_2

theorem laurent_order_neg_order (y : R⸨X⸩) : laurent_order_condition_2 (-y.order) y := fun _ hn =>
  HahnSeries.coeff_eq_zero_of_lt_order (by simpa using hn)

theorem exists_laurent_order_bound (y : R⸨X⸩) : ∃ m : ℕ, laurent_order_condition_2 m y :=
  ⟨(-y.order).toNat, (laurent_order_neg_order y).mono (Int.self_le_toNat _)⟩

theorem laurent_order_condition_iff {m : ℤ} {y : R⸨X⸩} (hy : y ≠ 0) : laurent_order_condition_2 m y ↔ -m ≤ y.order :=
  (HahnSeries.le_order_iff_forall hy).symm

theorem order_eq_neg_of_coeff_ne_zero {m : ℤ} {y : R⸨X⸩} (hy : laurent_order_condition_2 m y) (h : y.coeff (-m) ≠ 0) : y.order = -m :=
  le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h)
    ((laurent_order_condition_iff (HahnSeries.ne_zero_of_coeff_ne_zero h)).1 hy)

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.laurent_series_condition
open ArithmeticProducts

variable {R R' : Type} [CommRing R] [CommRing R'] {k l : ℕ} {y z : R⸨X⸩}

theorem laurent_order_of_series (h : laurent_series_condition k y) : laurent_order_condition_2 k y := h.2

theorem tendsto_of_flat_valuation_transfer : laurent_series_condition 0 (1 : R⸨X⸩) :=
  ⟨by simp, fun n hn => by rw [HahnSeries.coeff_one, ite_eq_right (by simpa using hn.ne)]⟩

theorem mul (hy : laurent_series_condition k y) (hz : laurent_series_condition l z) : laurent_series_condition (k + l) (y * z) :=
  ⟨by rw [Nat.cast_add, hy.laurent_order_of_series.laurent_product_coefficients hz.laurent_order_of_series, hy.1, hz.1, mul_one],
    by rw [Nat.cast_add]; exact hy.laurent_order_of_series.mul hz.laurent_order_of_series⟩

theorem pow (hy : laurent_series_condition k y) (n : ℕ) : laurent_series_condition (n * k) (y ^ n) := by
  induction n with
  | zero => simpa using tendsto_of_flat_valuation_transfer
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hy

theorem map (ρ : R →+* R') (hy : laurent_series_condition k y) : laurent_series_condition k (y.map ρ) :=
  ⟨by rw [HahnSeries.map_coeff, hy.1, map_one], hy.laurent_order_of_series.map ρ⟩

theorem laurent_condition_add_lower (hy : laurent_series_condition k y) (hz : laurent_order_condition_2 (k - 1) z) : laurent_series_condition k (y + z) :=
  ⟨by rw [HahnSeries.coeff_add, hy.1, hz _ (by omega), add_zero], hy.laurent_order_of_series.add (hz.mono (by omega))⟩

theorem local_factor_congruence [Nontrivial R] (hy : laurent_series_condition k y) : y ≠ 0 :=
  HahnSeries.ne_zero_of_coeff_ne_zero (by rw [hy.1]; exact one_ne_zero)

theorem dirichlet_series_factorization [Nontrivial R] (hy : laurent_series_condition k y) : y.order = -k :=
  order_eq_neg_of_coeff_ne_zero hy.laurent_order_of_series (by rw [hy.1]; exact one_ne_zero)

theorem laurent_order_pred_of_cancel (hy : laurent_series_condition k y) (hz : laurent_order_condition_2 k z) : laurent_order_condition_2 (k - 1) (z - z.coeff (-k) • y) :=
  (hz.fg_adjoin_and_is_transcendence_basis (hy.laurent_order_of_series.smul _)).derivation_place_of_computable_pred (by
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, hy.1, smul_eq_mul, mul_one, sub_self])

end w_arith.PolynomialLinearAlgebra_1.Genus_1.laurent_series_condition

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {R R' : Type} [CommRing R] [CommRing R']

def map_cell_measure (ρ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map ρ
  map_zero' := by ext; simp
  map_one' := by ext n; simp [HahnSeries.coeff_one, apply_ite ρ]
  map_add' y z := by ext; simp
  map_mul' y z := HahnSeries.map_mul ρ.toNonUnitalRingHom

theorem map_laurent_series_eq (ρ : R →+* R') (y : R⸨X⸩) : map_cell_measure ρ y = y.map ρ := rfl

theorem map_cell_measure_smul (ρ : R →+* R') (c : R) (y : R⸨X⸩) : map_cell_measure ρ (c • y) = ρ c • map_cell_measure ρ y := by
  ext; simp [map_laurent_series_eq]

theorem map_laurent_constant (ρ : R →+* R') (c : R) :
    map_cell_measure ρ (algebraMap R R⸨X⸩ c) = algebraMap R' R'⸨X⸩ (ρ c) := by
  rw [← mul_one (algebraMap R _ c), algebra_map_mul_eq_smul, map_cell_measure_smul, map_one, ← algebra_map_mul_eq_smul, mul_one]

theorem map_bivariate_aeval (ρ : R →+* R') (φ : R⸨X⸩) (q : R[X]) :
    map_cell_measure ρ (aeval φ q) = aeval (map_cell_measure ρ φ) (q.map ρ) := by
  rw [aeval_def, aeval_def, hom_eval₂, eval₂_map]
  congr 1
  ext1 c
  exact map_laurent_constant ρ c

section Echelon
variable {ι : Type*} {s : Finset ι} {v : ι → R⸨X⸩} {w : ι → ℕ} {c : ι → R} {m : ℤ}

theorem laurent_order_bound_sum_smul (wed_100 : ∀ i ∈ s, laurent_series_condition (w i) (v i)) (hc : ∀ i ∈ s, m < w i → c i = 0) :
    laurent_order_condition_2 m (∑ i ∈ s, c i • v i) := laurent_order_condition_2.pol_100 fun i hi => by
  by_cases h : m < w i
  · rw [hc i hi h, zero_smul]; exact laurent_order_condition_2.exists_bounded_local_ideal_expansion
  · exact ((wed_100 i hi).laurent_order_of_series.mono (not_lt.1 h)).smul _

theorem coeff_sum_eq_of_max_weight (hw : InjOn w s) (wed_100 : ∀ i ∈ s, laurent_series_condition (w i) (v i)) {i : ι} (hi : i ∈ s)
    (hc : ∀ j ∈ s, w i < w j → c j = 0) : (∑ j ∈ s, c j • v j).coeff (-(w i : ℤ)) = c i := by
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single_of_mem i hi]
  · rw [HahnSeries.coeff_smul, (wed_100 i hi).1, smul_eq_mul, mul_one]
  · intro j hj eva_108
    rw [HahnSeries.coeff_smul]
    rcases lt_trichotomy (w i) (w j) with h | h | h
    · rw [hc j hj h, zero_smul]
    · exact absurd (hw hi hj h).symm eva_108
    · rw [(wed_100 j hj).2 _ (by omega), smul_zero]

theorem coeff_eq_zero_of_weight_gt (hw : InjOn w s) (wed_100 : ∀ i ∈ s, laurent_series_condition (w i) (v i))
    (h : ∀ i ∈ s, m < w i → (∑ j ∈ s, c j • v j).coeff (-(w i : ℤ)) = 0) : ∀ i ∈ s, m < w i → c i = 0 := by
  classical
  by_contra eva_108
  push Not at eva_108
  obtain ⟨i, hi, hmax⟩ := (s.filter fun i => m < w i ∧ c i ≠ 0).exists_max_image w
    (let ⟨i, h1, h2⟩ := eva_108; ⟨i, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
  obtain ⟨hi, hm, hc⟩ := Finset.mem_filter.1 hi
  refine hc ((coeff_sum_eq_of_max_weight hw wed_100 hi fun j hj hlt => ?_).symm.trans (h i hi hm))
  by_contra hj'
  exact absurd (hmax j (Finset.mem_filter.2 ⟨hj, by omega, hj'⟩)) (not_le.2 hlt)

theorem coeff_zero_of_weight_gt_order (hw : InjOn w s) (wed_100 : ∀ i ∈ s, laurent_series_condition (w i) (v i))
    (h : laurent_order_condition_2 m (∑ j ∈ s, c j • v j)) : ∀ i ∈ s, m < w i → c i = 0 :=
  coeff_eq_zero_of_weight_gt hw wed_100 fun _ _ hm => h _ (by omega)

theorem coeff_eq_zero_of_distinct_orders (hw : InjOn w s) (wed_100 : ∀ i ∈ s, laurent_series_condition (w i) (v i))
    (h : ∑ j ∈ s, c j • v j = 0) : ∀ i ∈ s, c i = 0 := fun i hi =>
  coeff_zero_of_weight_gt_order (m := -1) hw wed_100 (h ▸ laurent_order_condition_2.exists_bounded_local_ideal_expansion) i hi (by omega)

theorem exists_smul_sum_kill_coeff (hw : InjOn w s) (wed_100 : ∀ i ∈ s, laurent_series_condition (w i) (v i)) (z : R⸨X⸩) :
    ∃ c : ι → R, ∀ i ∈ s, (z + ∑ j ∈ s, c j • v j).coeff (-(w i : ℤ)) = 0 := by
  classical
  induction s using Finset.induction_on_max_value w generalizing z with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha hmax ih =>
    have hva := wed_100 a (Finset.mem_insert_self a s)
    have hvs : ∀ i ∈ s, laurent_series_condition (w i) (v i) := fun i hi => wed_100 i (Finset.mem_insert_of_mem hi)
    obtain ⟨c, hc⟩ := ih (hw.mono (by simp)) hvs (z + (-z.coeff (-(w a : ℤ))) • v a)
    refine ⟨Function.update c a (-z.coeff (-(w a : ℤ))), fun i hi => ?_⟩
    rw [Finset.sum_insert ha, Function.update_self, ← add_assoc,
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj ha)]]
    rcases Finset.mem_insert.1 hi with rfl | hi
    · have hlt : ∀ j ∈ s, (w i : ℤ) - 1 < w j → c j = 0 := fun j hj h => absurd
        (hw (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self i s) (by have := hmax j hj; omega))
        (ne_of_mem_of_not_mem hj ha)
      rw [HahnSeries.coeff_add, laurent_order_bound_sum_smul hvs hlt _ (by omega), HahnSeries.coeff_add, HahnSeries.coeff_smul,
        hva.1, smul_eq_mul, mul_one, add_neg_cancel, add_zero]
    · exact hc i hi

end Echelon

theorem specialization_monic {d : ℕ} (b : Fin d → ℂ) : (monic_of_monic_specializations b).Monic :=
  monic_X_pow_add (degree_sum_fin_lt b)

theorem nat_degree_monic_specialization {d : ℕ} (b : Fin d → ℂ) : (monic_of_monic_specializations b).natDegree = d := by
  rw [monic_of_monic_specializations, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt b

theorem monic_specialization_coeff {d : ℕ} (b : Fin d → ℂ) (i : Fin d) : (monic_of_monic_specializations b).coeff i = b i := by
  rw [monic_of_monic_specializations, coeff_add, coeff_X_pow, ite_eq_right i.2.ne, zero_add, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [coeff_C_mul_X_pow, ite_eq_right fun h => hj (Fin.ext h).symm]
  · simp

theorem monic_reconstruction_eq {d : ℕ} {D : ℂ[X]} (hD : D.Monic) (hd : D.natDegree = d) :
    monic_of_monic_specializations (fun i : Fin d => D.coeff i) = D := by
  subst hd
  conv_rhs => rw [hD.as_sum]
  rw [monic_of_monic_specializations, Finset.sum_range fun i => C (D.coeff i) * X ^ i]

theorem monic_coordinates_injective {d : ℕ} : Function.Injective (monic_of_monic_specializations : (Fin d → ℂ) → ℂ[X]) := fun b b' h =>
  funext fun i => by rw [← monic_specialization_coeff b, h, monic_specialization_coeff]

section Gaps
variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ γ' : ℕ}

theorem laurent_subalgebra_condition.plane_interpolation_bound (h : laurent_subalgebra_condition A γ) (h' : laurent_subalgebra_condition A γ') : γ = γ' :=
  Nat.cast_injective (h.2.symm.trans h'.2)

theorem laurent_subalgebra_condition.integral_frame_root_estimate (h : laurent_subalgebra_condition A γ) {y : ℂ⸨X⸩} (hy : y ∈ A) (h0 : laurent_order_condition_2 (-1) y) : y = 0 := by
  by_contra eva_108
  have h1 := (laurent_order_condition_iff eva_108).1 h0
  have h2 := h.1 y hy
  omega

theorem gap_iff_no_laurent_series {j : ℕ} : (∀ y ∈ A, y.order ≠ -j) ↔ ¬∃ y ∈ A, laurent_series_condition j y := by
  refine ⟨fun h ⟨y, hy, hm⟩ => h y hy hm.dirichlet_series_factorization, fun h y hy e => h ?_⟩
  rcases eq_or_ne y 0 with rfl | eva_108
  · obtain rfl : j = 0 := by simpa using e.symm
    exact ⟨1, A.one_mem, laurent_series_condition.tendsto_of_flat_valuation_transfer⟩
  · have hc : y.coeff (-j) ≠ 0 := fun e' => eva_108 (HahnSeries.coeff_order_eq_zero.1 (e ▸ e'))
    refine ⟨(y.coeff (-j))⁻¹ • y, smul_mem_of_projector_data _ hy, ?_, laurent_order_condition_2.smul _ ((laurent_order_condition_iff eva_108).2 e.ge)⟩
    rw [HahnSeries.coeff_smul, smul_eq_mul, inv_mul_cancel₀ hc]

theorem apply_aeval_eq_eval (x : A →ₐ[ℂ] ℂ) (φ : A) (q : ℂ[X]) : x (aeval φ q) = q.eval (x φ) := by
  rw [← aeval_algHom_apply, coe_aeval_eq_eval]

end Gaps

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
