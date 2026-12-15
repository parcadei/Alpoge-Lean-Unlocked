import P.ValuativeRankOneBounds_M01964

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module NumberField DynamicalSetting_1 MvPolynomial
open scoped Classical

namespace number_field_abs_val_bound_1

variable {v : AbsoluteValue base_field ℝ}

theorem bound_of_disjoint_prime_supports (wed_100 : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → base_field) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i ∈ s, v (f i) ≤ c) : v (∑ i ∈ s, f i) ≤ c := by
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (wed_100 _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem valuation_sum_lt_one_3 (wed_100 : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → base_field)
    (h : ∀ i ∈ s, v (f i) < 1) : v (∑ i ∈ s, f i) < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (wed_100 _ _).trans_lt (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

def Num_100 (v : AbsoluteValue base_field ℝ) (f : Polynomial base_field) : Prop := ∀ n, v (f.coeff n) ≤ 1

theorem prime_power_window_mul (wed_100 : IsNonarchimedean v) {f g : Polynomial base_field} (hf : Num_100 v f)
    (hg : Num_100 v g) : Num_100 v (f * g) := by
  intro n
  rw [Polynomial.coeff_mul]
  exact bound_of_disjoint_prime_supports wed_100 _ _ zero_le_one fun x _ => by
    rw [map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) (hg _)).trans (hf _)

theorem prime_power_window_one : Num_100 v 1 := by
  intro n
  rw [Polynomial.coeff_one]
  split_ifs <;> simp

theorem lagrange_basis_divisor_valuation_bound (wed_100 : IsNonarchimedean v) {x y : base_field} (hy : v y = 1)
    (hxy : v (x - y) = 1) : Num_100 v (Lagrange.basisDivisor x y) := by
  intro n
  rw [Lagrange.basisDivisor, Polynomial.coeff_C_mul, map_mul, map_inv₀, hxy, inv_one, one_mul,
    Polynomial.coeff_sub, sub_eq_add_neg]
  refine (wed_100 _ _).trans (max_le ?_ ?_)
  · rw [Polynomial.coeff_X]
    split_ifs <;> simp
  · rw [map_neg_eq_map, Polynomial.coeff_C]
    split_ifs <;> simp [hy]

theorem valuation_interpolate_coeff_lt_one (wed_100 : IsNonarchimedean v) {s : ℕ} {b : Fin s → base_field} (hb : absolute_value_height_condition_1 v b)
    (w : Fin s → base_field) (hw : ∀ i, v (w i) < 1) (n : ℕ) :
    v ((Lagrange.interpolate Finset.univ b w).coeff n) < 1 := by
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
  refine valuation_sum_lt_one_3 wed_100 _ _ fun i _ => ?_
  rw [Polynomial.coeff_C_mul, map_mul]
  have hlo_168 : Num_100 v (Lagrange.basis Finset.univ b i) := by
    unfold Lagrange.basis
    refine Finset.prod_induction _ (Num_100 v) (fun _ _ => prime_power_window_mul wed_100) prime_power_window_one fun j hj => ?_
    exact lagrange_basis_divisor_valuation_bound wed_100 (hb.1 j) (hb.2 i j (Finset.ne_of_mem_erase hj).symm)
  exact (mul_le_of_le_one_right (v.nonneg _) (hlo_168 n)).trans_lt (hw i)

end number_field_abs_val_bound_1

open number_field_abs_val_bound_1 in
theorem number_field_abs_val_bound_1 : global_norm_condition := by
  intro L F _ _ _ P s r b u η v l hb hu hab hunit a i
  obtain ⟨wed_100, t, ht, h_ne_zero_17⟩ := hab
  have hlo_200 : ∀ x : F, 0 ≤ l x := fun x => by
    exact l.1.nonneg x
  have hp0 : ((P.p l : ℕ) : base_field) ≠ 0 := Nat.cast_ne_zero.mpr (P.prime l).ne_zero
  have hvp : v ((P.p l : ℕ) : base_field) < 1 := by
    have h := h_ne_zero_17 ((P.p l : ℕ) : F)
    rw [up, map_natCast] at h
    rw [h]
    exact Real.rpow_lt_one (hlo_200 _) (P.lt l) ht
  have hS := hu.fin v wed_100 (P.p l) (P.prime l) hvp
  have hinj : Set.InjOn b (Finset.univ : Finset (Fin s)) := hb.inj.injOn
  have hw : ∀ k, v (((P.p l : ℕ) : base_field) * u a k) < 1 := fun k => hS.unit a k (hunit.1 k)
  have hinv : ∀ (γ : base_field ≃ₐ[F] base_field) (n : ℕ),
      γ ((Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : base_field) * u a k).coeff n) =
        (Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : base_field) * u a k).coeff n := by
    intro γ n
    have is_unit_of_matrix_base_change : (Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : base_field) * u a k).map
        (γ : base_field →+* base_field) =
        Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : base_field) * u a k := by
      refine Lagrange.eq_interpolate_of_eval_eq _ hinj ?_ ?_
      · rw [Polynomial.degree_map]
        exact Lagrange.degree_interpolate_lt _ hinj
      · intro j _
        obtain ⟨k, hk⟩ := hb.der_100 γ.symm j
        have hk' : γ (b k) = b j := by rw [← hk]; simp
        have hk'' : (γ : base_field →+* base_field) (b k) = b j := hk'
        rw [← hk'', Polynomial.eval_map, Polynomial.eval₂_at_apply,
          Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ k)]
        simp [hu.modular_action_equivariance γ k j hk' a]
    have h := congrArg (fun f => f.coeff n) is_unit_of_matrix_base_change
    simpa [Polynomial.coeff_map] using h
  have hcoeff : ∀ n, v ((Lagrange.interpolate Finset.univ b
      fun k => ((P.p l : ℕ) : base_field) * u a k).coeff n) ≤ v (up (P.π l)) := by
    intro n
    obtain ⟨c, hc⟩ := (L.plain F).2.2.1 _ fun γ => hinv γ n
    have hlt := valuation_interpolate_coeff_lt_one wed_100 hunit _ hw n
    rw [← hc, h_ne_zero_17] at hlt ⊢
    have hc1 : l c < 1 := lt_of_not_ge fun h1 => (Real.one_le_rpow h1 ht.le).not_gt hlt
    rw [h_ne_zero_17]
    exact Real.rpow_le_rpow (hlo_200 _) (P.top l c hc1) ht.le
  have com_102 : v (((P.p l : ℕ) : base_field) * u a i) ≤ v (up (P.π l)) := by
    rw [← Lagrange.eval_interpolate_at_node (fun k => ((P.p l : ℕ) : base_field) * u a k) hinj
      (Finset.mem_univ i), Polynomial.eval_eq_sum_range]
    refine bound_of_disjoint_prime_supports wed_100 _ _ (v.nonneg _) fun n _ => ?_
    rw [map_mul, map_pow, hunit.1 i, one_pow, mul_one]
    exact hcoeff n
  have hpos : 0 < v ((P.p l : ℕ) : base_field) := v.pos hp0
  rw [up, map_div₀, map_natCast, map_div₀, le_div_iff₀ hpos, mul_comm, ← map_mul]
  exact com_102

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
