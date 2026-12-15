import P.AddLePowAddSucc_M30141
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1.Subspace_1
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private theorem one_lt_finite_place_weight_1 (v : FinitePlace K) : 1 < finite_place_weight v := by
  unfold finite_place_weight
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal

private theorem exists_finite_place_zpow (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    ∃ k : ℤ, v x = finite_place_weight v ^ k := by
  have h0 : v.maximalIdeal.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine ⟨(WithZero.unzero h0).toAdd, ?_⟩
  rw [← FinitePlace.norm_embedding_eq v x, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ h0, NNReal.coe_zpow]
  simp [finite_place_weight]

private theorem finite_place_nat_cast_le_one_4 (v : FinitePlace K) (a : ℕ) : v (a : K) ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (a : 𝓞 K)
  rwa [map_natCast, FinitePlace.norm_embedding_eq] at h

private theorem place_abs_norm_mul_weight_le_one (v : FinitePlace K) :
    v (Ideal.absNorm v.maximalIdeal.asIdeal : K) * finite_place_weight v ≤ 1 := by
  have hmem : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : 𝓞 K) ∈ v.maximalIdeal.asIdeal :=
    Ideal.absNorm_mem _
  have hlt := (FinitePlace.norm_lt_one_iff_mem K v.maximalIdeal _).2 hmem
  rw [map_natCast, FinitePlace.norm_embedding_eq] at hlt
  have hN := one_lt_finite_place_weight_1 v
  have lie_103 : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : K) ≠ 0 := by
    have h := NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    exact_mod_cast (lt_trans zero_lt_one h).ne'
  obtain ⟨k, hk⟩ := exists_finite_place_zpow v lie_103
  rw [hk] at hlt ⊢
  have matrix_comparison_of_local_data : k < 0 := (zpow_lt_one_iff_right₀ hN).1 hlt
  calc finite_place_weight v ^ k * finite_place_weight v = finite_place_weight v ^ (k + 1) := (zpow_add_one₀ (by linarith) k).symm
    _ ≤ 1 := zpow_le_one_of_nonpos₀ hN.le (by omega)

private theorem integral_of_finite_places_le_one {x : K} (h : ∀ v : FinitePlace K, v x ≤ 1) :
    IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 K) K x fun w => by
      have hw := h (FinitePlace.mk w)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at hw
      have hw' : WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero w)
          (w.valuation K x) ≤ 1 := by exact_mod_cast hw
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).1 hw'
  exact y.isIntegral_coe

private theorem one_le_vector_value_cons_one (v : FinitePlace K) (l : Fin n → K) :
    1 ≤ finite_place_vector_value v (Fin.cons 1 l : Fin (n + 1) → K) := by
  have h : v ((Fin.cons 1 l : Fin (n + 1) → K) 0) = 1 := by simp
  exact h.symm.le.trans (le_ciSup (f := fun i => v ((Fin.cons 1 l : Fin (n + 1) → K) i))
    (Set.finite_range _).bddAbove 0)

omit [NumberField K] in
private theorem one_le_infinite_norm_cons_one (w : InfinitePlace K) (l : Fin n → K) :
    1 ≤ infiniteNorm_1 w (Fin.cons 1 l : Fin (n + 1) → K) := by
  have h : w ((Fin.cons 1 l : Fin (n + 1) → K) 0) = 1 := by simp
  exact h.symm.le.trans (le_ciSup (f := fun i => w ((Fin.cons 1 l : Fin (n + 1) → K) i))
    (Set.finite_range _).bddAbove 0)

private theorem finite_place_le_vector_value (v : FinitePlace K) {m : ℕ} (x : Fin m → K) (i : Fin m) :
    v (x i) ≤ finite_place_vector_value v x :=
  le_ciSup (f := fun i => v (x i)) (Set.finite_range _).bddAbove i

private theorem affine_place_norm_eq_weight_pow (v : FinitePlace K) (l : Fin n → K) :
    ∃ e : ℕ, finite_place_vector_value v (Fin.cons 1 l : Fin (n + 1) → K) = finite_place_weight v ^ e := by
  obtain ⟨i, hi⟩ :=
    exists_eq_ciSup_of_finite (f := fun i => v ((Fin.cons 1 l : Fin (n + 1) → K) i))
  have hi' : finite_place_vector_value v (Fin.cons 1 l : Fin (n + 1) → K) = v ((Fin.cons 1 l : Fin (n + 1) → K) i) :=
    hi.symm
  have h1 := one_le_vector_value_cons_one v l
  have hyi : (Fin.cons 1 l : Fin (n + 1) → K) i ≠ 0 := by
    intro h0
    rw [hi', h0, map_zero] at h1
    linarith
  obtain ⟨k, hk⟩ := exists_finite_place_zpow v hyi
  have hN := one_lt_finite_place_weight_1 v
  have matrix_comparison_of_local_data : 0 ≤ k := (one_le_zpow_iff_right₀ hN).1 (by rw [← hk, ← hi']; exact h1)
  refine ⟨k.toNat, ?_⟩
  rw [hi', hk, ← zpow_natCast, Int.toNat_of_nonneg matrix_comparison_of_local_data]

private theorem finite_places_gt_one (x : K) : {v : FinitePlace K | 1 < v x}.Finite := by
  by_cases hx : x = 0
  · refine Set.Finite.subset Set.finite_empty fun v wed_100 => ?_
    simp [hx] at wed_100
    linarith
  · exact Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) fun v wed_100 => ne_of_gt wed_100

private theorem exists_common_denominator_eq_finite_place_prod (l : Fin n → K) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, IsIntegral ℤ ((m : K) * l j)) ∧
      (m : ℝ) = ∏ᶠ v : FinitePlace K, finite_place_vector_value v (Fin.cons 1 l : Fin (n + 1) → K) := by
  classical
  choose e he using fun v : FinitePlace K => affine_place_norm_eq_weight_pow v l
  have h_finite_95 : (⋃ j, {v : FinitePlace K | 1 < v (l j)}).Finite :=
    Set.finite_iUnion fun j => finite_places_gt_one (l j)
  have hlj : ∀ (v : FinitePlace K) (j : Fin n), v (l j) ≤ finite_place_weight v ^ e v := by
    intro v j
    rw [← he v]
    have h := finite_place_le_vector_value v (Fin.cons 1 l : Fin (n + 1) → K) j.succ
    rw [Fin.cons_succ] at h
    exact h
  have hsupp : Function.mulSupport
      (fun v : FinitePlace K => finite_place_vector_value v (Fin.cons 1 l : Fin (n + 1) → K)) ⊆ h_finite_95.toFinset := by
    intro v wed_100
    rw [Function.mem_mulSupport] at wed_100
    rw [Set.Finite.coe_toFinset]
    have hlt : 1 < finite_place_vector_value v (Fin.cons 1 l : Fin (n + 1) → K) :=
      lt_of_le_of_ne (one_le_vector_value_cons_one v l) (Ne.symm wed_100)
    obtain ⟨i, hi⟩ :=
      exists_eq_ciSup_of_finite (f := fun i => v ((Fin.cons 1 l : Fin (n + 1) → K) i))
    have hi' : 1 < v ((Fin.cons 1 l : Fin (n + 1) → K) i) := by rw [hi]; exact hlt
    cases i using Fin.cases with
    | zero => simp at hi'
    | succ j => exact Set.mem_iUnion.2 ⟨j, by simpa using hi'⟩
  refine ⟨∏ v ∈ h_finite_95.toFinset, Ideal.absNorm v.maximalIdeal.asIdeal ^ e v, ?_, ?_, ?_⟩
  · exact Finset.prod_pos fun v _ =>
      pow_pos (lt_trans zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm _)) _
  · intro j
    apply integral_of_finite_places_le_one
    intro v
    rw [map_mul]
    by_cases wed_100 : v ∈ h_finite_95.toFinset
    · rw [← Finset.mul_prod_erase _ _ wed_100, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
      have ha := place_abs_norm_mul_weight_le_one v
      have ha0 : 0 ≤ v (Ideal.absNorm v.maximalIdeal.asIdeal : K) := apply_nonneg _ _
      have h_mem_588 := finite_place_nat_cast_le_one_4 v
        (∏ u ∈ h_finite_95.toFinset.erase v, Ideal.absNorm u.maximalIdeal.asIdeal ^ e u)
      have hN := one_lt_finite_place_weight_1 v
      calc v (Ideal.absNorm v.maximalIdeal.asIdeal : K) ^ e v *
            v ((∏ u ∈ h_finite_95.toFinset.erase v,
              Ideal.absNorm u.maximalIdeal.asIdeal ^ e u : ℕ) : K) *
            v (l j)
          ≤ v (Ideal.absNorm v.maximalIdeal.asIdeal : K) ^ e v * 1 * finite_place_weight v ^ e v :=
            mul_le_mul (mul_le_mul_of_nonneg_left h_mem_588 (pow_nonneg ha0 _)) (hlj v j)
              (apply_nonneg _ _) (by rw [mul_one]; exact pow_nonneg ha0 _)
        _ = (v (Ideal.absNorm v.maximalIdeal.asIdeal : K) * finite_place_weight v) ^ e v := by
            rw [mul_one, mul_pow]
        _ ≤ 1 := pow_le_one₀ (mul_nonneg ha0 (by linarith)) ha
    · have h1 : v (l j) ≤ 1 := by
        by_contra hc
        exact wed_100 ((Set.Finite.mem_toFinset h_finite_95).2 (Set.mem_iUnion.2 ⟨j, lt_of_not_ge hc⟩))
      exact mul_le_one₀ (finite_place_nat_cast_le_one_4 v _) (apply_nonneg _ _) h1
  · rw [finprod_eq_prod_of_mulSupport_subset _ hsupp]
    push_cast
    exact Finset.prod_congr rfl fun v _ => by rw [he v, finite_place_weight]

private theorem infinite_product_affine_bound (w : InfinitePlace K) (l : Fin n → K) :
    infiniteNorm_1 w (Fin.cons 1 l : Fin (n + 1) → K) ≤
      ∏ u : InfinitePlace K, infiniteNorm_1 u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
  have h1 : (1 : ℝ) ≤
      ∏ u ∈ Finset.univ.erase w, infiniteNorm_1 u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult :=
    Finset.one_le_prod₀ fun u _ => one_le_pow₀ (one_le_infinite_norm_cons_one u l)
  have h0 := one_le_infinite_norm_cons_one w l
  calc infiniteNorm_1 w (Fin.cons 1 l : Fin (n + 1) → K)
      ≤ infiniteNorm_1 w (Fin.cons 1 l : Fin (n + 1) → K) ^ w.mult * 1 := by
        rw [mul_one]; exact le_self_pow₀ h0 InfinitePlace.mult_ne_zero
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (pow_nonneg (zero_le_one.trans h0) _)

private theorem one_le_infinite_norm_prod (l : Fin n → K) :
    1 ≤ ∏ u : InfinitePlace K, infiniteNorm_1 u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult :=
  Finset.one_le_prod₀ fun u _ => one_le_pow₀ (one_le_infinite_norm_cons_one u l)

private theorem infinite_product_affine_estimate (l : Fin n → K) (j : Fin n) :
    house (l j) ≤ ∏ u : InfinitePlace K, infiniteNorm_1 u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  have h := le_ciSup (f := fun i => (InfinitePlace.mk φ) ((Fin.cons 1 l : Fin (n + 1) → K) i))
    (Set.finite_range _).bddAbove j.succ
  rw [InfinitePlace.apply] at h
  simp only [Fin.cons_succ] at h
  exact h.trans (infinite_product_affine_bound (InfinitePlace.mk φ) l)

theorem explicit_prime_polynomial_bound : uniform_height_bound_1 fun _ _ d => d := by
  intro n R d K _ _ hd L
  choose m hm0 h_arg_3900 h_loc_19757 using fun r => exists_common_denominator_eq_finite_place_prod (L r)
  have key : ∀ r, (m r : ℝ) * ∏ u : InfinitePlace K,
        infiniteNorm_1 u (Fin.cons 1 (L r) : Fin (n + 1) → K) ^ u.mult ≤ Real.exp (d * (1 + listHeight_1 L)) ∧
      (m r : ℝ) ≤ Real.exp (d * (1 + listHeight_1 L)) := by
    intro r
    have hQ := one_le_infinite_norm_prod (L r)
    have hm1 : (1 : ℝ) ≤ m r := by exact_mod_cast hm0 r
    have hrel : relativeLogHeight_1 (Fin.cons 1 (L r) : Fin (n + 1) → K) = (m r : ℝ) * ∏ u : InfinitePlace K,
        infiniteNorm_1 u (Fin.cons 1 (L r) : Fin (n + 1) → K) ^ u.mult := by
      rw [h_loc_19757 r, relativeLogHeight_1, mul_comm]
    have hpos : 0 < relativeLogHeight_1 (Fin.cons 1 (L r) : Fin (n + 1) → K) := by
      rw [hrel]; exact mul_pos (by linarith) (by linarith)
    have has_matrix_derivative_at_ratio : (d : ℝ) ≠ 0 := by
      rw [← hd]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
    have exh_100 : Real.log (relativeLogHeight_1 (Fin.cons 1 (L r) : Fin (n + 1) → K)) = d * formHeight_1 (L r) := by
      rw [formHeight_1, affineHeight_1, hd]; field_simp
    have hh : formHeight_1 (L r) ≤ listHeight_1 L := le_ciSup (f := fun r => formHeight_1 (L r))
      (Set.finite_range _).bddAbove r
    have hle : relativeLogHeight_1 (Fin.cons 1 (L r) : Fin (n + 1) → K) ≤ Real.exp (d * (1 + listHeight_1 L)) := by
      rw [← Real.exp_log hpos, exh_100]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d))
    refine ⟨hrel ▸ hle, le_trans ?_ (hrel ▸ hle)⟩
    exact le_mul_of_one_le_right (by linarith) hQ
  refine ⟨m, hm0, fun r j => ⟨h_arg_3900 r j, ?_⟩, fun r => ?_⟩
  · show house ((m r : K) * L r j) ≤ Real.exp (d * (1 + listHeight_1 L))
    rw [house_nat_mul]
    exact (mul_le_mul_of_nonneg_left (infinite_product_affine_estimate (L r) j) (Nat.cast_nonneg _)).trans
      (key r).1
  · show Real.log (m r) ≤ d * (1 + listHeight_1 L)
    have hm : (0 : ℝ) < m r := by exact_mod_cast hm0 r
    rw [Real.log_le_iff_le_exp hm]
    exact (key r).2

end ExplicitBounds_1.EffectiveSubspace_1
