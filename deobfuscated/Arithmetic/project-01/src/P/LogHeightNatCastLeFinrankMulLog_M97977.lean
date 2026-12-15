module
public import P.UniformIdealGrowth_M87805

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Height NumberField Module Polynomial Real

section Rational

private lemma log_height_one_pair_1 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight_swap, logHeight₁_eq_logHeight]

private lemma infinite_place_le_mul_height {K : Type} [Field K] [NumberField K]
    (w : InfinitePlace K) (x : K) : w x ≤ mulHeight₁ x := by
  classical
  rw [NumberField.mulHeight₁_eq]
  have hfin : 1 ≤ ∏ᶠ v : FinitePlace K, max (v x) 1 := one_le_finprod fun _ ↦ le_max_right ..
  have hw : w x ≤ max (w x) 1 ^ w.mult :=
    (le_max_left _ _).trans (le_self_pow₀ (le_max_right _ _) w.mult_ne_zero)
  have height_bound_prod : max (w x) 1 ^ w.mult ≤ ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
    exact le_mul_of_one_le_right (by positivity)
      (Finset.one_le_prod₀ fun v _ ↦ one_le_pow₀ (le_max_right _ _))
  exact hw.trans (height_bound_prod.trans (le_mul_of_one_le_right (by positivity) hfin))

private lemma norm_embedding_le_mul_height_one_2 {K : Type} [Field K] [NumberField K] (σ : K →ₐ[ℚ] ℂ) (x : K) :
    ‖σ x‖ ≤ mulHeight₁ x :=
  infinite_place_le_mul_height (InfinitePlace.mk σ.toRingHom) x

private lemma rat_mul_height_le (q : ℚ) {n : ℕ} (hn : n ≠ 0) {m : ℤ} (hm : (n : ℚ) * q = m) :
    mulHeight₁ q ≤ n * max 1 |(q : ℝ)| := by
  rw [Rat.mulHeight₁_eq_max]
  have hq : q = (m : ℚ) / n := by
    rw [eq_div_iff (by exact_mod_cast hn), ← hm, mul_comm]
  have hden : (q.den : ℤ) ∣ n := by
    have h := Rat.den_dvd m n
    rwa [Rat.divInt_eq_div, Int.cast_natCast, ← hq] at h
  have h_loc_15074 : (q.den : ℝ) ≤ n := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (by exact_mod_cast hden)
  have hnum : (q.num.natAbs : ℝ) = q.den * |(q : ℝ)| := by
    have hd : (q.den : ℝ) ≠ 0 := by positivity
    have h : (q.num : ℝ) = q.den * (q : ℝ) := by
      rw [Rat.cast_def]; field_simp
    rw [Nat.cast_natAbs, Int.cast_abs, h, abs_mul, Nat.abs_cast]
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  push_cast
  refine max_le ?_ ?_
  · rw [hnum]
    exact mul_le_mul h_loc_15074 (le_max_right _ _) (abs_nonneg _) form_nonneg_of_mem
  · exact h_loc_15074.trans (le_mul_of_one_le_right form_nonneg_of_mem (le_max_left _ _))

private lemma log_height_nat_cast_le_finrank_mul_log {K : Type} [Field K] [NumberField K] (N : ℕ) :
    logHeight₁ (N : K) ≤ finrank ℚ K * log N := by
  have h := logHeight₁_sum_le (K := K) (Finset.range N) (fun _ ↦ (1 : K))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, logHeight₁_one,
    mul_zero, add_zero] at h
  rwa [NumberField.totalWeight_eq_finrank] at h

private lemma log_le_rat_log_height (q : ℚ) {N : ℕ} (hN : N ≤ max q.num.natAbs q.den) :
    log N ≤ logHeight₁ q := by
  rw [Rat.logHeight₁_eq_log_max]
  rcases Nat.eq_zero_or_pos N with h | h
  · rw [h, Nat.cast_zero, log_zero]
    exact log_nonneg (by exact_mod_cast le_max_of_le_right q.den_pos)
  · exact log_le_log (by exact_mod_cast h) (by exact_mod_cast hN)

private lemma log_height_rat_cast_le {K : Type} [Field K] [NumberField K] (q : ℚ) :
    logHeight₁ (q : K) ≤ 2 * finrank ℚ K * logHeight₁ q := by
  have hq : (q : K) = (q.num : K) * (q.den : K)⁻¹ := by
    rw [← div_eq_mul_inv, Rat.cast_def]
  have hnum : logHeight₁ (q.num : K) ≤ finrank ℚ K * log q.num.natAbs := by
    rcases Int.natAbs_eq q.num with h | h
    · conv_lhs => rw [h]
      rw [Int.cast_natCast]
      exact log_height_nat_cast_le_finrank_mul_log _
    · conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast, logHeight₁_neg]
      exact log_height_nat_cast_le_finrank_mul_log _
  have h1 := log_le_rat_log_height q (le_max_left _ _)
  have h2 := log_le_rat_log_height q (le_max_right _ _)
  have hD : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  calc logHeight₁ (q : K) ≤ logHeight₁ (q.num : K) + logHeight₁ ((q.den : K)⁻¹) := by
        rw [hq]; exact logHeight₁_mul_le _ _
    _ ≤ finrank ℚ K * log q.num.natAbs + finrank ℚ K * log q.den := by
        rw [logHeight₁_inv]; exact add_le_add hnum (log_height_nat_cast_le_finrank_mul_log _)
    _ ≤ 2 * finrank ℚ K * logHeight₁ q := by
        nlinarith [mul_le_mul_of_nonneg_left h1 hD, mul_le_mul_of_nonneg_left h2 hD]

private lemma abs_trace_le_finrank_mul_height {K : Type} [Field K] [NumberField K] (β : K) :
    |((Algebra.trace ℚ K β : ℚ) : ℝ)| ≤ finrank ℚ K * mulHeight₁ β := by
  have h := trace_eq_sum_embeddings (K := ℚ) (L := K) (E := ℂ) (x := β)
  rw [← Complex.norm_ratCast, ← eq_ratCast (algebraMap ℚ ℂ), h]
  calc ‖∑ σ : K →ₐ[ℚ] ℂ, σ β‖ ≤ ∑ σ : K →ₐ[ℚ] ℂ, ‖σ β‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : K →ₐ[ℚ] ℂ, mulHeight₁ β := Finset.sum_le_sum fun σ _ ↦ norm_embedding_le_mul_height_one_2 σ β
    _ = finrank ℚ K * mulHeight₁ β := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]

private lemma log_height_trace_le {K : Type} [Field K] [NumberField K] (β : K) :
    logHeight ![(1 : ℚ), Algebra.trace ℚ K β] ≤ 2 * logHeight₁ β + log (finrank ℚ K) := by
  obtain ⟨n, hn, h_le_2403, hint⟩ := NumberField.exists_nat_le_mulHeight₁ β
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_trace (L := ℚ) hint)
  have hm' : (n : ℚ) * Algebra.trace ℚ K β = m := by
    rw [← eq_intCast (algebraMap ℤ ℚ), hm, ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]
  have hD : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast (finrank_pos (R := ℚ) (M := K))
  have hH := one_le_mulHeight₁ β
  have key : mulHeight₁ (Algebra.trace ℚ K β) ≤ finrank ℚ K * mulHeight₁ β ^ 2 := by
    calc mulHeight₁ (Algebra.trace ℚ K β)
        ≤ n * max 1 |((Algebra.trace ℚ K β : ℚ) : ℝ)| := rat_mul_height_le _ hn hm'
      _ ≤ mulHeight₁ β * (finrank ℚ K * mulHeight₁ β) := by
          gcongr
          exact max_le (one_le_mul_of_one_le_of_one_le hD hH) (abs_trace_le_finrank_mul_height β)
      _ = finrank ℚ K * mulHeight₁ β ^ 2 := by ring
  rw [log_height_one_pair_1, logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁]
  calc log (mulHeight₁ (Algebra.trace ℚ K β)) ≤ log (finrank ℚ K * mulHeight₁ β ^ 2) :=
        log_le_log (mulHeight₁_pos _) key
    _ = 2 * log (mulHeight₁ β) + log (finrank ℚ K) := by
        rw [log_mul (by positivity) (by positivity), log_pow]; push_cast; ring

end Rational

section GaloisThetaForms

private lemma esymm_map_mul (c : ℂ) (s : Multiset ℂ) (j : ℕ) :
    (s.map (fun r ↦ c * r)).esymm j = c ^ j * s.esymm j := by
  rw [Multiset.esymm, Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map,
    ← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun t ht ↦ ?_)
  rw [Function.comp_apply, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
    Multiset.map_id', (Multiset.mem_powersetCard.mp ht).2]

private lemma is_integral_esymm (s : Multiset ℂ) (hs : ∀ r ∈ s, IsIntegral ℤ r) (j : ℕ) :
    IsIntegral ℤ (s.esymm j) := by
  rw [← mem_integralClosure_iff]
  refine Subalgebra.multiset_sum_mem _ fun x hx ↦ ?_
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
  refine Subalgebra.multiset_prod_mem _ fun y hy ↦ ?_
  exact hs y (Multiset.mem_of_le (Multiset.mem_powersetCard.mp ht).1 hy)

private lemma norm_multiset_prod_le_1 {H : ℝ} (hH : 0 ≤ H) :
    ∀ t : Multiset ℂ, (∀ r ∈ t, ‖r‖ ≤ H) → ‖t.prod‖ ≤ H ^ Multiset.card t := by
  intro t
  induction t using Multiset.induction_on with
  | empty => intro _; simp
  | cons a t ih =>
    intro h
    rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (h a (by simp)) (ih fun r hr ↦ h r (by simp [hr])) (norm_nonneg _) hH

private lemma elementary_symmetric_norm_bound (s : Multiset ℂ) {H : ℝ} (hH : 0 ≤ H) (hs : ∀ r ∈ s, ‖r‖ ≤ H)
    (j : ℕ) : ‖s.esymm j‖ ≤ (Multiset.card s).choose j * H ^ j := by
  rw [Multiset.esymm]
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  calc ((s.powersetCard j).map (norm ∘ Multiset.prod)).sum
      ≤ ((s.powersetCard j).map fun _ ↦ H ^ j).sum :=
        Multiset.sum_map_le_sum_map _ _ fun t ht ↦ by
          have h := Multiset.mem_powersetCard.mp ht
          simpa [h.2] using norm_multiset_prod_le_1 hH t fun r hr ↦ hs r (Multiset.mem_of_le h.1 hr)
    _ = (Multiset.card s).choose j * H ^ j := by
        rw [Multiset.map_const', Multiset.sum_replicate, Multiset.card_powersetCard,
          nsmul_eq_mul]

variable {L : Type} [Field L] [NumberField L]

private lemma exists_embedding_of_minpoly_root_1 (pb : PowerBasis ℚ L) {r : ℂ}
    (hr : r ∈ ((minpoly ℚ pb.gen).map (algebraMap ℚ ℂ)).roots) :
    ∃ σ : L →ₐ[ℚ] ℂ, σ pb.gen = r := by
  rw [mem_roots_map (minpoly.ne_zero pb.isIntegral_gen)] at hr
  exact ⟨pb.lift r (by rwa [aeval_def]), pb.lift_gen _ _⟩

private lemma log_height_minpoly_coeff_le (pb : PowerBasis ℚ L) (k : ℕ) :
    logHeight₁ ((minpoly ℚ pb.gen).coeff k) ≤
      2 * finrank ℚ L * logHeight₁ pb.gen + finrank ℚ L * log 2 := by
  set f := minpoly ℚ pb.gen with hf
  set D := finrank ℚ L with hD
  have h_loc_4093 : f.natDegree = D := by rw [hD, pb.finrank, pb.natDegree_minpoly]
  have h_ne_zero_1249 := zero_le_logHeight₁ pb.gen
  have h_loc_5194 : 0 ≤ log 2 := log_nonneg one_le_two
  by_cases hk : k ≤ D
  swap
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), logHeight₁_zero]
    positivity
  obtain ⟨n, hn, h_le_2403, hint⟩ := NumberField.exists_nat_le_mulHeight₁ pb.gen
  set H := mulHeight₁ pb.gen with h_arg_11003
  have hH : 1 ≤ H := one_le_mulHeight₁ _
  set p := f.map (algebraMap ℚ ℂ) with hp
  have projection_intertwines_matrix : p.Monic := (minpoly.monic pb.isIntegral_gen).map _
  have h_loc_2611 : p.natDegree = D := by rw [hp, natDegree_map, h_loc_4093]
  have hcard : Multiset.card p.roots = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hcoeff : algebraMap ℚ ℂ (f.coeff k) = (-1) ^ (D - k) * p.roots.esymm (D - k) := by
    rw [← coeff_map, ← hp, coeff_eq_esymm_roots_of_card hcard (h_loc_2611 ▸ hk), projection_intertwines_matrix.leadingCoeff,
      h_loc_2611, one_mul]
  have scaled_root_bound : ∀ r ∈ p.roots, ‖r‖ ≤ H ∧ IsIntegral ℤ ((n : ℂ) * r) := by
    intro r hr
    obtain ⟨σ, hσ⟩ := exists_embedding_of_minpoly_root_1 pb hr
    refine ⟨hσ ▸ norm_embedding_le_mul_height_one_2 σ pb.gen, ?_⟩
    have := hint.map (σ.restrictScalars ℤ)
    rwa [AlgHom.restrictScalars_apply, map_mul, map_natCast, hσ] at this
  have hint' : IsIntegral ℤ (algebraMap ℚ ℂ (((n ^ (D - k) : ℕ) : ℚ) * f.coeff k)) := by
    rw [map_mul, hcoeff, map_natCast, Nat.cast_pow, mul_left_comm, ← esymm_map_mul]
    refine IsIntegral.mul (IsIntegral.pow isIntegral_one.neg _) (is_integral_esymm _ ?_ _)
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    exact (scaled_root_bound r hr).2
  have h_loc_23450 := (isIntegral_algHom_iff ((Algebra.ofId ℚ ℂ).restrictScalars ℤ)
    (algebraMap ℚ ℂ).injective).mp hint'
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp h_loc_23450
  have habs : |((f.coeff k : ℚ) : ℝ)| ≤ 2 ^ D * H ^ D := by
    rw [← Complex.norm_ratCast, ← eq_ratCast (algebraMap ℚ ℂ), hcoeff, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul]
    refine (elementary_symmetric_norm_bound _ (by linarith) (fun r hr ↦ (scaled_root_bound r hr).1) _).trans ?_
    rw [hcard, h_loc_2611]
    gcongr
    · exact_mod_cast Nat.choose_le_two_pow _ _
    · omega
  have hmul : mulHeight₁ (f.coeff k) ≤ H ^ D * (2 ^ D * H ^ D) := by
    refine (rat_mul_height_le (f.coeff k) (n := n ^ (D - k)) (pow_ne_zero _ hn) (m := m)
      (by rw [← eq_intCast (algebraMap ℤ ℚ), hm])).trans ?_
    · push_cast
      gcongr
      · exact (pow_le_pow_left₀ (by positivity) h_le_2403 _).trans (pow_le_pow_right₀ hH (by omega))
      · exact max_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ hH))
          habs
  rw [logHeight₁_eq_log_mulHeight₁]
  calc log (mulHeight₁ (f.coeff k)) ≤ log (H ^ D * (2 ^ D * H ^ D)) :=
        log_le_log (mulHeight₁_pos _) hmul
    _ = 2 * D * log H + D * log 2 := by
        rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
          log_pow, log_pow]
        ring

end GaloisThetaForms

section affine_ratio_cover_point_coordinates

variable {L : Type} [Field L] [NumberField L]

private lemma log_height_minpoly_div_coeff_le (pb : PowerBasis ℚ L) {A : ℝ}
    (hA : ∀ k, logHeight₁ (algebraMap ℚ L ((minpoly ℚ pb.gen).coeff k)) ≤ A) (m : ℕ) :
    ∀ i, finrank ℚ L ≤ i + m → logHeight₁ ((minpolyDiv ℚ pb.gen).coeff i) ≤
      m * (finrank ℚ L * log 2 + A + logHeight₁ pb.gen) := by
  induction m with
  | zero =>
    intro i hi
    have h := natDegree_minpolyDiv_lt (R := ℚ) pb.isIntegral_gen
    rw [pb.natDegree_minpoly, ← pb.finrank] at h
    rw [coeff_eq_zero_of_natDegree_lt (by omega), logHeight₁_zero]
    simp
  | succ m ih =>
    intro i hi
    rw [coeff_minpolyDiv]
    have h1 := logHeight₁_add_le (algebraMap ℚ L ((minpoly ℚ pb.gen).coeff (i + 1)))
      ((minpolyDiv ℚ pb.gen).coeff (i + 1) * pb.gen)
    have h2 := logHeight₁_mul_le ((minpolyDiv ℚ pb.gen).coeff (i + 1)) pb.gen
    have h3 := ih (i + 1) (by omega)
    have h4 := hA (i + 1)
    rw [NumberField.totalWeight_eq_finrank] at h1
    calc _ ≤ finrank ℚ L * log 2 + A + (m * (finrank ℚ L * log 2 + A + logHeight₁ pb.gen) +
          logHeight₁ pb.gen) := by linarith
      _ = ((m + 1 : ℕ) : ℝ) * (finrank ℚ L * log 2 + A + logHeight₁ pb.gen) := by
          push_cast; ring

private lemma generator_log_norm_bound (pb : PowerBasis ℚ L) {B : ℝ}
    (hB : ∀ i, logHeight₁ ((minpolyDiv ℚ pb.gen).coeff i) ≤ B) :
    logHeight₁ (aeval pb.gen (derivative (minpoly ℚ pb.gen))) ≤
      finrank ℚ L * log (finrank ℚ L) + finrank ℚ L * (B + finrank ℚ L * logHeight₁ pb.gen) := by
  have h := natDegree_minpolyDiv_lt (R := ℚ) pb.isIntegral_gen
  rw [pb.natDegree_minpoly, ← pb.finrank] at h
  rw [← eval_minpolyDiv_self, eval_eq_sum_range' h]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [NumberField.totalWeight_eq_finrank, Finset.card_range]
  gcongr
  calc ∑ i ∈ Finset.range (finrank ℚ L), logHeight₁ ((minpolyDiv ℚ pb.gen).coeff i * pb.gen ^ i)
      ≤ ∑ _i ∈ Finset.range (finrank ℚ L), (B + finrank ℚ L * logHeight₁ pb.gen) := by
        refine Finset.sum_le_sum fun i hi ↦ (logHeight₁_mul_le _ _).trans (add_le_add (hB i) ?_)
        rw [logHeight₁_pow]
        gcongr
        exact_mod_cast (Finset.mem_range.mp hi).le
    _ = finrank ℚ L * (B + finrank ℚ L * logHeight₁ pb.gen) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma basis_coeff_eq_trace (pb : PowerBasis ℚ L) (α : L) (i : Fin pb.dim) :
    pb.basis.repr α i = Algebra.trace ℚ L (α * ((minpolyDiv ℚ pb.gen).coeff i /
      aeval pb.gen (derivative (minpoly ℚ pb.gen)))) := by
  have h := Basis.traceDual_repr_apply pb.basis.traceDual α i
  rwa [Basis.traceDual_traceDual, Algebra.traceForm_apply, Basis.traceDual_powerBasis_eq] at h

end affine_ratio_cover_point_coordinates

section Arithmetic

private lemma trace_height_estimate {D E X Y : ℝ} (hD0 : 0 ≤ D) (hDE : D ≤ E) (number_field_polynomial_4 : 1 ≤ E)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    2 * (Y + (D * (D * log 2 + 2 * D * (2 * D * X + D * log 2) + X) +
      (D * log D + D * (D * (D * log 2 + 2 * D * (2 * D * X + D * log 2) + X) + D * X)))) +
      log D ≤ 39 * E ^ 4 * (X + Y + 1) := by
  have exc_100 : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_loc_11107 : 0 ≤ log 2 := log_nonneg one_le_two
  have h_le_8600 : log D ≤ E := (log_le_self hD0).trans hDE
  have h_le_964 : D * log D ≤ E * E :=
    (mul_le_mul_of_nonneg_left (log_le_self hD0) hD0).trans (mul_le_mul hDE hDE hD0 (by linarith))
  set T := X + Y + 1 with hT
  have pol_110 : 1 ≤ T := by linarith
  have h_loc_1940 : 0 ≤ E := by linarith
  have double_block_equiv_1 : E ≤ E ^ 2 := by nlinarith
  have specialize_rename_eq_aeval : E ^ 2 ≤ E ^ 3 := by nlinarith
  have submodule_criterion_eq : E ^ 3 ≤ E ^ 4 := by nlinarith
  have hDX : D * X ≤ E * T := mul_le_mul hDE (by linarith) hX h_loc_1940
  have h_loc_19869 : D * log 2 ≤ E * T := mul_le_mul hDE (by linarith) h_loc_11107 h_loc_1940
  have hA : 2 * D * (2 * D * X + D * log 2) ≤ 6 * E ^ 2 * T := by
    have hi : 2 * D * X + D * log 2 ≤ 3 * E * T := by linarith
    have mul_vec_mem_kernel : 0 ≤ 2 * D * X + D * log 2 := by positivity
    nlinarith [mul_le_mul hDE hi mul_vec_mem_kernel h_loc_1940]
  have hB : D * (D * log 2 + 2 * D * (2 * D * X + D * log 2) + X) ≤ 8 * E ^ 3 * T := by
    have hi : D * log 2 + 2 * D * (2 * D * X + D * log 2) + X ≤ 8 * E ^ 2 * T := by
      nlinarith [mul_le_mul_of_nonneg_right double_block_equiv_1 (by linarith : (0 : ℝ) ≤ T),
        mul_le_mul_of_nonneg_left pol_110 (by positivity : (0 : ℝ) ≤ E ^ 2)]
    have mul_vec_mem_kernel : 0 ≤ D * log 2 + 2 * D * (2 * D * X + D * log 2) + X := by positivity
    nlinarith [mul_le_mul hDE hi mul_vec_mem_kernel h_loc_1940]
  have hF : D * log D + D * (D * (D * log 2 + 2 * D * (2 * D * X + D * log 2) + X) + D * X) ≤
      17 * E ^ 4 * T := by
    have hi : D * (D * log 2 + 2 * D * (2 * D * X + D * log 2) + X) + D * X ≤
        9 * E ^ 3 * T := by
      nlinarith [mul_le_mul_of_nonneg_right double_block_equiv_1 (by linarith : (0 : ℝ) ≤ T),
        mul_le_mul_of_nonneg_right specialize_rename_eq_aeval (by linarith : (0 : ℝ) ≤ T)]
    have mul_vec_mem_kernel : 0 ≤ D * (D * log 2 + 2 * D * (2 * D * X + D * log 2) + X) + D * X := by
      positivity
    have h1 := mul_le_mul hDE hi mul_vec_mem_kernel h_loc_1940
    nlinarith [mul_le_mul_of_nonneg_right double_block_equiv_1 (by linarith : (0 : ℝ) ≤ T),
      mul_le_mul_of_nonneg_right specialize_rename_eq_aeval (by linarith : (0 : ℝ) ≤ T),
      mul_le_mul_of_nonneg_right submodule_criterion_eq (by linarith : (0 : ℝ) ≤ T),
      mul_le_mul_of_nonneg_left pol_110 (by positivity : (0 : ℝ) ≤ E ^ 4)]
  nlinarith [mul_le_mul_of_nonneg_right double_block_equiv_1 (by linarith : (0 : ℝ) ≤ T),
    mul_le_mul_of_nonneg_right specialize_rename_eq_aeval (by linarith : (0 : ℝ) ≤ T),
    mul_le_mul_of_nonneg_right submodule_criterion_eq (by linarith : (0 : ℝ) ≤ T),
    mul_le_mul_of_nonneg_left pol_110 (by positivity : (0 : ℝ) ≤ E ^ 4)]

end Arithmetic

private def shifted_linear_quartic_bound (N : ℕ) : ℕ :=
  3 * (N + 1) + 39 * ((N + 1) * (N + 1) * (N + 1) * (N + 1))

private lemma computable_quartic_bound : Computable shifted_linear_quartic_bound := by
  have h1 : Primrec fun N : ℕ ↦ N + 1 := Primrec.nat_add.comp Primrec.id (Primrec.const 1)
  have h4 : Primrec fun N : ℕ ↦ (N + 1) * (N + 1) * (N + 1) * (N + 1) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp h1 h1) h1) h1
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) h1)
    (Primrec.nat_mul.comp (Primrec.const 39) h4)).to_comp

private lemma quartic_bound_cast (N : ℕ) :
    (shifted_linear_quartic_bound N : ℝ) = 3 * ((N : ℝ) + 1) + 39 * ((N : ℝ) + 1) ^ 4 := by
  unfold shifted_linear_quartic_bound
  push_cast
  ring

private lemma quartic_bound_spec : uniform_norm_growth shifted_linear_quartic_bound := by
  intro N d h_le_4383 L _ _ h_loc_13903 θ hθ
  rw [quartic_bound_cast]
  simp only [log_height_one_pair_1]
  have hDE : (finrank ℚ L : ℝ) ≤ (N : ℝ) + 1 := by
    have : (finrank ℚ L : ℝ) ≤ N := by exact_mod_cast h_loc_13903.trans h_le_4383
    linarith
  have number_field_polynomial_4 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hD0 : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have exc_100 : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_loc_11107 : 0 ≤ log 2 := log_nonneg one_le_two
  have h_loc_24386 := zero_le_logHeight₁ θ
  have submodule_criterion_eq : (0 : ℝ) ≤ 39 * ((N : ℝ) + 1) ^ 4 := by positivity
  have hadj : Algebra.adjoin ℚ {θ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic θ), hθ, IntermediateField.top_toSubalgebra]
  let pb := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral θ) hadj
  have hg : pb.gen = θ := rfl
  have h_loc_16179 : ∀ k, logHeight₁ ((minpoly ℚ θ).coeff k) ≤
      2 * finrank ℚ L * logHeight₁ θ + finrank ℚ L * log 2 := fun k ↦ by
    simpa only [hg] using log_height_minpoly_coeff_le pb k
  refine ⟨fun k ↦ ?_, fun α ↦ ?_⟩
  · refine (h_loc_16179 k).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hDE h_loc_24386, mul_le_mul hDE exc_100 h_loc_11107 (by linarith),
      mul_nonneg submodule_criterion_eq (by linarith : (0 : ℝ) ≤ logHeight₁ θ + 1)]
  have h_mem_1528 := zero_le_logHeight₁ α
  have hdim : finrank ℚ L = pb.dim := pb.finrank
  have hA : ∀ k, logHeight₁ (algebraMap ℚ L ((minpoly ℚ pb.gen).coeff k)) ≤
      2 * finrank ℚ L * (2 * finrank ℚ L * logHeight₁ θ + finrank ℚ L * log 2) := by
    intro k
    rw [eq_ratCast, hg]
    refine (log_height_rat_cast_le _).trans ?_
    gcongr
    exact h_loc_16179 k
  have hB : ∀ i, logHeight₁ ((minpolyDiv ℚ pb.gen).coeff i) ≤
      finrank ℚ L * (finrank ℚ L * log 2 +
        2 * finrank ℚ L * (2 * finrank ℚ L * logHeight₁ θ + finrank ℚ L * log 2) +
          logHeight₁ θ) := fun i ↦ by
    simpa only [hg] using log_height_minpoly_div_coeff_le pb hA (finrank ℚ L) i (by omega)
  have hF := generator_log_norm_bound pb hB
  rw [hg] at hF
  refine ⟨fun k ↦ pb.basis.repr α (Fin.cast hdim k), ?_, fun k ↦ ?_⟩
  · conv_lhs => rw [← pb.basis.sum_repr α]
    rw [← (finCongr hdim).sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerBasis.coe_basis, Algebra.smul_def, eq_ratCast]
    simp [hg]
  · change logHeight₁ (pb.basis.repr α (Fin.cast hdim k)) ≤ _
    rw [basis_coeff_eq_trace]
    have ht := log_height_trace_le (α * ((minpolyDiv ℚ pb.gen).coeff (Fin.cast hdim k) /
      aeval pb.gen (derivative (minpoly ℚ pb.gen))))
    rw [log_height_one_pair_1] at ht
    refine ht.trans ?_
    have hmul := logHeight₁_mul_le α ((minpolyDiv ℚ pb.gen).coeff (Fin.cast hdim k) /
      aeval pb.gen (derivative (minpoly ℚ pb.gen)))
    have height_ratio_le := logHeight₁_mul_le ((minpolyDiv ℚ pb.gen).coeff (Fin.cast hdim k))
      (aeval pb.gen (derivative (minpoly ℚ pb.gen)))⁻¹
    rw [logHeight₁_inv, ← div_eq_mul_inv, hg] at height_ratio_le
    rw [hg] at hmul
    have h_le_3745 := hB (Fin.cast hdim k)
    rw [hg] at h_le_3745
    have key := trace_height_estimate (D := finrank ℚ L) (X := logHeight₁ θ) (Y := logHeight₁ α)
      hD0 hDE number_field_polynomial_4 h_loc_24386 h_mem_1528
    rw [hg]
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * ((N : ℝ) + 1))
      (by linarith : (0 : ℝ) ≤ logHeight₁ θ + logHeight₁ α + 1)]

theorem dedekind_field_condition_of_quartic_bound : computable_uniform_norm_growth :=
  ⟨shifted_linear_quartic_bound, computable_quartic_bound, quartic_bound_spec⟩

end w_arith.AbelianHeights_1
