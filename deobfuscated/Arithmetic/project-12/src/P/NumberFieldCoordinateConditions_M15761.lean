import P.EtaleSolutionProductRatio_M67850

noncomputable section

namespace w_arith.PolyValuations

open Classical

namespace prime_field_continuity

def BoundedProductRing (p : ℕ) [Fact p.Prime] (ζ : PadicAlgCl p) : Subring (PadicAlgCl p) :=
  Subring.closure (insert ζ (algebraMap ℚ_[p] (PadicAlgCl p) '' {b | ‖b‖ ≤ 1}))

def Num_100 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (l : PadicAlgCl p → PadicAlgCl p) : Prop :=
  (∀ a ∈ F, ∀ b ∈ F, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : PadicAlgCl p)‖) ∧
  (∀ a ∈ F, ∀ b ∈ F,
    ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : PadicAlgCl p)‖ ∧
  ∀ b : ℚ_[p], ‖b‖ = 1 → ‖l (algebraMap ℚ_[p] (PadicAlgCl p) b)‖ ≤ ‖(p : PadicAlgCl p)‖

def Frame (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p)) (e m : ℕ)
    (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p)) : Prop :=
  0 < e ∧ 0 < m ∧ ¬ p ∣ m ∧ ζ ^ m = 1 ∧ ζ ∈ F ∧ π ∈ F ∧
  (∀ k, u.coeff k ∈ BoundedProductRing p ζ) ∧ u.natDegree < e ∧
  π ^ e = (p : PadicAlgCl p) * u.eval π ∧ ‖u.eval π‖ = 1 ∧
  (∀ x ∈ F, ‖x‖ ≤ 1 →
    ∃ U : Polynomial (PadicAlgCl p), (∀ k, U.coeff k ∈ BoundedProductRing p ζ) ∧ x = U.eval π) ∧
  (∀ G : Polynomial (PadicAlgCl p), (∀ k, G.coeff k ∈ BoundedProductRing p ζ) → G.eval π = 0 →
    ∃ S : Polynomial (PadicAlgCl p), (∀ k, S.coeff k ∈ BoundedProductRing p ζ) ∧
      G = (Polynomial.X ^ e - Polynomial.C (p : PadicAlgCl p) * u) * S) ∧
  ∀ x ∈ F, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n

theorem exists_algebraic_adjoin_mem (p : ℕ) [Fact p.Prime] (x : PadicAlgCl p) :
    ∃ y : PadicAlgCl p, IsAlgebraic ℚ y ∧ x ∈ IntermediateField.adjoin ℚ_[p] {y} := by
  have : IsKrasner ℚ_[p] (PadicAlgCl p) := IsKrasner.of_completeSpace ℚ_[p] (PadicAlgCl p)
  have hxi : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have h_monic_1 : (minpoly ℚ_[p] x).Monic := minpoly.monic hxi
  have h_loc_16470 : (minpoly ℚ_[p] x).aeval x = 0 := minpoly.aeval ℚ_[p] x
  have h_ne_zero_477 : (minpoly ℚ_[p] x).natDegree ≠ 0 := (minpoly.natDegree_pos hxi).ne'
  let S : Finset (PadicAlgCl p) :=
    {z ∈ ((minpoly ℚ_[p] x).rootSet (PadicAlgCl p)).toFinset | z ≠ x}
  let δ : ℝ := if hS : S.Nonempty then Finset.min' (S.image fun z => ‖x - z‖)
      (Finset.image_nonempty.mpr hS) else 1
  have norm_sub_le : ∀ x' : PadicAlgCl p, IsConjRoot ℚ_[p] x x' → x ≠ x' → δ ≤ ‖x - x'‖ := by
    intro x' conj ne
    by_cases hS : S.Nonempty <;> simp only [hS, ↓reduceDIte, δ]
    · apply Finset.min'_le (S.image fun z => ‖x - z‖) (‖x - x'‖)
      apply Finset.mem_image_of_mem
      simp only [Finset.mem_filter, Set.mem_toFinset, S]
      rw [← isConjRoot_iff_mem_minpoly_rootSet hxi]
      exact ⟨conj, ne.symm⟩
    · simp only [ne_eq, Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff,
        Set.mem_toFinset, not_not, S] at hS
      rw [isConjRoot_iff_mem_minpoly_rootSet hxi] at conj
      exact (ne (hS conj).symm).elim
  have δpos : δ > 0 := by
    by_cases hS : S.Nonempty <;> simp only [hS, ↓reduceDIte, δ]
    · simp only [gt_iff_lt, Finset.lt_min'_iff, Finset.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      rintro a' ha'
      simp only [Finset.mem_filter, Set.mem_toFinset, S] at ha'
      rw [norm_pos_iff, sub_ne_zero]
      exact ha'.2.symm
    · linarith
  have hε : (δ / (max ‖x‖ 1)) ^ (minpoly ℚ_[p] x).natDegree
      / ((minpoly ℚ_[p] x).natDegree + 1) > 0 := by positivity
  obtain ⟨g, gmon, flag_functional, h_arg_3237⟩ :=
    Polynomial.exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt (K := ℚ)
      (Padic.denseRange_ratCast p) h_monic_1 hε
  obtain ⟨b, hb, hab⟩ := Polynomial.exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt
      (L := PadicAlgCl p) hε h_loc_16470 h_monic_1 (gmon.map _)
      (by rw [Polynomial.natDegree_map]; exact flag_functional.symm) h_arg_3237 (IsAlgClosed.splits _)
  have hab : ‖x - b‖ < δ := by
    rw [← Real.rpow_natCast, ← mul_comm_div, div_self, one_mul,
        ← Real.rpow_mul (div_pos δpos (by positivity)).le, mul_inv_cancel₀] at hab
    · simpa [mul_assoc, div_mul_cancel₀ _ (by positivity : (max ‖x‖ 1) > 0).ne'] using hab
    · simp [h_ne_zero_477]
    · positivity
  refine ⟨b, ⟨g, gmon.ne_zero, ?_⟩, ?_⟩
  · have h := (Polynomial.mem_aroots'.mp hb).2
    rwa [Polynomial.aeval_map_algebraMap] at h
  · exact IsKrasner.krasner (minpoly.irreducible hxi).separable (IsAlgClosed.splits _)
      (Algebra.IsIntegral.isIntegral b) fun x' h1 h2 => lt_of_lt_of_le hab (norm_sub_le x' h1 h2)

theorem exists_exhaustion_by_finite_extensions (p : ℕ) [Fact p.Prime] :
    ∃ Fs : ℕ → IntermediateField ℚ_[p] (PadicAlgCl p), Monotone Fs ∧
      (∀ n, FiniteDimensional ℚ_[p] (Fs n)) ∧ ∀ x, ∃ n, x ∈ Fs n := by
  obtain ⟨e, he⟩ := (Algebraic.countable ℚ (PadicAlgCl p)).exists_eq_range
    ⟨0, isAlgebraic_zero⟩
  refine ⟨fun n => IntermediateField.adjoin ℚ_[p] (e '' Set.Iic n), ?_, ?_, ?_⟩
  · intro m n hmn
    exact IntermediateField.adjoin.mono _ _ _ (Set.image_mono (Set.Iic_subset_Iic.mpr hmn))
  · intro n
    have : Finite (e '' Set.Iic n) := ((Set.finite_Iic n).image e).to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  · intro x
    obtain ⟨y, hy, hxy⟩ := exists_algebraic_adjoin_mem p x
    have hy' : y ∈ Set.range e := he ▸ hy
    obtain ⟨n, rfl⟩ := hy'
    refine ⟨n, IntermediateField.adjoin.mono _ _ _ ?_ hxy⟩
    exact Set.singleton_subset_iff.mpr ⟨n, Set.mem_Iic.mpr le_rfl, rfl⟩

theorem norm_pow_finrank_eq_prime_zpow (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] (x : PadicAlgCl p) (hx : x ∈ F) (hx0 : x ≠ 0) :
    ∃ k : ℤ, ‖x‖ ^ Module.finrank ℚ_[p] F = (p : ℝ) ^ (-k) := by
  set y : F := ⟨x, hx⟩
  have hyi : IsIntegral ℚ_[p] y := Algebra.IsIntegral.isIntegral y
  have hdvd := minpoly.degree_dvd hyi
  rw [IntermediateField.minpoly_eq] at hdvd
  obtain ⟨c, hc⟩ := hdvd
  have hxi : IsIntegral ℚ_[p] x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hd : 0 < (minpoly ℚ_[p] x).natDegree := minpoly.natDegree_pos hxi
  have h1 : ‖x‖ = ‖(minpoly ℚ_[p] x).coeff 0‖ ^ (1 / ((minpoly ℚ_[p] x).natDegree : ℝ)) := by
    rw [← PadicAlgCl.spectralNorm_eq]
    exact spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow ℚ_[p] (PadicAlgCl p) x
  have h2 : ‖x‖ ^ (minpoly ℚ_[p] x).natDegree = ‖(minpoly ℚ_[p] x).coeff 0‖ := by
    rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    have : (1 / ((minpoly ℚ_[p] x).natDegree : ℝ)) * ((minpoly ℚ_[p] x).natDegree : ℝ) = 1 := by
      field_simp
    rw [this, Real.rpow_one]
  have hc0 : (minpoly ℚ_[p] x).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hxi hx0
  refine ⟨((minpoly ℚ_[p] x).coeff 0).valuation * c, ?_⟩
  rw [hc, pow_mul, h2, Padic.norm_eq_zpow_neg_valuation hc0, ← zpow_natCast, ← zpow_mul]
  congr 1
  ring

theorem norm_exponent_division (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (D : ℕ) (x y : PadicAlgCl p) (hx : x ∈ F) (hy : y ∈ F) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (a b q : ℤ) (ha : ‖x‖ ^ D = (p : ℝ) ^ (-a)) (hb : ‖y‖ ^ D = (p : ℝ) ^ (-b)) :
    x * y ^ q ∈ F ∧ x * y ^ q ≠ 0 ∧ ‖x * y ^ q‖ ^ D = (p : ℝ) ^ (-(a + b * q)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨F.mul_mem hx (zpow_mem hy q), mul_ne_zero hx0 (zpow_ne_zero q hy0), ?_⟩
  rw [norm_mul, norm_zpow, mul_pow, ha, ← zpow_natCast, ← zpow_mul, mul_comm _ (D : ℤ),
    zpow_mul, zpow_natCast, hb, ← zpow_mul, ← zpow_add₀ hp0]
  congr 1
  ring

theorem exists_uniformizer_1 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] :
    ∃ π ∈ F, ∃ e : ℕ, 0 < e ∧ ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖ ∧
      ∀ x ∈ F, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  set D := Module.finrank ℚ_[p] F with h_arg_1973
  have hD : 0 < D := Module.finrank_pos
  have h_loc_17082 : (p : PadicAlgCl p) ∈ F := IntermediateField.natCast_mem F p
  have hpne : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p))]
    exact (PadicAlgCl.norm_extends p (p : ℚ_[p])).trans Padic.norm_p
  have h_loc_2611 : ‖(p : PadicAlgCl p)‖ ^ D = (p : ℝ) ^ (-(D : ℤ)) := by
    rw [hpn, inv_pow, zpow_neg, zpow_natCast]
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ x ∈ F, x ≠ 0 ∧ ‖x‖ ^ D = (p : ℝ) ^ (-(n : ℤ)) :=
    ⟨D, hD, _, h_loc_17082, hpne, h_loc_2611⟩
  set g := Nat.find hex with h_arg_11927
  obtain ⟨hg0, π, h_mem_690, uniformizer_ne_zero_1, h_mem_1559⟩ := Nat.find_spec hex
  have height_ratio_le : ∀ x ∈ F, x ≠ 0 → ∀ k : ℤ, ‖x‖ ^ D = (p : ℝ) ^ (-k) → ∃ n : ℤ, k = g * n := by
    intro x hx hx0 k hk
    obtain ⟨hm, hm0, h_le_3673⟩ := norm_exponent_division p F D x π hx h_mem_690 hx0 uniformizer_ne_zero_1 k g (-(k / g)) hk h_mem_1559
    have hg : (g : ℤ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hr : k + g * -(k / g) = k % g := by rw [Int.emod_def]; ring
    rw [hr] at h_le_3673
    have hr0 : 0 ≤ k % g := Int.emod_nonneg k hg
    have h_loc_21209 : k % g < g := Int.emod_lt_of_pos k (by exact_mod_cast hg0)
    by_cases hz : k % g = 0
    · have h_lt_130 := Int.mul_ediv_add_emod k g
      exact ⟨k / g, by linarith⟩
    · exfalso
      have hpos : 0 < (k % g).toNat := by omega
      have hlt : (k % g).toNat < g := by omega
      refine Nat.find_min hex hlt ⟨hpos, _, hm, hm0, ?_⟩
      rw [Int.toNat_of_nonneg hr0]
      exact h_le_3673
  obtain ⟨e, he⟩ := height_ratio_le _ h_loc_17082 hpne D h_loc_2611
  have he0 : 0 < e := by
    have : (0 : ℤ) < g * e := by rw [← he]; exact_mod_cast hD
    exact pos_of_mul_pos_right this (by exact_mod_cast hg0.le)
  have h_loc_10858 : 0 < ‖π‖ := norm_pos_iff.mpr uniformizer_ne_zero_1
  refine ⟨π, h_mem_690, e.toNat, by omega, ?_, ?_⟩
  · refine (pow_left_inj₀ (by positivity) (norm_nonneg _) hD.ne').mp ?_
    rw [h_loc_2611, ← pow_mul, mul_comm, pow_mul, h_mem_1559, ← zpow_natCast, ← zpow_mul,
      Int.toNat_of_nonneg he0.le, he]
    congr 1
    ring
  · intro x hx hx0
    obtain ⟨k, hk⟩ := norm_pow_finrank_eq_prime_zpow p F x hx hx0
    obtain ⟨n, hn⟩ := height_ratio_le x hx hx0 k hk
    refine ⟨n, (pow_left_inj₀ (norm_nonneg _) (zpow_nonneg (norm_nonneg _) n) hD.ne').mp ?_⟩
    rw [hk, ← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul,
      zpow_natCast, h_mem_1559, ← zpow_mul, hn]
    congr 1
    ring

theorem norm_padic_algebra_map {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) :
    ‖algebraMap ℚ_[p] (PadicAlgCl p) x‖ = ‖x‖ :=
  PadicAlgCl.norm_extends p x

theorem norm_prime_eq_inv (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_padic_algebra_map, Padic.norm_p]

theorem padic_alg_cl_norm_prime_lt_one (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [norm_prime_eq_inv]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem norm_prime_pos_1 (p : ℕ) [Fact p.Prime] : 0 < ‖(p : PadicAlgCl p)‖ := by
  rw [norm_prime_eq_inv]
  exact inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)

theorem norm_nat_cast_eq_one_of_not_dvd {p : ℕ} [Fact p.Prime] (n : ℕ) (h : ¬ p ∣ n) :
    ‖(n : PadicAlgCl p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_padic_algebra_map]
  exact Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr h)

theorem norm_nat_cast_le_of_dvd {p : ℕ} [Fact p.Prime] (n : ℕ) (h : p ∣ n) :
    ‖(n : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ c)

theorem norm_root_of_unity_1 {p : ℕ} [Fact p.Prime] (η : PadicAlgCl p) (m : ℕ) (hm : 0 < m)
    (hη : η ^ m = 1) : ‖η‖ = 1 := by
  have h : ‖η‖ ^ m = 1 := by rw [← norm_pow, hη, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp h

theorem norm_pow_sub_one_le_1 {p : ℕ} [Fact p.Prime] (x : PadicAlgCl p) (hx : ‖x‖ ≤ 1) (k : ℕ) :
    ‖x ^ k - 1‖ ≤ ‖x - 1‖ := by
  rw [← mul_geom_sum, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hx

theorem norm_root_sub_one_eq_one {p : ℕ} [Fact p.Prime] (η : PadicAlgCl p) (m : ℕ) (projection_intertwines_matrix : ¬ p ∣ m)
    (hη : η ^ m = 1) (eva_108 : η ≠ 1) : ‖η - 1‖ = 1 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact projection_intertwines_matrix (dvd_zero p))
  have h1 : ‖η‖ = 1 := norm_root_of_unity_1 η m hm hη
  have hle : ‖η - 1‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [h1, norm_neg, norm_one, max_self]
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have hs : (∑ i ∈ Finset.range m, η ^ i) = 0 := by
    have h := geom_sum_mul η m
    rw [hη, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr eva_108)
  have h_loc_21093 : (m : PadicAlgCl p) = ∑ i ∈ Finset.range m, (1 - η ^ i) := by
    rw [Finset.sum_sub_distrib, hs, sub_zero]
    simp
  have hlt' : ‖(m : PadicAlgCl p)‖ < 1 := by
    rw [h_loc_21093]
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (η - 1))
      fun i _ => ?_).trans_lt hlt
    rw [norm_sub_rev]
    exact norm_pow_sub_one_le_1 η h1.le i
  rw [norm_nat_cast_eq_one_of_not_dvd m projection_intertwines_matrix] at hlt'
  exact lt_irrefl _ hlt'

theorem norm_prime_pow_sub_le {p : ℕ} [Fact p.Prime] (a b : PadicAlgCl p) (hb : ‖b‖ ≤ 1) (t : ℝ)
    (ht : ‖a - b‖ ≤ t) (mem_base_of_mem_dvr_localizations : t ≤ 1) :
    ‖a ^ p - b ^ p‖ ≤ max (‖(p : PadicAlgCl p)‖ * t) (t ^ p) := by
  have hp := (Fact.out : p.Prime)
  have exc_101 : 0 ≤ t := (norm_nonneg _).trans ht
  have key : a ^ p - b ^ p = ∑ i ∈ Finset.range p,
      (a - b) ^ (i + 1) * b ^ (p - (i + 1)) * (p.choose (i + 1) : PadicAlgCl p) := by
    have h := add_pow (a - b) b p
    rw [sub_add_cancel] at h
    rw [h, Finset.sum_range_succ']
    simp
  rw [key]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (le_max_of_le_right (pow_nonneg exc_101 p)) fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have polynomial_estimate_of_embedding_weights : ‖b‖ ^ (p - (i + 1)) ≤ 1 := pow_le_one₀ (norm_nonneg _) hb
  rcases Nat.lt_or_ge (i + 1) p with hlt | has_independent_restrictions
  · refine le_max_of_le_left ?_
    have h1 : ‖a - b‖ ^ (i + 1) ≤ t :=
      (pow_le_of_le_one (norm_nonneg _) (ht.trans mem_base_of_mem_dvr_localizations) (Nat.succ_ne_zero i)).trans ht
    have h2 : ‖((p.choose (i + 1) : ℕ) : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ :=
      norm_nat_cast_le_of_dvd _ (hp.dvd_choose_self (Nat.succ_ne_zero i) hlt)
    calc ‖a - b‖ ^ (i + 1) * ‖b‖ ^ (p - (i + 1)) * ‖((p.choose (i + 1) : ℕ) : PadicAlgCl p)‖
        ≤ t * 1 * ‖(p : PadicAlgCl p)‖ := by
          gcongr
      _ = ‖(p : PadicAlgCl p)‖ * t := by ring
  · have hip : i + 1 = p := by omega
    refine le_max_of_le_right ?_
    rw [hip, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, norm_one, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) ht p

theorem norm_iterated_frobenius_sub_le {p : ℕ} [Fact p.Prime] (τ : ℝ) (hτ : τ ≤ 1) (a b : PadicAlgCl p)
    (hb : ‖b‖ ≤ 1) (t : ℝ) (exc_101 : 0 ≤ t) (h_loc_18777 : t ≤ τ) (hab : ‖a - b‖ ≤ t)
    (n : ℕ) :
    ‖a ^ (p ^ n) - b ^ (p ^ n)‖ ≤ (max ‖(p : PadicAlgCl p)‖ (τ ^ (p - 1))) ^ n * t := by
  have hp := (Fact.out : p.Prime)
  have h_le_4907 : 0 ≤ τ := exc_101.trans h_loc_18777
  have hlo_200 : 0 ≤ max ‖(p : PadicAlgCl p)‖ (τ ^ (p - 1)) := le_max_of_le_left (norm_nonneg _)
  have level_ne_one : max ‖(p : PadicAlgCl p)‖ (τ ^ (p - 1)) ≤ 1 :=
    max_le (padic_alg_cl_norm_prime_lt_one p).le (pow_le_one₀ h_le_4907 hτ)
  induction n with
  | zero => simpa using hab
  | succ n ih =>
    set l := max ‖(p : PadicAlgCl p)‖ (τ ^ (p - 1))
    have hs0 : 0 ≤ l ^ n * t := mul_nonneg (pow_nonneg hlo_200 n) exc_101
    have h_loc_12128 : l ^ n * t ≤ τ := (mul_le_of_le_one_left exc_101 (pow_le_one₀ hlo_200 level_ne_one)).trans h_loc_18777
    have h := norm_prime_pow_sub_le (a ^ (p ^ n)) (b ^ (p ^ n))
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb) (l ^ n * t) ih (h_loc_12128.trans hτ)
    rw [pow_succ, pow_mul, pow_mul]
    refine h.trans (max_le ?_ ?_)
    · rw [pow_succ]
      have : ‖(p : PadicAlgCl p)‖ ≤ l := le_max_left _ _
      nlinarith
    · set s := l ^ n * t
      have hps : s ^ p = s ^ (p - 1) * s := by
        rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
      have h1 : s ^ (p - 1) ≤ τ ^ (p - 1) := pow_le_pow_left₀ hs0 h_loc_12128 _
      have h2 : τ ^ (p - 1) ≤ l := le_max_right _ _
      rw [hps, pow_succ]
      calc s ^ (p - 1) * s ≤ l * s := by gcongr; exact h1.trans h2
        _ = l ^ n * l * t := by ring

theorem exists_frobenius_fixed_lift (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] (N : ℕ) (hN : 0 < N) (x : PadicAlgCl p) (hx : x ∈ F)
    (hx1 : ‖x‖ ≤ 1) (hq : ‖x ^ (p ^ N) - x‖ < 1) :
    ∃ ω ∈ F, ω ^ (p ^ N) = ω ∧ ‖ω - x‖ < 1 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ‖x ^ (p ^ N) - x‖ := ⟨_, rfl⟩
  rw [← hτ] at hq
  have h_le_4907 : 0 ≤ τ := hτ ▸ norm_nonneg _
  obtain ⟨l, hl⟩ : ∃ l, l = max ‖(p : PadicAlgCl p)‖ (τ ^ (p - 1)) := ⟨_, rfl⟩
  have hlo_200 : 0 ≤ l := hl ▸ le_max_of_le_left (norm_nonneg _)
  have level_ne_one : l < 1 := hl ▸ max_lt (padic_alg_cl_norm_prime_lt_one p)
    (pow_lt_one₀ h_le_4907 hq (by have := hp.two_le; omega))
  let s : ℕ → PadicAlgCl p := fun n => x ^ ((p ^ N) ^ n)
  have hs1 : ∀ n, ‖s n‖ ≤ 1 := fun n => by
    simp only [s, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx1
  have hsucc : ∀ n, s (n + 1) = s n ^ (p ^ N) := fun n => by
    simp only [s, pow_succ, pow_mul]
  have exists_square_parameter_configuration : ∀ n, ‖s (n + 1) - s n‖ ≤ τ * l ^ n := by
    intro n
    induction n with
    | zero => simp [s, hτ]
    | succ n ih =>
      have e : s (n + 1 + 1) - s (n + 1) = s (n + 1) ^ (p ^ N) - s n ^ (p ^ N) := by
        rw [hsucc (n + 1), ← hsucc n]
      rw [e]
      have ht : τ * l ^ n ≤ τ := mul_le_of_le_one_right h_le_4907 (pow_le_one₀ hlo_200 level_ne_one.le)
      have h := norm_iterated_frobenius_sub_le τ hq.le (s (n + 1)) (s n) (hs1 _) (τ * l ^ n)
        (mul_nonneg h_le_4907 (pow_nonneg hlo_200 n)) ht ih N
      rw [← hl] at h
      refine h.trans ?_
      have : l ^ N ≤ l := pow_le_of_le_one hlo_200 level_ne_one.le hN.ne'
      calc l ^ N * (τ * l ^ n) ≤ l * (τ * l ^ n) := by gcongr
        _ = τ * l ^ (n + 1) := by ring
  have h_loc_22550 : CauchySeq s := by
    refine cauchySeq_of_le_geometric l τ level_ne_one fun n => ?_
    rw [dist_eq_norm, norm_sub_rev]
    exact exists_square_parameter_configuration n
  have hcomp : IsComplete ((F.toSubalgebra.toSubmodule : Set (PadicAlgCl p))) := by
    have : CompleteSpace F.toSubalgebra.toSubmodule := FiniteDimensional.complete ℚ_[p] _
    exact completeSpace_coe_iff_isComplete.mp this
  obtain ⟨ω, h_arg_559, hlim⟩ := cauchySeq_tendsto_of_isComplete hcomp
    (fun n => by show x ^ ((p ^ N) ^ n) ∈ F; exact pow_mem hx _) h_loc_22550
  refine ⟨ω, h_arg_559, ?_, ?_⟩
  · have h1 : Filter.Tendsto (fun n => s (n + 1)) Filter.atTop (nhds ω) :=
      hlim.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun n => s (n + 1)) Filter.atTop (nhds (ω ^ (p ^ N))) := by
      simp_rw [hsucc]
      exact hlim.pow _
    exact tendsto_nhds_unique h2 h1
  · have noe_100 : ∀ n, ‖s n - x‖ ≤ τ := by
      intro n
      induction n with
      | zero => simp [s, h_le_4907]
      | succ n ih =>
        rw [← sub_add_sub_cancel (s (n + 1)) (s n) x]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
        exact (exists_square_parameter_configuration n).trans (mul_le_of_le_one_right h_le_4907 (pow_le_one₀ hlo_200 level_ne_one.le))
    have ht : Filter.Tendsto (fun n => ‖s n - x‖) Filter.atTop (nhds ‖ω - x‖) :=
      (hlim.sub_const x).norm
    exact (le_of_tendsto' ht noe_100).trans_lt hq

def padic_intermediate_subring (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    Subring (PadicAlgCl p) where
  carrier := {x | x ∈ F ∧ ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := ⟨F.mul_mem ha.1 hb.1, by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans hb.2⟩
  one_mem' := ⟨F.one_mem, norm_one.le⟩
  add_mem' {a b} ha hb := ⟨F.add_mem ha.1 hb.1,
    (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨F.zero_mem, by simp⟩
  neg_mem' {a} ha := ⟨F.neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩

def intermediate_field_ideal (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    Ideal (padic_intermediate_subring p F) where
  carrier := {x | ‖(x : PadicAlgCl p)‖ < 1}
  add_mem' {a b} ha hb := by
    show ‖((a : PadicAlgCl p) + b)‖ < 1
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by
    show ‖((0 : PadicAlgCl p))‖ < 1
    simp
  smul_mem' c {x} hx := by
    show ‖((c : PadicAlgCl p) * x)‖ < 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) c.2.2).trans_lt hx

theorem mem_padic_ideal_iff_norm_lt_one {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (x : padic_intermediate_subring p F) : x ∈ intermediate_field_ideal p F ↔ ‖(x : PadicAlgCl p)‖ < 1 := Iff.rfl

theorem valuation_ideal_is_maximal (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    (intermediate_field_ideal p F).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x hle hx hxJ => ?_⟩
  · rw [mem_padic_ideal_iff_norm_lt_one] at h
    simp at h
  · rw [mem_padic_ideal_iff_norm_lt_one, not_lt] at hx
    have hx1 : ‖(x : PadicAlgCl p)‖ = 1 := le_antisymm x.2.2 hx
    have hx0 : (x : PadicAlgCl p) ≠ 0 := by
      intro h; rw [h, norm_zero] at hx1; exact zero_ne_one hx1
    let y : padic_intermediate_subring p F := ⟨(x : PadicAlgCl p)⁻¹, F.inv_mem x.2.1, by
      rw [norm_inv, hx1, inv_one]⟩
    have hyx : y * x = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
    rw [← hyx]
    exact J.mul_mem_left y hxJ

theorem finite_residue_field (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] : Finite (padic_intermediate_subring p F ⧸ intermediate_field_ideal p F) := by
  have : ProperSpace F.toSubalgebra.toSubmodule := FiniteDimensional.proper ℚ_[p] _
  have hK : IsCompact ((Subtype.val : F.toSubalgebra.toSubmodule → PadicAlgCl p) ''
      Metric.closedBall 0 1) :=
    (isCompact_closedBall 0 1).image continuous_subtype_val
  obtain ⟨t, polynomial_criterion_of_level_bounds, htf, hcov⟩ := hK.finite_cover_balls zero_lt_one
  have := htf.to_subtype
  have hmem : ∀ z ∈ t, z ∈ padic_intermediate_subring p F := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := polynomial_criterion_of_level_bounds hz
    refine ⟨w.2, ?_⟩
    simpa using hw
  refine Finite.of_surjective
    (fun z : t => Ideal.Quotient.mk (intermediate_field_ideal p F) ⟨z.1, hmem z.1 z.2⟩) ?_
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hxK : (x : PadicAlgCl p) ∈ (Subtype.val : F.toSubalgebra.toSubmodule → PadicAlgCl p) ''
      Metric.closedBall 0 1 :=
    ⟨⟨x.1, x.2.1⟩, by simpa using x.2.2, rfl⟩
  obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp (hcov hxK)
  refine ⟨⟨z, hz⟩, ?_⟩
  apply Ideal.Quotient.eq.mpr
  rw [mem_padic_ideal_iff_norm_lt_one]
  show ‖z - (x : PadicAlgCl p)‖ < 1
  rw [← dist_eq_norm, dist_comm]
  exact Metric.mem_ball.mp hxz

theorem exists_residue_root_generator (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] :
    ∃ ζ ∈ F, ∃ m : ℕ, 0 < m ∧ ¬ p ∣ m ∧ ζ ^ m = 1 ∧
      ∀ x ∈ F, ‖x‖ ≤ 1 → ‖x‖ < 1 ∨ ∃ j : ℕ, ‖x - ζ ^ j‖ < 1 := by
  have hp := (Fact.out : p.Prime)
  have := valuation_ideal_is_maximal p F
  let _ : Field (padic_intermediate_subring p F ⧸ intermediate_field_ideal p F) := Ideal.Quotient.field _
  have := finite_residue_field p F
  let _ := Fintype.ofFinite (padic_intermediate_subring p F ⧸ intermediate_field_ideal p F)
  have hpk : ((p : padic_intermediate_subring p F ⧸ intermediate_field_ideal p F)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (intermediate_field_ideal p F))]
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    rw [mem_padic_ideal_iff_norm_lt_one]
    push_cast
    exact padic_alg_cl_norm_prime_lt_one p
  have : CharP (padic_intermediate_subring p F ⧸ intermediate_field_ideal p F) p :=
    (CharP.charP_iff_prime_eq_zero hp).mpr hpk
  obtain ⟨n, -, hcard⟩ := FiniteField.card (padic_intermediate_subring p F ⧸ intermediate_field_ideal p F) p
  have hn : 0 < (n : ℕ) := n.pos
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (padic_intermediate_subring p F ⧸ intermediate_field_ideal p F)ˣ)
  obtain ⟨x0, hx0⟩ := Ideal.Quotient.mk_surjective (g : padic_intermediate_subring p F ⧸ intermediate_field_ideal p F)
  have hq : ‖(x0 : PadicAlgCl p) ^ (p ^ (n : ℕ)) - x0‖ < 1 := by
    have h : Ideal.Quotient.mk (intermediate_field_ideal p F) (x0 ^ (p ^ (n : ℕ))) =
        Ideal.Quotient.mk (intermediate_field_ideal p F) x0 := by
      rw [map_pow, hx0, ← hcard, FiniteField.pow_card]
    have h2 := Ideal.Quotient.eq.mp h
    rw [mem_padic_ideal_iff_norm_lt_one] at h2
    push_cast at h2
    exact h2
  obtain ⟨ζ, h_loc_2754, h_le_5953, h_loc_3589⟩ := exists_frobenius_fixed_lift p F n hn x0 x0.2.1 x0.2.2 hq
  have h_loc_21220 : ‖(x0 : PadicAlgCl p)‖ = 1 := by
    refine le_antisymm x0.2.2 (not_lt.mp fun h => ?_)
    have : Ideal.Quotient.mk (intermediate_field_ideal p F) x0 = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_padic_ideal_iff_norm_lt_one x0).mpr h)
    rw [hx0] at this
    exact g.ne_zero this
  have hζ1 : ‖ζ‖ ≤ 1 := by
    rw [← sub_add_cancel ζ x0]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h_loc_3589.le x0.2.2)
  have prime_measure_eq_1 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_sub, norm_neg, h_loc_21220] at h_loc_3589
    exact lt_irrefl _ h_loc_3589
  have tangent_size_one_of_height_axioms : 1 ≤ p ^ (n : ℕ) := Nat.one_le_pow _ _ hp.pos
  have rat_norm_inv_two_le_one : 1 < p ^ (n : ℕ) := Nat.one_lt_pow hn.ne' hp.one_lt
  refine ⟨ζ, h_loc_2754, p ^ (n : ℕ) - 1, by omega, ?_, ?_, ?_⟩
  · intro h
    have h2 : p ∣ p ^ (n : ℕ) := dvd_pow_self p hn.ne'
    have h3 := Nat.dvd_sub h2 h
    rw [Nat.sub_sub_self tangent_size_one_of_height_axioms] at h3
    exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
  · have h : ζ ^ (p ^ (n : ℕ) - 1) * ζ = 1 * ζ := by
      rw [← pow_succ, Nat.sub_add_cancel tangent_size_one_of_height_axioms, h_le_5953, one_mul]
    exact mul_right_cancel₀ prime_measure_eq_1 h
  · intro x hx hx1
    rcases lt_or_ge ‖x‖ 1 with h | h
    · exact Or.inl h
    right
    let joint_or_coordinate_function : padic_intermediate_subring p F := ⟨x, hx, hx1⟩
    let residue_family_point : padic_intermediate_subring p F := ⟨ζ, h_loc_2754, hζ1⟩
    have hxo : Ideal.Quotient.mk (intermediate_field_ideal p F) joint_or_coordinate_function ≠ 0 := by
      intro h0
      have := (mem_padic_ideal_iff_norm_lt_one joint_or_coordinate_function).mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      exact absurd h (not_le.mpr this)
    have h_loc_7612 : Ideal.Quotient.mk (intermediate_field_ideal p F) residue_family_point = g := by
      rw [← hx0]
      refine Ideal.Quotient.eq.mpr ((mem_padic_ideal_iff_norm_lt_one _).mpr ?_)
      exact h_loc_3589
    obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 _ hxo))
    have hj' : g ^ j = Units.mk0 _ hxo := hj
    refine ⟨j, ?_⟩
    have hjk : Ideal.Quotient.mk (intermediate_field_ideal p F) joint_or_coordinate_function =
        Ideal.Quotient.mk (intermediate_field_ideal p F) (residue_family_point ^ j) := by
      rw [map_pow, h_loc_7612, ← Units.val_pow_eq_pow_val, hj', Units.val_mk0]
    have h2 := (mem_padic_ideal_iff_norm_lt_one _).mp (Ideal.Quotient.eq.mp hjk)
    push_cast at h2
    exact h2

def padic_int_to_alg_closure (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* PadicAlgCl p :=
  (algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom

theorem norm_padic_int_embedding {p : ℕ} [Fact p.Prime] (b : ℤ_[p]) : ‖padic_int_to_alg_closure p b‖ = ‖b‖ := by
  rw [PadicInt.norm_def]
  exact norm_padic_algebra_map _

theorem exists_polynomial_eval_of_mem {p : ℕ} [Fact p.Prime] (ζ : PadicAlgCl p) :
    ∀ r ∈ BoundedProductRing p ζ, ∃ B : Polynomial ℤ_[p], r = B.eval₂ (padic_int_to_alg_closure p) ζ := by
  intro r hr
  have : BoundedProductRing p ζ ≤ (Polynomial.eval₂RingHom (padic_int_to_alg_closure p) ζ).range := by
    refine Subring.closure_le.mpr ?_
    rintro y (rfl | ⟨b, hb, rfl⟩)
    · exact ⟨Polynomial.X, by simp⟩
    · let b' : ℤ_[p] := ⟨b, hb⟩
      exact ⟨Polynomial.C b', by rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]; rfl⟩
  obtain ⟨B, hB⟩ := this hr
  exact ⟨B, hB.symm⟩

theorem norm_coeff_minpoly_root_le_one {p : ℕ} [Fact p.Prime] (ζ : PadicAlgCl p) (m : ℕ) (hm : 0 < m)
    (hζ : ζ ^ m = 1) (n : ℕ) : ‖(minpoly ℚ_[p] ζ).coeff n‖ ≤ 1 := by
  have hint : IsIntegral ℚ_[p] ζ := (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
  have h : spectralValue (minpoly ℚ_[p] ζ) ≤ 1 := by
    have : spectralNorm ℚ_[p] (PadicAlgCl p) ζ = 1 := by
      rw [PadicAlgCl.spectralNorm_eq]; exact norm_root_of_unity_1 ζ m hm hζ
    exact this.le
  exact (spectralValue_le_one_iff (minpoly.monic hint)).mp h n

theorem norm_det_le_one {p : ℕ} [Fact p.Prime] {d : ℕ} (A : Matrix (Fin d) (Fin d) (PadicAlgCl p))
    (hA : ∀ i j, ‖A i j‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  have height_bound_prod : ‖∏ i, A (σ i) i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hA _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact height_bound_prod
  · rw [h, Units.neg_smul, one_smul, norm_neg]; exact height_bound_prod

theorem vandermonde_coefficient_bound {p : ℕ} [Fact p.Prime] {d : ℕ} (z : Fin d → PadicAlgCl p)
    (hz : ∀ i, ‖z i‖ ≤ 1) (h_loc_20426 : ∀ i j, i ≠ j → ‖z i - z j‖ = 1) (c : Fin d → PadicAlgCl p)
    (ε : ℝ) (hε : 0 ≤ ε) (wed_100 : ∀ i, ‖∑ j, c j * z i ^ (j : ℕ)‖ ≤ ε) (j : Fin d) :
    ‖c j‖ ≤ ε := by
  have dif_105 : ‖(Matrix.vandermonde z).det‖ = 1 := by
    rw [Matrix.det_vandermonde, norm_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [norm_prod]
    refine Finset.prod_eq_one fun k hk => h_loc_20426 k i ?_
    rintro rfl
    simp at hk
  have h_loc_2247 : (Matrix.vandermonde z).det ≠ 0 := by
    intro h; rw [h, norm_zero] at dif_105; exact zero_ne_one dif_105
  have hv' : (Matrix.vandermonde z).mulVec c = fun i => ∑ j, c j * z i ^ (j : ℕ) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hadj : (Matrix.vandermonde z).adjugate.mulVec ((Matrix.vandermonde z).mulVec c) =
      (Matrix.vandermonde z).det • c := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul]
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  have key : c j = ((Matrix.vandermonde z).det)⁻¹ *
      ((Matrix.vandermonde z).adjugate.mulVec ((Matrix.vandermonde z).mulVec c)) j := by
    rw [hadj, Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h_loc_2247, one_mul]
  rw [key, norm_mul, norm_inv, dif_105, inv_one, one_mul, hv']
  simp only [Matrix.mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε fun i _ => ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (wed_100 i)
  rw [Matrix.adjugate_apply]
  refine norm_det_le_one _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · rw [Matrix.vandermonde_apply, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hz _)

theorem norm_aeval_eq_of_minpoly_eq {p : ℕ} [Fact p.Prime] (ζ z : PadicAlgCl p)
    (hz : minpoly ℚ_[p] z = minpoly ℚ_[p] ζ) (P : Polynomial ℚ_[p]) :
    ‖Polynomial.aeval z P‖ = ‖Polynomial.aeval ζ P‖ := by
  obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.mp
    ((Normal.minpoly_eq_iff_mem_orbit (PadicAlgCl p)).mp hz)
  rw [← hσ, AlgEquiv.smul_def, Polynomial.aeval_algHom_apply, ← PadicAlgCl.spectralNorm_eq,
    ← PadicAlgCl.spectralNorm_eq, ← spectralNorm_eq_of_equiv]

theorem exists_prime_mul_eval {p : ℕ} [Fact p.Prime] (ζ : PadicAlgCl p) (m : ℕ) (projection_intertwines_matrix : ¬ p ∣ m)
    (hζ : ζ ^ m = 1) (B : Polynomial ℤ_[p]) (hB : ‖B.eval₂ (padic_int_to_alg_closure p) ζ‖ < 1) :
    ∃ C : Polynomial ℤ_[p],
      B.eval₂ (padic_int_to_alg_closure p) ζ = (p : PadicAlgCl p) * C.eval₂ (padic_int_to_alg_closure p) ζ := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact projection_intertwines_matrix (dvd_zero p))
  have hint : IsIntegral ℚ_[p] ζ := (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
  have hgm : (minpoly ℚ_[p] ζ).Monic := minpoly.monic hint
  have hlift : minpoly ℚ_[p] ζ ∈ Polynomial.lifts (PadicInt.Coe.ringHom (p := p)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨(minpoly ℚ_[p] ζ).coeff n, norm_coeff_minpoly_root_le_one ζ m hm hζ n⟩, rfl⟩
  obtain ⟨coordinate_directional_data, h_lt_599, exists_weighted_homogeneous_monic_relation, h_monic_17⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hgm
  have h_loc_9470 : 0 < (minpoly ℚ_[p] ζ).natDegree := minpoly.natDegree_pos hint
  have hg1 : coordinate_directional_data ≠ 1 := by
    intro h
    rw [← exists_weighted_homogeneous_monic_relation, h, Polynomial.natDegree_one] at h_loc_9470
    exact lt_irrefl _ h_loc_9470
  have exi_115 : ∀ (Q : Polynomial ℤ_[p]) (y : PadicAlgCl p),
      Q.eval₂ (padic_int_to_alg_closure p) y = Polynomial.aeval y (Q.map PadicInt.Coe.ringHom) := by
    intro Q y
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    rfl
  have h_loc_20597 : coordinate_directional_data.eval₂ (padic_int_to_alg_closure p) ζ = 0 := by
    rw [exi_115, h_lt_599]; exact minpoly.aeval _ _
  have h_loc_22355 : B.eval₂ (padic_int_to_alg_closure p) ζ = (B %ₘ coordinate_directional_data).eval₂ (padic_int_to_alg_closure p) ζ := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div B coordinate_directional_data]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, h_loc_20597, zero_mul, add_zero]
  set R := B %ₘ coordinate_directional_data
  set d := (minpoly ℚ_[p] ζ).natDegree
  have h_loc_23105 : R.natDegree < d := exists_weighted_homogeneous_monic_relation ▸ Polynomial.natDegree_modByMonic_lt B h_monic_17 hg1
  set preserves_sum_symplectic_forms := (minpoly ℚ_[p] ζ).map (algebraMap ℚ_[p] (PadicAlgCl p))
  have hsep : preserves_sum_symplectic_forms.Separable := ((minpoly.irreducible hint).separable).map
  have hnd : preserves_sum_symplectic_forms.roots.Nodup := Polynomial.nodup_roots hsep
  have h_le_6559 : preserves_sum_symplectic_forms.roots.card = d := by
    rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits preserves_sum_symplectic_forms)]
    exact Polynomial.natDegree_map _
  classical
  have hcs : preserves_sum_symplectic_forms.roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup hnd, h_le_6559]
  let e := Finset.equivFinOfCardEq hcs
  let z : Fin d → PadicAlgCl p := fun i => (e.symm i).1
  have h_loc_8595 : ∀ i, Polynomial.aeval (z i) (minpoly ℚ_[p] ζ) = 0 := by
    intro i
    have h := (e.symm i).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_monic_ne_zero hgm),
      Polynomial.IsRoot, Polynomial.eval_map] at h
    rw [Polynomial.aeval_def]
    exact h
  have h_loc_17180 : ∀ i, minpoly ℚ_[p] (z i) = minpoly ℚ_[p] ζ := fun i =>
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) (h_loc_8595 i) hgm).symm
  have h_le_1494 : ∀ i, z i ^ m = 1 := by
    intro i
    have hdvd : minpoly ℚ_[p] ζ ∣ Polynomial.X ^ m - 1 :=
      minpoly.dvd ℚ_[p] ζ (by simp [hζ])
    obtain ⟨h, hh⟩ := hdvd
    have := congrArg (Polynomial.aeval (z i)) hh
    rw [map_mul, h_loc_8595 i, zero_mul] at this
    simpa [sub_eq_zero] using this
  have coordinate_height_bound_one : ∀ i, ‖z i‖ ≤ 1 := fun i => (norm_root_of_unity_1 (z i) m hm (h_le_1494 i)).le
  have h_loc_20426 : ∀ i j, i ≠ j → ‖z i - z j‖ = 1 := by
    intro i j hij
    have h_loc_114 : z j ≠ 0 := by
      intro h0; have := h_le_1494 j; rw [h0, zero_pow hm.ne'] at this; exact zero_ne_one this
    have eva_108 : z i / z j ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq h_loc_114] at h
      exact hij (e.symm.injective (Subtype.ext h))
    have ten_101 : (z i / z j) ^ m = 1 := by rw [div_pow, h_le_1494 i, h_le_1494 j, div_one]
    have h1 := norm_root_sub_one_eq_one (z i / z j) m projection_intertwines_matrix ten_101 eva_108
    have h2 : z i - z j = z j * (z i / z j - 1) := by field_simp
    rw [h2, norm_mul, h1, norm_root_of_unity_1 (z j) m hm (h_le_1494 j), mul_one]
  have h_le_1608 : ∀ i, ‖R.eval₂ (padic_int_to_alg_closure p) (z i)‖ = ‖B.eval₂ (padic_int_to_alg_closure p) ζ‖ := by
    intro i
    rw [h_loc_22355, exi_115, exi_115]
    exact norm_aeval_eq_of_minpoly_eq ζ (z i) (h_loc_17180 i) _
  have h_loc_16179 : ∀ j : Fin d, ‖padic_int_to_alg_closure p (R.coeff j)‖ ≤ ‖B.eval₂ (padic_int_to_alg_closure p) ζ‖ := by
    refine vandermonde_coefficient_bound z coordinate_height_bound_one h_loc_20426 (fun j => padic_int_to_alg_closure p (R.coeff j)) _ (norm_nonneg _) ?_
    intro i
    rw [← h_le_1608 i, Polynomial.eval₂_eq_sum_range' _ h_loc_23105,
      ← Fin.sum_univ_eq_sum_range (fun k => padic_int_to_alg_closure p (R.coeff k) * z i ^ k) d]
  have hdvd : Polynomial.C (p : ℤ_[p]) ∣ R := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro k
    rcases lt_or_ge k d with hk | hk
    · have h := (h_loc_16179 ⟨k, hk⟩).trans_lt hB
      rw [norm_padic_int_embedding] at h
      exact (PadicInt.norm_lt_one_iff_dvd _).mp h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h_loc_23105.trans_le hk)]
      exact dvd_zero _
  obtain ⟨C, hC⟩ := hdvd
  refine ⟨C, ?_⟩
  rw [h_loc_22355, hC, Polynomial.eval₂_mul, Polynomial.eval₂_C, map_natCast]

theorem norm_eq_prime_norm_pow {p : ℕ} [Fact p.Prime] (ζ : PadicAlgCl p) (m : ℕ) (projection_intertwines_matrix : ¬ p ∣ m)
    (hζ : ζ ^ m = 1) :
    ∀ r ∈ BoundedProductRing p ζ, r ≠ 0 → ∃ k : ℕ, ‖r‖ = ‖(p : PadicAlgCl p)‖ ^ k := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact projection_intertwines_matrix (dvd_zero p))
  have hle : ∀ B : Polynomial ℤ_[p], ‖B.eval₂ (padic_int_to_alg_closure p) ζ‖ ≤ 1 := by
    intro B
    rw [Polynomial.eval₂_eq_sum_range]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
    rw [norm_mul, norm_pow, norm_root_of_unity_1 ζ m hm hζ, one_pow, mul_one, norm_padic_int_embedding]
    exact PadicInt.norm_le_one _
  have hp0 := norm_prime_pos_1 p
  have key : ∀ N : ℕ, ∀ B : Polynomial ℤ_[p],
      ‖(p : PadicAlgCl p)‖ ^ N < ‖B.eval₂ (padic_int_to_alg_closure p) ζ‖ →
        ∃ k : ℕ, ‖B.eval₂ (padic_int_to_alg_closure p) ζ‖ = ‖(p : PadicAlgCl p)‖ ^ k := by
    intro N
    induction N with
    | zero =>
      intro B h
      rw [pow_zero] at h
      exact absurd (hle B) (not_le.mpr h)
    | succ N ih =>
      intro B h
      rcases (hle B).lt_or_eq with hlt | heq
      · obtain ⟨C, hC⟩ := exists_prime_mul_eval ζ m projection_intertwines_matrix hζ B hlt
        have hC' : ‖(p : PadicAlgCl p)‖ ^ N < ‖C.eval₂ (padic_int_to_alg_closure p) ζ‖ := by
          rw [hC, norm_mul, pow_succ, mul_comm] at h
          exact lt_of_mul_lt_mul_left h hp0.le
        obtain ⟨k, hk⟩ := ih C hC'
        exact ⟨k + 1, by rw [hC, norm_mul, hk, pow_succ, mul_comm]⟩
      · exact ⟨0, by rw [heq, pow_zero]⟩
  intro r hr hr0
  obtain ⟨B, rfl⟩ := exists_polynomial_eval_of_mem ζ r hr
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hr0) (padic_alg_cl_norm_prime_lt_one p)
  exact key N B hN

theorem exists_residue_representative_ring (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] :
    ∃ ζ ∈ F, ∃ m : ℕ, 0 < m ∧ ¬ p ∣ m ∧ ζ ^ m = 1 ∧
      (∀ x ∈ F, ‖x‖ ≤ 1 → ∃ r ∈ BoundedProductRing p ζ, ‖x - r‖ < 1) ∧
      ∀ r ∈ BoundedProductRing p ζ, r ≠ 0 → ∃ k : ℕ, ‖r‖ = ‖(p : PadicAlgCl p)‖ ^ k := by
  obtain ⟨ζ, h_loc_2754, m, hm, projection_intertwines_matrix, h_loc_3135, hres⟩ := exists_residue_root_generator p F
  refine ⟨ζ, h_loc_2754, m, hm, projection_intertwines_matrix, h_loc_3135, fun x hx hx1 => ?_, norm_eq_prime_norm_pow ζ m projection_intertwines_matrix h_loc_3135⟩
  rcases hres x hx hx1 with h | ⟨j, hj⟩
  · exact ⟨0, (BoundedProductRing p ζ).zero_mem, by rwa [sub_zero]⟩
  · exact ⟨ζ ^ j, (BoundedProductRing p ζ).pow_mem (Subring.subset_closure (Set.mem_insert _ _)) j, hj⟩

theorem norm_prime_lt_one_4 (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem bounded_product_ring_subset (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (ζ : PadicAlgCl p) (hζ : ζ ∈ F) : ∀ r ∈ BoundedProductRing p ζ, r ∈ F := by
  intro r hr
  have h : BoundedProductRing p ζ ≤ F.toSubalgebra.toSubring := by
    refine Subring.closure_le.mpr ?_
    rintro x (rfl | ⟨b, -, rfl⟩)
    · exact hζ
    · exact F.algebraMap_mem b
  exact h hr

theorem exists_root_power_expansion (p : ℕ) [Fact p.Prime] (ζ : PadicAlgCl p) (m : ℕ) (hm : 0 < m)
    (h_loc_3135 : ζ ^ m = 1) : ∀ r ∈ BoundedProductRing p ζ, ∃ c : Fin m → ℤ_[p],
      r = ∑ i : Fin m, algebraMap ℚ_[p] (PadicAlgCl p) (c i : ℚ_[p]) * ζ ^ (i : ℕ) := by
  let f : ℤ_[p] →+* PadicAlgCl p := (algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom
  have hle : BoundedProductRing p ζ ≤ (Polynomial.eval₂RingHom f ζ).range := by
    refine Subring.closure_le.mpr ?_
    rintro x (rfl | ⟨b, hb, rfl⟩)
    · exact ⟨Polynomial.X, by simp⟩
    · refine ⟨Polynomial.C ⟨b, hb⟩, ?_⟩
      exact (Polynomial.eval₂_C _ _).trans rfl
  intro r hr
  obtain ⟨P, rfl⟩ := hle hr
  have hmo : (Polynomial.X ^ m - 1 : Polynomial ℤ_[p]).Monic :=
    Polynomial.monic_X_pow_sub_one hm.ne'
  have hnd : (Polynomial.X ^ m - 1 : Polynomial ℤ_[p]).natDegree = m := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  have exists_weighted_homogeneous_monic_relation : (P %ₘ (Polynomial.X ^ m - 1)).natDegree < m := by
    have h1 := Polynomial.natDegree_modByMonic_lt P hmo (by
      intro h
      rw [h, Polynomial.natDegree_one] at hnd
      omega)
    rwa [hnd] at h1
  refine ⟨fun i => (P %ₘ (Polynomial.X ^ m - 1)).coeff i, ?_⟩
  have hP := Polynomial.modByMonic_add_div P (Polynomial.X ^ m - 1)
  have hz : (Polynomial.X ^ m - 1 : Polynomial ℤ_[p]).eval₂ f ζ = 0 := by simp [h_loc_3135]
  have exi_115 : Polynomial.eval₂ f ζ P = Polynomial.eval₂ f ζ (P %ₘ (Polynomial.X ^ m - 1)) := by
    conv_lhs => rw [← hP]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hz, zero_mul, add_zero]
  rw [Polynomial.coe_eval₂RingHom, exi_115, Polynomial.eval₂_eq_sum_range' f exists_weighted_homogeneous_monic_relation, Finset.sum_range]
  rfl

theorem sum_powers_mem_bounded_product_ring (p : ℕ) [Fact p.Prime] (ζ : PadicAlgCl p) (m : ℕ)
    (c : Fin m → ℤ_[p]) :
    ∑ i : Fin m, algebraMap ℚ_[p] (PadicAlgCl p) (c i : ℚ_[p]) * ζ ^ (i : ℕ) ∈ BoundedProductRing p ζ := by
  refine Subring.sum_mem _ fun i _ => Subring.mul_mem _ ?_ (Subring.pow_mem _ ?_ _)
  · exact Subring.subset_closure (Set.mem_insert_of_mem _ ⟨_, (c i).2, rfl⟩)
  · exact Subring.subset_closure (Set.mem_insert _ _)

theorem norm_sum_lt (p : ℕ) [Fact p.Prime] (s : Finset ℕ) (f : ℕ → PadicAlgCl p) (c : ℝ)
    (hc : 0 < c) : (∀ k ∈ s, ‖f k‖ < c) → ‖∑ k ∈ s, f k‖ < c := by
  refine Finset.induction_on s (fun _ => by simpa using hc) ?_
  intro a s ha ih h
  rw [Finset.sum_insert ha]
  exact (PadicAlgCl.isNonarchimedean p _ _).trans_lt
    (max_lt (h a (Finset.mem_insert_self a s)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem uniformizer_polynomial_bound_1 (p : ℕ) [Fact p.Prime] (π ζ : PadicAlgCl p) (e : ℕ) (he : 0 < e)
    (h_loc_15252 : ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖)
    (h_loc_16840 : ∀ r ∈ BoundedProductRing p ζ, r ≠ 0 → ∃ k : ℕ, ‖r‖ = ‖(p : PadicAlgCl p)‖ ^ k)
    (R : Polynomial (PadicAlgCl p)) (hR : ∀ k, R.coeff k ∈ BoundedProductRing p ζ) (exists_weighted_homogeneous_monic_relation : R.natDegree < e)
    (h0 : R.eval π = 0) : R = 0 := by
  by_contra eva_108
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn := norm_prime_lt_one_4 p
  have hpp : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.mpr hp0
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow he.ne'] at h_loc_15252
    exact hpp.ne h_loc_15252
  have h_lt_175 : 0 < ‖π‖ := norm_pos_iff.mpr uniformizer_ne_zero_1
  have h_loc_6046 : ‖π‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) he.ne').mp (h_loc_15252 ▸ hpn)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ k, R.coeff k ≠ 0 → ∃ a : ℕ, ‖R.coeff k * π ^ k‖ = ‖π‖ ^ (e * a + k) := by
    intro k hk
    obtain ⟨a, ha⟩ := h_loc_16840 _ (hR k) hk
    exact ⟨a, by rw [norm_mul, norm_pow, ha, ← h_loc_15252, ← pow_mul, ← pow_add]⟩
  have hsum := Polynomial.eval_eq_sum_range' exists_weighted_homogeneous_monic_relation π
  have hS : ((Finset.range e).filter (fun k => R.coeff k ≠ 0)).Nonempty := by
    obtain ⟨k, hk⟩ : ∃ k, R.coeff k ≠ 0 := by
      by_contra h
      exact eva_108 (Polynomial.ext fun n =>
        by_contra fun hn => h ⟨n, by rwa [Polynomial.coeff_zero] at hn⟩)
    exact ⟨k, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((Polynomial.le_natDegree_of_ne_zero hk).trans_lt exists_weighted_homogeneous_monic_relation), hk⟩⟩
  obtain ⟨com_109, h_arg_3058, hmax⟩ := Finset.exists_max_image _ (fun k => ‖R.coeff k * π ^ k‖) hS
  obtain ⟨h_arg_4191, matrix_comparison_of_local_data⟩ := Finset.mem_filter.mp h_arg_3058
  have hpos : 0 < ‖R.coeff com_109 * π ^ com_109‖ :=
    norm_pos_iff.mpr (mul_ne_zero matrix_comparison_of_local_data (pow_ne_zero _ uniformizer_ne_zero_1))
  have hlt : ∀ k ∈ (Finset.range e).erase com_109, ‖R.coeff k * π ^ k‖ < ‖R.coeff com_109 * π ^ com_109‖ := by
    intro k hk
    obtain ⟨h_loc_16638, pullback_vector_eq⟩ := Finset.mem_erase.mp hk
    by_cases hc : R.coeff k = 0
    · rw [hc, zero_mul, norm_zero]
      exact hpos
    · have hle := hmax k (Finset.mem_filter.mpr ⟨pullback_vector_eq, hc⟩)
      refine lt_of_le_of_ne hle fun heq => h_loc_16638 ?_
      obtain ⟨a, ha⟩ := parabolic_lie_automorphism_exp_of_nilpotent_ad k hc
      obtain ⟨b, hb⟩ := parabolic_lie_automorphism_exp_of_nilpotent_ad com_109 matrix_comparison_of_local_data
      rw [ha, hb] at heq
      have h2 : e * a + k = e * b + com_109 := pow_right_injective₀ h_lt_175 h_loc_6046.ne heq
      have h3 : (e * a + k) % e = (e * b + com_109) % e := by rw [h2]
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp pullback_vector_eq),
        Nat.mod_eq_of_lt (Finset.mem_range.mp h_arg_4191)] at h3
      exact h3
  have h_mem_588 := norm_sum_lt p _ (fun k => R.coeff k * π ^ k) _ hpos hlt
  rw [hsum, ← Finset.add_sum_erase _ _ h_arg_4191] at h0
  have h4 := eq_neg_of_add_eq_zero_left h0
  rw [h4, norm_neg] at h_mem_588
  exact lt_irrefl _ h_mem_588

theorem exists_bounded_polynomial_lift_1 (p : ℕ) [Fact p.Prime] (ζ π : PadicAlgCl p) (e : ℕ) (he : 0 < e)
    (s : Fin e → PadicAlgCl p) (hs : ∀ k, s k ∈ BoundedProductRing p ζ) :
    ∃ U : Polynomial (PadicAlgCl p), (∀ k, U.coeff k ∈ BoundedProductRing p ζ) ∧ U.natDegree < e ∧
      U.eval π = ∑ k : Fin e, s k * π ^ (k : ℕ) := by
  refine ⟨∑ k : Fin e, Polynomial.C (s k) * Polynomial.X ^ (k : ℕ), fun n => ?_, ?_, ?_⟩
  · rw [Polynomial.finsetSum_coeff]
    refine Subring.sum_mem _ fun k _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs
    exacts [hs k, zero_mem _]
  · by_cases h0 : (∑ k : Fin e, Polynomial.C (s k) * Polynomial.X ^ (k : ℕ)) = 0
    · rw [h0, Polynomial.natDegree_zero]
      exact he
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (Polynomial.degree_sum_fin_lt s)
  · simp [Polynomial.eval_finsetSum]

theorem uniformizer_residue_expansion (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (π : PadicAlgCl p) (hπ : π ∈ F) (e : ℕ) (he : 0 < e)
    (h_loc_15252 : ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖) (com_102 : ∀ x ∈ F, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n)
    (ζ : PadicAlgCl p) (hζ : ζ ∈ F) (m : ℕ) (hm : 0 < m) (h_loc_3135 : ζ ^ m = 1)
    (hres : ∀ x ∈ F, ‖x‖ ≤ 1 → ∃ r ∈ BoundedProductRing p ζ, ‖x - r‖ < 1) :
    ∀ x ∈ F, ‖x‖ ≤ 1 → ∃ s : Fin e → PadicAlgCl p, (∀ k, s k ∈ BoundedProductRing p ζ) ∧
      x = ∑ k : Fin e, s k * π ^ (k : ℕ) := by
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn := norm_prime_lt_one_4 p
  have hpp : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.mpr hp0
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow he.ne'] at h_loc_15252
    exact hpp.ne h_loc_15252
  have h_lt_175 : 0 < ‖π‖ := norm_pos_iff.mpr uniformizer_ne_zero_1
  have h_loc_6046 : ‖π‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) he.ne').mp (h_loc_15252 ▸ hpn)
  have h_loc_139 := bounded_product_ring_subset p F ζ hζ
  have hlift : ∀ z ∈ F, ‖z‖ ≤ 1 → ∃ r ∈ BoundedProductRing p ζ, ∃ w ∈ F, ‖w‖ ≤ 1 ∧ z = r + π * w := by
    intro z hz coordinate_height_bound_one
    obtain ⟨r, hr, hzr⟩ := hres z hz coordinate_height_bound_one
    have h_loc_10630 : z - r ∈ F := sub_mem hz (h_loc_139 r hr)
    by_cases hd : z - r = 0
    · exact ⟨r, hr, 0, zero_mem F, by simp, by linear_combination hd⟩
    obtain ⟨n, hn⟩ := com_102 _ h_loc_10630 hd
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · rcases k with _ | j
      · rw [hn] at hzr
        simp at hzr
      · refine ⟨r, hr, (z - r) / π, div_mem h_loc_10630 hπ, ?_, ?_⟩
        · rw [norm_div, hn, zpow_natCast, pow_succ, mul_div_assoc, div_self h_lt_175.ne', mul_one]
          exact pow_le_one₀ (norm_nonneg _) h_loc_6046.le
        · rw [mul_div_cancel₀ _ uniformizer_ne_zero_1]
          ring
    · exfalso
      rw [hn, zpow_neg, zpow_natCast] at hzr
      exact absurd hzr (not_lt.mpr ((one_le_inv₀ (pow_pos h_lt_175 k)).mpr
        (pow_le_one₀ (norm_nonneg _) h_loc_6046.le)))
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ j : ℕ, ∀ x ∈ F, ‖x‖ ≤ 1 → ∃ r : ℕ → PadicAlgCl p, (∀ k, r k ∈ BoundedProductRing p ζ) ∧
      ∃ z ∈ F, ‖z‖ ≤ 1 ∧ x = ∑ k ∈ Finset.range j, r k * π ^ k + π ^ j * z := by
    intro j
    induction j with
    | zero =>
      intro x hx hx1
      exact ⟨fun _ => 0, fun _ => zero_mem _, x, hx, hx1, by simp⟩
    | succ j ih =>
      intro x hx hx1
      obtain ⟨r, hr, z, hz, coordinate_height_bound_one, hxz⟩ := ih x hx hx1
      obtain ⟨tendsto_inv_pow_at_top_zero, hr0, w, hw, hw1, hzw⟩ := hlift z hz coordinate_height_bound_one
      refine ⟨fun k => if k = j then tendsto_inv_pow_at_top_zero else r k, fun k => ?_, w, hw, hw1, ?_⟩
      · dsimp only
        split_ifs
        exacts [hr0, hr k]
      · have hs : ∑ k ∈ Finset.range j, (if k = j then tendsto_inv_pow_at_top_zero else r k) * π ^ k =
            ∑ k ∈ Finset.range j, r k * π ^ k :=
          Finset.sum_congr rfl fun k hk => by rw [if_neg (Finset.mem_range.mp hk).ne]
        beta_reduce
        rw [Finset.sum_range_succ, if_pos rfl, hs, hxz, hzw]
        ring
  have h_loc_8726 : π ^ e / (p : PadicAlgCl p) ∈ F := div_mem (pow_mem hπ e) (natCast_mem F p)
  have h_loc_20450 : ‖π ^ e / (p : PadicAlgCl p)‖ = 1 := by
    rw [norm_div, norm_pow, h_loc_15252, div_self hpp.ne']
  have hbase : ∀ x ∈ F, ‖x‖ ≤ 1 → ∃ r : ℕ → PadicAlgCl p, (∀ k, r k ∈ BoundedProductRing p ζ) ∧
      ∃ z ∈ F, ‖z‖ ≤ 1 ∧ x = ∑ k ∈ Finset.range e, r k * π ^ k + p * z := by
    intro x hx hx1
    obtain ⟨r, hr, z, hz, coordinate_height_bound_one, hxz⟩ := parabolic_lie_automorphism_exp_of_nilpotent_ad e x hx hx1
    refine ⟨r, hr, π ^ e / p * z, mul_mem h_loc_8726 hz, ?_, ?_⟩
    · rw [norm_mul, h_loc_20450, one_mul]
      exact coordinate_height_bound_one
    · rw [hxz]
      congr 1
      rw [← mul_assoc, mul_div_cancel₀ _ hp0]
  have hN : ∀ N : ℕ, ∀ x ∈ F, ‖x‖ ≤ 1 → ∃ r : ℕ → PadicAlgCl p, (∀ k, r k ∈ BoundedProductRing p ζ) ∧
      ∃ z ∈ F, ‖z‖ ≤ 1 ∧
        x = ∑ k ∈ Finset.range e, r k * π ^ k + (p : PadicAlgCl p) ^ N * z := by
    intro N
    induction N with
    | zero =>
      intro x hx hx1
      exact ⟨fun _ => 0, fun _ => zero_mem _, x, hx, hx1, by simp⟩
    | succ N ih =>
      intro x hx hx1
      obtain ⟨r, hr, z, hz, coordinate_height_bound_one, hxz⟩ := ih x hx hx1
      obtain ⟨r', hr', z', hz', h_loc_1255, h_loc_20426⟩ := hbase z hz coordinate_height_bound_one
      refine ⟨fun k => r k + (p : PadicAlgCl p) ^ N * r' k,
        fun k => add_mem (hr k) (mul_mem (pow_mem (natCast_mem _ p) N) (hr' k)),
        z', hz', h_loc_1255, ?_⟩
      have hs : ∑ k ∈ Finset.range e, (r k + (p : PadicAlgCl p) ^ N * r' k) * π ^ k =
          ∑ k ∈ Finset.range e, r k * π ^ k +
            (p : PadicAlgCl p) ^ N * ∑ k ∈ Finset.range e, r' k * π ^ k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      beta_reduce
      rw [hs, hxz, h_loc_20426]
      ring
  let g : (Fin e → Fin m → ℤ_[p]) → PadicAlgCl p := fun c => ∑ k : Fin e,
    (∑ i : Fin m, algebraMap ℚ_[p] (PadicAlgCl p) (c k i : ℚ_[p]) * ζ ^ (i : ℕ)) * π ^ (k : ℕ)
  have hcont : Continuous g := by
    have hf : Continuous fun x : ℤ_[p] => algebraMap ℚ_[p] (PadicAlgCl p) (x : ℚ_[p]) :=
      (continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp continuous_subtype_val
    exact continuous_finsetSum _ fun k _ => (continuous_finsetSum _ fun i _ =>
      (hf.comp ((continuous_apply i).comp (continuous_apply k))).mul continuous_const).mul
        continuous_const
  have hclosed : IsClosed (Set.range g) := (isCompact_range hcont).isClosed
  intro x hx hx1
  have hmem : x ∈ closure (Set.range g) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, h_loc_8214⟩ := exists_pow_lt_of_lt_one hε hpn
    obtain ⟨r, hr, z, hz, coordinate_height_bound_one, hxz⟩ := hN N x hx hx1
    choose c hc using fun k : Fin e => exists_root_power_expansion p ζ m hm h_loc_3135 (r k) (hr k)
    refine ⟨g c, ⟨c, rfl⟩, ?_⟩
    have mem_bot_of_is_algebraic : g c = ∑ k ∈ Finset.range e, r k * π ^ k := by
      rw [Finset.sum_range]
      exact Finset.sum_congr rfl fun k _ => by simp only [hc k]
    rw [dist_eq_norm, mem_bot_of_is_algebraic, hxz, add_sub_cancel_left, norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) N) coordinate_height_bound_one) h_loc_8214
  rw [hclosed.closure_eq] at hmem
  obtain ⟨c, rfl⟩ := hmem
  exact ⟨fun k => ∑ i : Fin m, algebraMap ℚ_[p] (PadicAlgCl p) (c k i : ℚ_[p]) * ζ ^ (i : ℕ),
    fun k => sum_powers_mem_bounded_product_ring p ζ m (c k), rfl⟩

theorem exists_uniformizer_frame_data (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] (π : PadicAlgCl p) (hπ : π ∈ F) (e : ℕ) (he : 0 < e)
    (h_loc_15252 : ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖) (com_102 : ∀ x ∈ F, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n)
    (ζ : PadicAlgCl p) (hζ : ζ ∈ F) (m : ℕ) (hm : 0 < m) (projection_intertwines_matrix : ¬ p ∣ m) (h_loc_3135 : ζ ^ m = 1)
    (hres : ∀ x ∈ F, ‖x‖ ≤ 1 → ∃ r ∈ BoundedProductRing p ζ, ‖x - r‖ < 1)
    (h_loc_16840 : ∀ r ∈ BoundedProductRing p ζ, r ≠ 0 → ∃ k : ℕ, ‖r‖ = ‖(p : PadicAlgCl p)‖ ^ k) :
    ∃ u : Polynomial (PadicAlgCl p), Frame p F e m ζ π u := by
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpp : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.mpr hp0
  have hrep := uniformizer_residue_expansion p F π hπ e he h_loc_15252 com_102 ζ hζ m hm h_loc_3135 hres
  have h_loc_8726 : π ^ e / (p : PadicAlgCl p) ∈ F := div_mem (pow_mem hπ e) (natCast_mem F p)
  have h_loc_20450 : ‖π ^ e / (p : PadicAlgCl p)‖ = 1 := by
    rw [norm_div, norm_pow, h_loc_15252, div_self hpp.ne']
  obtain ⟨s, hs, uniform_points_of_torsion_orbit_sum⟩ := hrep _ h_loc_8726 h_loc_20450.le
  obtain ⟨u, hu, hud, h_loc_5603⟩ := exists_bounded_polynomial_lift_1 p ζ π e he s hs
  have h_loc_13844 : π ^ e = (p : PadicAlgCl p) * u.eval π := by
    rw [h_loc_5603, ← uniform_points_of_torsion_orbit_sum]
    exact (mul_div_cancel₀ _ hp0).symm
  refine ⟨u, he, hm, projection_intertwines_matrix, h_loc_3135, hζ, hπ, hu, hud, h_loc_13844, by rw [h_loc_5603, ← uniform_points_of_torsion_orbit_sum, h_loc_20450], ?_, ?_, com_102⟩
  · intro x hx hx1
    obtain ⟨s', hs', hx'⟩ := hrep x hx hx1
    obtain ⟨U, hU, -, h_mem_1269⟩ := exists_bounded_polynomial_lift_1 p ζ π e he s' hs'
    exact ⟨U, hU, hx'.trans h_mem_1269.symm⟩
  · intro G hG hne_106
    obtain ⟨f, h_arg_5757⟩ : ∃ f : Polynomial (PadicAlgCl p),
        f = Polynomial.X ^ e - Polynomial.C (p : PadicAlgCl p) * u := ⟨_, rfl⟩
    rw [← h_arg_5757]
    have hfe : f.eval π = 0 := by
      rw [h_arg_5757]
      simp [h_loc_13844]
    have hcs : ∀ P : Polynomial (PadicAlgCl p), (∀ k, P.coeff k ∈ BoundedProductRing p ζ) →
        (↑P.coeffs : Set (PadicAlgCl p)) ⊆ BoundedProductRing p ζ := by
      intro P hP c hc
      obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
      exact hP n
    have h_loc_21738 : ∀ k, f.coeff k ∈ BoundedProductRing p ζ := by
      intro k
      rw [h_arg_5757, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]
      refine sub_mem ?_ (mul_mem (natCast_mem _ p) (hu k))
      split_ifs
      exacts [one_mem _, zero_mem _]
    have h_loc_14535 : f.natDegree = e := by
      rw [h_arg_5757, Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
      rw [Polynomial.natDegree_X_pow]
      exact (Polynomial.natDegree_C_mul_le _ _).trans_lt hud
    have hfm : f.Monic := by
      show f.leadingCoeff = 1
      rw [Polynomial.leadingCoeff, h_loc_14535, h_arg_5757, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self,
        Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hud, mul_zero, sub_zero]
    have h_loc_3630 := hcs f h_loc_21738
    have h_loc_2847 := hcs G hG
    have h_monic_42 : (f.toSubring (BoundedProductRing p ζ) h_loc_3630).Monic := (Polynomial.monic_toSubring _ _ _).mpr hfm
    have h_mem_1416 := Polynomial.modByMonic_add_div (G.toSubring (BoundedProductRing p ζ) h_loc_2847)
      (f.toSubring (BoundedProductRing p ζ) h_loc_3630)
    have is_unit_of_matrix_base_change := congrArg (Polynomial.map (BoundedProductRing p ζ).subtype) h_mem_1416
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_toSubring,
      Polynomial.map_toSubring] at is_unit_of_matrix_base_change
    have h_le_7125 : ∀ k, (Polynomial.map (BoundedProductRing p ζ).subtype
        (G.toSubring (BoundedProductRing p ζ) h_loc_2847 %ₘ f.toSubring (BoundedProductRing p ζ) h_loc_3630)).coeff k ∈ BoundedProductRing p ζ := by
      intro k
      rw [Polynomial.coeff_map]
      exact SetLike.coe_mem _
    have h_loc_13445 : (Polynomial.map (BoundedProductRing p ζ).subtype
        (G.toSubring (BoundedProductRing p ζ) h_loc_2847 %ₘ f.toSubring (BoundedProductRing p ζ) h_loc_3630)).natDegree < e := by
      rw [Polynomial.natDegree_map_eq_of_injective (BoundedProductRing p ζ).subtype_injective]
      have h1 := Polynomial.natDegree_modByMonic_lt (G.toSubring (BoundedProductRing p ζ) h_loc_2847) h_monic_42 (by
        intro h
        have h2 := congrArg Polynomial.natDegree h
        rw [Polynomial.natDegree_toSubring, h_loc_14535, Polynomial.natDegree_one] at h2
        omega)
      rwa [Polynomial.natDegree_toSubring, h_loc_14535] at h1
    have hSc : ∀ k, (Polynomial.map (BoundedProductRing p ζ).subtype
        (G.toSubring (BoundedProductRing p ζ) h_loc_2847 /ₘ f.toSubring (BoundedProductRing p ζ) h_loc_3630)).coeff k ∈ BoundedProductRing p ζ := by
      intro k
      rw [Polynomial.coeff_map]
      exact SetLike.coe_mem _
    generalize Polynomial.map (BoundedProductRing p ζ).subtype
      (G.toSubring (BoundedProductRing p ζ) h_loc_2847 %ₘ f.toSubring (BoundedProductRing p ζ) h_loc_3630) = R at is_unit_of_matrix_base_change h_le_7125 h_loc_13445
    generalize Polynomial.map (BoundedProductRing p ζ).subtype
      (G.toSubring (BoundedProductRing p ζ) h_loc_2847 /ₘ f.toSubring (BoundedProductRing p ζ) h_loc_3630) = S at is_unit_of_matrix_base_change hSc
    have hlo_118 : R.eval π = 0 := by
      have h5 := congrArg (Polynomial.eval π) is_unit_of_matrix_base_change
      rw [Polynomial.eval_add, Polynomial.eval_mul, hfe, zero_mul, add_zero, hne_106] at h5
      exact h5
    have hR := uniformizer_polynomial_bound_1 p π ζ e he h_loc_15252 h_loc_16840 R h_le_7125 h_loc_13445 hlo_118
    refine ⟨S, hSc, ?_⟩
    rw [← is_unit_of_matrix_base_change, hR, zero_add]

theorem norm_le_one_of_mem_bounded_product_ring {p : ℕ} [Fact p.Prime] {ζ : PadicAlgCl p} {m : ℕ} (hm : 0 < m)
    (h_loc_3135 : ζ ^ m = 1) : ∀ r ∈ BoundedProductRing p ζ, ‖r‖ ≤ 1 := by
  have hζ : ‖ζ‖ = 1 := by
    have h : ‖ζ‖ ^ m = 1 := by rw [← norm_pow, h_loc_3135, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 h
  intro r hr
  unfold BoundedProductRing at hr
  induction hr using Subring.closure_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨b, hb, rfl⟩
    · exact hζ.le
    · rw [norm_algebraMap']
      exact hb
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => exact (PadicAlgCl.isNonarchimedean p x y).trans (max_le hx hy)
  | neg x _ hx => rwa [norm_neg]
  | mul x y _ _ hx hy =>
    rw [norm_mul]
    exact (mul_le_mul hx hy (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))

theorem norm_eval_le_pow {p : ℕ} [Fact p.Prime] (P : Polynomial (PadicAlgCl p)) (n : ℕ)
    (hP : ∀ k, ‖P.coeff k‖ ≤ 1) (h_mem_1963 : ∀ k < n, P.coeff k = 0) (x : PadicAlgCl p)
    (hx : ‖x‖ ≤ 1) : ‖P.eval x‖ ≤ ‖x‖ ^ n := by
  rw [Polynomial.eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (pow_nonneg (norm_nonneg _) _) ?_
  intro k _
  by_cases hk : k < n
  · rw [h_mem_1963 k hk, zero_mul, norm_zero]
    exact pow_nonneg (norm_nonneg _) _
  · rw [norm_mul, norm_pow]
    calc ‖P.coeff k‖ * ‖x‖ ^ k ≤ 1 * ‖x‖ ^ k :=
          mul_le_mul_of_nonneg_right (hP k) (pow_nonneg (norm_nonneg _) _)
      _ = ‖x‖ ^ k := one_mul _
      _ ≤ ‖x‖ ^ n := pow_le_pow_of_le_one (norm_nonneg _) hx (not_lt.1 hk)

theorem frame_polynomial_comparison (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (G H : Polynomial (PadicAlgCl p)) (n : ℕ)
    (hG : ∀ k, G.coeff k ∈ BoundedProductRing p ζ) (hH : ∀ k, H.coeff k ∈ BoundedProductRing p ζ)
    (h_le_7775 : Polynomial.X ^ n ∣ G) (h_le_6175 : Polynomial.X ^ n ∣ H) (hGH : G.eval π = H.eval π) :
    ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
      ‖(p : PadicAlgCl p)‖ *
        ‖(e : PadicAlgCl p) - π * (Polynomial.derivative u).eval π / u.eval π‖ * ‖π‖ ^ n := by
  obtain ⟨he, hm, -, h_loc_3135, -, -, hu, -, h_loc_15252, hu1, -, height_ratio_le, -⟩ := hF
  have hR := norm_le_one_of_mem_bounded_product_ring hm h_loc_3135
  have h_loc_1476 : ∀ k, (G - H).coeff k ∈ BoundedProductRing p ζ := fun k => by
    rw [Polynomial.coeff_sub]
    exact Subring.sub_mem _ (hG k) (hH k)
  have hD0 : (G - H).eval π = 0 := by rw [Polynomial.eval_sub, hGH, sub_self]
  obtain ⟨S, hS, h_mem_2232⟩ := height_ratio_le (G - H) h_loc_1476 hD0
  have hp0 : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, norm_algebraMap']
    exact Padic.norm_p_lt_one
  have h_loc_6046 : ‖π‖ < 1 := by
    have h : ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, h_loc_15252, norm_mul, hu1, mul_one]
    by_contra hc
    have := one_le_pow₀ (n := e) (not_lt.1 hc)
    rw [h] at this
    exact absurd hp1 (not_lt.2 this)
  have hu0 : u.eval π ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu1
    exact zero_ne_one hu1
  have hXE : ¬ Polynomial.X ∣ (Polynomial.X ^ e - Polynomial.C (p : PadicAlgCl p) * u) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul]
    simp only [he.ne, ↓reduceIte, zero_sub, neg_eq_zero]
    intro h
    have hc0 : u.coeff 0 = 0 := (mul_eq_zero.1 h).resolve_left hp0
    have hle := norm_eval_le_pow u 1 (fun k => hR _ (hu k))
      (fun k hk => by rw [Nat.lt_one_iff.1 hk]; exact hc0) π h_loc_6046.le
    rw [hu1, pow_one] at hle
    exact absurd h_loc_6046 (not_lt.2 hle)
  have hXD : Polynomial.X ^ n ∣ G - H := dvd_sub h_le_7775 h_le_6175
  rw [h_mem_2232] at hXD
  have h_loc_9068 : Polynomial.X ^ n ∣ S :=
    Prime.pow_dvd_of_dvd_mul_left Polynomial.prime_X n hXE hXD
  have h_le_7875 : ‖S.eval π‖ ≤ ‖π‖ ^ n :=
    norm_eval_le_pow S n (fun k => hR _ (hS k)) (Polynomial.X_pow_dvd_iff.1 h_loc_9068) π h_loc_6046.le
  have h_loc_1940 : (Polynomial.X ^ e - Polynomial.C (p : PadicAlgCl p) * u).eval π = 0 := by
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, h_loc_15252, sub_self]
  have h_loc_12740 : π * π ^ (e - 1) = π ^ e := by rw [← pow_succ', Nat.sub_add_cancel he]
  have h3 : π * (Polynomial.derivative u).eval π / u.eval π * u.eval π =
      π * (Polynomial.derivative u).eval π := div_mul_cancel₀ _ hu0
  have key : π * (Polynomial.derivative
      (Polynomial.X ^ e - Polynomial.C (p : PadicAlgCl p) * u)).eval π =
      (p : PadicAlgCl p) * u.eval π *
        ((e : PadicAlgCl p) - π * (Polynomial.derivative u).eval π / u.eval π) := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C_mul,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    linear_combination (e : PadicAlgCl p) * h_loc_12740 + (e : PadicAlgCl p) * h_loc_15252 +
      (p : PadicAlgCl p) * h3
  have hlhs : π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π =
      π * (Polynomial.derivative (G - H)).eval π := by
    rw [Polynomial.derivative_sub, Polynomial.eval_sub, mul_sub]
  rw [hlhs, h_mem_2232, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_mul, h_loc_1940, zero_mul, add_zero, ← mul_assoc, key, norm_mul, norm_mul,
    norm_mul, hu1, mul_one]
  exact mul_le_mul_of_nonneg_left h_le_7875 (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem coeff_mul_mem_subring {R : Type*} [CommRing R] (S : Subring R) (f g : Polynomial R)
    (hf : ∀ k, f.coeff k ∈ S) (hg : ∀ k, g.coeff k ∈ S) : ∀ k, (f * g).coeff k ∈ S := by
  intro k
  rw [Polynomial.coeff_mul]
  exact S.sum_mem fun i _ => S.mul_mem (hf _) (hg _)

theorem coeff_add_mem_subring {R : Type*} [CommRing R] (S : Subring R) (f g : Polynomial R)
    (hf : ∀ k, f.coeff k ∈ S) (hg : ∀ k, g.coeff k ∈ S) : ∀ k, (f + g).coeff k ∈ S := by
  intro k
  rw [Polynomial.coeff_add]
  exact S.add_mem (hf _) (hg _)

theorem coeff_var_pow_mem_subring {R : Type*} [CommRing R] (S : Subring R) (j : ℕ) :
    ∀ k, (Polynomial.X ^ j : Polynomial R).coeff k ∈ S := by
  intro k
  rw [Polynomial.coeff_X_pow]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem coeff_const_mem_subring {R : Type*} [CommRing R] (S : Subring R) (a : R) (ha : a ∈ S) :
    ∀ k, (Polynomial.C a).coeff k ∈ S := by
  intro k
  rw [Polynomial.coeff_C]
  split_ifs
  · exact ha
  · exact S.zero_mem

theorem padic_prime_norm_between_zero_one (p : ℕ) [Fact p.Prime] :
    0 < ‖(p : PadicAlgCl p)‖ ∧ ‖(p : PadicAlgCl p)‖ < 1 := by
  have h : ‖(p : PadicAlgCl p)‖ = ‖(p : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p]
    exact PadicAlgCl.norm_extends p (p : ℚ_[p])
  rw [h]
  refine ⟨norm_pos_iff.mpr ?_, Padic.norm_p_lt_one⟩
  exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem frame_uniformizer_norm (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) :
    π ≠ 0 ∧ 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨he, -, -, -, -, -, -, -, h_loc_15252, hu1, -⟩ := hF
  obtain ⟨hp0, hp1⟩ := padic_prime_norm_between_zero_one p
  have hn : ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖ := by
    rw [← norm_pow, h_loc_15252, norm_mul, hu1, mul_one]
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow he.ne'] at hn
    exact hp0.ne hn
  refine ⟨uniformizer_ne_zero_1, norm_pos_iff.mpr uniformizer_ne_zero_1, ?_, hn⟩
  by_contra hc
  have := one_le_pow₀ (n := e) (not_lt.mp hc)
  linarith

theorem le_of_pow_le_pow_of_lt_one {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {i j : ℕ} (h : r ^ j ≤ r ^ i) :
    i ≤ j :=
  (pow_le_pow_iff_right_of_lt_one₀ h0 h1).mp h

theorem exists_mul_pow_le_one {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (c : ℝ) : ∃ N : ℕ, c * r ^ N ≤ 1 := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (by positivity : (0:ℝ) < |c| + 1)) h1
  refine ⟨N, ?_⟩
  have hc : c ≤ |c| := le_abs_self c
  have hrN : 0 ≤ r ^ N := by positivity
  calc c * r ^ N ≤ |c| * r ^ N := mul_le_mul_of_nonneg_right hc hrN
    _ ≤ (|c| + 1) * (|c| + 1)⁻¹ := by
        apply mul_le_mul (by linarith) hN.le hrN (by positivity)
    _ = 1 := mul_inv_cancel₀ (by positivity)

theorem frame_log_derivative_condition (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) :
    (e : PadicAlgCl p) - π * (Polynomial.derivative u).eval π / u.eval π ≠ 0 := by
  obtain ⟨uniformizer_ne_zero_1, -, -, -⟩ := frame_uniformizer_norm p F e m ζ π u hF
  obtain ⟨he, -, -, -, -, -, hu, exists_weighted_homogeneous_monic_relation, h_loc_15252, hu1, -, hmul, -⟩ := hF
  have hu0 : u.eval π ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu1
    exact zero_ne_one hu1
  intro hγ
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  set E : Polynomial (PadicAlgCl p) :=
    Polynomial.X ^ (k + 1) - Polynomial.C (p : PadicAlgCl p) * u with hE
  have h_le_6634 : E.natDegree = k + 1 := by
    rw [hE, Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;>
      rw [Polynomial.natDegree_X_pow]
    exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) exists_weighted_homogeneous_monic_relation
  have hlo_107 : ∀ j, E.coeff j ∈ BoundedProductRing p ζ := by
    intro j
    rw [hE, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    exact (BoundedProductRing p ζ).sub_mem (coeff_var_pow_mem_subring (BoundedProductRing p ζ) (k + 1) j)
      ((BoundedProductRing p ζ).mul_mem (natCast_mem _ p) (hu j))
  have h_loc_1476 : ∀ j, (Polynomial.derivative E).coeff j ∈ BoundedProductRing p ζ := by
    intro j
    rw [Polynomial.coeff_derivative]
    exact (BoundedProductRing p ζ).mul_mem (hlo_107 _) ((BoundedProductRing p ζ).add_mem (natCast_mem _ j) (BoundedProductRing p ζ).one_mem)
  have h_loc_19104 : π * (Polynomial.derivative E).eval π = 0 := by
    have h1 : π * (Polynomial.derivative E).eval π =
        (k + 1 : PadicAlgCl p) * π ^ (k + 1) - p * π * (Polynomial.derivative u).eval π := by
      rw [hE, Polynomial.derivative_sub, Polynomial.derivative_X_pow_succ,
        Polynomial.derivative_C_mul]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      ring
    rw [h1]
    have h2 : (p : PadicAlgCl p) = π ^ (k + 1) / u.eval π := by
      rw [h_loc_15252]; field_simp
    rw [h2]
    have h3 : ((↑(k + 1) : ℕ) : PadicAlgCl p) = π * (Polynomial.derivative u).eval π / u.eval π :=
      sub_eq_zero.mp hγ
    push_cast at h3
    rw [h3]
    field_simp
    ring
  have h_loc_18705 : (Polynomial.derivative E).eval π = 0 := by
    rcases mul_eq_zero.mp h_loc_19104 with h | h
    · exact absurd h uniformizer_ne_zero_1
    · exact h
  obtain ⟨S, -, hS⟩ := hmul _ h_loc_1476 h_loc_18705
  have hD0 : Polynomial.derivative E ≠ 0 := by
    intro h0
    have hc := congrArg (fun q => Polynomial.coeff q k) h0
    simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
    have h_loc_8860 : E.coeff (k + 1) = 1 := by
      rw [hE, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self,
        Polynomial.coeff_eq_zero_of_natDegree_lt exists_weighted_homogeneous_monic_relation, mul_zero, sub_zero]
    rw [h_loc_8860, one_mul] at hc
    exact (Nat.cast_add_one_ne_zero k) hc
  have h_loc_1940 : E ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at h_le_6634
    omega
  have hS0 : S ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hS
    exact hD0 hS
  have hlt := Polynomial.natDegree_derivative_lt (p := E) (by omega)
  rw [hS, Polynomial.natDegree_mul h_loc_1940 hS0] at hlt
  omega

theorem exists_frame_expansion (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (x : PadicAlgCl p) (hx : x ∈ F) (hx0 : x ≠ 0) :
    ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ BoundedProductRing p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 := by
  obtain ⟨uniformizer_ne_zero_1, h_lt_175, -, -⟩ := frame_uniformizer_norm p F e m ζ π u hF
  obtain ⟨-, -, -, -, -, h_mem_690, -, -, -, -, parabolic_lie_automorphism_exp_of_nilpotent_ad, -, com_102⟩ := hF
  obtain ⟨n, hn⟩ := com_102 x hx hx0
  have h_loc_4881 : π ^ n ∈ F := by
    rcases n with k | k
    · rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact pow_mem h_mem_690 k
    · rw [zpow_negSucc]
      exact inv_mem (pow_mem h_mem_690 _)
  have h_loc_8439 : π ^ n ≠ 0 := zpow_ne_zero n uniformizer_ne_zero_1
  have hy : ‖x / π ^ n‖ = 1 := by
    rw [norm_div, norm_zpow, hn, div_self (zpow_ne_zero n h_lt_175.ne')]
  obtain ⟨U, hU, h_mem_1269⟩ := parabolic_lie_automorphism_exp_of_nilpotent_ad (x / π ^ n) (div_mem hx h_loc_4881) hy.le
  refine ⟨(n, U), hU, ?_, ?_⟩
  · show x = π ^ n * U.eval π
    rw [← h_mem_1269, mul_div_cancel₀ _ h_loc_8439]
  · show ‖U.eval π‖ = 1
    rw [← h_mem_1269, hy]

theorem padic_frame_linear_estimate (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (γ : PadicAlgCl p) (h_ne_zero_669 : γ ≠ 0)
    (l : PadicAlgCl p → PadicAlgCl p)
    (hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ BoundedProductRing p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π)
    (x : PadicAlgCl p) (hx : x ∈ F) (hx0 : x ≠ 0) (N : ℕ) (hN : ‖x‖ * ‖π‖ ^ N ≤ 1) :
    ∃ P : Polynomial (PadicAlgCl p), ∃ j : ℕ, (∀ k, P.coeff k ∈ BoundedProductRing p ζ) ∧
      Polynomial.X ^ j ∣ P ∧ P.eval π = π ^ N * x ∧ ‖π‖ ^ j = ‖x‖ * ‖π‖ ^ N ∧
      π * (Polynomial.derivative P).eval π = π ^ N * x * ((N : PadicAlgCl p) + γ * l x) := by
  obtain ⟨uniformizer_ne_zero_1, h_lt_175, h_loc_6046, -⟩ := frame_uniformizer_norm p F e m ζ π u hF
  obtain ⟨⟨n, U⟩, hU, hxU, dedekind_valuation, h_le_2154⟩ := hl x hx hx0
  simp only at hU hxU dedekind_valuation h_le_2154
  have h_loc_10578 : U.eval π ≠ 0 := by
    intro h
    rw [h, norm_zero] at dedekind_valuation
    exact zero_ne_one dedekind_valuation
  have hxn : ‖x‖ = ‖π‖ ^ n := by rw [hxU, norm_mul, norm_zpow, dedekind_valuation, mul_one]
  have hnN : 0 ≤ n + N := by
    have h1 : ‖π‖ ^ (n + N) ≤ ‖π‖ ^ (0 : ℤ) := by
      rw [zpow_add₀ h_lt_175.ne', zpow_natCast, ← hxn, zpow_zero]
      exact hN
    exact (zpow_le_zpow_iff_right_of_lt_one₀ h_lt_175 h_loc_6046).mp h1
  set j := (n + N).toNat with hj
  have h_loc_6635 : (j : ℤ) = n + N := Int.toNat_of_nonneg hnN
  have hpj : π ^ j = π ^ N * π ^ n := by
    rw [← zpow_natCast, h_loc_6635, zpow_add₀ uniformizer_ne_zero_1, zpow_natCast, mul_comm]
  have h_loc_23852 : ‖π‖ ^ j = ‖x‖ * ‖π‖ ^ N := by
    rw [← norm_pow, hpj, norm_mul, norm_pow, norm_zpow, hxn, mul_comm]
  have h_loc_17870 : (j : PadicAlgCl p) = (N : PadicAlgCl p) + (n : PadicAlgCl p) := by
    have : ((j : ℤ) : PadicAlgCl p) = ((n + N : ℤ) : PadicAlgCl p) := by rw [h_loc_6635]
    push_cast at this
    rw [this, add_comm]
  refine ⟨Polynomial.X ^ j * U, j, coeff_mul_mem_subring _ _ _ (coeff_var_pow_mem_subring _ j) hU,
    dvd_mul_right _ _, ?_, h_loc_23852, ?_⟩
  · rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hpj, hxU]
    ring
  · have hD : π * (Polynomial.derivative (Polynomial.X ^ j * U)).eval π =
        (j : PadicAlgCl p) * π ^ j * U.eval π + π ^ j * (π * (Polynomial.derivative U).eval π) := by
      rw [Polynomial.derivative_mul]
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · rw [h0]
        simp
      · obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [hi, Polynomial.derivative_X_pow_succ]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        push_cast
        ring
    rw [hD, h_le_2154, h_loc_17870, hxU, hpj]
    field_simp
    ring

theorem frame_scalar_estimate (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (γ : PadicAlgCl p) (h_ne_zero_669 : γ ≠ 0)
    (l : PadicAlgCl p → PadicAlgCl p)
    (hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ BoundedProductRing p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π)
    (h_loc_9143 : ∀ (G H : Polynomial (PadicAlgCl p)) (n : ℕ), (∀ k, G.coeff k ∈ BoundedProductRing p ζ) →
      (∀ k, H.coeff k ∈ BoundedProductRing p ζ) → Polynomial.X ^ n ∣ G → Polynomial.X ^ n ∣ H →
      G.eval π = H.eval π →
      ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
        ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ n)
    (x : PadicAlgCl p) (hx : x ∈ F) (G : Polynomial (PadicAlgCl p)) (N K : ℕ)
    (hG : ∀ k, G.coeff k ∈ BoundedProductRing p ζ) (hGK : Polynomial.X ^ K ∣ G) (h_loc_10555 : G.eval π = π ^ N * x)
    (hxK : ‖x‖ * ‖π‖ ^ N ≤ ‖π‖ ^ K) :
    ‖π * (Polynomial.derivative G).eval π - π ^ N * x * ((N : PadicAlgCl p) + γ * l x)‖ ≤
      ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ K := by
  obtain ⟨-, h_lt_175, h_loc_6046, -⟩ := frame_uniformizer_norm p F e m ζ π u hF
  by_cases hx0 : x = 0
  · subst hx0
    have h := h_loc_9143 G 0 K hG (fun k => by simp [(BoundedProductRing p ζ).zero_mem]) hGK (dvd_zero _)
      (by rw [h_loc_10555]; simp)
    simpa using h
  · obtain ⟨P, j, hP, h_loc_21592, hPe, hjn, h_loc_22298⟩ := padic_frame_linear_estimate p F e m ζ π u hF γ h_ne_zero_669 l hl x hx hx0 N
      (hxK.trans (pow_le_one₀ h_lt_175.le h_loc_6046.le))
    have hKj : K ≤ j := le_of_pow_le_pow_of_lt_one h_lt_175 h_loc_6046 (by rw [hjn]; exact hxK)
    have h := h_loc_9143 G P K hG hP hGK ((pow_dvd_pow _ hKj).trans h_loc_21592) (by rw [h_loc_10555, hPe])
    rw [h_loc_22298] at h
    exact h

theorem frame_log_condition (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (γ : PadicAlgCl p) (h_ne_zero_669 : γ ≠ 0)
    (l : PadicAlgCl p → PadicAlgCl p)
    (hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ BoundedProductRing p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π)
    (h_loc_9143 : ∀ (G H : Polynomial (PadicAlgCl p)) (n : ℕ), (∀ k, G.coeff k ∈ BoundedProductRing p ζ) →
      (∀ k, H.coeff k ∈ BoundedProductRing p ζ) → Polynomial.X ^ n ∣ G → Polynomial.X ^ n ∣ H →
      G.eval π = H.eval π →
      ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
        ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ n)
    (a : PadicAlgCl p) (ha : a ∈ F) (b : PadicAlgCl p) (hb : b ∈ F) (ha0 : a ≠ 0)
    (analytic_polynomial_condition_of_special_linear : b ≠ 0) : ‖l (a * b) - l a - l b‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨uniformizer_ne_zero_1, h_lt_175, h_loc_6046, -⟩ := frame_uniformizer_norm p F e m ζ π u hF
  obtain ⟨N, hN⟩ := exists_mul_pow_le_one h_lt_175 h_loc_6046 (max ‖a‖ ‖b‖)
  have h_loc_24857 : ‖a‖ * ‖π‖ ^ N ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hN
  have h_le_2509 : ‖b‖ * ‖π‖ ^ N ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hN
  obtain ⟨has_bounded_polynomial_representation, i, hPa, h_arg_9133, h_arg_9717, hi, h_arg_13288⟩ :=
    padic_frame_linear_estimate p F e m ζ π u hF γ h_ne_zero_669 l hl a ha ha0 N h_loc_24857
  obtain ⟨Int_100, j, hPb, h_arg_8746, h_arg_6197, hj, h_arg_10873⟩ :=
    padic_frame_linear_estimate p F e m ζ π u hF γ h_ne_zero_669 l hl b hb analytic_polynomial_condition_of_special_linear N h_le_2509
  have h := frame_scalar_estimate p F e m ζ π u hF γ h_ne_zero_669 l hl h_loc_9143 (a * b) (F.mul_mem ha hb) (has_bounded_polynomial_representation * Int_100)
    (N + N) (i + j) (coeff_mul_mem_subring _ _ _ hPa hPb)
    (by rw [pow_add]; exact mul_dvd_mul h_arg_9133 h_arg_8746)
    (by rw [Polynomial.eval_mul, h_arg_9717, h_arg_6197]; ring)
    (le_of_eq (by rw [pow_add, pow_add, hi, hj, norm_mul]; ring))
  have hD : π * (Polynomial.derivative (has_bounded_polynomial_representation * Int_100)).eval π =
      (π * (Polynomial.derivative has_bounded_polynomial_representation).eval π) * Int_100.eval π +
        has_bounded_polynomial_representation.eval π * (π * (Polynomial.derivative Int_100).eval π) := by
    rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul]
    ring
  have hE : π * (Polynomial.derivative (has_bounded_polynomial_representation * Int_100)).eval π -
      π ^ (N + N) * (a * b) * (((N + N : ℕ) : PadicAlgCl p) + γ * l (a * b)) =
      -(π ^ (N + N) * a * b * γ * (l (a * b) - l a - l b)) := by
    rw [hD, h_arg_13288, h_arg_10873, h_arg_9717, h_arg_6197]
    push_cast
    ring
  rw [hE, norm_neg] at h
  have hM : 0 < ‖π‖ ^ (N + N) * ‖a‖ * ‖b‖ * ‖γ‖ := by
    have := norm_pos_iff.mpr ha0
    have := norm_pos_iff.mpr analytic_polynomial_condition_of_special_linear
    have := norm_pos_iff.mpr h_ne_zero_669
    positivity
  refine le_of_mul_le_mul_left ?_ hM
  calc ‖π‖ ^ (N + N) * ‖a‖ * ‖b‖ * ‖γ‖ * ‖l (a * b) - l a - l b‖
      = ‖π ^ (N + N) * a * b * γ * (l (a * b) - l a - l b)‖ := by
        simp only [norm_mul, norm_pow]
    _ ≤ ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ (i + j) := h
    _ = ‖π‖ ^ (N + N) * ‖a‖ * ‖b‖ * ‖γ‖ * ‖(p : PadicAlgCl p)‖ := by
        rw [pow_add, pow_add, hi, hj]
        ring

theorem frame_log_estimate (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (γ : PadicAlgCl p) (h_ne_zero_669 : γ ≠ 0)
    (l : PadicAlgCl p → PadicAlgCl p)
    (hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ BoundedProductRing p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π)
    (h_loc_9143 : ∀ (G H : Polynomial (PadicAlgCl p)) (n : ℕ), (∀ k, G.coeff k ∈ BoundedProductRing p ζ) →
      (∀ k, H.coeff k ∈ BoundedProductRing p ζ) → Polynomial.X ^ n ∣ G → Polynomial.X ^ n ∣ H →
      G.eval π = H.eval π →
      ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
        ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ n)
    (a : PadicAlgCl p) (ha : a ∈ F) (b : PadicAlgCl p) (hb : b ∈ F) :
    ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖ := by
  obtain ⟨uniformizer_ne_zero_1, h_lt_175, h_loc_6046, -⟩ := frame_uniformizer_norm p F e m ζ π u hF
  have hp0 := (padic_prime_norm_between_zero_one p).1
  by_cases ha0 : a = 0
  · subst ha0
    simp only [zero_add, zero_mul, sub_zero, sub_self, norm_zero]
    positivity
  by_cases analytic_polynomial_condition_of_special_linear : b = 0
  · subst analytic_polynomial_condition_of_special_linear
    simp only [add_zero, zero_mul, sub_self, norm_zero]
    positivity
  obtain ⟨N, hN⟩ := exists_mul_pow_le_one h_lt_175 h_loc_6046 (max ‖a‖ ‖b‖)
  have h_loc_24857 : ‖a‖ * ‖π‖ ^ N ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hN
  have h_le_2509 : ‖b‖ * ‖π‖ ^ N ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hN
  obtain ⟨has_bounded_polynomial_representation, i, hPa, h_arg_9133, h_arg_9717, hi, h_arg_13288⟩ :=
    padic_frame_linear_estimate p F e m ζ π u hF γ h_ne_zero_669 l hl a ha ha0 N h_loc_24857
  obtain ⟨Int_100, j, hPb, h_arg_8746, h_arg_6197, hj, h_arg_10873⟩ :=
    padic_frame_linear_estimate p F e m ζ π u hF γ h_ne_zero_669 l hl b hb analytic_polynomial_condition_of_special_linear N h_le_2509
  have stable_subspace_of_commuting_span : ‖π‖ ^ min i j = max ‖a‖ ‖b‖ * ‖π‖ ^ N := by
    rw [max_mul_of_nonneg _ _ (by positivity), ← hi, ← hj]
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_left (pow_le_pow_of_le_one h_lt_175.le h_loc_6046.le h)]
    · rw [min_eq_right h, max_eq_right (pow_le_pow_of_le_one h_lt_175.le h_loc_6046.le h)]
  have h := frame_scalar_estimate p F e m ζ π u hF γ h_ne_zero_669 l hl h_loc_9143 (a + b) (F.add_mem ha hb) (has_bounded_polynomial_representation + Int_100)
    N (min i j) (coeff_add_mem_subring _ _ _ hPa hPb)
    (dvd_add ((pow_dvd_pow _ (min_le_left i j)).trans h_arg_9133)
      ((pow_dvd_pow _ (min_le_right i j)).trans h_arg_8746))
    (by rw [Polynomial.eval_add, h_arg_9717, h_arg_6197]; ring)
    (by
      rw [stable_subspace_of_commuting_span]
      exact mul_le_mul_of_nonneg_right (PadicAlgCl.isNonarchimedean p a b) (by positivity))
  have hE : π * (Polynomial.derivative (has_bounded_polynomial_representation + Int_100)).eval π -
      π ^ N * (a + b) * ((N : PadicAlgCl p) + γ * l (a + b)) =
      -(π ^ N * γ * ((a + b) * l (a + b) - a * l a - b * l b)) := by
    rw [Polynomial.derivative_add, Polynomial.eval_add, mul_add, h_arg_13288, h_arg_10873]
    ring
  rw [hE, norm_neg, stable_subspace_of_commuting_span] at h
  have hM : 0 < ‖π‖ ^ N * ‖γ‖ := by
    have := norm_pos_iff.mpr h_ne_zero_669
    positivity
  refine le_of_mul_le_mul_left ?_ hM
  calc ‖π‖ ^ N * ‖γ‖ * ‖(a + b) * l (a + b) - a * l a - b * l b‖
      = ‖π ^ N * γ * ((a + b) * l (a + b) - a * l a - b * l b)‖ := by
        simp only [norm_mul, norm_pow]
    _ ≤ ‖(p : PadicAlgCl p)‖ * ‖γ‖ * (max ‖a‖ ‖b‖ * ‖π‖ ^ N) := h
    _ = ‖π‖ ^ N * ‖γ‖ * (‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖) := by ring

theorem frame_log_comparison (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (γ : PadicAlgCl p) (h_ne_zero_669 : γ ≠ 0)
    (l : PadicAlgCl p → PadicAlgCl p)
    (hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ BoundedProductRing p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π)
    (hγ : γ = (e : PadicAlgCl p) - π * (Polynomial.derivative u).eval π / u.eval π)
    (h_loc_9143 : ∀ (G H : Polynomial (PadicAlgCl p)) (n : ℕ), (∀ k, G.coeff k ∈ BoundedProductRing p ζ) →
      (∀ k, H.coeff k ∈ BoundedProductRing p ζ) → Polynomial.X ^ n ∣ G → Polynomial.X ^ n ∣ H →
      G.eval π = H.eval π →
      ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
        ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ n) :
    ‖l p - 1‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨uniformizer_ne_zero_1, h_lt_175, h_loc_6046, h_loc_15252⟩ := frame_uniformizer_norm p F e m ζ π u hF
  obtain ⟨hp0, hp1⟩ := padic_prime_norm_between_zero_one p
  have hF' := hF
  obtain ⟨he, -, -, -, -, -, hu, -, h_arg_10826, hu1, -⟩ := hF'
  have hu0 : u.eval π ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu1
    exact zero_ne_one hu1
  have hpne : (p : PadicAlgCl p) ≠ 0 := norm_pos_iff.mp hp0
  obtain ⟨P, j, hP, h_loc_21592, hPe, hjn, h_loc_22298⟩ := padic_frame_linear_estimate p F e m ζ π u hF γ h_ne_zero_669 l hl p
    (IntermediateField.natCast_mem F p) hpne 0 (by rw [pow_zero, mul_one]; exact hp1.le)
  rw [pow_zero, mul_one] at hjn
  rw [pow_zero, one_mul] at hPe h_loc_22298
  have h_loc_24662 : e ≤ j := le_of_pow_le_pow_of_lt_one h_lt_175 h_loc_6046 (by rw [hjn, h_loc_15252])
  have h := h_loc_9143 (P * u) (Polynomial.X ^ e) e (coeff_mul_mem_subring _ _ _ hP hu)
    (coeff_var_pow_mem_subring _ e) (dvd_mul_of_dvd_left ((pow_dvd_pow _ h_loc_24662).trans h_loc_21592) _) dvd_rfl
    (by rw [Polynomial.eval_mul, hPe, Polynomial.eval_pow, Polynomial.eval_X, h_arg_10826])
  have hXe : π * (Polynomial.derivative (Polynomial.X ^ e)).eval π = e * π ^ e := by
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    rw [Polynomial.derivative_X_pow_succ]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    push_cast
    ring
  have hE : π * (Polynomial.derivative (P * u)).eval π -
      π * (Polynomial.derivative (Polynomial.X ^ e)).eval π =
      (p : PadicAlgCl p) * u.eval π * γ * (l p - 1) := by
    rw [hXe, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, hPe, h_arg_10826]
    have analytic_norm_bound_eq : π * ((Polynomial.derivative P).eval π * u.eval π) =
        (π * (Polynomial.derivative P).eval π) * u.eval π := by ring
    rw [mul_add, analytic_norm_bound_eq, h_loc_22298]
    simp only [Nat.cast_zero, zero_add]
    rw [hγ]
    field_simp
    ring
  rw [hE, h_loc_15252] at h
  have hM : 0 < ‖(p : PadicAlgCl p)‖ * ‖γ‖ := by
    have := norm_pos_iff.mpr h_ne_zero_669
    positivity
  refine le_of_mul_le_mul_left ?_ hM
  calc ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖l p - 1‖
      = ‖(p : PadicAlgCl p) * u.eval π * γ * (l p - 1)‖ := by
        simp only [norm_mul, hu1, mul_one]
    _ ≤ ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖(p : PadicAlgCl p)‖ := h

theorem frame_log_bound (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (γ : PadicAlgCl p) (h_ne_zero_669 : γ ≠ 0)
    (l : PadicAlgCl p → PadicAlgCl p)
    (hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ BoundedProductRing p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π)
    (h_loc_9143 : ∀ (G H : Polynomial (PadicAlgCl p)) (n : ℕ), (∀ k, G.coeff k ∈ BoundedProductRing p ζ) →
      (∀ k, H.coeff k ∈ BoundedProductRing p ζ) → Polynomial.X ^ n ∣ G → Polynomial.X ^ n ∣ H →
      G.eval π = H.eval π →
      ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
        ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ n) (b : ℚ_[p]) (hb : ‖b‖ = 1) :
    ‖l (algebraMap ℚ_[p] (PadicAlgCl p) b)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  set x := algebraMap ℚ_[p] (PadicAlgCl p) b with h_arg_1444
  have hx1 : ‖x‖ = 1 := by rw [h_arg_1444, ← hb]; exact PadicAlgCl.norm_extends p b
  have hxR : x ∈ BoundedProductRing p ζ :=
    Subring.subset_closure (Set.mem_insert_of_mem _ ⟨b, le_of_eq hb, rfl⟩)
  have h := frame_scalar_estimate p F e m ζ π u hF γ h_ne_zero_669 l hl h_loc_9143 x (F.algebraMap_mem b)
    (Polynomial.C x) 0 0 (coeff_const_mem_subring _ x hxR) (by rw [pow_zero]; exact one_dvd _)
    (by rw [Polynomial.eval_C, pow_zero, one_mul]) (by rw [hx1, pow_zero, mul_one])
  have hE : π * (Polynomial.derivative (Polynomial.C x)).eval π -
      π ^ 0 * x * (((0 : ℕ) : PadicAlgCl p) + γ * l x) = -(x * γ * l x) := by
    rw [Polynomial.derivative_C]
    simp only [Polynomial.eval_zero, mul_zero, pow_zero, one_mul, Nat.cast_zero, zero_add,
      zero_sub]
    ring
  rw [hE, norm_neg, pow_zero, mul_one] at h
  have hM : 0 < ‖γ‖ := norm_pos_iff.mpr h_ne_zero_669
  refine le_of_mul_le_mul_left ?_ hM
  calc ‖γ‖ * ‖l x‖ = ‖x * γ * l x‖ := by simp only [norm_mul, hx1, one_mul]
    _ ≤ ‖(p : PadicAlgCl p)‖ * ‖γ‖ := h
    _ = ‖γ‖ * ‖(p : PadicAlgCl p)‖ := mul_comm _ _

theorem frame_of_polynomial_comparison (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u)
    (h_loc_9143 : ∀ (G H : Polynomial (PadicAlgCl p)) (n : ℕ), (∀ k, G.coeff k ∈ BoundedProductRing p ζ) →
      (∀ k, H.coeff k ∈ BoundedProductRing p ζ) → Polynomial.X ^ n ∣ G → Polynomial.X ^ n ∣ H →
      G.eval π = H.eval π →
      ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
        ‖(p : PadicAlgCl p)‖ *
          ‖(e : PadicAlgCl p) - π * (Polynomial.derivative u).eval π / u.eval π‖ * ‖π‖ ^ n) :
    ∃ l : PadicAlgCl p → PadicAlgCl p, Num_100 p F l := by
  have hrep := exists_frame_expansion p F e m ζ π u hF
  have h_ne_zero_669 := frame_log_derivative_condition p F e m ζ π u hF
  set γ := (e : PadicAlgCl p) - π * (Polynomial.derivative u).eval π / u.eval π with hγ
  obtain ⟨l, h_arg_66⟩ : ∃ l : PadicAlgCl p → PadicAlgCl p, l = fun x =>
      if h : x ∈ F ∧ x ≠ 0 then
        (((Classical.choose (hrep x h.1 h.2)).1 : PadicAlgCl p) +
          π * (Polynomial.derivative (Classical.choose (hrep x h.1 h.2)).2).eval π /
            (Classical.choose (hrep x h.1 h.2)).2.eval π) / γ
      else 0 := ⟨_, rfl⟩
  have hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ BoundedProductRing p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π := by
    intro x hx hx0
    obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (hrep x hx hx0)
    refine ⟨_, h1, h2, h3, ?_⟩
    rw [h_arg_66]
    dsimp only
    rw [dif_pos ⟨hx, hx0⟩, mul_div_cancel₀ _ h_ne_zero_669]
  refine ⟨l, fun a ha b hb ha0 analytic_polynomial_condition_of_special_linear => ?_, fun a ha b hb => ?_, ?_, fun b hb => ?_⟩
  · exact frame_log_condition p F e m ζ π u hF γ h_ne_zero_669 l hl h_loc_9143 a ha b hb ha0 analytic_polynomial_condition_of_special_linear
  · exact frame_log_estimate p F e m ζ π u hF γ h_ne_zero_669 l hl h_loc_9143 a ha b hb
  · exact frame_log_comparison p F e m ζ π u hF γ h_ne_zero_669 l hl hγ h_loc_9143
  · exact frame_log_bound p F e m ζ π u hF γ h_ne_zero_669 l hl h_loc_9143 b hb

theorem padic_closure_norm_add_le {p : ℕ} [Fact p.Prime] (x y : PadicAlgCl p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem norm_add_three_le {p : ℕ} [Fact p.Prime] (x y z : PadicAlgCl p) {c : ℝ} (hx : ‖x‖ ≤ c)
    (hy : ‖y‖ ≤ c) (hz : ‖z‖ ≤ c) : ‖x + y + z‖ ≤ c :=
  (padic_closure_norm_add_le _ _).trans (max_le ((padic_closure_norm_add_le _ _).trans (max_le hx hy)) hz)

theorem norm_log_one_le_prime {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {l : PadicAlgCl p → PadicAlgCl p} (hl : Num_100 p F l) : ‖l 1‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  have h := hl.1 1 F.one_mem 1 F.one_mem one_ne_zero one_ne_zero
  rwa [mul_one, sub_self, zero_sub, norm_neg] at h

theorem unit_ball_pair_estimate {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {l : PadicAlgCl p → PadicAlgCl p} (hl : Num_100 p F l) {a b : PadicAlgCl p} (ha : a ∈ F)
    (hb : b ∈ F) (harnack_imaginary_part : ‖a‖ ≤ 1) (hb1 : ‖b‖ ≤ 1) (dependent_of_height_axioms : ‖a * l a‖ ≤ ‖(p : PadicAlgCl p)‖)
    (hbl : ‖b * l b‖ ≤ ‖(p : PadicAlgCl p)‖) : ‖a * b * l (a * b)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  by_cases ha0 : a = 0
  · rw [ha0, zero_mul, zero_mul, norm_zero]
    exact norm_nonneg _
  by_cases analytic_polynomial_condition_of_special_linear : b = 0
  · rw [analytic_polynomial_condition_of_special_linear, mul_zero, zero_mul, norm_zero]
    exact norm_nonneg _
  have hE := hl.1 a ha b hb ha0 analytic_polynomial_condition_of_special_linear
  have e : a * b * l (a * b) =
      b * (a * l a) + a * (b * l b) + a * b * (l (a * b) - l a - l b) := by ring
  rw [e]
  refine norm_add_three_le _ _ _ ?_ ?_ ?_
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb1).trans dependent_of_height_axioms
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) harnack_imaginary_part).trans hbl
  · rw [norm_mul, norm_mul]
    have hab : ‖a‖ * ‖b‖ ≤ 1 := (mul_le_of_le_one_left (norm_nonneg _) harnack_imaginary_part).trans hb1
    exact (mul_le_of_le_one_left (norm_nonneg _) hab).trans hE

theorem window_power_bound {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {l : PadicAlgCl p → PadicAlgCl p} (hl : Num_100 p F l) {x : PadicAlgCl p} (hx : x ∈ F)
    (hx1 : ‖x‖ ≤ 1) (hxl : ‖x * l x‖ ≤ ‖(p : PadicAlgCl p)‖) (k : ℕ) :
    x ^ k ∈ F ∧ ‖x ^ k‖ ≤ 1 ∧ ‖x ^ k * l (x ^ k)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul, norm_one]
    exact ⟨F.one_mem, le_rfl, norm_log_one_le_prime hl⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [pow_succ]
    refine ⟨F.mul_mem h1 hx, ?_, unit_ball_pair_estimate hl h1 hx h2 hx1 h3 hxl⟩
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans hx1

theorem log_pow_error_le {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {l : PadicAlgCl p → PadicAlgCl p} (hl : Num_100 p F l) {ζ : PadicAlgCl p} (h_loc_2754 : ζ ∈ F)
    (prime_measure_eq_1 : ζ ≠ 0) (k : ℕ) : ‖l (ζ ^ k) - k * l ζ‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, sub_zero]
    exact norm_log_one_le_prime hl
  | succ k ih =>
    have hE := hl.1 (ζ ^ k) (pow_mem h_loc_2754 k) ζ h_loc_2754 (pow_ne_zero k prime_measure_eq_1) prime_measure_eq_1
    have e : l (ζ ^ (k + 1)) - ((k + 1 : ℕ) : PadicAlgCl p) * l ζ =
        (l (ζ ^ k * ζ) - l (ζ ^ k) - l ζ) + (l (ζ ^ k) - k * l ζ) := by
      rw [pow_succ]
      push_cast
      ring
    rw [e]
    exact (padic_closure_norm_add_le _ _).trans (max_le hE ih)

theorem norm_prime_to_p_eq_one {p : ℕ} [Fact p.Prime] {m : ℕ} (projection_intertwines_matrix : ¬ p ∣ m) :
    ‖(m : PadicAlgCl p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) m, PadicAlgCl.norm_extends,
    Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2 projection_intertwines_matrix

theorem window_padic_integer_bound {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {l : PadicAlgCl p → PadicAlgCl p} (hl : Num_100 p F l) (b : ℚ_[p]) (hb : ‖b‖ ≤ 1) :
    ‖algebraMap ℚ_[p] (PadicAlgCl p) b * l (algebraMap ℚ_[p] (PadicAlgCl p) b)‖ ≤
      ‖(p : PadicAlgCl p)‖ := by
  by_cases analytic_polynomial_condition_of_special_linear : b = 0
  · rw [analytic_polynomial_condition_of_special_linear, map_zero, zero_mul, norm_zero]
    exact norm_nonneg _
  set x : ℤ_[p] := ⟨b, hb⟩ with h_arg_1444
  have hx : x ≠ 0 := fun h => analytic_polynomial_condition_of_special_linear (congrArg Subtype.val h)
  have hs := congrArg (fun y : ℤ_[p] => (y : ℚ_[p])) (PadicInt.unitCoeff_spec hx)
  simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] at hs
  set u : ℚ_[p] := ((PadicInt.unitCoeff hx : ℤ_[p]) : ℚ_[p]) with h_arg_9824
  have hu : ‖u‖ = 1 := by
    rw [h_arg_9824, ← PadicInt.norm_def]
    exact PadicInt.norm_units _
  have hbx : b = u * (p : ℚ_[p]) ^ x.valuation := hs
  have h_loc_17082 : (p : PadicAlgCl p) ∈ F := F.natCast_mem p
  have hp1 : ‖(p : PadicAlgCl p)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) p
  have mul_map_div_of_fixed : ‖l p‖ ≤ 1 := by
    have h := padic_closure_norm_add_le (l p - 1) 1
    rw [sub_add_cancel, norm_one] at h
    exact h.trans (max_le (hl.2.2.1.trans hp1) le_rfl)
  have mat_106 : ‖(p : PadicAlgCl p) * l p‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) mul_map_div_of_fixed
  obtain ⟨h_loc_22416, hP1, hPl⟩ := window_power_bound hl h_loc_17082 hp1 mat_106 x.valuation
  have dedekind_valuation : ‖algebraMap ℚ_[p] (PadicAlgCl p) u‖ = 1 := by rw [PadicAlgCl.norm_extends, hu]
  have hle_119 : ‖algebraMap ℚ_[p] (PadicAlgCl p) u * l (algebraMap ℚ_[p] (PadicAlgCl p) u)‖ ≤
      ‖(p : PadicAlgCl p)‖ := by
    rw [norm_mul, dedekind_valuation, one_mul]
    exact hl.2.2.2 u hu
  have e : algebraMap ℚ_[p] (PadicAlgCl p) b =
      algebraMap ℚ_[p] (PadicAlgCl p) u * (p : PadicAlgCl p) ^ x.valuation := by
    rw [hbx, map_mul, map_pow, map_natCast]
  rw [e]
  exact unit_ball_pair_estimate hl (F.algebraMap_mem u) h_loc_22416 dedekind_valuation.le hP1 hle_119 hPl

theorem prime_power_window_estimate_2 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (ζ : PadicAlgCl p) (m : ℕ) (hm : 0 < m) (projection_intertwines_matrix : ¬ p ∣ m) (h_loc_3135 : ζ ^ m = 1) (h_loc_2754 : ζ ∈ F)
    (l : PadicAlgCl p → PadicAlgCl p) (hl : Num_100 p F l) :
    ∀ r ∈ BoundedProductRing p ζ, ‖r * l r‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  intro r hr
  have hr' : r ∈ Subring.closure
      (insert ζ (algebraMap ℚ_[p] (PadicAlgCl p) '' {b | ‖b‖ ≤ 1})) := hr
  have prime_measure_eq_1 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at h_loc_3135
    exact zero_ne_one h_loc_3135
  have hζ1 : ‖ζ‖ = 1 := by
    have h := congrArg norm h_loc_3135
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 h
  refine (Subring.closure_induction
    (p := fun x _ => x ∈ F ∧ ‖x‖ ≤ 1 ∧ ‖x * l x‖ ≤ ‖(p : PadicAlgCl p)‖)
    ?_ ?_ ?_ ?_ ?_ ?_ hr').2.2
  · intro x hx
    rcases hx with hx | ⟨b, hb, rfl⟩
    · subst x
      refine ⟨h_loc_2754, hζ1.le, ?_⟩
      have hk := log_pow_error_le hl h_loc_2754 prime_measure_eq_1 m
      rw [h_loc_3135] at hk
      have h := padic_closure_norm_add_le (l 1) (-(l 1 - m * l ζ))
      rw [norm_neg, ← sub_eq_add_neg, sub_sub_cancel, norm_mul, norm_prime_to_p_eq_one projection_intertwines_matrix,
        one_mul] at h
      rw [norm_mul, hζ1, one_mul]
      exact h.trans (max_le (norm_log_one_le_prime hl) hk)
    · have hb' : ‖b‖ ≤ 1 := hb
      refine ⟨F.algebraMap_mem b, ?_, window_padic_integer_bound hl b hb'⟩
      rw [PadicAlgCl.norm_extends]
      exact hb'
  · refine ⟨F.zero_mem, by rw [norm_zero]; exact zero_le_one, ?_⟩
    rw [zero_mul, norm_zero]
    exact norm_nonneg _
  · refine ⟨F.one_mem, norm_one.le, ?_⟩
    rw [one_mul]
    exact norm_log_one_le_prime hl
  · rintro x y - - ⟨hxF, hx1, hxl⟩ ⟨definable_irreducible_chart_criterion, hy1, uniform_points_of_field_descent⟩
    refine ⟨F.add_mem hxF definable_irreducible_chart_criterion, (padic_closure_norm_add_le _ _).trans (max_le hx1 hy1), ?_⟩
    have hE := hl.2.1 x hxF y definable_irreducible_chart_criterion
    have e : (x + y) * l (x + y) =
        x * l x + y * l y + ((x + y) * l (x + y) - x * l x - y * l y) := by ring
    rw [e]
    exact norm_add_three_le _ _ _ hxl uniform_points_of_field_descent
      (hE.trans (mul_le_of_le_one_right (norm_nonneg _) (max_le hx1 hy1)))
  · rintro x - ⟨hxF, hx1, hxl⟩
    refine ⟨F.neg_mem hxF, by rw [norm_neg]; exact hx1, ?_⟩
    have hE := hl.2.1 x hxF (-x) (F.neg_mem hxF)
    rw [norm_neg] at hE
    have e : -x * l (-x) =
        -(x * l x) + -((x + -x) * l (x + -x) - x * l x - -x * l (-x)) := by ring
    rw [e]
    refine (padic_closure_norm_add_le _ _).trans (max_le ?_ ?_)
    · rw [norm_neg]
      exact hxl
    · rw [norm_neg]
      exact hE.trans (mul_le_of_le_one_right (norm_nonneg _) (max_le hx1 hx1))
  · rintro x y - - ⟨hxF, hx1, hxl⟩ ⟨definable_irreducible_chart_criterion, hy1, uniform_points_of_field_descent⟩
    refine ⟨F.mul_mem hxF definable_irreducible_chart_criterion, ?_, unit_ball_pair_estimate hl hxF definable_irreducible_chart_criterion hx1 hy1 hxl uniform_points_of_field_descent⟩
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx1).trans hy1

theorem norm_add_le_max_1 (p : ℕ) [Fact p.Prime] (x y : PadicAlgCl p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem norm_prime_le_one_1 (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) p

theorem norm_prime_lt_one_3 (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ < 1 := by
  have h : ‖(algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]))‖ = ‖(p : ℚ_[p])‖ :=
    PadicAlgCl.norm_extends (p := p) _
  rw [map_natCast] at h
  rw [h]
  exact Padic.norm_p_lt_one

theorem norm_eq_one_of_close_to_one (p : ℕ) [Fact p.Prime] (z : PadicAlgCl p)
    (hz : ‖z - 1‖ ≤ ‖(p : PadicAlgCl p)‖) : ‖z‖ = 1 := by
  have h3 : ‖z - 1‖ < 1 := hz.trans_lt (norm_prime_lt_one_3 p)
  have h1 := norm_add_le_max_1 p (z - 1) 1
  rw [sub_add_cancel, norm_one] at h1
  have h2 := norm_add_le_max_1 p z (-(z - 1))
  rw [show z + -(z - 1) = 1 by ring, norm_one, norm_neg] at h2
  apply le_antisymm (h1.trans (max_le h3.le le_rfl))
  by_contra h4
  rw [not_le] at h4
  have := max_lt h4 h3
  linarith

theorem norm_add_three_le_1 (p : ℕ) [Fact p.Prime] (a b d : PadicAlgCl p) (B : ℝ) (ha : ‖a‖ ≤ B)
    (hb : ‖b‖ ≤ B) (hd : ‖d‖ ≤ B) : ‖a + b + d‖ ≤ B :=
  (norm_add_le_max_1 p _ _).trans (max_le ((norm_add_le_max_1 p _ _).trans (max_le ha hb)) hd)

theorem norm_scaled_sub_le_prime (p : ℕ) [Fact p.Prime] (c X Y : PadicAlgCl p) (hc : ‖c‖ ≤ 1)
    (hX : ‖X‖ ≤ ‖(p : PadicAlgCl p)‖) (hY : ‖Y‖ ≤ ‖(p : PadicAlgCl p)‖) :
    ‖c * X - Y‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  rw [sub_eq_add_neg]
  refine (norm_add_le_max_1 p _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hX
  · rw [norm_neg]; exact hY

theorem mem_field_and_norm_le_one (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (ζ : PadicAlgCl p) (m : ℕ) (hm : 0 < m) (h_loc_3135 : ζ ^ m = 1) (hζ : ζ ∈ F)
    {r : PadicAlgCl p} (hr : r ∈ BoundedProductRing p ζ) : r ∈ F ∧ ‖r‖ ≤ 1 := by
  induction hr using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · rw [hx]
      refine ⟨hζ, ?_⟩
      have h1 : ‖ζ‖ ^ m = 1 := by rw [← norm_pow, h_loc_3135, norm_one]
      exact le_of_eq ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp h1)
    · exact ⟨F.algebraMap_mem b, (PadicAlgCl.norm_extends (p := p) b).le.trans hb⟩
  | zero => exact ⟨zero_mem F, by simp⟩
  | one => exact ⟨one_mem F, by simp⟩
  | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, (norm_add_le_max_1 p x y).trans (max_le hx.2 hy.2)⟩
  | neg x _ hx => exact ⟨neg_mem hx.1, by rw [norm_neg]; exact hx.2⟩
  | mul x y _ _ hx hy =>
    refine ⟨mul_mem hx.1 hy.1, ?_⟩
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx.2).trans hy.2

theorem log_pow_error_le_1 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (l : PadicAlgCl p → PadicAlgCl p) (hl : Num_100 p F l) (π : PadicAlgCl p) (hπ : π ∈ F)
    (uniformizer_ne_zero_1 : π ≠ 0) (k : ℕ) : ‖l (π ^ k) - k * l π‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  induction k with
  | zero =>
    have h := hl.1 1 (one_mem F) 1 (one_mem F) one_ne_zero one_ne_zero
    have e1 : l (1 * 1) - l 1 - l 1 = -(l (π ^ 0) - ((0 : ℕ) : PadicAlgCl p) * l π) := by
      simp
    rw [e1, norm_neg] at h
    exact h
  | succ k ih =>
    have h := hl.1 (π ^ k) (pow_mem hπ k) π hπ (pow_ne_zero k uniformizer_ne_zero_1) uniformizer_ne_zero_1
    have e1 : l (π ^ (k + 1)) - ((k + 1 : ℕ) : PadicAlgCl p) * l π =
        (l (π ^ k * π) - l (π ^ k) - l π) + (l (π ^ k) - k * l π) := by
      rw [pow_succ]; push_cast; ring
    rw [e1]
    exact (norm_add_le_max_1 p _ _).trans (max_le h ih)

theorem window_uniformizer_product_bound (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (l : PadicAlgCl p → PadicAlgCl p) (hl : Num_100 p F l) (π : PadicAlgCl p) (hπ : π ∈ F)
    (uniformizer_ne_zero_1 : π ≠ 0) (h_loc_6046 : ‖π‖ ≤ 1) (r : PadicAlgCl p) (h_loc_11683 : r ∈ F) (hr1 : ‖r‖ ≤ 1)
    (h_loc_14562 : ‖r * l r‖ ≤ ‖(p : PadicAlgCl p)‖) (k : ℕ) :
    ‖r * π ^ k * l (r * π ^ k) - k * r * π ^ k * l π‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  by_cases hr0 : r = 0
  · subst hr0
    have e0 : (0 : PadicAlgCl p) * π ^ k * l (0 * π ^ k) - k * 0 * π ^ k * l π = 0 := by ring
    rw [e0, norm_zero]
    exact norm_nonneg _
  · have h1 := hl.1 r h_loc_11683 (π ^ k) (pow_mem hπ k) hr0 (pow_ne_zero k uniformizer_ne_zero_1)
    have h2 := log_pow_error_le_1 p F l hl π hπ uniformizer_ne_zero_1 k
    have hpk : ‖π ^ k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h_loc_6046
    have h_le_2357 : ‖r * π ^ k‖ ≤ 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hr1).trans hpk
    have e1 : r * π ^ k * l (r * π ^ k) - k * r * π ^ k * l π = π ^ k * (r * l r) +
        r * π ^ k * ((l (r * π ^ k) - l r - l (π ^ k)) + (l (π ^ k) - k * l π)) := by ring
    rw [e1]
    refine (norm_add_le_max_1 p _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hpk).trans h_loc_14562
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) h_le_2357).trans
        ((norm_add_le_max_1 p _ _).trans (max_le h1 h2))

theorem uniformizer_series_bound (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (l : PadicAlgCl p → PadicAlgCl p) (hl : Num_100 p F l) (π : PadicAlgCl p) (hπ : π ∈ F)
    (uniformizer_ne_zero_1 : π ≠ 0) (h_loc_6046 : ‖π‖ ≤ 1) (a : ℕ → PadicAlgCl p)
    (ha : ∀ k, a k ∈ F ∧ ‖a k‖ ≤ 1 ∧ ‖a k * l (a k)‖ ≤ ‖(p : PadicAlgCl p)‖) (s : Finset ℕ) :
    (∑ k ∈ s, a k * π ^ k) ∈ F ∧ ‖∑ k ∈ s, a k * π ^ k‖ ≤ 1 ∧
      ‖(∑ k ∈ s, a k * π ^ k) * l (∑ k ∈ s, a k * π ^ k) -
        (∑ k ∈ s, (k : PadicAlgCl p) * a k * π ^ k) * l π‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, zero_mul, sub_self, norm_zero]
    exact ⟨zero_mem F, zero_le_one, norm_nonneg _⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    obtain ⟨h_mem_130, hS1, hS⟩ := ih
    generalize (∑ k ∈ s, a k * π ^ k) = S at h_mem_130 hS1 hS ⊢
    generalize (∑ k ∈ s, (k : PadicAlgCl p) * a k * π ^ k) = T at hS ⊢
    have htF : a j * π ^ j ∈ F := mul_mem (ha j).1 (pow_mem hπ j)
    have hpj : ‖π ^ j‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h_loc_6046
    have mem_base_of_mem_dvr_localizations : ‖a j * π ^ j‖ ≤ 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (ha j).2.1).trans hpj
    refine ⟨add_mem htF h_mem_130, (norm_add_le_max_1 p _ _).trans (max_le mem_base_of_mem_dvr_localizations hS1), ?_⟩
    have h2 := hl.2.1 (a j * π ^ j) htF S h_mem_130
    have h3 := window_uniformizer_product_bound p F l hl π hπ uniformizer_ne_zero_1 h_loc_6046 (a j) (ha j).1 (ha j).2.1 (ha j).2.2 j
    have e1 : (a j * π ^ j + S) * l (a j * π ^ j + S) -
        ((j : PadicAlgCl p) * a j * π ^ j + T) * l π =
        ((a j * π ^ j + S) * l (a j * π ^ j + S) - a j * π ^ j * l (a j * π ^ j) - S * l S) +
        (a j * π ^ j * l (a j * π ^ j) - j * a j * π ^ j * l π) + (S * l S - T * l π) := by
      ring
    rw [e1]
    refine norm_add_three_le_1 p _ _ _ _ ?_ h3 hS
    exact h2.trans (mul_le_of_le_one_right (norm_nonneg _) (max_le mem_base_of_mem_dvr_localizations hS1))

theorem uniformizer_expansion (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (L : PadicAlgCl p → PadicAlgCl p) (hL : Num_100 p F L) (π : PadicAlgCl p) (hπ : π ∈ F)
    (uniformizer_ne_zero_1 : π ≠ 0) (e : ℕ) (v : PadicAlgCl p) (h_loc_12629 : v ∈ F) (hv1 : ‖v‖ = 1)
    (h_loc_15252 : π ^ e = (p : PadicAlgCl p) * v) (T : PadicAlgCl p)
    (hP : ‖v * L v - T * L π‖ ≤ ‖(p : PadicAlgCl p)‖) :
    ‖((e : PadicAlgCl p) - T / v) * L π - 1‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  have height_cons_one_le_sum : v ≠ 0 := by
    intro h; rw [h, norm_zero] at hv1; exact zero_ne_one hv1
  have hpne : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hA := log_pow_error_le_1 p F L hL π hπ uniformizer_ne_zero_1 e
  rw [h_loc_15252] at hA
  have hB := hL.1 (p : PadicAlgCl p) (natCast_mem F p) v h_loc_12629 hpne height_cons_one_le_sum
  have hC := hL.2.2.1
  have h_loc_23247 : v⁻¹ * (v * L v) = L v := by rw [← mul_assoc, inv_mul_cancel₀ height_cons_one_le_sum, one_mul]
  have e1 : ((e : PadicAlgCl p) - T / v) * L π - 1 =
      (-(L ((p : PadicAlgCl p) * v) - e * L π) + (L ((p : PadicAlgCl p) * v) - L p - L v) +
        (L p - 1)) + v⁻¹ * (v * L v - T * L π) := by
    rw [div_eq_mul_inv]; linear_combination (-1 : PadicAlgCl p) * h_loc_23247
  rw [e1]
  have h_loc_18471 : ‖v⁻¹‖ = 1 := by rw [norm_inv, hv1, inv_one]
  refine (norm_add_le_max_1 p _ _).trans (max_le ?_ ?_)
  · refine norm_add_three_le_1 p _ _ _ _ ?_ hB hC
    rw [norm_neg]; exact hA
  · rw [norm_mul, h_loc_18471, one_mul]; exact hP

theorem exists_near_one_multiplier (p : ℕ) [Fact p.Prime] (γ a b : PadicAlgCl p)
    (ha : ‖γ * a - 1‖ ≤ ‖(p : PadicAlgCl p)‖) (hb : ‖γ * b - 1‖ ≤ ‖(p : PadicAlgCl p)‖) :
    ∃ c : PadicAlgCl p, ‖c - 1‖ ≤ ‖(p : PadicAlgCl p)‖ ∧ ‖c‖ ≤ 1 ∧ c * b = a := by
  have hb1 := norm_eq_one_of_close_to_one p _ hb
  have h_le_3021 : γ * b ≠ 0 := by intro h; rw [h, norm_zero] at hb1; exact zero_ne_one hb1
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := right_ne_zero_of_mul h_le_3021
  have hc : ‖a / b - 1‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    have e1 : a / b - 1 = ((γ * a - 1) + -(γ * b - 1)) / (γ * b) := by
      rw [eq_div_iff h_le_3021, sub_mul, show a / b * (γ * b) = γ * (a / b * b) by ring,
        div_mul_cancel₀ a analytic_polynomial_condition_of_special_linear]
      ring
    rw [e1, norm_div, hb1, div_one]
    refine (norm_add_le_max_1 p _ _).trans (max_le ha ?_)
    rw [norm_neg]; exact hb
  refine ⟨a / b, hc, ?_, div_mul_cancel₀ a analytic_polynomial_condition_of_special_linear⟩
  have h := norm_add_le_max_1 p (a / b - 1) 1
  rw [sub_add_cancel, norm_one] at h
  exact h.trans (max_le (hc.trans (norm_prime_le_one_1 p)) le_rfl)

theorem frame_window_comparison (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (l l' : PadicAlgCl p → PadicAlgCl p)
    (hl : Num_100 p F l) (hl' : Num_100 p F l')
    (hR : ∀ r ∈ BoundedProductRing p ζ, ‖r * l r‖ ≤ ‖(p : PadicAlgCl p)‖)
    (hR' : ∀ r ∈ BoundedProductRing p ζ, ‖r * l' r‖ ≤ ‖(p : PadicAlgCl p)‖) :
    ∃ c : PadicAlgCl p, ‖c - 1‖ ≤ ‖(p : PadicAlgCl p)‖ ∧
      ∀ x ∈ F, x ≠ 0 → ‖c * l' x - l x‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨he, hm, -, h_loc_3135, h_loc_2754, h_mem_690, hu, -, h_loc_15252, hu1, hrep, -, com_102⟩ := hF
  have hpne : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hnπ : ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖ := by
    rw [← norm_pow, h_loc_15252, norm_mul, hu1, mul_one]
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow he.ne'] at hnπ
    exact hpne (norm_eq_zero.mp hnπ.symm)
  have h_loc_6046 : ‖π‖ ≤ 1 := by
    by_contra h
    rw [not_le] at h
    have h2 := one_lt_pow₀ h he.ne'
    rw [hnπ] at h2
    linarith [norm_prime_le_one_1 p]
  have h_le_663 : ∀ r ∈ BoundedProductRing p ζ, r ∈ F ∧ ‖r‖ ≤ 1 := fun r hr => mem_field_and_norm_le_one p F ζ m hm h_loc_3135 h_loc_2754 hr
  have exists_mvpolynomial_of_bivariate : ∀ U : Polynomial (PadicAlgCl p), (∀ k, U.coeff k ∈ BoundedProductRing p ζ) →
      ∃ T : PadicAlgCl p, U.eval π ∈ F ∧ ‖U.eval π‖ ≤ 1 ∧
        ‖U.eval π * l (U.eval π) - T * l π‖ ≤ ‖(p : PadicAlgCl p)‖ ∧
        ‖U.eval π * l' (U.eval π) - T * l' π‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    intro U hU
    obtain ⟨h1, h2, h3⟩ := uniformizer_series_bound p F l hl π h_mem_690 uniformizer_ne_zero_1 h_loc_6046 U.coeff
      (fun k => ⟨(h_le_663 _ (hU k)).1, (h_le_663 _ (hU k)).2, hR _ (hU k)⟩)
      (Finset.range (U.natDegree + 1))
    obtain ⟨-, -, h4⟩ := uniformizer_series_bound p F l' hl' π h_mem_690 uniformizer_ne_zero_1 h_loc_6046 U.coeff
      (fun k => ⟨(h_le_663 _ (hU k)).1, (h_le_663 _ (hU k)).2, hR' _ (hU k)⟩)
      (Finset.range (U.natDegree + 1))
    rw [Polynomial.eval_eq_sum_range]
    exact ⟨_, h1, h2, h3, h4⟩
  obtain ⟨coordinate_comparison, h_loc_12629, -, hPl, h_loc_130⟩ := exists_mvpolynomial_of_bivariate u hu
  obtain ⟨c, hc1, uniform_point_valuation_bound, hcb⟩ := exists_near_one_multiplier p _ _ _
    (uniformizer_expansion p F l hl π h_mem_690 uniformizer_ne_zero_1 e _ h_loc_12629 hu1 h_loc_15252 coordinate_comparison hPl)
    (uniformizer_expansion p F l' hl' π h_mem_690 uniformizer_ne_zero_1 e _ h_loc_12629 hu1 h_loc_15252 coordinate_comparison h_loc_130)
  have h_loc_14607 : ∀ y ∈ F, ‖y‖ = 1 → ‖c * l' y - l y‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    intro y definable_irreducible_chart_criterion hy1
    obtain ⟨U, hU, hyU⟩ := hrep y definable_irreducible_chart_criterion hy1.le
    obtain ⟨T, -, -, h1, h2⟩ := exists_mvpolynomial_of_bivariate U hU
    rw [← hyU] at h1 h2
    have e1 : y * (c * l' y - l y) =
        c * (y * l' y - T * l' π) - (y * l y - T * l π) + T * (c * l' π - l π) := by ring
    rw [hcb, sub_self, mul_zero, add_zero] at e1
    have h3 : ‖y * (c * l' y - l y)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
      rw [e1]; exact norm_scaled_sub_le_prime p c _ _ uniform_point_valuation_bound h2 h1
    rwa [norm_mul, hy1, one_mul] at h3
  have h_irred_13 : ∀ k : ℕ, ‖c * l' (π ^ k) - l (π ^ k)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    intro k
    have e1 : c * l' (π ^ k) - l (π ^ k) = (c * (l' (π ^ k) - k * l' π) - (l (π ^ k) - k * l π))
        + k * (c * l' π - l π) := by ring
    rw [e1, hcb, sub_self, mul_zero, add_zero]
    exact norm_scaled_sub_le_prime p c _ _ uniform_point_valuation_bound (log_pow_error_le_1 p F l' hl' π h_mem_690 uniformizer_ne_zero_1 k)
      (log_pow_error_le_1 p F l hl π h_mem_690 uniformizer_ne_zero_1 k)
  have h_loc_2190 : ∀ a ∈ F, ∀ b ∈ F, a ≠ 0 → b ≠ 0 →
      ‖(c * l' (a * b) - l (a * b)) - (c * l' a - l a) - (c * l' b - l b)‖ ≤
        ‖(p : PadicAlgCl p)‖ := by
    intro a ha b hb ha0 analytic_polynomial_condition_of_special_linear
    have e1 : (c * l' (a * b) - l (a * b)) - (c * l' a - l a) - (c * l' b - l b) =
        c * (l' (a * b) - l' a - l' b) - (l (a * b) - l a - l b) := by ring
    rw [e1]
    exact norm_scaled_sub_le_prime p c _ _ uniform_point_valuation_bound (hl'.1 a ha b hb ha0 analytic_polynomial_condition_of_special_linear) (hl.1 a ha b hb ha0 analytic_polynomial_condition_of_special_linear)
  refine ⟨c, hc1, fun x hxF hx0 => ?_⟩
  obtain ⟨n, hn⟩ := com_102 x hxF hx0
  have h_ne_zero_936 : ‖π‖ ≠ 0 := norm_ne_zero_iff.mpr uniformizer_ne_zero_1
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast] at hn
    have h_ne_zero_1051 : π ^ k ≠ 0 := pow_ne_zero k uniformizer_ne_zero_1
    have definable_irreducible_chart_criterion : x / π ^ k ∈ F := div_mem hxF (pow_mem h_mem_690 k)
    have hy1 : ‖x / π ^ k‖ = 1 := by
      rw [norm_div, norm_pow, hn, div_self (pow_ne_zero k h_ne_zero_936)]
    have hy0 : x / π ^ k ≠ 0 := div_ne_zero hx0 h_ne_zero_1051
    have h1 := h_loc_2190 _ definable_irreducible_chart_criterion _ (pow_mem h_mem_690 k) hy0 h_ne_zero_1051
    rw [div_mul_cancel₀ x h_ne_zero_1051] at h1
    have e1 : c * l' x - l x = ((c * l' x - l x) - (c * l' (x / π ^ k) - l (x / π ^ k)) -
        (c * l' (π ^ k) - l (π ^ k))) + (c * l' (x / π ^ k) - l (x / π ^ k)) +
        (c * l' (π ^ k) - l (π ^ k)) := by ring
    rw [e1]
    exact norm_add_three_le_1 p _ _ _ _ h1 (h_loc_14607 _ definable_irreducible_chart_criterion hy1) (h_irred_13 k)
  · rw [zpow_neg, zpow_natCast] at hn
    have h_ne_zero_1051 : π ^ k ≠ 0 := pow_ne_zero k uniformizer_ne_zero_1
    have definable_irreducible_chart_criterion : x * π ^ k ∈ F := mul_mem hxF (pow_mem h_mem_690 k)
    have hy1 : ‖x * π ^ k‖ = 1 := by
      rw [norm_mul, norm_pow, hn, inv_mul_cancel₀ (pow_ne_zero k h_ne_zero_936)]
    have h1 := h_loc_2190 x hxF _ (pow_mem h_mem_690 k) hx0 h_ne_zero_1051
    have e1 : c * l' x - l x = (c * l' (x * π ^ k) - l (x * π ^ k)) +
        -(c * l' (π ^ k) - l (π ^ k)) + -((c * l' (x * π ^ k) - l (x * π ^ k)) -
        (c * l' x - l x) - (c * l' (π ^ k) - l (π ^ k))) := by ring
    rw [e1]
    refine norm_add_three_le_1 p _ _ _ _ (h_loc_14607 _ definable_irreducible_chart_criterion hy1) ?_ ?_
    · rw [norm_neg]; exact h_irred_13 k
    · rw [norm_neg]; exact h1

theorem exists_coordinate_valuation_ge {p : ℕ} [Fact p.Prime] (x y : PadicAlgCl p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem norm_prime_le_one {p : ℕ} [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) p

theorem prime_power_window_comparison {p : ℕ} [Fact p.Prime] {F F' : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (h : F ≤ F') {l : PadicAlgCl p → PadicAlgCl p} (hl : Num_100 p F' l) : Num_100 p F l :=
  ⟨fun a ha b hb => hl.1 a (h ha) b (h hb), fun a ha b hb => hl.2.1 a (h ha) b (h hb),
    hl.2.2.1, hl.2.2.2⟩

theorem prime_power_window_smul {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {l : PadicAlgCl p → PadicAlgCl p} (hl : Num_100 p F l) {c : PadicAlgCl p}
    (hc : ‖c - 1‖ ≤ ‖(p : PadicAlgCl p)‖) : Num_100 p F (fun x => c * l x) := by
  have hc1 : ‖c‖ ≤ 1 := by
    have h := exists_coordinate_valuation_ge (c - 1) 1
    rw [sub_add_cancel, norm_one] at h
    exact h.trans (max_le (hc.trans norm_prime_le_one) le_rfl)
  obtain ⟨h1, h2, h3, h4⟩ := hl
  refine ⟨fun a ha b hb ha0 analytic_polynomial_condition_of_special_linear => ?_, fun a ha b hb => ?_, ?_, fun b hb => ?_⟩
  · have e1 : c * l (a * b) - c * l a - c * l b = c * (l (a * b) - l a - l b) := by ring
    show ‖c * l (a * b) - c * l a - c * l b‖ ≤ _
    rw [e1, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans (h1 a ha b hb ha0 analytic_polynomial_condition_of_special_linear)
  · have e1 : (a + b) * (c * l (a + b)) - a * (c * l a) - b * (c * l b) =
        c * ((a + b) * l (a + b) - a * l a - b * l b) := by ring
    show ‖(a + b) * (c * l (a + b)) - a * (c * l a) - b * (c * l b)‖ ≤ _
    rw [e1, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans (h2 a ha b hb)
  · have e1 : c * l p - 1 = c * (l p - 1) + (c - 1) := by ring
    show ‖c * l p - 1‖ ≤ _
    rw [e1]
    refine (exists_coordinate_valuation_ge _ _).trans (max_le ?_ hc)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans h3
  · show ‖c * l (algebraMap ℚ_[p] (PadicAlgCl p) b)‖ ≤ _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans (h4 b hb)

theorem exists_padic_frame (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] :
    ∃ (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p)), Frame p F e m ζ π u := by
  obtain ⟨π, hπ, e, he, h_loc_15252, com_102⟩ := exists_uniformizer_1 p F
  obtain ⟨ζ, hζ, m, hm, projection_intertwines_matrix, h_loc_3135, hres, h_loc_16840⟩ := exists_residue_representative_ring p F
  obtain ⟨u, hu⟩ := exists_uniformizer_frame_data p F π hπ e he h_loc_15252 com_102 ζ hζ m hm projection_intertwines_matrix h_loc_3135 hres h_loc_16840
  exact ⟨e, m, ζ, π, u, hu⟩

theorem exists_linear_indep_on_spanning (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] : ∃ l : PadicAlgCl p → PadicAlgCl p, Num_100 p F l := by
  obtain ⟨e, m, ζ, π, u, hF⟩ := exists_padic_frame p F
  exact frame_of_polynomial_comparison p F e m ζ π u hF
    (fun G H n hG hH h_le_7775 h_le_6175 hGH => frame_polynomial_comparison p F e m ζ π u hF G H n hG hH h_le_7775 h_le_6175 hGH)

theorem eq_of_coefficient_map_eq (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] {l l' : PadicAlgCl p → PadicAlgCl p}
    (hl : Num_100 p F l) (hl' : Num_100 p F l') :
    ∃ c : PadicAlgCl p, ‖c - 1‖ ≤ ‖(p : PadicAlgCl p)‖ ∧
      ∀ x ∈ F, x ≠ 0 → ‖c * l' x - l x‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨e, m, ζ, π, u, hF⟩ := exists_padic_frame p F
  have hF' := hF
  unfold Frame at hF'
  obtain ⟨-, hm, projection_intertwines_matrix, h_loc_3135, h_loc_2754, -⟩ := hF'
  exact frame_window_comparison p F e m ζ π u hF l l' hl hl' (prime_power_window_estimate_2 p F ζ m hm projection_intertwines_matrix h_loc_3135 h_loc_2754 l hl)
    (prime_power_window_estimate_2 p F ζ m hm projection_intertwines_matrix h_loc_3135 h_loc_2754 l' hl')

theorem separability_of_monic_family (p : ℕ) [Fact p.Prime] : ∃ l : PadicAlgCl p → PadicAlgCl p,
    (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : PadicAlgCl p)‖) ∧
    (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖) ∧
    ‖l p - 1‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨Fs, hmono, hfin, hcov⟩ := exists_exhaustion_by_finite_extensions p
  have step : ∀ (n : ℕ) (l : PadicAlgCl p → PadicAlgCl p), Num_100 p (Fs n) l →
      ∃ l' : PadicAlgCl p → PadicAlgCl p, Num_100 p (Fs (n + 1)) l' ∧
        ∀ x ∈ Fs n, x ≠ 0 → ‖l' x - l x‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    intro n l hl
    have := hfin n
    have := hfin (n + 1)
    obtain ⟨analytic_at_of_local_condition, hlo_200⟩ := exists_linear_indep_on_spanning p (Fs (n + 1))
    obtain ⟨c, hc, nonvanishing_on_closed_ball_of_frequently⟩ := eq_of_coefficient_map_eq p (Fs n) hl (prime_power_window_comparison (hmono (Nat.le_succ n)) hlo_200)
    exact ⟨fun x => c * analytic_at_of_local_condition x, prime_power_window_smul hlo_200 hc, nonvanishing_on_closed_ball_of_frequently⟩
  choose valuation_bound_of_not_integral h_exists_101 using step
  have h0 : ∃ l : PadicAlgCl p → PadicAlgCl p, Num_100 p (Fs 0) l := by
    have := hfin 0
    exact exists_linear_indep_on_spanning p (Fs 0)
  let sq : (n : ℕ) → {l : PadicAlgCl p → PadicAlgCl p // Num_100 p (Fs n) l} := fun n =>
    Nat.rec (motive := fun n => {l : PadicAlgCl p → PadicAlgCl p // Num_100 p (Fs n) l})
      ⟨h0.choose, h0.choose_spec⟩ (fun n s => ⟨valuation_bound_of_not_integral n s.1 s.2, (h_exists_101 n s.1 s.2).1⟩) n
  have hsucc : ∀ n, (sq (n + 1)).1 = valuation_bound_of_not_integral n (sq n).1 (sq n).2 := fun n => rfl
  have h_loc_8553 : ∀ m n, m ≤ n → ∀ x ∈ Fs m, x ≠ 0 →
      ‖(sq n).1 x - (sq m).1 x‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base =>
      intro x _ _
      rw [sub_self, norm_zero]
      exact norm_nonneg _
    | succ n hmn ih =>
      intro x hx hx0
      have h1 := (h_exists_101 n (sq n).1 (sq n).2).2 x (hmono hmn hx) hx0
      rw [← hsucc] at h1
      have e1 : (sq (n + 1)).1 x - (sq m).1 x =
          ((sq (n + 1)).1 x - (sq n).1 x) + ((sq n).1 x - (sq m).1 x) := by ring
      rw [e1]
      exact (exists_coordinate_valuation_ge _ _).trans (max_le h1 (ih x hx hx0))
  let N : PadicAlgCl p → ℕ := fun x => Nat.find (hcov x)
  have hN : ∀ x, x ∈ Fs (N x) := fun x => Nat.find_spec (hcov x)
  have h_le_6503 : ∀ n x, x ∈ Fs n → N x ≤ n := fun n x hx => Nat.find_min' (hcov x) hx
  let L : PadicAlgCl p → PadicAlgCl p := fun x => (sq (N x)).1 x
  have key : ∀ n x, x ∈ Fs n → x ≠ 0 → ‖L x - (sq n).1 x‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    intro n x hx hx0
    rw [norm_sub_rev]
    exact h_loc_8553 (N x) n (h_le_6503 n x hx) x (hN x) hx0
  have grading_compatibility_of_conjugation : ∀ n x, x ∈ Fs n →
      ‖x * L x - x * (sq n).1 x‖ ≤ ‖(p : PadicAlgCl p)‖ * ‖x‖ := by
    intro n x hx
    by_cases hx0 : x = 0
    · subst hx0
      simp
    · rw [← mul_sub, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (key n x hx hx0) (norm_nonneg _)
  have combine_arithmetic_bounds : ∀ x n, N x ≤ n → x ∈ Fs n := fun x n h => hmono h (hN x)
  refine ⟨L, ?_, ?_, ?_⟩
  · intro a b ha hb
    let n := max (max (N a) (N b)) (N (a * b))
    have han : a ∈ Fs n := combine_arithmetic_bounds a n (le_trans (le_max_left _ _) (le_max_left _ _))
    have admissible_forms_criterion : b ∈ Fs n := combine_arithmetic_bounds b n (le_trans (le_max_right _ _) (le_max_left _ _))
    have h_mem_2312 : a * b ∈ Fs n := combine_arithmetic_bounds (a * b) n (le_max_right _ _)
    have e1 : L (a * b) - L a - L b = ((L (a * b) - (sq n).1 (a * b)) +
        ((sq n).1 (a * b) - (sq n).1 a - (sq n).1 b)) + ((sq n).1 a - L a) +
        ((sq n).1 b - L b) := by ring
    rw [e1]
    refine (exists_coordinate_valuation_ge _ _).trans (max_le ((exists_coordinate_valuation_ge _ _).trans (max_le ((exists_coordinate_valuation_ge _ _).trans
      (max_le (key n _ h_mem_2312 (mul_ne_zero ha hb)) ((sq n).2.1 a han b admissible_forms_criterion ha hb))) ?_)) ?_)
    · rw [norm_sub_rev]; exact key n a han ha
    · rw [norm_sub_rev]; exact key n b admissible_forms_criterion hb
  · intro a b
    let n := max (max (N a) (N b)) (N (a + b))
    have han : a ∈ Fs n := combine_arithmetic_bounds a n (le_trans (le_max_left _ _) (le_max_left _ _))
    have admissible_forms_criterion : b ∈ Fs n := combine_arithmetic_bounds b n (le_trans (le_max_right _ _) (le_max_left _ _))
    have h_mem_2312 : a + b ∈ Fs n := combine_arithmetic_bounds (a + b) n (le_max_right _ _)
    have hP := norm_nonneg (p : PadicAlgCl p)
    have e1 : (a + b) * L (a + b) - a * L a - b * L b =
        (((a + b) * L (a + b) - (a + b) * (sq n).1 (a + b)) +
        ((a + b) * (sq n).1 (a + b) - a * (sq n).1 a - b * (sq n).1 b)) +
        (a * (sq n).1 a - a * L a) + (b * (sq n).1 b - b * L b) := by ring
    rw [e1]
    have t1 : ‖(a + b) * L (a + b) - (a + b) * (sq n).1 (a + b)‖ ≤
        ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖ :=
      (grading_compatibility_of_conjugation n (a + b) h_mem_2312).trans (mul_le_mul_of_nonneg_left (exists_coordinate_valuation_ge a b) hP)
    have matrix_submodule_bound_combined : ‖a * (sq n).1 a - a * L a‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖ := by
      rw [norm_sub_rev]
      exact (grading_compatibility_of_conjugation n a han).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hP)
    have integral_base_of_positive_level : ‖b * (sq n).1 b - b * L b‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖ := by
      rw [norm_sub_rev]
      exact (grading_compatibility_of_conjugation n b admissible_forms_criterion).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hP)
    exact (exists_coordinate_valuation_ge _ _).trans (max_le ((exists_coordinate_valuation_ge _ _).trans (max_le ((exists_coordinate_valuation_ge _ _).trans
      (max_le t1 ((sq n).2.2.1 a han b admissible_forms_criterion))) matrix_submodule_bound_combined)) integral_base_of_positive_level)
  · have hp0 : (p : PadicAlgCl p) ≠ 0 := by
      exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hp1 : (p : PadicAlgCl p) ∈ Fs 0 := natCast_mem (Fs 0) p
    have e1 : L p - 1 = (L p - (sq 0).1 p) + ((sq 0).1 p - 1) := by ring
    rw [e1]
    exact (exists_coordinate_valuation_ge _ _).trans (max_le (key 0 _ hp1 hp0) (sq 0).2.2.2.1)

end prime_field_continuity

theorem prime_field_continuity : padic_approximate_log_existence := by
  intro p _
  exact prime_field_continuity.separability_of_monic_family p

end w_arith.PolyValuations
