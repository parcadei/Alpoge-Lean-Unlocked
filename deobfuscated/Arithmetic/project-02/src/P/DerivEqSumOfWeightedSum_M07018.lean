import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



namespace adjoin_property_1

open Polynomial IntermediateField

section Level

variable {E L : Type} [Field E] [Field L] [Algebra E L]

theorem transcendental_power_sum_ne_zero {x : L} (hx : Transcendental E x) {n : ℕ} {c : ℕ → E}
    (hc : ∃ j ∈ Finset.range n, c j ≠ 0) :
    ∑ j ∈ Finset.range n, algebraMap E L (c j) * x ^ j ≠ 0 := by
  obtain ⟨eventually_eq_of_equal_invariants, hj0, hcj⟩ := hc
  intro h
  apply hx
  refine ⟨∑ j ∈ Finset.range n, Polynomial.C (c j) * Polynomial.X ^ j, fun h0 => hcj ?_, ?_⟩
  · have := congrArg (fun P : E[X] => P.coeff eventually_eq_of_equal_invariants) h0
    simpa [finsetSum_coeff, coeff_C_mul_X_pow, hj0] using this
  · simpa [map_sum] using h

@[reducible] def adjoin_polynomial_algebra (x : L) : Algebra E[X] E⟮x⟯ :=
  (aeval (AdjoinSimple.gen E x)).toRingHom.toAlgebra

attribute [local instance] adjoin_polynomial_algebra

theorem coe_algebra_map_eq_aeval (x : L) (p : E[X]) :
    ((algebraMap E[X] E⟮x⟯ p : E⟮x⟯) : L) = aeval x p :=
  (aeval_algHom_apply (E⟮x⟯).val (AdjoinSimple.gen E x) p).symm

theorem monic_irreducible_fraction_field_criterion {x : L} (hx : Transcendental E x) : IsFractionRing E[X] E⟮x⟯ := by
  have inj : Function.Injective (algebraMap E[X] E⟮x⟯) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    by_contra eva_108
    exact hx ⟨p, eva_108, by rw [← coe_algebra_map_eq_aeval, hp]; rfl⟩
  have : FaithfulSMul E[X] E⟮x⟯ := (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
  refine IsFractionRing.of_field E[X] E⟮x⟯ fun z => ?_
  obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff E (z : L)).mp z.2
  refine ⟨r, s, Subtype.ext ?_⟩
  rw [IntermediateField.coe_div, coe_algebra_map_eq_aeval, coe_algebra_map_eq_aeval]
  exact h

theorem exists_bounded_rational_representation {x : L} (hx : Transcendental E x) {y : L} (hy : y ∈ E⟮x⟯) (F : E[X][X])
    (h0 : F.coeff 0 ≠ 0) {D : ℕ} (hD : ∀ i, (F.coeff i).natDegree ≤ D)
    (hF : F.eval₂ (aeval x).toRingHom y = 0) :
    ∃ p q : E[X], q ≠ 0 ∧ p.natDegree ≤ D ∧ q.natDegree ≤ D ∧ aeval x q * y = aeval x p := by
  have := monic_irreducible_fraction_field_criterion hx
  set r : E⟮x⟯ := ⟨y, hy⟩ with h_arg_1849
  have hr : aeval r F = 0 := by
    apply Subtype.val_injective
    have h1 := Polynomial.hom_eval₂ F (algebraMap E[X] E⟮x⟯) (E⟮x⟯).val.toRingHom r
    have h2 : (E⟮x⟯).val.toRingHom.comp (algebraMap E[X] E⟮x⟯) = (aeval x).toRingHom :=
      RingHom.ext fun p => coe_algebra_map_eq_aeval x p
    rw [h2] at h1
    show (E⟮x⟯).val.toRingHom (aeval r F) = (E⟮x⟯).val.toRingHom 0
    rw [map_zero, aeval_def]
    exact h1.trans hF
  have hnum := num_dvd_of_is_root (A := E[X]) hr
  have hden := den_dvd_of_is_root (A := E[X]) hr
  have hF0 : F ≠ 0 := fun h => h0 (by simp [h])
  refine ⟨IsFractionRing.num E[X] r, IsFractionRing.den E[X] r,
    nonZeroDivisors.coe_ne_zero _, (natDegree_le_of_dvd hnum h0).trans (hD 0),
    (natDegree_le_of_dvd hden (leadingCoeff_ne_zero.mpr hF0)).trans (hD _), ?_⟩
  have h3 := IsFractionRing.mk'_num_den' E[X] r
  have hd : algebraMap E[X] E⟮x⟯ (IsFractionRing.den E[X] r) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (IsFractionRing.den E[X] r).2
  rw [div_eq_iff hd] at h3
  have h4 := congrArg (fun z : E⟮x⟯ => (z : L)) h3
  simp only [IntermediateField.coe_mul, coe_algebra_map_eq_aeval] at h4
  rw [mul_comm, h4]

theorem clear {x : L} (hx : Transcendental E x) {y : L} (hy0 : y ≠ 0)
    (hy : IsAlgebraic E⟮x⟯ y) :
    ∃ F : E[X][X], F.coeff 0 ≠ 0 ∧ F.eval₂ (aeval x).toRingHom y = 0 := by
  have := monic_irreducible_fraction_field_criterion hx
  let : Algebra E[X] L := (aeval x).toRingHom.toAlgebra
  have : IsScalarTower E[X] E⟮x⟯ L :=
    IsScalarTower.of_algebraMap_eq fun p => (coe_algebra_map_eq_aeval x p).symm
  obtain ⟨G, hG, h_loc_7876⟩ := (IsFractionRing.isAlgebraic_iff E[X] E⟮x⟯ L).mpr hy
  obtain ⟨H, hGH, hH⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd G hG 0
  refine ⟨H, ?_, ?_⟩
  · rwa [map_zero, sub_zero, X_dvd_iff] at hH
  · rw [hGH, map_zero, sub_zero, map_mul, map_pow, aeval_X] at h_loc_7876
    have := (mul_eq_zero.mp h_loc_7876).resolve_left (pow_ne_zero _ hy0)
    rw [aeval_def] at this
    exact this

end Level

section Sums

variable {E L : Type} [Field E] [Field L] [Algebra E L]

def sum_fun_sum_type (D : ℕ) (c : ℕ → E) (x : L) : L :=
  ∑ j ∈ Finset.range (D + 1), algebraMap E L (c j) * x ^ j

def deriv_eq_sum_of_weighted_sum (d D : ℕ) (c : ℕ × ℕ → E) (x y : L) : L :=
  ∑ weighted_polynomial_degree ∈ Finset.range (d + 1) ×ˢ Finset.range (D + 1), algebraMap E L (c weighted_polynomial_degree) * x ^ weighted_polynomial_degree.2 * y ^ weighted_polynomial_degree.1

theorem polynomial_sum_ne_zero_of_transcendental {x : L} (hx : Transcendental E x) {D : ℕ} {c : ℕ → E}
    (hc : ∃ j ∈ Finset.range (D + 1), c j ≠ 0) : sum_fun_sum_type D c x ≠ 0 :=
  transcendental_power_sum_ne_zero hx hc

theorem polynomial_sum_mem_adjoin (D : ℕ) (c : ℕ → E) (x : L) : sum_fun_sum_type D c x ∈ E⟮x⟯ :=
  sum_mem fun _ _ =>
    mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (mem_adjoin_simple_self E x) _)

theorem aeval_eq_sum_of_nat_degree_le {D : ℕ} (p : E[X]) (hp : p.natDegree ≤ D) (x : L) :
    aeval x p = sum_fun_sum_type D (fun j => p.coeff j) x := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp only [sum_fun_sum_type, Algebra.smul_def]

theorem exists_relation_with_nonzero_constant_row {x : L} (hx : Transcendental E x) {y : L} (hy0 : y ≠ 0)
    (hy : IsAlgebraic E⟮x⟯ y) : ∃ (d D : ℕ) (c : ℕ × ℕ → E),
      (∃ j ∈ Finset.range (D + 1), c (0, j) ≠ 0) ∧ deriv_eq_sum_of_weighted_sum d D c x y = 0 := by
  obtain ⟨F, h0, hF⟩ := clear hx hy0 hy
  have hle : ∀ i ∈ Finset.range (F.natDegree + 1), (F.coeff i).natDegree ≤
      (Finset.range (F.natDegree + 1)).sup fun i => (F.coeff i).natDegree :=
    fun i hi => Finset.le_sup (f := fun i => (F.coeff i).natDegree) hi
  refine ⟨F.natDegree, (Finset.range (F.natDegree + 1)).sup fun i => (F.coeff i).natDegree,
    fun weighted_polynomial_degree => (F.coeff weighted_polynomial_degree.1).coeff weighted_polynomial_degree.2, ⟨(F.coeff 0).natDegree,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hle 0 (by simp))),
      leadingCoeff_ne_zero.mpr h0⟩, ?_⟩
  rw [eval₂_eq_sum_range] at hF
  rw [← hF, deriv_eq_sum_of_weighted_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_eq_sum_of_nat_degree_le _ (hle i hi), sum_fun_sum_type,
    Finset.sum_mul]

theorem exists_coefficients_of_weighted_relation {x : L} (hx : Transcendental E x) {y : L} (hy : y ∈ E⟮x⟯) {d D : ℕ}
    {c : ℕ × ℕ → E} (h0 : ∃ j ∈ Finset.range (D + 1), c (0, j) ≠ 0)
    (hs : deriv_eq_sum_of_weighted_sum d D c x y = 0) : ∃ α β : ℕ → E,
      (∃ j ∈ Finset.range (D + 1), β j ≠ 0) ∧ sum_fun_sum_type D β x * y = sum_fun_sum_type D α x := by
  obtain ⟨eventually_eq_of_equal_invariants, hj0, hc0⟩ := h0
  set s := Finset.range (d + 1) ×ˢ Finset.range (D + 1)
  set F : E[X][X] := ∑ weighted_polynomial_degree ∈ s, Polynomial.C (monomial weighted_polynomial_degree.2 (c weighted_polynomial_degree)) * Polynomial.X ^ weighted_polynomial_degree.1 with h_arg_6082
  have hcoeff : ∀ i, F.coeff i = ∑ weighted_polynomial_degree ∈ s, if i = weighted_polynomial_degree.1 then monomial weighted_polynomial_degree.2 (c weighted_polynomial_degree) else 0 := by
    intro i
    simp only [h_arg_6082, finsetSum_coeff, coeff_C_mul_X_pow]
  have hD : ∀ i, (F.coeff i).natDegree ≤ D := by
    intro i
    rw [hcoeff]
    refine natDegree_sum_le_of_forall_le _ _ fun weighted_polynomial_degree hij => ?_
    split_ifs
    · exact (natDegree_monomial_le _).trans
        (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hij).2))
    · simp
  have hF0 : F.coeff 0 ≠ 0 := by
    intro h
    apply hc0
    have h' := congrArg (fun P : E[X] => P.coeff eventually_eq_of_equal_invariants) h
    simp only [hcoeff, finsetSum_coeff, coeff_zero] at h'
    rw [Finset.sum_eq_single (0, eventually_eq_of_equal_invariants)] at h'
    · simpa using h'
    · rintro ⟨i, j⟩ _ eva_108
      split_ifs with hi
      · subst hi
        rw [coeff_monomial]
        exact ite_eq_right_iff.mpr fun h => (eva_108 (by simp only at h; rw [h])).elim
      · simp
    · intro hn
      exact absurd (Finset.mem_product.mpr ⟨by simp, hj0⟩) hn
  have h_monic_44 : F.eval₂ (aeval x).toRingHom y = 0 := by
    rw [← hs, h_arg_6082, eval₂_finsetSum, deriv_eq_sum_of_weighted_sum]
    refine Finset.sum_congr rfl fun weighted_polynomial_degree _ => ?_
    simp [aeval_monomial]
  obtain ⟨p, q, tan_101, hp, hq, h⟩ := exists_bounded_rational_representation hx hy F hF0 hD h_monic_44
  refine ⟨fun j => p.coeff j, fun j => q.coeff j, ⟨q.natDegree,
    Finset.mem_range.mpr (Nat.lt_succ_of_le hq), leadingCoeff_ne_zero.mpr tan_101⟩, ?_⟩
  rw [← aeval_eq_sum_of_nat_degree_le q hq, ← aeval_eq_sum_of_nat_degree_le p hp, h]

end Sums

section Limit

variable {𝒰 : Ultrafilter ℕ} {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)]
  [∀ k, Algebra (E k) (L k)] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  {e : (∀ k, E k) →+* K} {ℓ : (∀ k, L k) →+* Ω}

theorem eventually_ne_zero_of_map_ne_zero {F : ℕ → Type} [∀ k, Field (F k)] {M : Type} [Field M]
    {f : (∀ k, F k) →+* M} (hf : ultrafilter_map_condition 𝒰 f) {w : ∀ k, F k} (h : f w ≠ 0) :
    ∀ᶠ k in 𝒰, w k ≠ 0 :=
  Ultrafilter.eventually_not.mpr fun h' => h ((hf.2 w).mpr h')

theorem sum_linear_map_eq (hc : ∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k))
    (D : ℕ) (c : ℕ → ∀ k, E k) (x : ∀ k, L k) :
    ℓ (fun k => sum_fun_sum_type D (fun j => c j k) (x k)) = sum_fun_sum_type D (fun j => e (c j)) (ℓ x) := by
  have : (fun k => sum_fun_sum_type D (fun j => c j k) (x k)) =
      ∑ j ∈ Finset.range (D + 1), (fun k => algebraMap (E k) (L k) (c j k)) * x ^ j := by
    funext k
    simp [sum_fun_sum_type, Finset.sum_apply]
  rw [this, map_sum, sum_fun_sum_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, hc]

theorem weighted_relation_ultraproduct (hc : ∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k))
    (d D : ℕ) (c : ℕ × ℕ → ∀ k, E k) (x y : ∀ k, L k) :
    ℓ (fun k => deriv_eq_sum_of_weighted_sum d D (fun weighted_polynomial_degree => c weighted_polynomial_degree k) (x k) (y k)) =
      deriv_eq_sum_of_weighted_sum d D (fun weighted_polynomial_degree => e (c weighted_polynomial_degree)) (ℓ x) (ℓ y) := by
  have : (fun k => deriv_eq_sum_of_weighted_sum d D (fun weighted_polynomial_degree => c weighted_polynomial_degree k) (x k) (y k)) =
      ∑ weighted_polynomial_degree ∈ Finset.range (d + 1) ×ˢ Finset.range (D + 1),
        (fun k => algebraMap (E k) (L k) (c weighted_polynomial_degree k)) * x ^ weighted_polynomial_degree.2 * y ^ weighted_polynomial_degree.1 := by
    funext k
    simp [deriv_eq_sum_of_weighted_sum, Finset.sum_apply]
  rw [this, map_sum, deriv_eq_sum_of_weighted_sum]
  refine Finset.sum_congr rfl fun weighted_polynomial_degree _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, hc]

theorem transcendental_ultraproduct (he : ultrafilter_map_condition 𝒰 e) (hℓ : ultrafilter_map_condition 𝒰 ℓ)
    (hc : ∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k))
    (x : ∀ k, L k) (hx : ∀ k, Transcendental (E k) (x k)) : Transcendental K (ℓ x) := by
  rintro ⟨P, hP, hPx⟩
  set c : ℕ → ∀ k, E k := fun j => Function.surjInv he.1 (P.coeff j)
  have hce : ∀ j, e (c j) = P.coeff j := fun j => Function.surjInv_eq he.1 _
  have h1 : ℓ (fun k => sum_fun_sum_type P.natDegree (fun j => c j k) (x k)) = 0 := by
    rw [sum_linear_map_eq hc, ← hPx, aeval_eq_sum_of_nat_degree_le P le_rfl]
    simp only [hce]
  have h2 : ∀ᶠ k in 𝒰, c P.natDegree k ≠ 0 :=
    eventually_ne_zero_of_map_ne_zero he (by rw [hce]; exact leadingCoeff_ne_zero.mpr hP)
  obtain ⟨k, val_151, valuation_condition_of_analytic_hypotheses⟩ := (((hℓ.2 _).mp h1).and h2).exists
  exact polynomial_sum_ne_zero_of_transcendental (hx k) ⟨P.natDegree, Finset.self_mem_range_succ _, valuation_condition_of_analytic_hypotheses⟩ val_151

theorem algebraic_ultraproduct_of_rational_functions (he : ultrafilter_map_condition 𝒰 e) (hℓ : ultrafilter_map_condition 𝒰 ℓ)
    (hc : ∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k))
    (x : ∀ k, L k) (hx : ∀ k, Transcendental (E k) (x k)) (w : ∀ k, L k)
    (hw : ∀ k, w k ∈ (E k)⟮x k⟯) (halg : IsAlgebraic K⟮ℓ x⟯ (ℓ w)) : ℓ w ∈ K⟮ℓ x⟯ := by
  by_cases hw0 : ℓ w = 0
  · rw [hw0]
    exact zero_mem _
  have hxK := transcendental_ultraproduct he hℓ hc x hx
  obtain ⟨d, D, c, ⟨eventually_eq_of_equal_invariants, hj0, hc0⟩, hs⟩ := exists_relation_with_nonzero_constant_row hxK hw0 halg
  set a : ℕ × ℕ → ∀ k, E k := fun weighted_polynomial_degree => Function.surjInv he.1 (c weighted_polynomial_degree)
  have hae : ∀ weighted_polynomial_degree, e (a weighted_polynomial_degree) = c weighted_polynomial_degree := fun weighted_polynomial_degree => Function.surjInv_eq he.1 _
  have h1 : ℓ (fun k => deriv_eq_sum_of_weighted_sum d D (fun weighted_polynomial_degree => a weighted_polynomial_degree k) (x k) (w k)) = 0 := by
    rw [weighted_relation_ultraproduct hc]
    simpa only [hae] using hs
  have h2 : ∀ᶠ k in 𝒰, a (0, eventually_eq_of_equal_invariants) k ≠ 0 := eventually_ne_zero_of_map_ne_zero he (by rw [hae]; exact hc0)
  have hS := ((hℓ.2 _).mp h1).and h2
  have hex : ∀ k, ∃ α β : ℕ → E k,
      (deriv_eq_sum_of_weighted_sum d D (fun weighted_polynomial_degree => a weighted_polynomial_degree k) (x k) (w k) = 0 ∧ a (0, eventually_eq_of_equal_invariants) k ≠ 0) →
      (∃ j ∈ Finset.range (D + 1), β j ≠ 0) ∧ sum_fun_sum_type D β (x k) * w k = sum_fun_sum_type D α (x k) := by
    intro k
    by_cases hk : deriv_eq_sum_of_weighted_sum d D (fun weighted_polynomial_degree => a weighted_polynomial_degree k) (x k) (w k) = 0 ∧ a (0, eventually_eq_of_equal_invariants) k ≠ 0
    · obtain ⟨α, β, h⟩ := exists_coefficients_of_weighted_relation (hx k) (hw k) ⟨eventually_eq_of_equal_invariants, hj0, hk.2⟩ hk.1
      exact ⟨α, β, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hk⟩
  choose α β hαβ using hex
  have hS' : ∀ᶠ k in 𝒰, (∃ j ∈ Finset.range (D + 1), β k j ≠ 0) ∧
      sum_fun_sum_type D (β k) (x k) * w k = sum_fun_sum_type D (α k) (x k) := hS.mono fun k hk => hαβ k hk
  have hq : sum_fun_sum_type D (fun j => e (fun k => β k j)) (ℓ x) ≠ 0 := by
    refine polynomial_sum_ne_zero_of_transcendental hxK ?_
    by_contra szp_100
    push Not at szp_100
    have hz : ∀ᶠ k in 𝒰, ∀ j ∈ Finset.range (D + 1), β k j = 0 :=
      (Filter.eventually_all_finset _).mpr fun j hj => (he.2 _).mp (szp_100 j hj)
    obtain ⟨k, val_151, valuation_condition_of_analytic_hypotheses⟩ := (hS'.and hz).exists
    obtain ⟨j, hj, eva_108⟩ := val_151.1
    exact eva_108 (valuation_condition_of_analytic_hypotheses j hj)
  have heq : sum_fun_sum_type D (fun j => e (fun k => β k j)) (ℓ x) * ℓ w =
      sum_fun_sum_type D (fun j => e (fun k => α k j)) (ℓ x) := by
    rw [← sum_linear_map_eq hc D (fun j k => β k j), ← sum_linear_map_eq hc D (fun j k => α k j), ← map_mul,
      ← sub_eq_zero, ← map_sub]
    exact (hℓ.2 _).mpr (hS'.mono fun k hk => sub_eq_zero.mpr hk.2)
  rw [mul_comm, ← eq_div_iff hq] at heq
  rw [heq]
  exact div_mem (polynomial_sum_mem_adjoin _ _ _) (polynomial_sum_mem_adjoin _ _ _)

end Limit

end adjoin_property_1

theorem adjoin_property_1 : core_auxiliary_condition_2 := by
  intro _ 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hℓ hc x hx
  exact ⟨w_arith.SmoothCurve_1.witt_homogeneous_certificate.adjoin_property_1.transcendental_ultraproduct he hℓ hc x hx,
    fun w hw halg =>
      w_arith.SmoothCurve_1.witt_homogeneous_certificate.adjoin_property_1.algebraic_ultraproduct_of_rational_functions he hℓ hc x hx w hw halg⟩

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
