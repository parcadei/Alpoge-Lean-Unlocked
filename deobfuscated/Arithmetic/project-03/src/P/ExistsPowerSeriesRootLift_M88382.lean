module

public import P.SpecializedSeriesCoefficients_M63656
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.Algebra.Polynomial.Identities

@[expose] public section

noncomputable section

namespace Corollaries_1.Curves_1

open Polynomial

private theorem witt_constant_coefficient_evaluation {E : Type*} [Field E] (P : (PowerSeries E)[X])
    (a : PowerSeries E) :
    PowerSeries.constantCoeff (P.eval a) =
      (P.map PowerSeries.constantCoeff).eval (PowerSeries.constantCoeff a) := by
  rw [eval_map, eval₂_hom]

private theorem dvd_eval_of_dvd_coeff {A : Type*} [CommRing A] (P : A[X]) (d a : A)
    (h : ∀ i, d ∣ P.coeff i) : d ∣ P.eval a := by
  rw [eval_eq_sum_range]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (h i) _

private theorem map_lagrange_basis_range {E A : Type*} [Field E] [CharZero E] [CommRing A] (φ : E →+* A)
    (n e e' : ℕ) (he : e ∈ Finset.range (n + 1)) (lie_bracket_eq_zero_of_ne : e' ∈ Finset.range (n + 1)) :
    ((Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).map φ).eval (φ (e' : E)) =
      if e = e' then 1 else 0 := by
  have hinj : Set.InjOn (fun e : ℕ => (e : E)) (Finset.range (n + 1)) :=
    fun a _ b _ h => Nat.cast_injective h
  rw [eval_map, eval₂_hom]
  split_ifs with h
  · subst h
    rw [Lagrange.eval_basis_self hinj he, map_one]
  · rw [Lagrange.eval_basis_of_ne h lie_bracket_eq_zero_of_ne, map_zero]

private theorem lagrange_interpolation_expansion {E A : Type*} [Field E] [CharZero E] [CommRing A] [IsDomain A]
    (φ : E →+* A) (n : ℕ) (Q : A[X]) (hQ : Q.natDegree ≤ n) :
    Q = ∑ e ∈ Finset.range (n + 1), C (Q.eval (φ (e : E))) *
      (Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).map φ := by
  classical
  have hinj : Set.InjOn (fun e : ℕ => (e : E)) (Finset.range (n + 1)) :=
    fun a _ b _ h => Nat.cast_injective h
  rw [← sub_eq_zero]
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
    ((Finset.range (n + 1)).image fun e : ℕ => φ (e : E)) ?_ ?_
  · intro x hx
    obtain ⟨e', lie_bracket_eq_zero_of_ne, rfl⟩ := Finset.mem_image.mp hx
    rw [eval_sub, eval_finsetSum, Finset.sum_eq_single e']
    · rw [eval_mul, eval_C, map_lagrange_basis_range φ n e' e' lie_bracket_eq_zero_of_ne lie_bracket_eq_zero_of_ne]
      simp
    · intro e he eva_108
      rw [eval_mul, map_lagrange_basis_range φ n e e' he lie_bracket_eq_zero_of_ne]
      simp [eva_108]
    · intro h
      exact absurd lie_bracket_eq_zero_of_ne h
  · have hi : Function.Injective fun e : ℕ => φ (e : E) := φ.injective.comp Nat.cast_injective
    rw [Finset.card_image_of_injective _ hi, Finset.card_range]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (Nat.lt_succ_of_le (max_le hQ ?_))
    refine natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_map, Lagrange.natDegree_basis hinj he, Finset.card_range, Nat.add_sub_cancel]

private theorem exists_power_series_root_lift {E : Type*} [Field E] (P : (PowerSeries E)[X]) (a : PowerSeries E)
    (L N : ℕ) (hL : 0 < L) (hN : P.natDegree ≤ N) (hlead : IsUnit (P.coeff N))
    (ha : PowerSeries.X ^ L ∣ P.eval a) (hd : IsUnit (P.derivative.eval a)) :
    ∃ σ, P.eval σ = 0 ∧ PowerSeries.X ^ L ∣ σ - a := by
  obtain ⟨w, hw⟩ := hlead
  have h_monic_17 : (C (↑w⁻¹ : PowerSeries E) * P).Monic := by
    refine monic_of_natDegree_le_of_coeff_eq_one N ((natDegree_C_mul_le _ _).trans hN) ?_
    rw [coeff_C_mul, ← hw, Units.inv_mul]
  have h_le_3843 : (PowerSeries.X : PowerSeries E) ∣ PowerSeries.X ^ L := dvd_pow_self _ hL.ne'
  obtain ⟨σ, hσ, h_loc_16077⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X})
    (C (↑w⁻¹ : PowerSeries E) * P) h_monic_17 a
    (by
      rw [Ideal.mem_span_singleton, eval_mul, eval_C]
      exact dvd_mul_of_dvd_right (h_le_3843.trans ha) _)
    (by rw [derivative_C_mul, eval_mul, eval_C]; exact ((Units.isUnit _).mul hd).map _)
  have h_loc_9292 : P.eval σ = 0 := by
    have h0 := hσ.eq_zero
    rw [eval_mul, eval_C] at h0
    exact (Units.mul_right_eq_zero _).mp h0
  refine ⟨σ, h_loc_9292, ?_⟩
  obtain ⟨k, hk⟩ := binomExpansion P σ (a - σ)
  rw [add_sub_cancel, h_loc_9292, zero_add] at hk
  have hc : PowerSeries.constantCoeff σ = PowerSeries.constantCoeff a := by
    have h1 := Ideal.mem_span_singleton.mp h_loc_16077
    rwa [PowerSeries.X_dvd_iff, map_sub, sub_eq_zero] at h1
  have hunit : IsUnit (P.derivative.eval σ + k * (a - σ)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff] at hd ⊢
    rwa [map_add, map_mul, map_sub, hc, sub_self, mul_zero, add_zero, witt_constant_coefficient_evaluation, hc,
      ← witt_constant_coefficient_evaluation]
  have hfac : P.eval a = (a - σ) * (P.derivative.eval σ + k * (a - σ)) := by
    rw [hk]
    ring
  rw [hfac] at ha
  rw [← neg_sub, dvd_neg]
  exact hunit.dvd_mul_right.mp ha


private theorem exists_series_with_prescribed_constant (E : Type) [Field E] (ι : Type) [Fintype ι]
    (u : ι → PowerSeries E) (D₀ : ℕ) :
    ∃ σ : ι → PowerSeries E, ∀ j, PowerSeries.X ^ 0 ∣ σ j - u j ∧
      PowerSeries.constantCoeff (σ j) = PowerSeries.constantCoeff (u j) ∧
      ∃ W : E[X][X], W ≠ 0 ∧ DegreeLe_1 W ((Fintype.card ι + 1) * (D₀ + 1)) ∧
        W.eval₂ Polynomial.coeToPowerSeries.ringHom (σ j) = 0 := by
  refine ⟨fun j => PowerSeries.C (PowerSeries.constantCoeff (u j)), fun j => ?_⟩
  refine ⟨by rw [pow_zero]; exact one_dvd _, by simp,
    (X - C (PowerSeries.constantCoeff (u j))).map C, ?_, ⟨?_, fun i => ?_⟩, ?_⟩
  · intro h
    have h1 := congrArg (fun P : E[X][X] => P.coeff 1) h
    simp [coeff_X_one] at h1
  · refine natDegree_map_le.trans ?_
    rw [natDegree_X_sub_C]
    nlinarith
  · rw [coeff_map, natDegree_C]
    exact Nat.zero_le _
  · rw [eval₂_map]
    simp [coeToPowerSeries.ringHom_apply, coe_C]

theorem finite_field_ideal_condition : local_valuation_condition_54 := by
  intro E _ _ ι _ u D₀ L p r hinj eva_108 h_arg_5932
  classical
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact exists_series_with_prescribed_constant E ι u D₀
  set n := Fintype.card ι
  have hsn : ∀ e ∈ Finset.range (n + 1), e ≤ n := fun e he =>
    Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  have h_inj_153 : Set.InjOn (fun e : ℕ => (e : E)) (Finset.range (n + 1)) :=
    fun a _ b _ h => Nat.cast_injective h
  have h_loc_7657 : ∀ e ∈ Finset.range (n + 1),
      (Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).natDegree = n := by
    intro e he
    rw [Lagrange.natDegree_basis h_inj_153 he, Finset.card_range, Nat.add_sub_cancel]
  obtain ⟨GradedDomain, h_loc_5131⟩ : ∃ GradedDomain : ℕ → E[X], GradedDomain = fun e => ∏ e' ∈ (Finset.range (n + 1)).erase e, r e' :=
    ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : E[X], R = ∏ e ∈ Finset.range (n + 1), r e := ⟨_, rfl⟩
  have h_mem_2062 : ∀ e ∈ Finset.range (n + 1), r e * GradedDomain e = R := fun e he => by
    rw [h_loc_5131, hR, Finset.mul_prod_erase _ _ he]
  have h_loc_23105 : ∀ e ∈ Finset.range (n + 1), (GradedDomain e).natDegree ≤ n * D₀ := by
    intro e he
    rw [h_loc_5131]
    refine le_trans (natDegree_prod_le _ _) (le_trans (Finset.sum_le_card_nsmul _ _ D₀ fun e' lie_bracket_eq_zero_of_ne =>
      (h_arg_5932 e' (hsn e' (Finset.mem_of_mem_erase lie_bracket_eq_zero_of_ne))).2.2.1) ?_)
    rw [Finset.card_erase_of_mem he, Finset.card_range, smul_eq_mul, Nat.add_sub_cancel]
  obtain ⟨W, hW⟩ : ∃ W : E[X][X], W = ∑ e ∈ Finset.range (n + 1), C (p e * GradedDomain e) *
      (Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).map C := ⟨_, rfl⟩
  obtain ⟨DifferentialHeightData, h_loc_11380⟩ : ∃ DifferentialHeightData : (PowerSeries E)[X], DifferentialHeightData = ∑ e ∈ Finset.range (n + 1),
      C ((p e : PowerSeries E) * (GradedDomain e : PowerSeries E)) *
        (Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).map PowerSeries.C :=
    ⟨_, rfl⟩
  have hcomp : coeToPowerSeries.ringHom.comp (C : E →+* E[X]) =
      (PowerSeries.C : E →+* PowerSeries E) := by
    ext c
    simp [coeToPowerSeries.ringHom_apply, coe_C]
  have h_loc_10440 : W.map coeToPowerSeries.ringHom = DifferentialHeightData := by
    simp only [hW, h_loc_11380, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_map, hcomp,
      map_mul, coeToPowerSeries.ringHom_apply]
  have h_le_3235 : DifferentialHeightData.natDegree ≤ n := by
    rw [h_loc_11380]
    refine natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_C_mul_le _ _).trans ?_
    exact natDegree_map_le.trans (h_loc_7657 e he).le
  have h_mem_665 : ∀ e' ∈ Finset.range (n + 1), DifferentialHeightData.eval (PowerSeries.C (e' : E)) =
      (p e' : PowerSeries E) * (GradedDomain e' : PowerSeries E) := by
    intro e' lie_bracket_eq_zero_of_ne
    rw [h_loc_11380, eval_finsetSum, Finset.sum_eq_single e']
    · rw [eval_mul, eval_C, map_lagrange_basis_range (PowerSeries.C : E →+* PowerSeries E) n e' e' lie_bracket_eq_zero_of_ne lie_bracket_eq_zero_of_ne]
      simp
    · intro e he eva_108
      rw [eval_mul, map_lagrange_basis_range (PowerSeries.C : E →+* PowerSeries E) n e e' he lie_bracket_eq_zero_of_ne]
      simp [eva_108]
    · intro h
      exact absurd lie_bracket_eq_zero_of_ne h
  obtain ⟨f, hf⟩ : ∃ f : (PowerSeries E)[X], f = Lagrange.nodal Finset.univ u := ⟨_, rfl⟩
  have h_loc_13924 : f.natDegree = n := by rw [hf, Lagrange.natDegree_nodal, Finset.card_univ]
  have pairing_neg_left : f.coeff n = 1 := by
    rw [← h_loc_13924]
    exact hf ▸ Lagrange.nodal_monic
  obtain ⟨pair_eq_code_of_equality, eq_zero_of_rat_mul_integral⟩ : ∃ pair_eq_code_of_equality : PowerSeries E, pair_eq_code_of_equality = ∏ j, -u j := ⟨_, rfl⟩
  have h_loc_21801 : f.eval 0 = pair_eq_code_of_equality := by
    rw [hf, Lagrange.eval_nodal, eq_zero_of_rat_mul_integral]
    simp only [zero_sub]
  have h_ne_zero_1254 : PowerSeries.constantCoeff pair_eq_code_of_equality ≠ 0 := by
    rw [eq_zero_of_rat_mul_integral, map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    rw [map_neg]
    exact neg_ne_zero.mpr (by simpa using eva_108 j 0 (Nat.zero_le _))
  have h_loc_16381 : IsUnit pair_eq_code_of_equality := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    exact isUnit_iff_ne_zero.mpr h_ne_zero_1254
  have h_le_7125 : PowerSeries.constantCoeff (R : PowerSeries E) = 1 := by
    rw [constantCoeff_coe, hR, coeff_zero_prod]
    exact Finset.prod_eq_one fun e he => (h_arg_5932 e (hsn e he)).1
  obtain ⟨D, hD⟩ : ∃ D : (PowerSeries E)[X], D = C pair_eq_code_of_equality * DifferentialHeightData - C (R : PowerSeries E) * f :=
    ⟨_, rfl⟩
  have h_le_7129 : D.natDegree ≤ n := by
    rw [hD]
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans h_le_3235) ?_)
    exact (natDegree_C_mul_le _ _).trans h_loc_13924.le
  have h_loc_18705 : ∀ e ∈ Finset.range (n + 1),
      PowerSeries.X ^ L ∣ D.eval (PowerSeries.C (e : E)) := by
    intro e he
    have h1 := (h_arg_5932 e (hsn e he)).2.2.2
    have h2 : D.eval (PowerSeries.C (e : E)) = -(GradedDomain e : PowerSeries E) *
        ((r e : PowerSeries E) * ∏ j, ((e : PowerSeries E) - u j) -
          (p e : PowerSeries E) * ∏ j, -u j) := by
      rw [hD, eval_sub, eval_mul, eval_C, eval_mul, eval_C, h_mem_665 e he, hf, Lagrange.eval_nodal,
        map_natCast, ← h_mem_2062 e he, Polynomial.coe_mul, ← eq_zero_of_rat_mul_integral]
      ring
    rw [h2]
    exact dvd_mul_of_dvd_right h1 _
  have h_loc_1476 : ∀ i, PowerSeries.X ^ L ∣ D.coeff i := by
    intro i
    rw [lagrange_interpolation_expansion (PowerSeries.C : E →+* PowerSeries E) n D h_le_7129, finsetSum_coeff]
    exact Finset.dvd_sum fun e he => by
      rw [coeff_C_mul]
      exact dvd_mul_of_dvd_left (h_loc_18705 e he) _
  have h_le_3843 : (PowerSeries.X : PowerSeries E) ∣ PowerSeries.X ^ L := dvd_pow_self _ hL.ne'
  have hlead : IsUnit (DifferentialHeightData.coeff n) := by
    have h1 := PowerSeries.X_dvd_iff.mp (h_le_3843.trans (h_loc_1476 n))
    rw [hD, coeff_sub, coeff_C_mul, coeff_C_mul, pairing_neg_left, mul_one, map_sub, map_mul, h_le_7125] at h1
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    intro h0
    rw [h0, mul_zero, zero_sub, neg_eq_zero] at h1
    exact one_ne_zero h1
  have hex : ∀ j, ∃ σ, DifferentialHeightData.eval σ = 0 ∧ PowerSeries.X ^ L ∣ σ - u j := by
    intro j
    refine exists_power_series_root_lift DifferentialHeightData (u j) L n hL h_le_3235 hlead ?_ ?_
    · have h1 := dvd_eval_of_dvd_coeff D _ (u j) h_loc_1476
      rw [hD, eval_sub, eval_mul, eval_C, eval_mul, eval_C, hf,
        Lagrange.eval_nodal_at_node (Finset.mem_univ j), mul_zero, sub_zero] at h1
      exact h_loc_16381.dvd_mul_left.mp h1
    · have h1 := dvd_eval_of_dvd_coeff (derivative D) _ (u j) fun i => by
        rw [coeff_derivative]
        exact dvd_mul_of_dvd_left (h_loc_1476 (i + 1)) _
      have h2 := PowerSeries.X_dvd_iff.mp (h_le_3843.trans h1)
      have hfd : PowerSeries.constantCoeff ((derivative f).eval (u j)) ≠ 0 := by
        rw [hf, Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ j),
          Lagrange.eval_nodal, map_prod]
        refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
        rw [map_sub, sub_ne_zero]
        exact fun h => (Finset.mem_erase.mp hk).1 (hinj h).symm
      rw [hD, derivative_sub, derivative_C_mul, derivative_C_mul, eval_sub, eval_mul, eval_C,
        eval_mul, eval_C, map_sub, map_mul, map_mul, h_le_7125, one_mul, sub_eq_zero] at h2
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      intro h0
      rw [h0, mul_zero] at h2
      exact hfd h2.symm
  choose σ hσ using hex
  refine ⟨σ, fun j => ⟨(hσ j).2, ?_, W, ?_, ⟨?_, fun i => ?_⟩, ?_⟩⟩
  · have h1 := PowerSeries.X_dvd_iff.mp (h_le_3843.trans (hσ j).2)
    rwa [map_sub, sub_eq_zero] at h1
  · intro h
    have h1 : DifferentialHeightData = 0 := by rw [← h_loc_10440, h, Polynomial.map_zero]
    rw [h1, coeff_zero] at hlead
    exact not_isUnit_zero hlead
  · rw [hW]
    refine natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_C_mul_le _ _).trans ?_
    refine natDegree_map_le.trans ((h_loc_7657 e he).le.trans ?_)
    nlinarith
  · rw [hW, finsetSum_coeff]
    refine natDegree_sum_le_of_forall_le _ _ fun e he => ?_
    rw [coeff_C_mul, coeff_map]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, add_zero]
    refine natDegree_mul_le.trans ?_
    have h1 := (h_arg_5932 e (hsn e he)).2.1
    have h2 := h_loc_23105 e he
    nlinarith
  · rw [← eval_map, h_loc_10440]
    exact (hσ j).1

end Corollaries_1.Curves_1
