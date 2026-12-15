import Mathlib
import P.WittCoordinateLift_M28223
import P.SmallParameterValuation_M38332
import P.ArithmeticAction_M22590
import P.EvalMapEqEvalRingHom_M09520
import P.SmallParameterValuation_M76050
import P.ExistsNonzeroMinorAndLargerVanish_M83831
import P.ReducedPeriodMatrixBounds_M15397
import P.AnalyticImpliesFiniteCondition_M55562

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.EllipticFieldExtensions.PolynomialIntegration

open MvPolynomial

noncomputable section

theorem trdeg_le_one_of_krull_dim {K : Type} [Field K] {σ : Type} [Finite σ] (p : Ideal (MvPolynomial σ K))
    (hp : p.IsPrime) (hdim : ringKrullDim (MvPolynomial σ K ⧸ p) ≤ 1) :
    Algebra.trdeg K (MvPolynomial σ K ⧸ p) ≤ 1 := by
  have := hp
  have : IsDomain (MvPolynomial σ K ⧸ p) := Ideal.Quotient.isDomain p
  have : Ring.KrullDimLE 1 (MvPolynomial σ K ⧸ p) :=
    Ring.krullDimLE_iff.mpr (by exact_mod_cast hdim)
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K (MvPolynomial σ K ⧸ p)
  let _ : Algebra (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) := g.toRingHom.toAlgebra
  letI : SMul (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) := Algebra.toSMul
  have : IsScalarTower K (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) :=
    IsScalarTower.of_algebraMap_eq (fun r => (g.commutes r).symm)
  have : Algebra.IsIntegral (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) :=
    ⟨fun x => hint x⟩
  have : FaithfulSMul (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hs : s ≤ 1 := by
    by_contra hs
    push Not at hs
    let i0 : Fin s := ⟨0, by omega⟩
    let ist_101 : Fin s := ⟨1, hs⟩
    have hei_103 : ist_101 ≠ i0 := by simp [i0, ist_101, Fin.ext_iff]
    let h_loc_3617 : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s) K := aeval (Function.update X i0 0)
    let h_mem_2215 : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s) K :=
      aeval (Function.update (Function.update X i0 0) ist_101 0)
    have hcomp : h_mem_2215 = h_mem_2215.comp h_loc_3617 := by
      apply MvPolynomial.algHom_ext
      intro j
      by_cases hj : j = i0
      · subst hj
        simp [h_loc_3617, h_mem_2215, Function.update_apply]
      · simp [h_loc_3617, h_mem_2215, Function.update_apply, hj]
    have hle : RingHom.ker h_loc_3617 ≤ RingHom.ker h_mem_2215 := by
      intro f hf
      rw [RingHom.mem_ker] at hf ⊢
      rw [hcomp, AlgHom.comp_apply, hf, map_zero]
    have eva_108 : RingHom.ker h_loc_3617 ≠ RingHom.ker h_mem_2215 := by
      intro h
      have h2 : X ist_101 ∈ RingHom.ker h_mem_2215 := by
        rw [RingHom.mem_ker]
        simp [h_mem_2215]
      rw [← h, RingHom.mem_ker] at h2
      simp [h_loc_3617, hei_103] at h2
    have hbot : RingHom.ker h_loc_3617 ≠ ⊥ := by
      intro h
      have h1 : X i0 ∈ RingHom.ker h_loc_3617 := by
        rw [RingHom.mem_ker]
        simp [h_loc_3617]
      rw [h, Ideal.mem_bot] at h1
      exact X_ne_zero i0 h1
    have := RingHom.ker_isPrime h_loc_3617
    have hc0 : (⊥ : Ideal (MvPolynomial σ K ⧸ p)).under (MvPolynomial (Fin s) K) = ⊥ := by
      rw [Ideal.under_def]; exact Ideal.comap_bot_of_injective _ hinj
    obtain ⟨Q, -, hQ, one_sub_commutes_ad⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker h_loc_3617)
      (⊥ : Ideal (MvPolynomial σ K ⧸ p)) (by rw [hc0]; exact bot_le)
    have h_ne_zero_983 : Q ≠ ⊥ := by
      intro h
      rw [h, hc0] at one_sub_commutes_ad
      exact hbot one_sub_commutes_ad.symm
    have := hQ.isMaximal_of_ne_bot h_ne_zero_983
    have hm := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := MvPolynomial (Fin s) K) Q
    rw [one_sub_commutes_ad] at hm
    exact eva_108 (hm.eq_of_le (RingHom.ker_isPrime h_mem_2215).ne_top hle)
  have trace_bound_of_entry_bounds := trdeg_add_eq K (MvPolynomial (Fin s) K) (A := MvPolynomial σ K ⧸ p)
  rw [MvPolynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero] at trace_bound_of_entry_bounds
  rw [← trace_bound_of_entry_bounds]
  simp only [Cardinal.mk_fin, Cardinal.lift_id]
  exact_mod_cast hs

theorem aeval_tower_eq_eval {K R : Type} [Field K] [CommRing R] [Algebra K R] (a y : R)
    (H : Polynomial (Polynomial K)) :
    Polynomial.aevalTower (Polynomial.aeval (R := K) a) y H =
      H.eval₂ (Polynomial.eval₂RingHom (algebraMap K R) a) y := by
  have h : ((Polynomial.aeval (R := K) a : Polynomial K →ₐ[K] R) : Polynomial K →+* R) =
      Polynomial.eval₂RingHom (algebraMap K R) a := by
    apply Polynomial.ringHom_ext
    · intro b
      simp
    · simp
  show H.eval₂ ((Polynomial.aeval (R := K) a : Polynomial K →ₐ[K] R) : Polynomial K →+* R) y = _
  rw [h]

theorem exists_nonzero_polynomial_relation {K : Type} [Field K] {σ : Type} (p : Ideal (MvPolynomial σ K))
    (trace_bound_of_entry_bounds : Algebra.trdeg K (MvPolynomial σ K ⧸ p) ≤ 1) (v : σ) (F : MvPolynomial σ K) :
    ∃ H : Polynomial (Polynomial K), H ≠ 0 ∧
      H.eval₂ (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial σ K)) (X v)) F ∈ p := by
  by_contra hcon
  push Not at hcon
  let ψ := (Ideal.Quotient.mkₐ K p).comp
    (Polynomial.aevalTower (Polynomial.aeval (R := K) (X v : MvPolynomial σ K)) F)
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    by_contra eva_108
    apply hcon P eva_108
    have h : Ideal.Quotient.mk p (Polynomial.aevalTower
        (Polynomial.aeval (R := K) (X v : MvPolynomial σ K)) F P) = 0 := hP
    rw [← aeval_tower_eq_eval]
    exact Ideal.Quotient.eq_zero_iff_mem.1 h
  have h2 := trdeg_le_of_injective ψ hinj
  rw [EllipticFunctionArithmetic.E.IntegralPolynomial_5.trdeg_bivariate_polynomial] at h2
  have h3 := h2.trans trace_bound_of_entry_bounds
  norm_num at h3

theorem exists_polynomial_of_eval_mem {K R : Type} [Field K] [CommRing R] (p : Ideal R) (hp : p.IsPrime)
    (φ : Polynomial K →+* R) (F : R) (hF : F ∉ p) :
    ∀ (d : ℕ) (H : Polynomial (Polynomial K)), H.natDegree = d → H ≠ 0 → H.eval₂ φ F ∈ p →
      ∃ (w : Polynomial K) (G : Polynomial (Polynomial K)), w ≠ 0 ∧ φ w + F * G.eval₂ φ F ∈ p := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro H hd hH hmem
    have hsplit : H.eval₂ φ F = F * H.divX.eval₂ φ F + φ (H.coeff 0) := by
      conv_lhs => rw [← Polynomial.X_mul_divX_add H]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
        Polynomial.eval₂_C]
    by_cases h0 : H.coeff 0 = 0
    · have height_ratio_le : H.divX ≠ 0 := by
        intro h
        rw [Polynomial.divX_eq_zero_iff, h0, map_zero] at h
        exact hH h
      have h_loc_11548 : H.divX.eval₂ φ F ∈ p := by
        rw [hsplit, h0, map_zero, add_zero] at hmem
        exact (hp.mem_or_mem hmem).resolve_left hF
      have exists_weighted_homogeneous_monic_relation : H.divX.natDegree < d := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, ← hd]
        have hpos : 0 < H.natDegree := by
          by_contra hz
          push Not at hz
          have hc := Polynomial.eq_C_of_natDegree_eq_zero (p := H) (by omega)
          rw [h0, map_zero] at hc
          exact hH hc
        omega
      exact ih _ exists_weighted_homogeneous_monic_relation H.divX rfl height_ratio_le h_loc_11548
    · refine ⟨H.coeff 0, H.divX, h0, ?_⟩
      rw [hsplit] at hmem
      rwa [add_comm] at hmem

theorem exists_polynomial_eliminant {K : Type} [Field K] {σ : Type} (p : Ideal (MvPolynomial σ K)) (hp : p.IsPrime)
    (trace_bound_of_entry_bounds : Algebra.trdeg K (MvPolynomial σ K ⧸ p) ≤ 1) (v : σ) (F : MvPolynomial σ K)
    (hF : F ∉ p) :
    ∃ (w : Polynomial K) (G : Polynomial (Polynomial K)), w ≠ 0 ∧
      Polynomial.aeval (X v : MvPolynomial σ K) w +
        F * G.eval₂ (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial σ K)) (X v)) F ∈ p := by
  obtain ⟨H, hH, hmem⟩ := exists_nonzero_polynomial_relation p trace_bound_of_entry_bounds v F
  obtain ⟨w, G, hw, hG⟩ := exists_polynomial_of_eval_mem p hp _ F hF _ H rfl hH hmem
  refine ⟨w, G, hw, ?_⟩
  rw [Polynomial.aeval_def]
  exact hG

theorem eval_map_coefficients {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (P : Polynomial (Polynomial K)) (a y : S) :
    Polynomial.evalEval a y (P.map (Polynomial.mapRingHom (algebraMap K S))) =
      P.eval₂ (Polynomial.eval₂RingHom (algebraMap K S) a) y := by
  have hc : (Polynomial.evalRingHom a).comp (Polynomial.mapRingHom (algebraMap K S)) =
      Polynomial.eval₂RingHom (algebraMap K S) a := by
    apply Polynomial.ringHom_ext
    · intro b
      simp
    · simp
  unfold Polynomial.evalEval
  rw [Polynomial.eval_map]
  have h2 := Polynomial.hom_eval₂ P (Polynomial.mapRingHom (algebraMap K S))
    (Polynomial.evalRingHom a) (Polynomial.C y)
  rw [Polynomial.coe_evalRingHom] at h2
  rw [h2, hc]
  simp

theorem elliptic_differential_continuity : AnalyticFieldExtensions_1.EllipticFieldExtensions.differential_continuity_condition_35 := by
  intro n k p hp v _ F hF
  have trace_bound_of_entry_bounds := trdeg_le_one_of_krull_dim p hp.1 hp.2.1.le
  obtain ⟨w, G, hw, hG⟩ := exists_polynomial_eliminant p hp.1 trace_bound_of_entry_bounds v F hF
  refine ⟨w, -G, hw, ?_⟩
  rw [eval_map_coefficients, Polynomial.eval₂_neg, mul_neg, sub_neg_eq_add]
  exact hG

theorem aeval_polynomial_variable {K S : Type} [Field K] [CommRing S] [Algebra K S] {σ : Type}
    (P : σ → S) (v : σ) (w : Polynomial K) (F : MvPolynomial σ K) (G : Polynomial (Polynomial K)) :
    MvPolynomial.aeval P (Polynomial.aeval (X v : MvPolynomial σ K) w -
        F * Polynomial.evalEval (X v) F
          (G.map (Polynomial.mapRingHom (algebraMap K (MvPolynomial σ K))))) =
      Polynomial.aeval (P v) w - MvPolynomial.aeval P F *
        G.eval₂ (Polynomial.eval₂RingHom (algebraMap K S) (P v)) (MvPolynomial.aeval P F) := by
  rw [map_sub, map_mul, eval_map_coefficients, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  congr 2
  have h2 := Polynomial.hom_eval₂ G (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial σ K)) (X v))
    ((MvPolynomial.aeval P : MvPolynomial σ K →ₐ[K] S) : MvPolynomial σ K →+* S) F
  simp only [RingHom.coe_coe] at h2
  rw [h2]
  congr 1
  apply Polynomial.ringHom_ext
  · intro b
    simp
  · simp

theorem exists_nonzero_algebraic_specialization (h_le_3236 : differential_continuity_condition_35) {n k : ℕ} (p : Ideal (polynomial_family_type_3 n k)) (hp : is_curve_prime_avoiding_right_variables p) (F : polynomial_family_type_3 n k)
    (hF : F ∉ p) (v : Fin n ⊕ Fin k) : ∃ w : Polynomial EllipticFunctionArithmetic.Alg_100, w ≠ 0 ∧
      ∀ P ∈ complex_ideal_zero_locus p, MvPolynomial.aeval P F = 0 → Polynomial.aeval (P v) w = 0 := by
  by_cases wed_100 : v ∈ ideal_variable_locus p
  · obtain ⟨w, G, hw, hG⟩ := h_le_3236 n k p hp v wed_100 F hF
    refine ⟨w, hw, fun P hP h_loc_22416 => ?_⟩
    have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
    have h := hP' _ hG
    rw [aeval_polynomial_variable, h_loc_22416, zero_mul, sub_zero] at h
    exact h
  · have hv' : ∃ a : EllipticFunctionArithmetic.Alg_100, (MvPolynomial.X v - MvPolynomial.C a : polynomial_family_type_3 n k) ∈ p := by
      by_contra hc
      push Not at hc
      exact wed_100 hc
    obtain ⟨a, ha⟩ := hv'
    refine ⟨Polynomial.X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a, fun P hP _ => ?_⟩
    have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
    have h := hP' _ ha
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    exact h

theorem finite_algebraic_zero_set (w : Polynomial EllipticFunctionArithmetic.Alg_100) (hw : w ≠ 0) :
    {z : ℂ | Polynomial.aeval z w = 0}.Finite := by
  have hm : w.map (algebraMap EllipticFunctionArithmetic.Alg_100 ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap EllipticFunctionArithmetic.Alg_100 ℂ).injective).2 hw
  refine (Polynomial.finite_setOfPred_isRoot hm).subset ?_
  intro z hz
  have hz' : Polynomial.aeval z w = 0 := hz
  show Polynomial.IsRoot _ z
  rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
  exact hz'

theorem is_algebraic_of_aeval_eq_zero (w : Polynomial EllipticFunctionArithmetic.Alg_100) (hw : w ≠ 0) (z : ℂ)
    (hz : Polynomial.aeval z w = 0) : IsAlgebraic ℚ z := by
  rw [Polynomial.aeval_def] at hz
  obtain ⟨b, hb⟩ := EllipticFunctionArithmetic.E.IntegralPolynomial_5.exists_preimage_of_is_root w hw z hz
  rw [← hb]
  exact mem_algebraicClosure_iff.1 b.2

theorem valuation_matrix_of_differential_continuity (h_le_3236 : differential_continuity_condition_35) : witt_lift_matrix_condition := by
  intro n k p hp F hF
  choose w hw hwP using exists_nonzero_algebraic_specialization h_le_3236 p hp F hF
  refine ⟨?_, fun P hP h_loc_22416 v => is_algebraic_of_aeval_eq_zero (w v) (hw v) _ (hwP v P hP h_loc_22416)⟩
  refine (Set.Finite.pi (t := fun v => {z : ℂ | Polynomial.aeval z (w v) = 0})
    (fun v => finite_algebraic_zero_set (w v) (hw v))).subset ?_
  intro P hP
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq]
  exact fun v => hwP v P hP.1 hP.2

theorem elliptic_valuation_matrix_condition : AnalyticFieldExtensions_1.EllipticFieldExtensions.witt_lift_matrix_condition := valuation_matrix_of_differential_continuity elliptic_differential_continuity

theorem ideal_condition_of_differential_continuity (h_le_3236 : differential_continuity_condition_35) : intermediate_field_polynomial_condition_17 := by
  intro n k p hp hex x
  obtain ⟨i, hi⟩ := hex
  have hi' : ∀ a : EllipticFunctionArithmetic.Alg_100, (MvPolynomial.X (Sum.inl i) - MvPolynomial.C a : polynomial_family_type_3 n k) ∉ p := hi
  by_cases hc : ∃ a : EllipticFunctionArithmetic.Alg_100, algebraMap EllipticFunctionArithmetic.Alg_100 ℂ a = x i
  · obtain ⟨a, ha⟩ := hc
    refine ((valuation_matrix_of_differential_continuity h_le_3236 n k p hp _ (hi' a)).1).subset ?_
    intro P hP
    refine ⟨hP.1, ?_⟩
    have h2 : P (Sum.inl i) = x i := congrFun hP.2 i
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, h2, ha, sub_self]
  · push Not at hc
    have key : ∀ j : Fin k, ∃ q : Polynomial ℂ, q ≠ 0 ∧
        ∀ P ∈ complex_ideal_zero_locus p, left_coordinates P = x → q.eval (P (Sum.inr j)) = 0 := by
      intro j
      obtain ⟨w, G, hw, hG⟩ := h_le_3236 n k p hp _ hi _ (hp.2.2 j)
      let Hp : Polynomial (Polynomial EllipticFunctionArithmetic.Alg_100) := Polynomial.C w - Polynomial.X * G
      have hHp : Hp ≠ 0 := by
        intro h
        have h0 := congrArg (fun q => q.coeff 0) h
        simp only [Hp, Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
          sub_zero, Polynomial.coeff_zero] at h0
        exact hw h0
      refine ⟨Hp.map (Polynomial.eval₂RingHom (algebraMap EllipticFunctionArithmetic.Alg_100 ℂ) (x i)),
        EllipticFunctionArithmetic.E.IntegralPolynomial_5.map_ne_zero_of_transcendental Hp hHp (x i) hc, fun P hP hx => ?_⟩
      have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
      have h := hP' _ hG
      rw [aeval_polynomial_variable, MvPolynomial.aeval_X] at h
      have h2 : P (Sum.inl i) = x i := congrFun hx i
      rw [h2] at h
      rw [Polynomial.eval_map]
      simp only [Hp, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, Polynomial.coe_eval₂RingHom]
      rw [← Polynomial.aeval_def]
      exact h
    choose q hq h_loc_17231 using key
    let t : Fin n ⊕ Fin k → Set ℂ :=
      fun v => Sum.elim (fun j => ({x j} : Set ℂ)) (fun j => {z | (q j).eval z = 0}) v
    refine (Set.Finite.pi (t := t) ?_).subset ?_
    · intro v
      cases v with
      | inl j => exact Set.finite_singleton _
      | inr j =>
        refine (Polynomial.finite_setOfPred_isRoot (hq j)).subset ?_
        intro z hz
        exact hz
    · intro P hP
      simp only [Set.mem_pi, Set.mem_univ, true_implies]
      intro v
      cases v with
      | inl j =>
        show P (Sum.inl j) ∈ ({x j} : Set ℂ)
        exact congrFun hP.2 j
      | inr j => exact h_loc_17231 j P hP.1 hP.2

theorem elliptic_finite_ideal_condition : AnalyticFieldExtensions_1.EllipticFieldExtensions.intermediate_field_polynomial_condition_17 := ideal_condition_of_differential_continuity elliptic_differential_continuity

theorem exists_algebraic_coordinates {n k : ℕ} (p : Ideal (polynomial_family_type_3 n k)) (P : Fin n ⊕ Fin k → ℂ) (hP : P ∈ complex_zero_locus p) :
    ∃ x ∈ EllipticFunctionArithmetic.ideal_zero_locus (elimination_ideal p), ∀ i : Fin n, algebraMap EllipticFunctionArithmetic.Alg_100 ℂ (x i) = P (Sum.inl i) := by
  obtain ⟨Q, hQ, -, rfl⟩ := hP
  refine ⟨fun i => Q (Sum.inl i), ?_, fun i => rfl⟩
  intro F hF
  have h := hQ _ (Ideal.mem_comap.mp hF)
  rw [MvPolynomial.eval_rename] at h
  exact h

theorem elliptic_extension_ideal_condition : AnalyticFieldExtensions_1.EllipticFieldExtensions.complex_ideal_condition_of_elimination := by
  intro n k p hp
  refine ⟨fun i c hc => ?_, fun i i' N hii' => ?_⟩
  · obtain ⟨P, hP, eva_108⟩ := hp.1 i c hc
    obtain ⟨x, hx, hxP⟩ := exists_algebraic_coordinates p P hP
    exact ⟨x, hx, by rw [hxP]; exact eva_108⟩
  · obtain ⟨P, hP, eva_108⟩ := hp.2.1 i i' N hii'
    obtain ⟨x, hx, hxP⟩ := exists_algebraic_coordinates p P hP
    exact ⟨x, hx, by rw [hxP, hxP]; exact eva_108⟩

theorem elliptic_ideal_index_condition : AnalyticFieldExtensions_1.EllipticFieldExtensions.intermediate_field_transfer_condition := by
  intro n k p hp hnc
  have hc : ∀ i : Fin n, ∃ a : EllipticFunctionArithmetic.Alg_100,
      (MvPolynomial.X (Sum.inl i) - MvPolynomial.C a : polynomial_family_type_3 n k) ∈ p := by
    intro i
    by_contra h
    push Not at h
    exact hnc i h
  choose a ha using hc
  have hV : ∀ P ∈ complex_zero_locus p, ∀ i, P (Sum.inl i) = algebraMap EllipticFunctionArithmetic.Alg_100 ℂ (a i) := by
    rintro P ⟨Q, hQ, -, rfl⟩ i
    have h := hQ _ (ha i)
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at h
    show algebraMap EllipticFunctionArithmetic.Alg_100 ℂ (Q (Sum.inl i)) = _
    rw [h]
  have hG : ∀ P ∈ complex_ideal_zero_locus p, ∀ i, P (Sum.inl i) = algebraMap EllipticFunctionArithmetic.Alg_100 ℂ (a i) := by
    intro P hP i
    have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
    have h := hP' _ (ha i)
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero] at h
    exact h
  ext P
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hP, i, i', i₂, i₂', -, hc1, -⟩
  unfold EllipticFunctionArithmetic.valuation_sequence_condition_2 at hc1
  split_ifs at hc1 with hii
  · rw [show left_coordinates P i = algebraMap EllipticFunctionArithmetic.Alg_100 ℂ (a i) from hG P hP i] at hc1
    obtain ⟨P', hP', eva_108⟩ := hp.1 i _ hc1
    exact eva_108 (hV P' hP' i)
  · obtain ⟨N, hN⟩ := hc1
    rw [show left_coordinates P i = algebraMap EllipticFunctionArithmetic.Alg_100 ℂ (a i) from hG P hP i,
      show left_coordinates P i' = algebraMap EllipticFunctionArithmetic.Alg_100 ℂ (a i') from hG P hP i'] at hN
    obtain ⟨P', hP', eva_108⟩ := hp.2.1 i i' N hii
    apply eva_108
    rw [hV P' hP' i, hV P' hP' i']
    exact hN

theorem elliptic_field_polynomial_condition : AnalyticFieldExtensions_1.EllipticFieldExtensions.polynomial_extension_condition_52 := by
  intro h_loc_8148 hcon hns h_loc_2541 hlo_133 hconst A B hA hU n k p hp h_arg_9834
  by_cases hi : ∃ i : Fin n, Sum.inl i ∈ ideal_variable_locus p
  · obtain ⟨hprime, hdim⟩ := hcon n k p hp hi
    have hfin := h_loc_8148 A B hA hU EllipticFunctionArithmetic.Alg_100 n (elimination_ideal p) hprime hdim (hns n k p h_arg_9834)
    refine (hfin.biUnion (t := fun x => {P | P ∈ complex_ideal_zero_locus p ∧ left_coordinates P = x})
      (fun x _ => hlo_133 n k p hp hi x)).subset ?_
    intro P hP
    obtain ⟨h_loc_4065, ist_101, h_loc_7965, ite_101, h_integrable_82, eva_108, h1, h2⟩ := hP
    simp only [Set.mem_iUnion]
    exact ⟨left_coordinates P, ⟨h_loc_2541 n k p P h_loc_4065, ist_101, h_loc_7965, ite_101, h_integrable_82, eva_108, h1, h2⟩, h_loc_4065, rfl⟩
  · push Not at hi
    rw [hconst n k p h_arg_9834 hi]
    exact Set.finite_empty

theorem is_maximal_of_sub_mem {σ : Type} (Q : Ideal (MvPolynomial σ EllipticFunctionArithmetic.Alg_100)) (hQ : Q.IsPrime)
    (a : σ → EllipticFunctionArithmetic.Alg_100) (ha : ∀ i, MvPolynomial.X i - MvPolynomial.C (a i) ∈ Q) : Q.IsMaximal := by
  have hsub : ∀ g : MvPolynomial σ EllipticFunctionArithmetic.Alg_100, g - MvPolynomial.C (MvPolynomial.eval a g) ∈ Q := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C c => simp
    | add g h hg hh =>
      convert Q.add_mem hg hh using 1
      simp only [map_add]
      ring
    | mul_X g i hg =>
      have e : g * MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval a (g * MvPolynomial.X i)) =
          (g - MvPolynomial.C (MvPolynomial.eval a g)) * MvPolynomial.X i +
            MvPolynomial.C (MvPolynomial.eval a g) * (MvPolynomial.X i - MvPolynomial.C (a i)) := by
        simp only [map_mul, MvPolynomial.eval_X]
        ring
      rw [e]
      exact Q.add_mem (Q.mul_mem_right _ hg) (Q.mul_mem_left _ (ha i))
  have heq : Q = RingHom.ker (MvPolynomial.eval a) := by
    ext g
    rw [RingHom.mem_ker]
    constructor
    · intro hg
      by_contra eva_108
      apply hQ.ne_top
      have hC : MvPolynomial.C (MvPolynomial.eval a g) ∈ Q := by
        have h := Q.sub_mem hg (hsub g)
        simpa using h
      exact Q.eq_top_of_isUnit_mem hC ((isUnit_iff_ne_zero.2 eva_108).map MvPolynomial.C)
    · intro hg
      have h := hsub g
      rwa [hg, map_zero, sub_zero] at h
  rw [heq]
  exact RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨MvPolynomial.C c, by simp⟩)

theorem ideal_separation_of_mem {n k : ℕ} (p : Ideal (polynomial_family_type_3 n k)) (hp : is_curve_prime_avoiding_right_variables p)
    (Q : Ideal (MvPolynomial (Fin n) EllipticFunctionArithmetic.Alg_100)) (hQ : Q.IsPrime) (hle : elimination_ideal p ≤ Q)
    (f : MvPolynomial (Fin n) EllipticFunctionArithmetic.Alg_100) (h_mem_1557 : f ∈ Q) (hfp : f ∉ elimination_ideal p) : Q.IsMaximal := by
  have h_loc_3367 := trdeg_le_one_of_krull_dim p hp.1 hp.2.1.le
  have hpX := elimination_ideal_prime p hp
  have h_le_8765 : Algebra.trdeg EllipticFunctionArithmetic.Alg_100 (MvPolynomial (Fin n) EllipticFunctionArithmetic.Alg_100 ⧸ elimination_ideal p) ≤ 1 := by
    refine le_trans (trdeg_le_of_injective (Ideal.quotientMapₐ p
      (MvPolynomial.rename (R := EllipticFunctionArithmetic.Alg_100) (Sum.inl : Fin n → Fin n ⊕ Fin k)) le_rfl) ?_) h_loc_3367
    exact Ideal.quotientMap_injective' (H := le_rfl) le_rfl
  have hx : ∀ i : Fin n, ∃ a : EllipticFunctionArithmetic.Alg_100, (MvPolynomial.X i - MvPolynomial.C a) ∈ Q := by
    intro i
    obtain ⟨w, G, hw, hG⟩ := exists_polynomial_eliminant (elimination_ideal p) hpX h_le_8765 i f hfp
    have h_loc_20749 : Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) EllipticFunctionArithmetic.Alg_100) w ∈ Q := by
      have h1 := hle hG
      have h2 := Q.mul_mem_right
        (G.eval₂ (Polynomial.eval₂RingHom (algebraMap EllipticFunctionArithmetic.Alg_100 (MvPolynomial (Fin n) EllipticFunctionArithmetic.Alg_100))
          (MvPolynomial.X i)) f) h_mem_1557
      have h3 := Q.sub_mem h1 h2
      simpa using h3
    rw [(IsAlgClosed.splits w).eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map] at h_loc_20749
    rcases hQ.mem_or_mem h_loc_20749 with h | h
    · exfalso
      apply hQ.ne_top
      refine Q.eq_top_of_isUnit_mem h ?_
      rw [Polynomial.aeval_C]
      exact (isUnit_iff_ne_zero.2 (Polynomial.leadingCoeff_ne_zero.2 hw)).map _
    · obtain ⟨q, hq, h_loc_1783⟩ := (hQ.multiset_prod_mem_iff_exists_mem _).1 h
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hq
      refine ⟨r, ?_⟩
      simpa using h_loc_1783
  choose a ha using hx
  exact is_maximal_of_sub_mem Q hQ a ha

theorem valuation_eq_one_of_sum_zero {d : WithBot ℕ∞} (h1 : d ≤ 1) (h0 : ¬ d ≤ 0) : d = 1 := by
  induction d using WithBot.recBotCoe with
  | bot => exact absurd bot_le h0
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have h_loc_21736 : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((1 : ℕ∞) : WithBot ℕ∞) := h1
      rw [WithBot.coe_le_coe, top_le_iff] at h_loc_21736
      exact ENat.top_ne_one h_loc_21736.symm
    | coe m =>
      norm_cast at h1 h0 ⊢
      omega

theorem elliptic_field_polynomial_property : AnalyticFieldExtensions_1.EllipticFieldExtensions.intermediate_field_evaluation_condition_3 := by
  intro n k p hp hex
  obtain ⟨i0, mul_vec_mem_kernel⟩ := hex
  have h_loc_1735 : ∀ a : EllipticFunctionArithmetic.Alg_100, (MvPolynomial.X (Sum.inl i0) - MvPolynomial.C a : polynomial_family_type_3 n k) ∉ p := mul_vec_mem_kernel
  have hpX := elimination_ideal_prime p hp
  refine ⟨hpX, ?_⟩
  have : IsDomain (MvPolynomial (Fin n) EllipticFunctionArithmetic.Alg_100 ⧸ elimination_ideal p) := Ideal.Quotient.isDomain _
  have h_le_3549 : Ring.KrullDimLE 1 (MvPolynomial (Fin n) EllipticFunctionArithmetic.Alg_100 ⧸ elimination_ideal p) := by
    rw [Ring.krullDimLE_one_iff_of_noZeroDivisors]
    intro I hI hIp
    let Q := I.comap (Ideal.Quotient.mk (elimination_ideal p))
    have hQp : Q.IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨z, hzI, h_loc_8439⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    have h_mem_1557 : f ∈ Q := hzI
    have hfp : f ∉ elimination_ideal p := fun h => h_loc_8439 (Ideal.Quotient.eq_zero_iff_mem.2 h)
    have h_le_8025 : elimination_ideal p ≤ Q := fun g hg => by
      show Ideal.Quotient.mk _ g ∈ I
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hg]
      exact I.zero_mem
    have h_monic_31 := ideal_separation_of_mem p hp Q hQp h_le_8025 f h_mem_1557 hfp
    have hk : RingHom.ker (Ideal.Quotient.mk (elimination_ideal p)) ≤ Q := by
      rw [Ideal.mk_ker]
      exact h_le_8025
    have is_unit_of_matrix_base_change := Ideal.IsMaximal.map_of_surjective_of_ker_le
      (f := Ideal.Quotient.mk (elimination_ideal p)) Ideal.Quotient.mk_surjective hk
    rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at is_unit_of_matrix_base_change
  have hnot : ¬ Ring.KrullDimLE 0 (MvPolynomial (Fin n) EllipticFunctionArithmetic.Alg_100 ⧸ elimination_ideal p) := by
    intro h0
    have h_loc_7392 := Ring.KrullDimLE.isField_of_isDomain (R := MvPolynomial (Fin n) EllipticFunctionArithmetic.Alg_100 ⧸ elimination_ideal p)
    have hmax : (elimination_ideal p).IsMaximal := Ideal.Quotient.maximal_of_isField _ h_loc_7392
    obtain ⟨x, hx⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (K := EllipticFunctionArithmetic.Alg_100)).1 hmax
    have hm : MvPolynomial.X i0 - MvPolynomial.C (x i0) ∈ elimination_ideal p := by
      rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff]
      simp
    have h := Ideal.mem_comap.1 hm
    exact h_loc_1735 (x i0) (by simpa using h)
  have h1 : ringKrullDim (MvPolynomial (Fin n) EllipticFunctionArithmetic.Alg_100 ⧸ elimination_ideal p) ≤ 1 := by
    exact_mod_cast Ring.krullDimLE_iff.1 h_le_3549
  have h0 : ¬ ringKrullDim (MvPolynomial (Fin n) EllipticFunctionArithmetic.Alg_100 ⧸ elimination_ideal p) ≤ 0 := fun h =>
    hnot (Ring.krullDimLE_iff.2 (by exact_mod_cast h))
  exact valuation_eq_one_of_sum_zero h1 h0

theorem elliptic_field_extension_criterion : AnalyticFieldExtensions_1.EllipticFieldExtensions.elimination_ideal_condition := fun _ => elliptic_field_polynomial_property

theorem analytic_extension_intertwining : AnalyticFieldExtensions_1.intertwining_condition :=
  elliptic_field_polynomial_condition EllipticFunctionArithmetic.Top.small_parameter_valuation elliptic_field_polynomial_property elliptic_extension_ideal_condition AnalyticFieldExtensions_1.EllipticFieldExtensions.ideal_elimination
    elliptic_finite_ideal_condition elliptic_ideal_index_condition

end

end AnalyticFieldExtensions_1.EllipticFieldExtensions.PolynomialIntegration
