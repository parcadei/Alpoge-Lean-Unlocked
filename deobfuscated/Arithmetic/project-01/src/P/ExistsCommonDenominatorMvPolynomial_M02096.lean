module
public import P.ProjectiveImageCriterion_M90199
public import P.TaylorSubMemSpanSq_M75684

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33.PolynomialSubstitution_2
open MvPolynomial

variable {K ι κ μ ν : Type} [Field K] [CharZero K] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem exists_common_denominator_mv_polynomial_1 {σ : Type} (Q : MvPolynomial σ ℚ) :
    ∃ D : ℕ, D ≠ 0 ∧ ∃ Q' : MvPolynomial σ ℤ, map_int_coefficients ℚ Q' = D • Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, a.den_ne_zero, C a.num, ?_⟩
    rw [map_C, nsmul_eq_mul, ← map_natCast (C : ℚ →+* MvPolynomial σ ℚ), ← C_mul]
    congr 1
    simp [mul_comm, Rat.mul_den_eq_num]
  | add p q hp hq =>
    obtain ⟨D₁, h₁, P₁, e₁⟩ := hp
    obtain ⟨D₂, h₂, P₂, e₂⟩ := hq
    refine ⟨D₁ * D₂, mul_ne_zero h₁ h₂, D₂ • P₁ + D₁ • P₂, ?_⟩
    rw [map_add, map_nsmul, map_nsmul, e₁, e₂, smul_smul, smul_smul, smul_add, mul_comm D₂ D₁]
  | mul_X p i hp =>
    obtain ⟨D, hD, P, e⟩ := hp
    exact ⟨D, hD, P * X i, by rw [map_mul, e, map_X, smul_mul_assoc]⟩

theorem mem_span_of_aeval_eq_zero {σ ν' : Type} (v : σ → K) (G : ν' → MvPolynomial σ ℤ) (n : ℕ)
    (hn : n ≠ 0) (hgen : ∀ Q ∈ witt_constraint_polynomials v, ∃ a : ℕ, n ^ a • Q ∈ Ideal.span (Set.range G))
    (Q : MvPolynomial σ ℚ) (hQ : aeval v Q = 0) : Q ∈ Ideal.span (Set.range fun i => map_int_coefficients ℚ (G i)) := by
  obtain ⟨D, hD, Q', hQ'⟩ := exists_common_denominator_mv_polynomial_1 Q
  have h₁ : Q' ∈ witt_constraint_polynomials v := by
    rw [RingHom.mem_ker]
    have := congrArg (aeval v) hQ'
    rw [map_int_coefficients, ← algebraMap_int_eq, aeval_map_algebraMap, map_nsmul, hQ, smul_zero] at this
    exact this
  obtain ⟨a, ha⟩ := hgen Q' h₁
  have h₂ := Ideal.mem_map_of_mem (map_int_coefficients ℚ) ha
  rw [Ideal.map_span, ← Set.range_comp, map_nsmul, hQ', smul_smul] at h₂
  have eva_108 : ((n ^ a * D : ℕ) : ℚ) ≠ 0 := by exact_mod_cast mul_ne_zero (pow_ne_zero _ hn) hD
  have h₃ := Ideal.mul_mem_left _ (C ((n ^ a * D : ℕ) : ℚ)⁻¹) h₂
  rwa [nsmul_eq_mul, ← mul_assoc, ← map_natCast (C : ℚ →+* MvPolynomial σ ℚ), ← C_mul, inv_mul_cancel₀ eva_108, C_1,
    one_mul] at h₃

theorem exists_kernel_generators {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.FormallySmooth A B] (f : MvPolynomial κ A →ₐ[A] B) (hf : Function.Surjective f) :
    ∃ U : κ → MvPolynomial κ A, (∀ t, U t ∈ RingHom.ker f.toRingHom) ∧ ∀ Q ∈ RingHom.ker f.toRingHom,
      Q - ∑ t, pderiv t Q * U t ∈ RingHom.ker f.toRingHom ^ 2 := by
  obtain ⟨g, hg⟩ := (Algebra.FormallySmooth.iff_split_surjection f hf).mp inferInstance
  choose p hp using fun t => Ideal.Quotient.mk_surjective (g (X t |> f))
  have hfp : ∀ t, f (p t) = f (X t) := fun t => by
    rw [← AlgHom.kerSquareLift_mk, hp t]
    exact congrArg (fun φ : B →ₐ[A] B => φ (f (X t))) hg
  refine ⟨fun t => X t - p t, fun t => by simp [RingHom.mem_ker, hfp], fun Q hQ => ?_⟩
  have h₁ : aeval p Q ∈ RingHom.ker f.toRingHom ^ 2 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have e₁ : (Ideal.Quotient.mkₐ A (RingHom.ker f.toRingHom ^ 2)).comp (aeval p) = g.comp f := by
      ext t
      simp only [AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk, hp]
    have := congrArg (fun φ => φ Q) e₁
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
    have hQ' : f Q = 0 := hQ
    rw [this, hQ', map_zero]
  have hlo_136 : Ideal.span (Set.range fun t => X t - p t) ≤ RingHom.ker f.toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨t, rfl⟩
    simp [RingHom.mem_ker, hfp]
  have h₂ := Ideal.pow_right_mono hlo_136 2 (w_arith.AnalyticHypotheses.taylor_sub_mem_span_sq (fun t => X t - p t) Q)
  have e₂ : (fun t => X t - (X t - p t)) = p := by funext t; ring
  rw [e₂] at h₂
  have := Ideal.sub_mem _ h₁ h₂
  rwa [sub_sub_cancel] at this

omit [Fintype ι] in
theorem witt_constraints_of_combined_coordinates (w : ι → K) (z : κ → K) (F : μ → MvPolynomial (κ ⊕ ι) ℤ)
    (h : ν → MvPolynomial ι ℤ) (n₁ n₂ : ℕ) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    (hF : ∀ j, F j ∈ witt_constraint_polynomials (Sum.elim z w))
    (h_arg_11226 : ∀ Q ∈ witt_constraint_polynomials (Sum.elim z w), ∃ a : ℕ, n₁ ^ a • Q ∈ Ideal.span (Set.range F))
    (h_arg_1810 : ∀ Q ∈ witt_constraint_polynomials w, ∃ a : ℕ, n₂ ^ a • Q ∈ Ideal.span (Set.range h))
    (hs : Algebra.FormallySmooth (rat_adjoin_range w) (Algebra.adjoin (rat_adjoin_range w) (Set.range z))) :
    ∃ (e : κ → μ → MvPolynomial (κ ⊕ ι) ℚ) (c : μ → μ → μ → MvPolynomial (κ ⊕ ι) ℚ)
      (d : μ → ν → MvPolynomial (κ ⊕ ι) ℚ), ∀ j, map_int_coefficients ℚ (F j) =
        ∑ t, pderiv (Sum.inl t) (map_int_coefficients ℚ (F j)) * ∑ k, e t k * map_int_coefficients ℚ (F k) +
          ∑ l, ∑ k, c j l k * (map_int_coefficients ℚ (F l) * map_int_coefficients ℚ (F k)) + ∑ i, d j i * map_int_coefficients ℚ (rename Sum.inr (h i)) := by
  classical
  set A := rat_adjoin_range w
  let B := Algebra.adjoin A (Set.range z)
  let projective_reduction_family : κ → B := fun t => ⟨z t, Algebra.subset_adjoin ⟨t, rfl⟩⟩
  let h_loc_9225 : ι → A := fun i => ⟨w i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let f : MvPolynomial κ A →ₐ[A] B := aeval projective_reduction_family
  have hfK : ∀ Q, (f Q : K) = aeval z Q := fun Q =>
    congrArg (fun φ : MvPolynomial κ A →ₐ[A] K => φ Q) (MvPolynomial.comp_aeval (f := projective_reduction_family) B.val)
  have hf : Function.Surjective f := by
    intro b
    have hb : (b : K) ∈ (aeval z : MvPolynomial κ A →ₐ[A] K).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact b.2
    obtain ⟨Q, hQ⟩ := hb
    exact ⟨Q, Subtype.ext ((hfK Q).trans hQ)⟩
  obtain ⟨U, hUI, hU⟩ := exists_kernel_generators f hf
  set I := RingHom.ker f.toRingHom with hI
  let π : MvPolynomial (κ ⊕ ι) ℚ →+* MvPolynomial κ A := eval₂Hom (C.comp (algebraMap ℚ A)) (Sum.elim X fun i => C (h_loc_9225 i))
  have h_loc_21278 : ∀ t Q, π (pderiv (Sum.inl t) Q) = pderiv t (π Q) := fun t Q =>
    w_arith.AnalyticHypotheses.pderiv_specialize_sum (algebraMap ℚ A) h_loc_9225 t Q
  have h_loc_12275 : ∀ Q, (f (π Q) : K) = aeval (Sum.elim z w) Q := by
    intro Q
    have : (B.val.toRingHom.comp f.toRingHom).comp π = (aeval (Sum.elim z w)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [π, f]
      · rintro (t | i)
        · simp [π, f, projective_reduction_family]
        · simp [π, f, h_loc_9225]
    exact congrArg (fun φ => φ Q) this
  let φ : MvPolynomial ι ℚ →+* A := (aeval h_loc_9225).toRingHom
  have h_loc_7227 : ∀ P, (φ P : K) = aeval w P := fun P =>
    congrArg (fun ψ : MvPolynomial ι ℚ →ₐ[ℚ] K => ψ P) (MvPolynomial.comp_aeval (f := h_loc_9225) A.val)
  have h_surj_15 : Function.Surjective φ := by
    intro a
    have ha : (a : K) ∈ (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
    obtain ⟨P, hP⟩ := ha
    exact ⟨P, Subtype.ext ((h_loc_7227 P).trans hP)⟩
  have h_loc_15697 : π = (map φ).comp (sumAlgEquiv ℚ κ ι).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change eval₂Hom _ _ (C r) = map φ (sumAlgEquiv ℚ κ ι (C r))
      rw [eval₂Hom_C, RingHom.comp_apply, sumAlgEquiv_C_inl, map_C]
      congr 1
      exact (aeval_C h_loc_9225 r).symm
    · rintro (t | i)
      · simp [π, sumAlgEquiv_X_inl]
      · simp [π, φ, sumAlgEquiv_X_inr]
  have h_surj_33 : Function.Surjective π := by
    rw [h_loc_15697]
    exact (MvPolynomial.map_surjective φ h_surj_15).comp (sumAlgEquiv ℚ κ ι).surjective
  set finite_place_sum : Ideal (MvPolynomial (κ ⊕ ι) ℚ) := Ideal.span (Set.range fun i => map_int_coefficients ℚ (rename Sum.inr (h i)))
  have exists_det_difference_representation : RingHom.ker π ≤ finite_place_sum := by
    intro Q hQ
    rw [RingHom.mem_ker, h_loc_15697, RingHom.comp_apply] at hQ
    have h₁ : sumAlgEquiv ℚ κ ι Q ∈ RingHom.ker (map φ : MvPolynomial κ _ →+* MvPolynomial κ A) := hQ
    rw [MvPolynomial.ker_map] at h₁
    have hle : RingHom.ker φ ≤ Ideal.comap (C : MvPolynomial ι ℚ →+* MvPolynomial κ (MvPolynomial ι ℚ))
        (Ideal.comap (sumAlgEquiv ℚ κ ι).symm finite_place_sum) := by
      intro P hP
      have hP' : P ∈ Ideal.span (Set.range fun i => map_int_coefficients ℚ (h i)) :=
        mem_span_of_aeval_eq_zero w h n₂ hn₂ h_arg_1810 P (by rw [← h_loc_7227]; simpa using hP)
      refine (Ideal.span_le.mpr ?_) hP'
      rintro _ ⟨i, rfl⟩
      have e₁ : (sumAlgEquiv ℚ κ ι).symm (C (map_int_coefficients ℚ (h i))) = map_int_coefficients ℚ (rename Sum.inr (h i)) := by
        rw [AlgEquiv.symm_apply_eq, map_rename]
        exact (AlgHom.congr_fun (sumAlgEquiv_comp_rename_inr (R := ℚ) (S₁ := κ) (S₂ := ι)) _).symm
      change (sumAlgEquiv ℚ κ ι).symm (C (map_int_coefficients ℚ (h i))) ∈ finite_place_sum
      rw [e₁]
      exact Ideal.subset_span ⟨i, rfl⟩
    have h₂ := (Ideal.map_le_iff_le_comap.mpr hle) h₁
    simpa using h₂
  set Fs : Ideal (MvPolynomial (κ ⊕ ι) ℚ) := Ideal.span (Set.range fun k => map_int_coefficients ℚ (F k))
  set directional_valuation_bounds := Ideal.comap π I
  have idempotent_1 : directional_valuation_bounds ≤ Fs := by
    intro Q hQ
    refine mem_span_of_aeval_eq_zero (Sum.elim z w) F n₁ hn₁ h_arg_11226 Q ?_
    have hQ' : f (π Q) = 0 := hQ
    rw [← h_loc_12275, hQ']
    rfl
  have hFI : ∀ j, map_int_coefficients ℚ (F j) ∈ directional_valuation_bounds := by
    intro j
    change f (π (map_int_coefficients ℚ (F j))) = 0
    apply Subtype.ext
    rw [h_loc_12275, map_int_coefficients, ← algebraMap_int_eq, aeval_map_algebraMap]
    exact hF j
  choose Ũ h_arg_472 using fun t => h_surj_33 (U t)
  have h_mem_872 : ∀ t, Ũ t ∈ Fs := fun t => idempotent_1 (by change π (Ũ t) ∈ I; rw [h_arg_472]; exact hUI t)
  choose e he using fun t => Ideal.mem_span_range_iff_exists_fun.mp (h_mem_872 t)
  set Ps : Ideal (MvPolynomial (κ ⊕ ι) ℚ) :=
    Ideal.span (Set.range fun p : μ × μ => map_int_coefficients ℚ (F p.1) * map_int_coefficients ℚ (F p.2))
  have hsq : directional_valuation_bounds ^ 2 ≤ Ps := by
    rw [pow_two, Ideal.mul_le]
    intro r hr s hs'
    obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp (idempotent_1 hr)
    obtain ⟨b, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp (idempotent_1 hs')
    rw [Finset.sum_mul_sum]
    refine Ideal.sum_mem _ fun l _ => Ideal.sum_mem _ fun k _ => ?_
    rw [show a l * map_int_coefficients ℚ (F l) * (b k * map_int_coefficients ℚ (F k)) =
      (a l * b k) * (map_int_coefficients ℚ (F l) * map_int_coefficients ℚ (F k)) by ring]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(l, k), rfl⟩)
  have is_unit_of_matrix_base_change : Ideal.map π directional_valuation_bounds = I := Ideal.map_comap_of_surjective π h_surj_33 I
  have hj : ∀ j, ∃ (c : μ → μ → MvPolynomial (κ ⊕ ι) ℚ) (d : ν → MvPolynomial (κ ⊕ ι) ℚ),
      map_int_coefficients ℚ (F j) = ∑ t, pderiv (Sum.inl t) (map_int_coefficients ℚ (F j)) * ∑ k, e t k * map_int_coefficients ℚ (F k) +
        ∑ l, ∑ k, c l k * (map_int_coefficients ℚ (F l) * map_int_coefficients ℚ (F k)) + ∑ i, d i * map_int_coefficients ℚ (rename Sum.inr (h i)) := by
    intro j
    set R := map_int_coefficients ℚ (F j) - ∑ t, pderiv (Sum.inl t) (map_int_coefficients ℚ (F j)) * Ũ t with hR
    have h_mem_2443 : π R ∈ I ^ 2 := by
      have := hU _ (hFI j)
      simpa [hR, map_sub, map_sum, map_mul, h_loc_21278, h_arg_472] using this
    have hR' : R ∈ directional_valuation_bounds ^ 2 ⊔ RingHom.ker π := by
      rw [RingHom.ker_eq_comap_bot, ← Ideal.comap_map_of_surjective π h_surj_33, Ideal.map_pow, is_unit_of_matrix_base_change]
      exact h_mem_2443
    have hR'' : R ∈ Ps ⊔ finite_place_sum := sup_le_sup hsq exists_det_difference_representation hR'
    obtain ⟨y, hy, y', hy', h_loc_7969⟩ := Submodule.mem_sup.mp hR''
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hy
    obtain ⟨d, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hy'
    refine ⟨fun l k => c (l, k), d, ?_⟩
    rw [← Fintype.sum_prod_type' (f := fun l k => c (l, k) * (map_int_coefficients ℚ (F l) * map_int_coefficients ℚ (F k)))]
    simp_rw [he]
    rw [add_assoc, h_loc_7969, hR]
    ring
  choose c d hcd using hj
  exact ⟨e, c, d, hcd⟩

end w_arith.number_field_absolute_value_condition_33.PolynomialSubstitution_2
