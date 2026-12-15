module
public import P.PeriodRelationIdeal_M99757

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial Filter Topology ContinuousIntegrals

private theorem mem_period_matrix_set_of_siegel {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    τ ∈ period_matrix_set g := by
  have h : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hτ.1.eq]
    exact Matrix.map_add _ Complex.add_im _ _
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [h]
  exact hτ.2.add hτ.2

private theorem continuous_period_polynomial (h_loc_24413 : derivation_divergence_regularity) (h_arg_5857 : complex_lattice_continuous_derivative_condition)
    {g M : ℕ} (G : MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ) :
    matrix_function_regularity (fun τ => aeval (period_frame_coordinates M τ) G) ∧
      ContinuousOn (fun τ => aeval (period_frame_coordinates M τ) G) (period_matrix_set g) :=
  h_arg_5857 g _ (fun s τ => period_frame_coordinates M τ s) (by
    rintro (c | f)
    · exact (h_loc_24413 g M).1 c
    · exact (h_loc_24413 g M).2 f) G

private theorem period_frame_polynomial_relation (hSI : siegel_vanishing_of_eventually_zero) (h_loc_24413 : derivation_divergence_regularity)
    (h_arg_5857 : complex_lattice_continuous_derivative_condition) {g M : ℕ}
    (P Q : MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ)
    (hP : ∃ τ, Siegel_1 τ ∧ aeval (period_frame_coordinates M τ) P ≠ 0)
    (hPQ : ∀ τ, Siegel_1 τ →
      aeval (period_frame_coordinates M τ) P * aeval (period_frame_coordinates M τ) Q = 0) :
    ∀ τ, Siegel_1 τ → aeval (period_frame_coordinates M τ) Q = 0 := by
  obtain ⟨τ₀, h_loc_6163, hP₀⟩ := hP
  have hcont : ContinuousWithinAt (fun τ => aeval (period_frame_coordinates M τ) P) {τ | Siegel_1 τ} τ₀ :=
    ((continuous_period_polynomial h_loc_24413 h_arg_5857 P).2.mono fun τ hτ => mem_period_matrix_set_of_siegel hτ) τ₀ h_loc_6163
  have eva_108 : ∀ᶠ τ in 𝓝[{τ | Siegel_1 τ}] τ₀, aeval (period_frame_coordinates M τ) P ≠ 0 :=
    Filter.Tendsto.eventually_ne hcont hP₀
  refine hSI g _ (continuous_period_polynomial h_loc_24413 h_arg_5857 Q).1 τ₀ h_loc_6163 ?_
  filter_upwards [eva_108, self_mem_nhdsWithin] with τ h1 h2
  exact (mul_eq_zero.1 (hPQ τ h2)).resolve_left h1

private theorem exists_uniform_frame_polynomial (hJB : period_frame_polynomial_condition) (h_arg_5925 : generic_period_frame_parametrization)
    (hBI : integral_polynomial_extension) (hSI : siegel_vanishing_of_eventually_zero) (h_loc_24413 : derivation_divergence_regularity)
    (h_arg_5857 : complex_lattice_continuous_derivative_condition) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ f : Frame g M,
      ∃ Q : Polynomial (MvPolynomial (Der_100 g M) ℂ), Q.Monic ∧
        ∀ τ, Siegel_1 τ →
          (Q.map (aeval (R := ℂ) (theta_value_at_level M τ)).toRingHom).eval (derivation_divergence M τ f) =
            0 := by
  obtain ⟨M₁, hM₁, hB⟩ := hJB g
  obtain ⟨M₂, hM₂, hI⟩ := h_arg_5925 g
  refine ⟨Nat.lcm M₁ M₂, Nat.lcm_pos hM₁ hM₂, fun M hM hdvd f => ?_⟩
  obtain ⟨K, hK⟩ := hB M hM ((Nat.dvd_lcm_left _ _).trans hdvd)
  obtain ⟨h, ⟨τ₁, hτ₁, hh⟩, h_loc_2541⟩ := hI M hM ((Nat.dvd_lcm_right _ _).trans hdvd)
  let F : Der_100 g M ⊕ Frame g M → {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} → ℂ :=
    fun s τ => period_frame_coordinates M τ.1 s
  let ev := aeval (R := ℂ) F
  have exi_115 : ∀ G τ, ev G τ = aeval (period_frame_coordinates M τ.1) G := by
    intro G τ
    show Pi.evalAlgHom ℂ (fun _ => ℂ) τ (aeval F G) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  have : Nonempty {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} := ⟨⟨τ₁, hτ₁⟩⟩
  have : NoZeroDivisors ev.range := by
    refine ⟨fun {a b} hab => ?_⟩
    obtain ⟨P, hP⟩ := (AlgHom.mem_range ev).1 a.2
    obtain ⟨Q, hQ⟩ := (AlgHom.mem_range ev).1 b.2
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    have hab' : ∀ τ : {τ // Siegel_1 τ}, a.1 τ * b.1 τ = 0 := fun τ =>
      congrArg (fun x : ev.range => x.1 τ) hab
    have hP0 : ∃ τ, Siegel_1 τ ∧ aeval (period_frame_coordinates M τ) P ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_and, not_not] at hc
      apply ha
      apply Subtype.ext
      funext τ
      show a.1 τ = 0
      rw [← hP, exi_115]
      exact hc τ.1 τ.2
    have h_ne_zero_368 := period_frame_polynomial_relation hSI h_loc_24413 h_arg_5857 P Q hP0 fun τ hτ => by
      rw [← exi_115 P ⟨τ, hτ⟩, ← exi_115 Q ⟨τ, hτ⟩, hP, hQ]
      exact hab' ⟨τ, hτ⟩
    apply Subtype.ext
    funext τ
    show b.1 τ = 0
    rw [← hQ, exi_115]
    exact h_ne_zero_368 τ.1 τ.2
  have : IsDomain ev.range := NoZeroDivisors.to_isDomain _
  have : Algebra.FiniteType ℂ ev.range :=
    Algebra.FiniteType.of_surjective ev.rangeRestrict ev.rangeRestrict_surjective
  let ρ := ev.rangeRestrict
  let e := Fintype.equivFin (Der_100 g M)
  let s : Fin (Fintype.card (Der_100 g M)) → ev.range :=
    fun j => ρ (X (Sum.inl (e.symm j)))
  have hρ : ∀ G τ, (ρ G).1 τ = aeval (period_frame_coordinates M τ.1) G := fun G τ => exi_115 G τ
  have log_height_linear_family : ρ h ≠ 0 := by
    intro h0
    apply hh
    have := congrArg (fun x : ev.range => x.1 ⟨τ₁, hτ₁⟩) h0
    simp only [hρ] at this
    rw [← coe_aeval_eq_eval]
    exact this
  have hbound : ∀ φ : ev.range →ₐ[ℂ] ℂ, φ (ρ h) ≠ 0 →
      ‖φ (ρ (X (Sum.inr f)))‖ ≤ |K| * (1 + ∑ j, ‖φ (s j)‖) ^ matrix_size_bound_3 g := by
    intro φ h_ne_zero_445
    let x : Der_100 g M ⊕ Frame g M → ℂ := fun i => φ (ρ (X i))
    have hφ : ∀ G, φ (ρ G) = eval x G := by
      intro G
      have hc : φ.comp ρ = aeval x := MvPolynomial.algHom_ext fun i => by
        simp only [AlgHom.comp_apply, aeval_X, x]
      rw [← coe_aeval_eq_eval, ← hc]
      rfl
    have hrel : ∀ G : MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ,
        (∀ τ, Siegel_1 τ → eval (period_frame_coordinates M τ) G = 0) → eval x G = 0 := by
      intro G hG
      have : ρ G = 0 := by
        apply Subtype.ext
        funext τ
        show (ρ G).1 τ = 0
        rw [hρ]
        exact hG τ.1 τ.2
      rw [← hφ, this, map_zero]
    obtain ⟨τ, hτ, t, hx⟩ := h_loc_2541 x hrel (by rwa [← hφ])
    obtain ⟨c, hc⟩ := hK τ hτ f
    have hr : φ (ρ (X (Sum.inr f))) = t ^ matrix_size_bound_3 g * derivation_divergence M τ f := by
      rw [hφ, eval_X, hx]
      rfl
    have aev_102 : φ (s (e c)) = t * theta_value_at_level M τ c := by
      show φ (ρ (X (Sum.inl (e.symm (e c))))) = _
      rw [hφ, eval_X, hx, Equiv.symm_apply_apply]
      rfl
    have hle : ‖φ (s (e c))‖ ≤ 1 + ∑ j, ‖φ (s j)‖ := by
      have := Finset.single_le_sum (f := fun j => ‖φ (s j)‖) (fun j _ => norm_nonneg _)
        (Finset.mem_univ (e c))
      linarith
    have h_loc_22224 : ‖derivation_divergence M τ f‖ ≤ |K| * ‖theta_value_at_level M τ c‖ ^ matrix_size_bound_3 g :=
      hc.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
    calc ‖φ (ρ (X (Sum.inr f)))‖ = ‖t‖ ^ matrix_size_bound_3 g * ‖derivation_divergence M τ f‖ := by
          rw [hr, norm_mul, norm_pow]
      _ ≤ ‖t‖ ^ matrix_size_bound_3 g * (|K| * ‖theta_value_at_level M τ c‖ ^ matrix_size_bound_3 g) :=
          mul_le_mul_of_nonneg_left h_loc_22224 (by positivity)
      _ = |K| * ‖φ (s (e c))‖ ^ matrix_size_bound_3 g := by
          rw [aev_102, norm_mul, mul_pow]
          ring
      _ ≤ |K| * (1 + ∑ j, ‖φ (s j)‖) ^ matrix_size_bound_3 g :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle _) (abs_nonneg K)
  have hint := hBI ev.range _ (matrix_size_bound_3 g) s (ρ (X (Sum.inr f))) (ρ h) |K| log_height_linear_family hbound
  rw [Algebra.adjoin_range_eq_range_aeval] at hint
  obtain ⟨p, projection_intertwines_matrix, hp⟩ := hint
  have hlift : p ∈ Polynomial.lifts (aeval s).rangeRestrict.toRingHom :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun n => (aeval s).rangeRestrict_surjective (p.coeff n)
  obtain ⟨q, h_loc_3965, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift projection_intertwines_matrix
  have tan_101 : q.eval₂ (aeval s : _ →ₐ[ℂ] ev.range).toRingHom (ρ (X (Sum.inr f))) = 0 := by
    rw [← h_loc_3965, Polynomial.eval₂_map] at hp
    exact hp
  refine ⟨q.map (rename e.symm).toRingHom, hqm.map _, fun τ hτ => ?_⟩
  let h_loc_10501 : ev.range →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) ⟨τ, hτ⟩).comp ev.range.val
  have hcomp : (aeval (R := ℂ) (theta_value_at_level M τ)).comp (rename e.symm) = h_loc_10501.comp (aeval s) :=
    MvPolynomial.algHom_ext fun j => by
      simp only [AlgHom.comp_apply, rename_X, aeval_X]
      exact ((hρ (X (Sum.inl (e.symm j))) ⟨τ, hτ⟩).trans (aeval_X _ _)).symm
  calc ((q.map (rename e.symm).toRingHom).map (aeval (R := ℂ) (theta_value_at_level M τ)).toRingHom).eval
        (derivation_divergence M τ f)
      = q.eval₂ (((aeval (R := ℂ) (theta_value_at_level M τ)).comp (rename e.symm)).toRingHom)
          (derivation_divergence M τ f) := by
        rw [Polynomial.map_map, Polynomial.eval_map]
        rfl
    _ = q.eval₂ (h_loc_10501.toRingHom.comp (aeval s : _ →ₐ[ℂ] ev.range).toRingHom)
          (h_loc_10501 (ρ (X (Sum.inr f)))) := by
        rw [hcomp]
        congr 1
        exact ((hρ (X (Sum.inr f)) ⟨τ, hτ⟩).trans (aeval_X _ _)).symm
    _ = h_loc_10501.toRingHom (q.eval₂ (aeval s : _ →ₐ[ℂ] ev.range).toRingHom (ρ (X (Sum.inr f)))) :=
        (Polynomial.hom_eval₂ _ _ _ _).symm
    _ = 0 := by rw [tan_101, map_zero]


private def map_additive_coefficients {ι : Type} (ℓ : ℂ →+ ℂ) (G : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  ∑ d ∈ G.support, monomial d (ℓ (G.coeff d))

private theorem coeff_map_add_hom {ι : Type} (ℓ : ℂ →+ ℂ) (G : MvPolynomial ι ℂ) (d : ι →₀ ℕ) :
    (map_additive_coefficients ℓ G).coeff d = ℓ (G.coeff d) := by
  classical
  rw [map_additive_coefficients, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

private def map_coefficients_add_hom {ι : Type} (ℓ : ℂ →+ ℂ) : MvPolynomial ι ℂ →+ MvPolynomial ι ℂ where
  toFun := map_additive_coefficients ℓ
  map_zero' := by ext d; simp [coeff_map_add_hom]
  map_add' G H := by ext d; simp [coeff_map_add_hom]

private theorem map_coeff_monomial {ι : Type} (ℓ : ℂ →+ ℂ) (u : ι →₀ ℕ) (a : ℂ) :
    map_coefficients_add_hom ℓ (monomial u a) = monomial u (ℓ a) := by
  classical
  ext d
  simp only [map_coefficients_add_hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff_map_add_hom]
  rw [coeff_monomial, coeff_monomial]
  split_ifs <;> simp

private theorem map_coeff_rename_mul_var_pow {ι κ : Type} (ℓ : ℂ →+ ℂ) (p : MvPolynomial ι ℂ)
    (b : κ) (i : ℕ) :
    map_coefficients_add_hom ℓ (rename (Sum.inl : ι → ι ⊕ κ) p * X (Sum.inr b) ^ i) =
      rename Sum.inl (map_coefficients_add_hom ℓ p) * X (Sum.inr b) ^ i := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    simp only [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one,
      map_coeff_monomial]
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]

private theorem map_mul_algebraic (φ : ℂ →ₗ[algebraicClosure ℚ ℂ] algebraicClosure ℚ ℂ)
    (c r : ℂ) (hr : r ∈ algebraicClosure ℚ ℂ) :
    ((φ (c * r) : algebraicClosure ℚ ℂ) : ℂ) = r * (φ c : ℂ) := by
  have h : c * r = (⟨r, hr⟩ : algebraicClosure ℚ ℂ) • c := by
    rw [Algebra.smul_def, mul_comm]
    rfl
  rw [h, map_smul, smul_eq_mul]
  rfl

private theorem relative_polynomial_evaluation_1 {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M)
    (Q : Polynomial (MvPolynomial (Der_100 g M) ℂ)) :
    aeval (period_frame_coordinates M τ) (Q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr f))) =
      (Q.map (aeval (R := ℂ) (theta_value_at_level M τ)).toRingHom).eval (derivation_divergence M τ f) := by
  rw [Polynomial.eval_map]
  change (aeval (period_frame_coordinates M τ)).toRingHom _ = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · ext p
    · simp [period_frame_coordinates]
    · simp [period_frame_coordinates]
  · simp [period_frame_coordinates]

private theorem frame_relation_descent (hRA : integral_continuity_condition) {g M : ℕ} (hM : 0 < M)
    (f : Frame g M) (Q : Polynomial (MvPolynomial (Der_100 g M) ℂ)) (hQ : Q.Monic)
    (wed_100 : ∀ τ, Siegel_1 τ →
      (Q.map (aeval (R := ℂ) (theta_value_at_level M τ)).toRingHom).eval (derivation_divergence M τ f) = 0) :
    ∃ Q' : Polynomial (MvPolynomial (Der_100 g M) ℂ), Q'.Monic ∧
      (∀ i d, IsAlgebraic ℚ ((Q'.coeff i).coeff d)) ∧
      ∀ τ, Siegel_1 τ →
        (Q'.map (aeval (R := ℂ) (theta_value_at_level M τ)).toRingHom).eval (derivation_divergence M τ f) = 0 := by
  classical
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective
    (Algebra.linearMap (algebraicClosure ℚ ℂ) ℂ)
    (LinearMap.ker_eq_bot.mpr (algebraMap (algebraicClosure ℚ ℂ) ℂ).injective)
  have hφ1 : φ 1 = 1 := by
    have := LinearMap.congr_fun hφ 1
    simpa using this
  let ℓ : ℂ →+ ℂ :=
    { toFun := fun z => ((φ z : algebraicClosure ℚ ℂ) : ℂ)
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have hℓ : ∀ z, ℓ z = ((φ z : algebraicClosure ℚ ℂ) : ℂ) := fun _ => rfl
  have h_le_7570 : ℓ 1 = 1 := by rw [hℓ, hφ1]; rfl
  set G : MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ :=
    Q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr f)) with h_loc_7129
  have hG : ∀ τ, Siegel_1 τ → aeval (period_frame_coordinates M τ) G = 0 := fun τ hτ => by
    rw [h_loc_7129, relative_polynomial_evaluation_1]; exact wed_100 τ hτ
  have key : ∀ x ∈ Submodule.span ℂ {G' : MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ |
      (∀ τ, Siegel_1 τ → aeval (period_frame_coordinates M τ) G' = 0) ∧
        ∀ m, IsAlgebraic ℚ (G'.coeff m)}, ∀ c : ℂ, ∀ τ, Siegel_1 τ →
      aeval (period_frame_coordinates M τ) (map_coefficients_add_hom ℓ (c • x)) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      intro c τ hτ
      have hx' : map_coefficients_add_hom ℓ (c • x) = ℓ c • x := by
        ext d
        simp only [map_coefficients_add_hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff_map_add_hom,
          coeff_smul, smul_eq_mul, hℓ]
        rw [map_mul_algebraic φ c _ (mem_algebraicClosure_iff.mpr (hx.2 d)), mul_comm]
      rw [hx', map_smul, hx.1 τ hτ, smul_zero]
    | zero => intro c τ hτ; simp
    | add x y _ _ hx hy =>
      intro c τ hτ
      rw [smul_add, map_add, map_add, hx c τ hτ, hy c τ hτ, add_zero]
    | smul a x _ hx =>
      intro c τ hτ
      rw [smul_smul]
      exact hx _ τ hτ
  set n := Q.natDegree
  let Q' : Polynomial (MvPolynomial (Der_100 g M) ℂ) :=
    ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (map_coefficients_add_hom ℓ (Q.coeff i))
  have hcoeff : ∀ j, Q'.coeff j = map_coefficients_add_hom ℓ (Q.coeff j) := by
    intro j
    simp only [Q', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at h; omega), map_zero]
  have exists_weighted_homogeneous_monic_relation : Q'.natDegree ≤ n := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt hN, map_zero]
  have bounded_field_representation_one : map_coefficients_add_hom ℓ (1 : MvPolynomial (Der_100 g M) ℂ) = 1 := by
    rw [← C_1, ← monomial_zero', map_coeff_monomial, h_le_7570]
  have hmonic : Q'.Monic :=
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one n exists_weighted_homogeneous_monic_relation
      (by rw [hcoeff, hQ.coeff_natDegree, bounded_field_representation_one])
  refine ⟨Q', hmonic, fun i d => ?_, fun τ hτ => ?_⟩
  · rw [hcoeff]
    simp only [map_coefficients_add_hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff_map_add_hom, hℓ]
    exact mem_algebraicClosure_iff.mp (SetLike.coe_mem _)
  · rw [← relative_polynomial_evaluation_1]
    have hsum : Q'.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr f)) = map_coefficients_add_hom ℓ G := by
      rw [h_loc_7129, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le exists_weighted_homogeneous_monic_relation),
        Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self n), map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [map_coeff_rename_mul_var_pow, hcoeff]
    rw [hsum]
    simpa using key G (hRA g M hM G hG) 1 τ hτ


private theorem is_integral_eval_algebraic_coeff {Y ι : Type} (θ : ι → Y → ℂ)
    (p : MvPolynomial ι ℂ) (halg : ∀ d, IsAlgebraic ℚ (p.coeff d)) :
    IsIntegral (aeval (R := ℚ) θ).range (aeval (R := ℂ) θ p) := by
  have hθ : ∀ i, IsIntegral (aeval (R := ℚ) θ).range (θ i) := fun i =>
    (isIntegral_algebraMap (R := (aeval (R := ℚ) θ).range)
      (x := (⟨θ i, ⟨X i, aeval_X _ _⟩⟩ : (aeval (R := ℚ) θ).range)))
  have hc : ∀ c : ℂ, IsAlgebraic ℚ c →
      IsIntegral (aeval (R := ℚ) θ).range (algebraMap ℂ (Y → ℂ) c) := by
    intro c hc
    have h1 : IsIntegral ℚ (algebraMap ℂ (Y → ℂ) c) :=
      (hc.isIntegral).map ((Algebra.ofId ℂ (Y → ℂ)).restrictScalars ℚ)
    exact h1.tower_top
  rw [p.as_sum, map_sum]
  refine IsIntegral.sum _ fun d _ => ?_
  rw [aeval_monomial]
  refine (hc _ (halg d)).mul ?_
  rw [Finsupp.prod]
  exact IsIntegral.prod _ fun i _ => (hθ i).pow _

private theorem is_integral_of_monic_algebraic_relation {Y ι : Type} (θ : ι → Y → ℂ) (w : Y → ℂ)
    (Q : Polynomial (MvPolynomial ι ℂ)) (hQ : Q.Monic)
    (halg : ∀ i d, IsAlgebraic ℚ ((Q.coeff i).coeff d))
    (hw : (Q.map (aeval (R := ℂ) θ).toRingHom).eval w = 0) :
    IsIntegral (aeval (R := ℚ) θ).range w := by
  set R₀ := (aeval (R := ℚ) θ).range
  set I := integralClosure R₀ (Y → ℂ)
  have hlift : Q.map (aeval (R := ℂ) θ).toRingHom ∈ Polynomial.lifts (algebraMap I (Y → ℂ)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, is_integral_eval_algebraic_coeff θ _ (halg n)⟩, rfl⟩
  obtain ⟨p, h_loc_4767, -, projection_intertwines_matrix⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (hQ.map _)
  have hI : IsIntegral I w := ⟨p, projection_intertwines_matrix, by rw [← Polynomial.eval_map, h_loc_4767, hw]⟩
  exact isIntegral_trans w hI

private theorem relation_of_is_integral {Y ι : Type} (θ : ι → Y → ℂ) (w : Y → ℂ)
    (hw : IsIntegral (aeval (R := ℚ) θ).range w) :
    ∃ q : Polynomial (MvPolynomial ι ℚ), q.Monic ∧
      q.eval₂ (aeval (R := ℚ) θ).toRingHom w = 0 := by
  obtain ⟨p, projection_intertwines_matrix, hlo_148⟩ := hw
  have hsurj : Function.Surjective (aeval (R := ℚ) θ).rangeRestrict.toRingHom :=
    AlgHom.rangeRestrict_surjective _
  have hlift : p ∈ Polynomial.lifts (aeval (R := ℚ) θ).rangeRestrict.toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => hsurj _
  obtain ⟨q, h_loc_3965, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift projection_intertwines_matrix
  refine ⟨q, hqm, ?_⟩
  rw [← h_loc_3965, Polynomial.eval₂_map] at hlo_148
  exact hlo_148

private theorem frame_relation_of_algebraic_coeff {g M : ℕ} (f : Frame g M)
    (Q : Polynomial (MvPolynomial (Der_100 g M) ℂ)) (hQ : Q.Monic)
    (halg : ∀ i d, IsAlgebraic ℚ ((Q.coeff i).coeff d))
    (wed_100 : ∀ τ, Siegel_1 τ →
      (Q.map (aeval (R := ℂ) (theta_value_at_level M τ)).toRingHom).eval (derivation_divergence M τ f) = 0) :
    ∃ q : Polynomial (MvPolynomial (Der_100 g M) ℚ), q.Monic ∧
      ∀ τ, Siegel_1 τ →
        (q.map (aeval (R := ℚ) (theta_value_at_level M τ)).toRingHom).eval (derivation_divergence M τ f) = 0 := by
  set θ : Der_100 g M → {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} → ℂ :=
    fun c τ => theta_value_at_level M τ.1 c
  set w : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} → ℂ := fun τ => derivation_divergence M τ.1 f
  have hw : (Q.map (aeval (R := ℂ) θ).toRingHom).eval w = 0 := by
    funext τ
    have h := wed_100 τ.1 τ.2
    rw [Polynomial.eval_map] at h ⊢
    rw [Pi.zero_apply, ← h]
    have := Polynomial.hom_eval₂ Q (aeval (R := ℂ) θ).toRingHom
      (Pi.evalRingHom (fun _ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} => ℂ) τ) w
    refine this.trans ?_
    congr 1
    have hc := MvPolynomial.comp_aeval (R := ℂ) θ (Pi.evalAlgHom ℂ
      (fun _ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} => ℂ) τ)
    exact congrArg AlgHom.toRingHom hc
  obtain ⟨q, hqm, hq⟩ := relation_of_is_integral θ w
    (is_integral_of_monic_algebraic_relation θ w Q hQ halg hw)
  refine ⟨q, hqm, fun τ hτ => ?_⟩
  have h := congrFun hq ⟨τ, hτ⟩
  rw [Polynomial.eval_map]
  have := Polynomial.hom_eval₂ q (aeval (R := ℚ) θ).toRingHom
    (Pi.evalRingHom (fun _ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} => ℂ) ⟨τ, hτ⟩) w
  rw [Pi.zero_apply] at h
  rw [← h]
  refine (this.trans ?_).symm
  congr 1
  have hc := MvPolynomial.comp_aeval (R := ℚ) θ (Pi.evalAlgHom ℚ
    (fun _ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} => ℂ) ⟨τ, hτ⟩)
  exact congrArg AlgHom.toRingHom hc


private lemma weight_frame_monomial {g M : ℕ} (f : Frame g M)
    (a : Der_100 g M →₀ ℕ) (i : ℕ) :
    Finsupp.weight (frame_index_degree g M)
        (Finsupp.mapDomain Sum.inl a + Finsupp.single (Sum.inr f) i) =
      a.degree + matrix_size_bound_3 g * i := by
  rw [map_add, Finsupp.weight_single, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => add_smul _ _ _)]
  simp [frame_index_degree, Finsupp.sum, Finsupp.degree_apply, smul_eq_mul, mul_comm]

private lemma weighted_component_mul_frame_pow {g M : ℕ} (f : Frame g M)
    (p : MvPolynomial (Der_100 g M) ℚ) {i m : ℕ} (hi : matrix_size_bound_3 g * i ≤ m) :
    weightedHomogeneousComponent (frame_index_degree g M) m
        (rename Sum.inl p * X (Sum.inr f) ^ i) =
      rename Sum.inl (homogeneousComponent (m - matrix_size_bound_3 g * i) p) * X (Sum.inr f) ^ i := by
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    have hw := weight_frame_monomial f a i
    have hL : IsWeightedHomogeneous (frame_index_degree g M)
        (monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (Sum.inr f) i) c)
        (a.degree + matrix_size_bound_3 g * i) := isWeightedHomogeneous_monomial _ _ _ hw
    have hR : IsHomogeneous (monomial a c) a.degree :=
      isWeightedHomogeneous_monomial _ _ _ (by rw [Finsupp.degree_eq_weight_one]; rfl)
    rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    by_cases h : a.degree = m - matrix_size_bound_3 g * i
    · have hm : a.degree + matrix_size_bound_3 g * i = m := by omega
      rw [← h, homogeneousComponent_eq_self hR, rename_monomial, monomial_mul_monomial, mul_one]
      conv_lhs => rw [← hm]
      rw [hL.weightedHomogeneousComponent_same]
    · rw [hL.weightedHomogeneousComponent_ne _ (by omega), homogeneousComponent_of_mem hR]
      simp [Ne.symm h]
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]

private lemma map_weighted_homogeneous_component {σ R S : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (w : σ → ℕ) (m : ℕ) (p : MvPolynomial σ R) :
    map φ (weightedHomogeneousComponent w m p) = weightedHomogeneousComponent w m (map φ p) := by
  classical
  ext d
  simp only [coeff_map, coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

private lemma rational_theta_evaluation {g M : ℕ} (f : Frame g M)
    (q : Polynomial (MvPolynomial (Der_100 g M) ℚ)) (τ : Matrix (Fin g) (Fin g) ℂ) :
    aeval (R := ℚ) (period_frame_coordinates M τ)
        (q.eval₂ (rename (R := ℚ)
          (Sum.inl : Der_100 g M → Der_100 g M ⊕ Frame g M)).toRingHom
          (X (Sum.inr f))) =
      (q.map (aeval (R := ℚ) (theta_value_at_level M τ)).toRingHom).eval (derivation_divergence M τ f) := by
  rw [Polynomial.eval_map]
  change (aeval (R := ℚ) (period_frame_coordinates M τ)).toRingHom (q.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · ext p
    · simp
    · simp [period_frame_coordinates]
  · simp [period_frame_coordinates]

private theorem homogeneous_frame_relation (h_loc_8291 : polynomial_filtration_condition_1) {g M : ℕ} (hg : 1 ≤ g) (h2 : 2 ∣ M)
    (hM : 0 < M) (f : Frame g M) (q : Polynomial (MvPolynomial (Der_100 g M) ℚ))
    (hq : q.Monic)
    (wed_100 : ∀ τ, Siegel_1 τ →
      (q.map (aeval (R := ℚ) (theta_value_at_level M τ)).toRingHom).eval (derivation_divergence M τ f) = 0) :
    ∃ q' : Polynomial (MvPolynomial (Der_100 g M) ℚ), q'.Monic ∧
      (∀ i, (q'.coeff i).IsHomogeneous (matrix_size_bound_3 g * (q'.natDegree - i))) ∧
      ∀ τ, Siegel_1 τ →
        (q'.map (aeval (R := ℚ) (theta_value_at_level M τ)).toRingHom).eval (derivation_divergence M τ f) = 0 := by
  set n := q.natDegree with hn
  set k := matrix_size_bound_3 g
  set q' : Polynomial (MvPolynomial (Der_100 g M) ℚ) :=
    ∑ i ∈ Finset.range (n + 1),
      Polynomial.monomial i (homogeneousComponent (k * (n - i)) (q.coeff i))
  have hcoeff : ∀ i, q'.coeff i = homogeneousComponent (k * (n - i)) (q.coeff i) := by
    intro i
    simp only [q', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
      Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have hn1 : q'.coeff n = 1 := by
    rw [hcoeff, Nat.sub_self, mul_zero, homogeneousComponent_zero, hn, hq.coeff_natDegree]
    simp
  have exists_weighted_homogeneous_monic_relation : q'.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    rw [hcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), map_zero]
  have h_monic_17 : q'.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one n exists_weighted_homogeneous_monic_relation hn1
  have log_height_nat_cast_le_finrank_mul : q'.natDegree = n :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero exists_weighted_homogeneous_monic_relation (by rw [hn1]; exact one_ne_zero)
  refine ⟨q', h_monic_17, fun i => ?_, fun τ hτ => ?_⟩
  · rw [hcoeff, log_height_nat_cast_le_finrank_mul]
    exact homogeneousComponent_isHomogeneous _ _
  set ι := (rename (R := ℚ)
    (Sum.inl : Der_100 g M → Der_100 g M ⊕ Frame g M)).toRingHom
  have hcomp : weightedHomogeneousComponent (frame_index_degree g M) (k * n)
      (q.eval₂ ι (X (Sum.inr f))) = q'.eval₂ ι (X (Sum.inr f)) := by
    rw [Polynomial.eval₂_eq_sum_range,
      Polynomial.eval₂_eq_sum_range' ι (n := n + 1) (by omega), map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have combine_arithmetic_bounds : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    simp only [ι, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [weighted_component_mul_frame_pow f _ (Nat.mul_le_mul_left k combine_arithmetic_bounds), hcoeff,
      mul_tsub]
  rw [← rational_theta_evaluation, ← hcomp, ← aeval_map_algebraMap (A := ℂ),
    map_weighted_homogeneous_component]
  refine h_loc_8291 g M hg h2 hM _ (fun τ' hτ' => ?_) _ τ hτ
  rw [aeval_map_algebraMap, rational_theta_evaluation]
  exact wed_100 τ' hτ'

theorem continuous_integral_condition_5 : continuous_integral_condition := by
  intro hJB h_arg_5925 hBI h_loc_8291 hRA hSI h_loc_24413 h_arg_5857 g hg
  obtain ⟨M₁, hM₁, h⟩ := exists_uniform_frame_polynomial hJB h_arg_5925 hBI hSI h_loc_24413 h_arg_5857 g
  refine ⟨Nat.lcm M₁ 2, Nat.lcm_pos hM₁ two_pos, fun M hM hdvd f => ?_⟩
  obtain ⟨Q, hQ, wed_100⟩ := h M hM ((Nat.dvd_lcm_left _ _).trans hdvd) f
  obtain ⟨Q', hQ', halg, hv'⟩ := frame_relation_descent hRA hM f Q hQ wed_100
  obtain ⟨q, hq, h_le_85⟩ := frame_relation_of_algebraic_coeff f Q' hQ' halg hv'
  exact homogeneous_frame_relation h_loc_8291 (by omega) ((Nat.dvd_lcm_right _ _).trans hdvd) hM f q hq h_le_85

end w_arith.AbelianHeights_1
