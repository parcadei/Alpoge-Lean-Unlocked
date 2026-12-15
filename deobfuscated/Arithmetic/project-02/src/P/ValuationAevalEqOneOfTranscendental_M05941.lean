import P.Algebraic_M91589

noncomputable section

open Metric Set Topology

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

section Points
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

private def restrict_torus_coordinates {A R : Subalgebra k K} (h : A ≤ R) (φ : TorusCoordinateRealization R) : TorusCoordinateRealization A :=
  (show R →ₐ[k] ℂ from φ).comp (Subalgebra.inclusion h)

private lemma restricted_valuation_apply {A R : Subalgebra k K} (h : A ≤ R) (φ : TorusCoordinateRealization R) {s : K} (hs : s ∈ A) :
    (restrict_torus_coordinates h φ).val s = φ.val s := by
  simp only [TorusCoordinateRealization.val, dite_eq_left hs, dite_eq_left (h hs)]
  rfl

private lemma point_val_mul {R : Subalgebra k K} (φ : TorusCoordinateRealization R) {s t : K} (hs : s ∈ R) (ht : t ∈ R) :
    φ.val (s * t) = φ.val s * φ.val t := by
  simp only [TorusCoordinateRealization.val, dite_eq_left hs, dite_eq_left ht, dite_eq_left (R.mul_mem hs ht)]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma val_100 {R : Subalgebra k K} (φ : TorusCoordinateRealization R) : φ.val (1 : K) = 1 := by
  simp only [TorusCoordinateRealization.val, dite_eq_left R.one_mem]
  exact map_one (show R →ₐ[k] ℂ from φ)

end Points

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {n d c : ℕ} {y : Fin (d + 2) → K}

private lemma coordinate_extension_compatibility (connected : polynomial_zero_null_and_complement_preconnected) (space : coordinate_closed_embedding_and_range) (inverse : torus_coordinates_local_homeomorph)
    (finite : valuation_descent_condition_3) (extend : valuation_restriction_condition_75) (projection : AuxiliaryPolynomialData) (A : PolynomialReconstructionConditions k y n)
    (R : Subalgebra k K) (U : BoundaryClosedFlags (TorusCoordinateRealization R) n) (residue_derivation_span_bound : A.extension_values_compatible c) (val_111 : A.AuxiliarySizeBounds R)
    (dense_rational_place_criterion : ClopenCoordinateChart U A.coordinate_derivation A.D) (b : Fin A.N) (B : ℝ) :
    ∃ (V : BoundaryClosedFlags (TorusCoordinateRealization R) n) (N : ℕ) (T : Fin N → PowerSeriesFrobeniusLift (TorusCoordinateRealization R) n), (∀ γ, (T γ).V = V) ∧
      (∀ γ, (∃ ζ ∈ (T γ).prime_quotient_substitution_relations, (T γ).ι ζ ∈ U.Ω) → (T γ).FiniteLeftContinuousFiltration U ∧ A.local_series_growth b (T γ)) ∧
      (∃ γ, ∃ ζ ∈ (T γ).prime_quotient_substitution_relations, (T γ).ι ζ ∈ U.Ω) ∧
      (∀ x ∈ V.Ω, MvPolynomial.eval (V.p x) V.Δ ≠ 0) ∧
      ∀ x ∈ U.Ω, x ∈ V.Ω → (∀ i, ‖x.val (A.w i / A.σ b)‖ ≤ B) →
        ∃ γ, V.p x ∈ ball (T γ).c (T γ).r ∧ (T γ).ι (V.p x) = x := by
  have h_le_1577 : A.ring b ≤ R := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    show A.w i / A.σ b ∈ R
    rw [div_eq_mul_inv]
    exact R.mul_mem (val_111.1 i) (val_111.2.2 b).1)
  have : IsFractionRing (A.ring b) K := (residue_derivation_span_bound.2 b).2.2.1
  have hFG : (A.ring b).FG := Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩
  have denominator_mul_height_le_prod : IsTranscendenceBasis k (A.z b) := (residue_derivation_span_bound.2 b).2.1
  have h_analytic_18 : ∀ i, A.z b i ∈ A.ring b := fun i => ((A.exists_chart_for_parameter_fiber b).2.mem i).1
  have hloc := inverse k K n (d + 2) y (A.ring b) (A.z b) (A.a b) hFG (A.exists_chart_for_parameter_fiber b) denominator_mul_height_le_prod
  have : Nonempty (TorusCoordinateRealization R) := ⟨dense_rational_place_criterion.matrix_bound_of_analytic_bound.2.nonempty.some⟩
  obtain ⟨H, e, hH, normalized_weight_parameter_eq, he⟩ := extend k K n (A.ring b) R (A.z b) h_le_1577 dense_rational_place_criterion.fg h_analytic_18 denominator_mul_height_le_prod
  obtain ⟨V, J, hch, h_subset_104, h_le_6023, h_loc_13578⟩ := (projection k K n R U A.coordinate_derivation (A.z b) A.D dense_rational_place_criterion
    (fun i => h_le_1577 (h_analytic_18 i)) (residue_derivation_span_bound.2 b).1 (val_111.2.2 b).2.2.1).2 H hH
  obtain ⟨x₀, hx₀⟩ := hch.2.1
  obtain ⟨h_loc_6245, -⟩ := space k K (Fin A.M) (A.ring b) (fun i => A.w i / A.σ b) rfl
  set h_loc_16503 := restrict_torus_coordinates h_le_1577 x₀
  set Q : Set (TorusCoordinateRealization (A.ring b)) :=
    TorusCoordinateRealization.exi_110 (fun i => A.w i / A.σ b) ⁻¹' univ.pi (fun _ => closedBall 0 B) ∪ {h_loc_16503} with h_loc_22225
  have hQ : IsCompact Q :=
    (h_loc_6245.isCompact_preimage (isCompact_univ_pi fun _ => isCompact_closedBall 0 B)).union isCompact_singleton
  obtain ⟨M, cc, r, Φ, hΦ, h_arg_9721⟩ := finite n _ (TorusCoordinateRealization.exi_110 (A.z b)) Q hloc hQ
  have h_mem_705 : ∀ φ ∈ V.Ω, φ ∈ U.Ω ∧ MvPolynomial.eval (φ.exi_110 (A.z b)) V.Δ ≠ 0 := fun φ hφ => by
    rw [h_subset_104] at hφ
    exact hφ
  have ring_hom_ext_of_surjective_mod : ∀ ψ : TorusCoordinateRealization (A.ring b), MvPolynomial.eval (ψ.exi_110 (A.z b)) H ≠ 0 →
      ∀ s ∈ A.ring b, (e ψ).val s = ψ.val s := fun ψ h => (he ψ h (e ψ)).1 rfl
  have weierstrass_root_parameters : ∀ ψ : TorusCoordinateRealization (A.ring b), MvPolynomial.eval (ψ.exi_110 (A.z b)) H ≠ 0 →
      (e ψ).exi_110 (A.z b) = ψ.exi_110 (A.z b) := fun ψ h => funext fun i => ring_hom_ext_of_surjective_mod ψ h _ (h_analytic_18 i)
  have hres : ∀ φ : TorusCoordinateRealization R, (restrict_torus_coordinates h_le_1577 φ).exi_110 (A.z b) = φ.exi_110 (A.z b) := fun φ =>
    funext fun i => restricted_valuation_apply h_le_1577 φ (h_analytic_18 i)
  have huniq : ∀ φ ∈ V.Ω, e (restrict_torus_coordinates h_le_1577 φ) = φ := by
    intro φ hφ
    have h : MvPolynomial.eval ((restrict_torus_coordinates h_le_1577 φ).exi_110 (A.z b)) H ≠ 0 := by
      rw [hres]
      exact h_le_6023 _ (h_mem_705 φ hφ).2
    exact ((he _ h φ).2 fun s hs => (restricted_valuation_apply h_le_1577 φ hs).symm).symm
  let T : Fin M → PowerSeriesFrobeniusLift (TorusCoordinateRealization R) n := fun γ => ⟨V, J, cc γ, r γ, e ∘ Φ γ⟩
  have h_mem_1176 : ∀ γ, ∀ ζ ∈ (T γ).prime_quotient_substitution_relations, (Φ γ ζ).exi_110 (A.z b) = ζ := fun γ ζ hζ =>
    (hΦ γ).2.2 ζ (ball_subset_closedBall hζ.1)
  have h_ne_zero_779 : ∀ γ, ∀ ζ ∈ (T γ).prime_quotient_substitution_relations, MvPolynomial.eval ((Φ γ ζ).exi_110 (A.z b)) H ≠ 0 := fun γ ζ hζ => by
    rw [h_mem_1176 γ ζ hζ]
    exact h_le_6023 ζ hζ.2
  have h_mem_2081 : ∀ γ, ∀ ζ ∈ (T γ).prime_quotient_substitution_relations, ((T γ).ι ζ).exi_110 (A.z b) = ζ := fun γ ζ hζ => by
    show (e (Φ γ ζ)).exi_110 (A.z b) = ζ
    rw [weierstrass_root_parameters _ (h_ne_zero_779 γ ζ hζ), h_mem_1176 γ ζ hζ]
  have hcont : ∀ γ, ContinuousOn (T γ).ι (T γ).prime_quotient_substitution_relations := fun γ =>
    normalized_weight_parameter_eq.comp ((hΦ γ).2.1.mono fun ζ hζ => ball_subset_closedBall hζ.1) fun ζ hζ => h_ne_zero_779 γ ζ hζ
  have hopen : ∀ γ, IsOpen (T γ).prime_quotient_substitution_relations := fun γ =>
    isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
  have hpre : ∀ γ, IsPreconnected (T γ).prime_quotient_substitution_relations := fun γ =>
    (connected n (ball (cc γ) (2 * r γ)) V.Δ isOpen_ball hch.1.1).2.2 (convex_ball _ _)
  have hdom : ∀ x ∈ V.Ω, ∀ γ, x.exi_110 (A.z b) ∈ ball (cc γ) (r γ) → x.exi_110 (A.z b) ∈ (T γ).prime_quotient_substitution_relations :=
    fun x hx γ h => ⟨ball_subset_ball (by linarith [(hΦ γ).1]) h, (h_mem_705 x hx).2⟩
  refine ⟨V, M, T, fun _ => rfl, ?_, ?_, hch.1.2.1, ?_⟩
  · rintro γ ⟨h_loc_4676, h_loc_21639, hU⟩
    have hsub : (T γ).ι '' (T γ).prime_quotient_substitution_relations ⊆ U.Ω :=
      ((hpre γ).image _ (hcont γ)).subset_isClopen dense_rational_place_criterion.zero_set_constant_of_card_const ⟨_, ⟨h_loc_4676, h_loc_21639, rfl⟩, hU⟩
    refine ⟨⟨hch, (hΦ γ).1, hopen γ, hcont γ, fun ζ hζ => ?_⟩,
      ⟨h_loc_13578, Φ γ, (hΦ γ).2.1, (hΦ γ).2.2, fun ζ hζ s hs => ring_hom_ext_of_surjective_mod _ (h_ne_zero_779 γ ζ hζ) s hs⟩⟩
    have hV : (T γ).ι ζ ∈ V.Ω := by
      rw [h_subset_104]
      exact ⟨hsub ⟨ζ, hζ, rfl⟩, by rw [h_mem_2081 γ ζ hζ]; exact hζ.2⟩
    exact ⟨hV, by rw [(h_loc_13578 _ hV).1, h_mem_2081 γ ζ hζ]⟩
  · obtain ⟨γ, hγ, h_arg_2034⟩ := h_arg_9721 h_loc_16503 (Or.inr rfl)
    rw [hres] at hγ h_arg_2034
    refine ⟨γ, _, hdom x₀ hx₀ γ hγ, ?_⟩
    show e (Φ γ (x₀.exi_110 (A.z b))) ∈ U.Ω
    rw [h_arg_2034, huniq x₀ hx₀]
    exact (h_mem_705 x₀ hx₀).1
  · intro x hx hxV hB
    have hψ : restrict_torus_coordinates h_le_1577 x ∈ Q := Or.inl fun i _ => by
      rw [mem_closedBall, dist_zero_right]
      show ‖(restrict_torus_coordinates h_le_1577 x).val (A.w i / A.σ b)‖ ≤ B
      rw [restricted_valuation_apply h_le_1577 x (Algebra.subset_adjoin ⟨i, rfl⟩)]
      exact hB i
    obtain ⟨γ, hγ, h_arg_2034⟩ := h_arg_9721 _ hψ
    rw [hres] at hγ h_arg_2034
    rw [(h_loc_13578 x hxV).1]
    refine ⟨γ, hγ, ?_⟩
    show e (Φ γ (x.exi_110 (A.z b))) = x
    rw [h_arg_2034, huniq x hxV]

theorem valuation_extension_of_auxiliary_polynomial_data : core_comparison_condition_4 := by
  intro connected _ space inverse finite extend projection k K _ _ _ _ n d c y A R U _ _ _ residue_derivation_span_bound val_111 dense_rational_place_criterion
  have hbound : ∀ i, ∃ C : ℝ, ∀ φ : TorusCoordinateRealization R, ‖φ.val (A.w i)‖ ^ 2 ≤ C * exists_bounded_radical_certificate (φ.exi_110 A.σ) := fun i =>
    dense_rational_place_criterion.absolute_value_extension_estimate (Fin A.N) A.σ (A.w i) (fun b' => val_111.1 (A.s b')) (val_111.1 i) (A.dom i).2
  choose C hC using hbound
  choose V N T hV hlo_168 h_ne_zero_1097 hΔ hcov using fun b =>
    coordinate_extension_compatibility connected space inverse finite extend projection A R U residue_derivation_span_bound val_111 dense_rational_place_criterion b
      (Real.sqrt ((∑ i, |C i|) * A.N))
  classical
  let ι := {p : Σ b, Fin (N b) // ∃ ζ ∈ (T p.1 p.2).prime_quotient_substitution_relations, (T p.1 p.2).ι ζ ∈ U.Ω}
  let f := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun γ => (f.symm γ).1.1, fun γ => T (f.symm γ).1.1 (f.symm γ).1.2,
    ⟨fun γ => (hlo_168 _ _ (f.symm γ).2).1, ?_⟩, fun γ => (hlo_168 _ _ (f.symm γ).2).2⟩
  intro x hx szp_100
  have hxV : ∀ b, x ∈ (V b).Ω := by
    intro b
    obtain ⟨γ, hγ⟩ := h_ne_zero_1097 b
    have h := szp_100 (f ⟨⟨b, γ⟩, hγ⟩)
    rw [hV, Equiv.symm_apply_apply] at h
    exact h
  have : Nonempty (Fin A.N) := by
    obtain ⟨b, -⟩ := residue_derivation_span_bound.1 ⊤ fun _ => trivial
    exact ⟨b⟩
  obtain ⟨b, -, hb⟩ :=
    Finset.exists_max_image Finset.univ (fun b => ‖x.val (A.σ b)‖) Finset.univ_nonempty
  have h_loc_7330 : A.σ b ∈ R := val_111.1 (A.s b)
  have h_ne_zero_434 : A.σ b ≠ 0 := A.ne b
  have hσ : x.val (A.σ b) ≠ 0 := by
    intro h0
    have h1 := point_val_mul x h_loc_7330 (val_111.2.2 b).1
    rw [mul_inv_cancel₀ h_ne_zero_434, val_100, h0, zero_mul] at h1
    exact one_ne_zero h1
  have hs : 0 < ‖x.val (A.σ b)‖ := norm_pos_iff.2 hσ
  have h_loc_12721 : ∀ i, ‖x.val (A.w i / A.σ b)‖ ≤ Real.sqrt ((∑ i, |C i|) * A.N) := by
    intro i
    have hmul : x.val (A.w i / A.σ b) * x.val (A.σ b) = x.val (A.w i) := by
      have h_loc_11357 : A.w i / A.σ b ∈ R := by
        rw [div_eq_mul_inv]
        exact R.mul_mem (val_111.1 i) (val_111.2.2 b).1
      rw [← point_val_mul x h_loc_11357 h_loc_7330,
        div_mul_cancel₀ _ h_ne_zero_434]
    have h_loc_16538 : exists_bounded_radical_certificate (x.exi_110 A.σ) ≤ A.N * ‖x.val (A.σ b)‖ ^ 2 := by
      calc exists_bounded_radical_certificate (x.exi_110 A.σ) = ∑ b', ‖x.val (A.σ b')‖ ^ 2 := rfl
        _ ≤ ∑ _b' : Fin A.N, ‖x.val (A.σ b)‖ ^ 2 :=
          Finset.sum_le_sum fun b' _ => pow_le_pow_left₀ (norm_nonneg _) (hb b' (Finset.mem_univ _)) 2
        _ = A.N * ‖x.val (A.σ b)‖ ^ 2 := by simp
    have h_loc_17455 : |C i| ≤ ∑ j, |C j| := Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)
    have hwi : ‖x.val (A.w i)‖ ^ 2 ≤ (∑ j, |C j|) * A.N * ‖x.val (A.σ b)‖ ^ 2 :=
      calc ‖x.val (A.w i)‖ ^ 2 ≤ C i * exists_bounded_radical_certificate (x.exi_110 A.σ) := hC i x
        _ ≤ |C i| * exists_bounded_radical_certificate (x.exi_110 A.σ) := mul_le_mul_of_nonneg_right (le_abs_self _) (by unfold exists_bounded_radical_certificate; positivity)
        _ ≤ |C i| * (A.N * ‖x.val (A.σ b)‖ ^ 2) := mul_le_mul_of_nonneg_left h_loc_16538 (abs_nonneg _)
        _ ≤ (∑ j, |C j|) * (A.N * ‖x.val (A.σ b)‖ ^ 2) := mul_le_mul_of_nonneg_right h_loc_17455 (by positivity)
        _ = (∑ j, |C j|) * A.N * ‖x.val (A.σ b)‖ ^ 2 := by ring
    apply Real.le_sqrt_of_sq_le
    rw [← hmul, norm_mul, mul_pow] at hwi
    exact le_of_mul_le_mul_right hwi (by positivity)
  obtain ⟨γ, h_loc_1431, h_loc_1177⟩ := hcov b x hx (hxV b) h_loc_12721
  have hk : ∃ ζ ∈ (T b γ).prime_quotient_substitution_relations, (T b γ).ι ζ ∈ U.Ω := by
    refine ⟨(V b).p x, ⟨ball_subset_ball ?_ h_loc_1431, ?_⟩, by rw [h_loc_1177]; exact hx⟩
    · linarith [pos_of_mem_ball h_loc_1431]
    · rw [hV]
      exact hΔ b x (hxV b)
  let p : ι := ⟨⟨b, γ⟩, hk⟩
  refine ⟨f p, ?_⟩
  show (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).V.p x ∈
      ball (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).c (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).r ∧
    (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).ι ((T (f.symm (f p)).1.1 (f.symm (f p)).1.2).V.p x) = x
  rw [Equiv.symm_apply_apply, hV]
  exact ⟨h_loc_1431, h_loc_1177⟩

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
