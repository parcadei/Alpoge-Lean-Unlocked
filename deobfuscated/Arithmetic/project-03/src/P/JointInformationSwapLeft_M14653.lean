module
public import P.ExistsQuarticDuplicationMatrix_M46938
public import P.ValuationExponentMul_M24412
public import P.ResidueBoundLeLogMeanAbs_M05842
public import P.HomCongruenceOfTraceNondegenerate_M95083
public import P.ComponentSizeEqFilterRatio_M90108
public import P.ReindexedWeightNonneg_M43052

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.AdicSumProduct
open Finset Real NumberField IsDedekindDomain power_series_derivative_condition HeightOneBalls
open scoped Classical

section Laws
variable {Ω α β γ : Type}

private lemma entropy_reindex (μ : AdicLiftingConditions Ω) (X : Ω → α) (f : α → β) (hf : Function.Injective f) :
    μ.exists_uniform_residue_bound (fun ω => f (X ω)) = μ.exists_uniform_residue_bound X := by
  unfold AdicLiftingConditions.exists_uniform_residue_bound
  rw [show μ.supp.image (fun ω => f (X ω)) = (μ.supp.image X).image f by rw [Finset.image_image]; rfl,
    Finset.sum_image fun x _ y _ h => hf h]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [AdicLiftingConditions.analytic_component_size, hf.eq_iff]

private lemma joint_information_swap_left (μ : AdicLiftingConditions Ω) (X : Ω → α) (Z : Ω → γ) (Y : Ω → β) :
    μ.joint_information (fun ω => (Z ω, X ω)) Y = μ.joint_information (fun ω => (X ω, Z ω)) Y := by
  unfold AdicLiftingConditions.joint_information
  congr 1
  have h := entropy_reindex μ (fun ω => ((X ω, Z ω), Y ω)) (fun p => ((p.1.2, p.1.1), p.2))
    (fun p p' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1.2 h.1.1) h.2)
  exact h

private lemma joint_information_le_of_dependence (hE : number_field_arithmetic_condition_2) (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (X : Ω → α) (Y : Ω → γ)
    (W : Ω → β) (h : μ.observable_dependence (fun ω => (W ω, Y ω)) X) : μ.joint_information X W ≤ μ.joint_information Y W := by
  have h1 := (hE μ Y W X hμ).2.2.2.2.2
  have h2 := (hE μ X W Y hμ).2.2.2.2.2
  have h3 := (hE μ X (fun ω => (W ω, Y ω)) X hμ).2.2.2.2.1 h
  have h4 := (hE μ Y (fun ω => (W ω, X ω)) X hμ).1
  have h5 := joint_information_swap_left μ X Y W
  linarith

private lemma joint_information_change (hE : number_field_arithmetic_condition_2) (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) {δ : Type} (X : Ω → α) (Y : Ω → β)
    (Y' : Ω → δ) (Z : Ω → γ) (int_109 : μ.observable_dependence (fun ω => (Y ω, X ω)) Z)
    (hY : μ.observable_dependence (fun ω => (Y ω, Z ω)) Y') : μ.joint_information X Y - μ.joint_information X Y' ≤ μ.joint_information Z Y := by
  have h1 := (hE μ Z Y X hμ).2.2.2.2.2
  have h2 := (hE μ X Y Z hμ).2.2.2.2.2
  have h3 := (hE μ Z (fun ω => (Y ω, X ω)) Z hμ).2.2.2.2.1 int_109
  have h4 := (hE μ X Y' (fun ω => (Y ω, Z ω)) hμ).2.2.2.1 hY
  have h5 := joint_information_swap_left μ X Z Y
  linarith

private lemma joint_information_difference_le (hE : number_field_arithmetic_condition_2) (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) {δ : Type} (X : Ω → α) (Y : Ω → β)
    (Y' : Ω → δ) (Z : Ω → γ) (hY : μ.observable_dependence Y' (fun ω => (Y ω, Z ω))) :
    μ.joint_information Z Y - μ.joint_information Z (fun ω => (Y ω, X ω)) ≤ μ.joint_information X Y - μ.joint_information X Y' := by
  have h1 := (hE μ Z Y X hμ).2.2.2.2.2
  have h2 := (hE μ X Y Z hμ).2.2.2.2.2
  have h4 := (hE μ X (fun ω => (Y ω, Z ω)) Y' hμ).2.2.2.1 hY
  have h5 := joint_information_swap_left μ X Z Y
  linarith

private lemma adic_bound_condition_of_nonempty (s : Finset Ω) (hs : s.Nonempty) : (AdicLiftingConditions.exists_uniform_eventual_bound s).adic_lifting_property := by
  refine ⟨fun _ => by simp [AdicLiftingConditions.exists_uniform_eventual_bound], ?_⟩
  simp only [AdicLiftingConditions.exists_uniform_eventual_bound, Finset.sum_const, nsmul_eq_mul]
  have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  field_simp

end Laws

variable {K : Type} [Field K] [NumberField K]

def height_bound_constant (K₁ : ℝ) : ℝ := 3 + Real.log (2 + 3 * K₁)

private lemma neighborhood_eq_iff_sub_mem (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x y : K) :
    prime_valuation_neighborhood q k x = prime_valuation_neighborhood q k y ↔ x - y ∈ valuation_subgroup q k := by
  constructor
  · intro h
    have hx : x ∈ prime_valuation_neighborhood q k x := by simp [prime_valuation_neighborhood]
    rw [h] at hx
    exact hx
  · intro h
    ext z
    simp only [prime_valuation_neighborhood, Set.mem_ofPred_eq]
    constructor
    · intro hz
      have := (valuation_subgroup q k).add_mem hz h
      simpa [sub_add_sub_cancel] using this
    · intro hz
      have := (valuation_subgroup q k).sub_mem hz h
      simpa [sub_sub_sub_cancel_left] using this

private lemma shadow_approximation_estimate (hE : number_field_arithmetic_condition_2) {ε κ K₁ : ℝ} (hε : 0 < ε) (hK₁ : 0 < K₁) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : RationalShadowApproximation K} (hB : B.Nonempty)
    (hC : C.Nonempty) (h_loc_13934 : (0 : K) ∉ C) (hst : σ.approximation_threshold P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) {Δ : ℕ} {m : K → ℤ} {κ₁ : ℝ} (aev_102 : σ.prime_approximation_condition_1 B C q Δ m K₁ κ₁) :
    (σ.exists_computable_theta_level B C).joint_information (fun ω => (hom_congruence_of_trace_nondegenerate q m Δ ω.2.2, prime_valuation_neighborhood q (σ.n q + hom_congruence_of_trace_nondegenerate q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ height_bound_constant K₁ + 2 * height_bound_constant K₁ / ε := by
  obtain ⟨hV, -, -, hnc⟩ := hst
  obtain ⟨h_le_2572, h_arg_2855, h_arg_9160, h_loc_4881, h_arg_4806⟩ := hV
  obtain ⟨hΔ, hm, parabolic_lie_automorphism_exp_of_nilpotent_ad, -⟩ := aev_102
  have hμ : (σ.exists_computable_theta_level B C).adic_lifting_property := adic_bound_condition_of_nonempty _ (h_arg_2855.product (hB.product hC))
  have hsupp : ∀ ω ∈ (σ.exists_computable_theta_level B C).supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [RationalShadowApproximation.exists_computable_theta_level, AdicLiftingConditions.exists_uniform_eventual_bound, Finset.mem_product] using hω
  let h_loc_21711 : K × K → ℤ × Set K := fun p =>
    (hom_congruence_of_trace_nondegenerate q m Δ p.2, prime_valuation_neighborhood q (σ.n q + hom_congruence_of_trace_nondegenerate q m Δ p.2) (p.1 * p.2))
  let mu' : Setoid K := ⟨fun c c' => σ.mu.r c c' ∧ hom_congruence_of_trace_nondegenerate q m Δ c = hom_congruence_of_trace_nondegenerate q m Δ c',
    ⟨fun c => ⟨σ.mu.iseqv.refl c, rfl⟩, fun h => ⟨σ.mu.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.mu.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let F' : Setoid (K × K) := ⟨fun p p' => σ.F.r p p' ∧ h_loc_21711 p = h_loc_21711 p',
    ⟨fun p => ⟨σ.F.iseqv.refl p, rfl⟩, fun h => ⟨σ.F.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.F.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let τ₁ : RationalShadowApproximation K := ⟨σ.A', σ.n, σ.lam, mu', F'⟩
  let τ₂ : RationalShadowApproximation K := ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩
  have uniform_number_field_tuple_estimate : RationalShadowApproximation.theta_value_entry_nonvanishing P A C τ₁ := by
    refine ⟨h_le_2572, h_arg_2855, ?_, ?_, ?_⟩
    · intro a ha a' ha' c hc c' hc' h
      exact ⟨h_arg_9160 a ha a' ha' c hc c' hc' h.1, congrArg Prod.fst h.2⟩
    · intro a ha a' ha' c hc c' hc' hz h_loc_24055
      refine ⟨h_loc_4881 a ha a' ha' c hc c' hc' hz h_loc_24055.1, ?_⟩
      show (hom_congruence_of_trace_nondegenerate q m Δ c, prime_valuation_neighborhood q (σ.n q + hom_congruence_of_trace_nondegenerate q m Δ c) (a * c)) =
        (hom_congruence_of_trace_nondegenerate q m Δ c', prime_valuation_neighborhood q (σ.n q + hom_congruence_of_trace_nondegenerate q m Δ c') (a' * c'))
      rw [h_loc_24055.2, hz]
    · intro a ha a' ha' c hc h
      refine ⟨h_arg_4806 a ha a' ha' c hc h, ?_⟩
      show (hom_congruence_of_trace_nondegenerate q m Δ c, prime_valuation_neighborhood q (σ.n q + hom_congruence_of_trace_nondegenerate q m Δ c) (a * c)) =
        (hom_congruence_of_trace_nondegenerate q m Δ c, prime_valuation_neighborhood q (σ.n q + hom_congruence_of_trace_nondegenerate q m Δ c) (a' * c))
      have hc0 : c ≠ 0 := fun h0 => h_loc_13934 (h0 ▸ hc)
      have h2 := (residue_eq_iff_sub_mem_1 q σ.n a a' hq).1 (congrFun h q)
      have := mul_mem_valuation_subgroup q h2 hc0
      rw [sub_mul] at this
      refine Prod.ext rfl ((neighborhood_eq_iff_sub_mem _ _ _ _).2 ?_)
      exact valuation_subgroup_antitone q (by linarith [trace_congruence_le_exponent q m hΔ c]) this
  have exists_square_parameter_configuration : RationalShadowApproximation.SiegelGeneratorStep P A C σ τ₁ τ₂ := by
    refine ⟨uniform_number_field_tuple_estimate, Or.inl rfl, Finset.disjoint_empty_right _, Finset.union_empty _, ?_⟩
    intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · exact ⟨le_rfl, le_rfl, Setoid.le_def.2 fun h => h.1, Setoid.le_def.2 fun h => h.1⟩
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hcard : (#σ.A' : ℝ) ≠ 0 := by exact_mod_cast h_arg_2855.card_pos.ne'
  have h_loc_21451 : ∀ f : RationalShadowApproximation K → ℝ, RationalShadowApproximation.mul_volume_ball_le_lintegral_of_circle_average σ τ₁ τ₂ f = f τ₁ := by
    intro f
    show (#σ.A' / #σ.A' : ℝ) * f τ₁ + (#(∅ : Finset K) / #σ.A' : ℝ) * f τ₂ = f τ₁
    rw [div_self hcard]
    simp
  have h_loc_19563 := hnc τ₁ τ₂
  unfold RationalShadowApproximation.finite_place_condition_at_indices at h_loc_19563
  rw [h_loc_21451, h_loc_21451] at h_loc_19563
  set μ := σ.exists_computable_theta_level B C with h_arg_11858
  have h_loc_13319 : μ.joint_information (fun ω => hom_congruence_of_trace_nondegenerate q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) ≤ height_bound_constant K₁ := by
    set J : K × K × K → ℤ := fun ω => (valuation_pow_degree_le_of_total_degree_le q ω.2.2 - m ω.2.2) / analytic_coordinates_of_denominator_ne_zero Δ with blo_104
    have hd := denominator_factor_pos hΔ
    have h1 : μ.joint_information (fun ω => hom_congruence_of_trace_nondegenerate q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) ≤
        μ.joint_information J (fun ω => Quotient.mk σ.mu ω.2.2) := by
      refine joint_information_le_of_dependence hE μ hμ _ _ _ fun ω hω ω' h_loc_10146 h => ?_
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have parabolic_automorphism_and_mul_inv : m ω.2.2 = m ω'.2.2 := hm _ (hsupp ω hω).2.2 _ (hsupp ω' h_loc_10146).2.2 (Quotient.exact h1)
      show m ω.2.2 + analytic_coordinates_of_denominator_ne_zero Δ * J ω = m ω'.2.2 + analytic_coordinates_of_denominator_ne_zero Δ * J ω'
      rw [parabolic_automorphism_and_mul_inv, h2]
    have h2 := (hE μ J (fun ω => Quotient.mk σ.mu ω.2.2) J hμ).2.1
    have h3 := AdicLogBound.residue_bound_le_log_mean_abs μ J hμ
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ ω, |(J ω : ℝ)| ≤ |(valuation_pow_degree_le_of_total_degree_le q ω.2.2 : ℝ) - m ω.2.2| / analytic_coordinates_of_denominator_ne_zero Δ + 1 := by
      intro ω
      have e1 := Int.mul_ediv_add_emod (valuation_pow_degree_le_of_total_degree_le q ω.2.2 - m ω.2.2) (analytic_coordinates_of_denominator_ne_zero Δ)
      have e2 := Int.emod_nonneg (valuation_pow_degree_le_of_total_degree_le q ω.2.2 - m ω.2.2) hd.ne'
      have spe_100 := Int.emod_lt_of_pos (valuation_pow_degree_le_of_total_degree_le q ω.2.2 - m ω.2.2) hd
      have hdR : (0 : ℝ) < analytic_coordinates_of_denominator_ne_zero Δ := by exact_mod_cast hd
      have key : (analytic_coordinates_of_denominator_ne_zero Δ : ℝ) * |(J ω : ℝ)| ≤ |(valuation_pow_degree_le_of_total_degree_le q ω.2.2 : ℝ) - m ω.2.2| + analytic_coordinates_of_denominator_ne_zero Δ := by
        have h_loc_19995 : (analytic_coordinates_of_denominator_ne_zero Δ : ℝ) * (J ω : ℝ) + ((valuation_pow_degree_le_of_total_degree_le q ω.2.2 - m ω.2.2) % analytic_coordinates_of_denominator_ne_zero Δ : ℤ) =
            (valuation_pow_degree_le_of_total_degree_le q ω.2.2 : ℝ) - m ω.2.2 := by exact_mod_cast e1
        have h_loc_9570 : (0 : ℝ) ≤ ((valuation_pow_degree_le_of_total_degree_le q ω.2.2 - m ω.2.2) % analytic_coordinates_of_denominator_ne_zero Δ : ℤ) := by exact_mod_cast e2
        have h_loc_11365 : (((valuation_pow_degree_le_of_total_degree_le q ω.2.2 - m ω.2.2) % analytic_coordinates_of_denominator_ne_zero Δ : ℤ) : ℝ) < analytic_coordinates_of_denominator_ne_zero Δ := by exact_mod_cast spe_100
        rw [← abs_of_pos hdR, ← abs_mul, abs_of_pos hdR]
        have : (analytic_coordinates_of_denominator_ne_zero Δ : ℝ) * (J ω : ℝ) = ((valuation_pow_degree_le_of_total_degree_le q ω.2.2 : ℝ) - m ω.2.2) -
            ((valuation_pow_degree_le_of_total_degree_le q ω.2.2 - m ω.2.2) % analytic_coordinates_of_denominator_ne_zero Δ : ℤ) := by linarith
        rw [this]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg h_loc_9570]
        linarith
      rw [div_add_one hdR.ne', le_div_iff₀ hdR]
      linarith
    have h_loc_23716 : μ.adic_integral (fun ω => |(J ω : ℝ)|) ≤ 1 + 3 * K₁ := by
      have hdR : (0 : ℝ) < analytic_coordinates_of_denominator_ne_zero Δ := by exact_mod_cast hd
      have h_loc_16653 : (Δ : ℝ) ≤ 3 * analytic_coordinates_of_denominator_ne_zero Δ := by
        have : (Δ : ℤ) ≤ 3 * analytic_coordinates_of_denominator_ne_zero Δ := by unfold analytic_coordinates_of_denominator_ne_zero; omega
        exact_mod_cast this
      have hle : μ.adic_integral (fun ω => |(J ω : ℝ)|) ≤
          μ.adic_integral (fun ω => |(valuation_pow_degree_le_of_total_degree_le q ω.2.2 : ℝ) - m ω.2.2|) / analytic_coordinates_of_denominator_ne_zero Δ + 1 := by
        unfold AdicLiftingConditions.adic_integral
        calc ∑ ω ∈ μ.supp, μ.w ω * |(J ω : ℝ)|
            ≤ ∑ ω ∈ μ.supp, μ.w ω * (|(valuation_pow_degree_le_of_total_degree_le q ω.2.2 : ℝ) - m ω.2.2| / analytic_coordinates_of_denominator_ne_zero Δ + 1) :=
              Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (exists_ad_nilpotent_eigenvector_of_row_pairings ω) (hμ.1 ω)
          _ = (∑ ω ∈ μ.supp, μ.w ω * |(valuation_pow_degree_le_of_total_degree_le q ω.2.2 : ℝ) - m ω.2.2|) / analytic_coordinates_of_denominator_ne_zero Δ + ∑ ω ∈ μ.supp, μ.w ω := by
              rw [Finset.sum_div, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun ω _ => ?_
              ring
          _ = _ := by rw [hμ.2]
      have hK : μ.adic_integral (fun ω => |(valuation_pow_degree_le_of_total_degree_le q ω.2.2 : ℝ) - m ω.2.2|) / analytic_coordinates_of_denominator_ne_zero Δ ≤ 3 * K₁ := by
        rw [div_le_iff₀ hdR]
        nlinarith
      linarith
    have h_loc_1940 : 0 ≤ μ.adic_integral (fun ω => |(J ω : ℝ)|) :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (abs_nonneg _)
    have h4 : Real.log (1 + μ.adic_integral fun ω => |(J ω : ℝ)|) ≤ Real.log (2 + 3 * K₁) :=
      Real.log_le_log (by linarith) (by linarith)
    unfold height_bound_constant
    linarith
  have h_loc_3226 : σ.local_log_height P B C - τ₁.local_log_height P B C ≤ height_bound_constant K₁ := by
    have level_ne_one : σ.local_log_height P B C = μ.joint_information (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1)) +
        μ.joint_information (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) := rfl
    have exc_100 : τ₁.local_log_height P B C = μ.joint_information (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1)) +
        μ.joint_information (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2)) := rfl
    have c2 := joint_information_change hE μ hμ (fun ω => ω.2.2)
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2))
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2)) (fun ω => hom_congruence_of_trace_nondegenerate q m Δ ω.2.2)
      (fun ω _ ω' _ h => by
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        show hom_congruence_of_trace_nondegenerate q m Δ ω.2.2 = hom_congruence_of_trace_nondegenerate q m Δ ω'.2.2
        rw [h2])
      (fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h_loc_5274, h12⟩ := Prod.mk.inj h1
        obtain ⟨h_loc_13487, h_loc_4888⟩ := Prod.mk.inj h12
        have hr : mu'.r ω.2.2 ω'.2.2 := ⟨Quotient.exact h_loc_4888, h2⟩
        show (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2) =
          (ω'.1 * ω'.2.2, Quotient.mk σ.lam ω'.1, Quotient.mk mu' ω'.2.2)
        rw [h_loc_5274, h_loc_13487, Quotient.sound (s := mu') hr])
    have differential_extension_condition_holds := (hE μ (fun ω => hom_congruence_of_trace_nondegenerate q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) hμ).2.2.2.1 (fun ω _ ω' _ h => by
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        obtain ⟨-, h_loc_5346⟩ := Prod.mk.inj h2
        exact h_loc_5346)
    rw [level_ne_one, exc_100]
    linarith
  have h_loc_4271 : μ.joint_information (fun ω => (hom_congruence_of_trace_nondegenerate q m Δ ω.2.2, prime_valuation_neighborhood q (σ.n q + hom_congruence_of_trace_nondegenerate q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - height_bound_constant K₁ ≤ σ.wedge_derivative_formula P B C - τ₁.wedge_derivative_formula P B C := by
    have hp1 : σ.wedge_derivative_formula P B C = μ.joint_information (fun ω => ω.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.1) +
        μ.joint_information (fun ω => ω.2.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.2.1) +
        μ.joint_information (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.joint_information (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        μ.joint_information (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) := rfl
    have hp2 : τ₁.wedge_derivative_formula P B C = μ.joint_information (fun ω => ω.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.1) +
        μ.joint_information (fun ω => ω.2.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.2.1) +
        μ.joint_information (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.joint_information (fun ω => ω.2.2) (fun ω => Quotient.mk mu' ω.2.2) +
        μ.joint_information (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk F' (ω.1, ω.2.2)) := rfl
    have level_subgroup_of_matrix_and_polynomial := (hE μ (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (fun ω => Quotient.mk mu' ω.2.2)
      hμ).2.2.2.1 (fun ω _ ω' _ h => by
        have hr : mu'.r ω.2.2 ω'.2.2 := Quotient.exact h
        exact Quotient.sound hr.1)
    have polynomial_bound_of_joint_filtration := joint_information_difference_le hE μ hμ (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
      (fun ω => Quotient.mk F' (ω.1, ω.2.2)) (fun ω => (hom_congruence_of_trace_nondegenerate q m Δ ω.2.2,
        prime_valuation_neighborhood q (σ.n q + hom_congruence_of_trace_nondegenerate q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω _ ω' _ h => by
        have hr : F'.r (ω.1, ω.2.2) (ω'.1, ω'.2.2) := Quotient.exact h
        have rea_104 : h_loc_21711 (ω.1, ω.2.2) = h_loc_21711 (ω'.1, ω'.2.2) := hr.2
        show (Quotient.mk σ.F (ω.1, ω.2.2), h_loc_21711 (ω.1, ω.2.2)) =
          (Quotient.mk σ.F (ω'.1, ω'.2.2), h_loc_21711 (ω'.1, ω'.2.2))
        rw [Quotient.sound (s := σ.F) hr.1, rea_104])
    have determinant_bounds_of_local_subgroups : μ.joint_information (fun ω => (hom_congruence_of_trace_nondegenerate q m Δ ω.2.2, prime_valuation_neighborhood q (σ.n q + hom_congruence_of_trace_nondegenerate q m Δ ω.2.2) (ω.1 * ω.2.2)))
        (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) ≤
        μ.joint_information (fun ω => hom_congruence_of_trace_nondegenerate q m Δ ω.2.2) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) :=
      joint_information_le_of_dependence hE μ hμ _ _ _ fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨-, h12⟩ := Prod.mk.inj h1
        have h2' : hom_congruence_of_trace_nondegenerate q m Δ ω.2.2 = hom_congruence_of_trace_nondegenerate q m Δ ω'.2.2 := h2
        have h_loc_17291 : ω.1 * ω.2.2 = ω'.1 * ω'.2.2 := h12
        show (hom_congruence_of_trace_nondegenerate q m Δ ω.2.2, prime_valuation_neighborhood q (σ.n q + hom_congruence_of_trace_nondegenerate q m Δ ω.2.2) (ω.1 * ω.2.2)) =
          (hom_congruence_of_trace_nondegenerate q m Δ ω'.2.2, prime_valuation_neighborhood q (σ.n q + hom_congruence_of_trace_nondegenerate q m Δ ω'.2.2) (ω'.1 * ω'.2.2))
        rw [h2', h_loc_17291]
    have continuous_polynomial_of_lie_reduction := (hE μ (fun ω => hom_congruence_of_trace_nondegenerate q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
      (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) hμ).2.2.2.1 (fun ω hω ω' h_loc_10146 h => by
        obtain ⟨h1, -⟩ := Prod.mk.inj h
        exact Quotient.sound (h_arg_9160 _ (hsupp ω hω).1 _ (hsupp ω' h_loc_10146).1 _ (hsupp ω hω).2.2 _ (hsupp ω' h_loc_10146).2.2
          (Quotient.exact h1)))
    rw [hp1, hp2]
    linarith
  have hK₂ : 0 ≤ height_bound_constant K₁ := by
    unfold height_bound_constant
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + 3 * K₁ by linarith)
    linarith
  have h_le_3692 : 0 ≤ height_bound_constant K₁ / ε := div_nonneg hK₂ hε.le
  by_cases hlt : τ₁.wedge_derivative_formula P B C < σ.wedge_derivative_formula P B C
  · have hc : ¬ (σ.local_log_height P B C - τ₁.local_log_height P B C ≤ ε * (σ.wedge_derivative_formula P B C - τ₁.wedge_derivative_formula P B C)) :=
      fun h => h_loc_19563 ⟨exists_square_parameter_configuration, h, Or.inl hlt⟩
    rw [not_le] at hc
    have h1 := mul_le_mul_of_nonneg_left h_loc_4271 hε.le
    have h2 : μ.joint_information (fun ω => (hom_congruence_of_trace_nondegenerate q m Δ ω.2.2, prime_valuation_neighborhood q (σ.n q + hom_congruence_of_trace_nondegenerate q m Δ ω.2.2) (ω.1 * ω.2.2)))
        (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - height_bound_constant K₁ < height_bound_constant K₁ / ε := by
      rw [lt_div_iff₀ hε]
      linarith
    have : 2 * height_bound_constant K₁ / ε = 2 * (height_bound_constant K₁ / ε) := by ring
    linarith
  · rw [not_lt] at hlt
    have : 2 * height_bound_constant K₁ / ε = 2 * (height_bound_constant K₁ / ε) := by ring
    linarith

def epsilon_threshold (ε K₁ : ℝ) : ℝ := height_bound_constant K₁ + 2 * height_bound_constant K₁ / ε

def height_error_constant (ε κ₁ K₁ : ℝ) : ℝ := κ₁ / 4 * Real.exp (-4 * epsilon_threshold ε K₁ / κ₁)

section DisjointPrimeBlocks
variable {Ω γ : Type}

private lemma component_size_swap (μ : AdicLiftingConditions Ω) (W : Ω → γ) (E : Ω × Ω → Prop) :
    (μ.nonempty_limit_model_reindex W).analytic_component_size (fun x => E x.swap) = (μ.nonempty_limit_model_reindex W).analytic_component_size E := by
  unfold AdicLiftingConditions.analytic_component_size AdicLiftingConditions.nonempty_limit_model_reindex
  refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨⟨hx.1.1.2, hx.1.1.1⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨⟨hx.1.1.2, hx.1.1.1⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [hx.1.2, mul_comm]

private lemma adic_lifting_reindex (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (W : Ω → γ) : (μ.nonempty_limit_model_reindex W).adic_lifting_property := by
  refine ⟨fun p => ?_, ?_⟩
  · unfold AdicLiftingConditions.nonempty_limit_model_reindex
    exact div_nonneg (mul_nonneg (hμ.1 _) (hμ.1 _)) (Finset.sum_nonneg fun ω _ => hμ.1 ω)
  · have h := FiniteRealSums.component_size_reindex μ W hμ (fun _ => True)
    simp only [AdicLiftingConditions.analytic_component_size] at h
    rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.filter_true_of_mem (fun _ _ => trivial)] at h
    rw [h, hμ.2]

private lemma component_size_union_le (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (E F : Ω → Prop) :
    μ.analytic_component_size (fun ω => E ω ∨ F ω) ≤ μ.analytic_component_size E + μ.analytic_component_size F := by
  simp only [AdicLiftingConditions.analytic_component_size, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have := hμ.1 ω
  split_ifs <;> simp_all

end DisjointPrimeBlocks

theorem rational_shadow_bound (hE : number_field_arithmetic_condition_2) (hC' : prediction_mass_lower_bound) {ε κ κ₁ K₁ : ℝ} (hε : 0 < ε) (hκ₁ : 0 < κ₁)
    (hK₁ : 0 < K₁) {R₀ : ℕ} {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : RationalShadowApproximation K}
    (hB : B.Nonempty) (hC : C.Nonempty) (h_loc_13934 : (0 : K) ∉ C) (hst : σ.approximation_threshold P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {Δ : ℕ} {m : K → ℤ} (aev_102 : σ.prime_approximation_condition_1 B C q Δ m K₁ κ₁) :
    ∃ x₀ : (HeightOneSpectrum (𝓞 K) → Set K) → Set K, height_error_constant ε κ₁ K₁ * #σ.A' ≤
      #(σ.A'.filter fun a => prime_valuation_neighborhood q (σ.n q + lift Δ) a = x₀ (exists_surjective_residue_map_1 P σ.n a)) := by
  have hK₃ := shadow_approximation_estimate hE hε hK₁ hB hC h_loc_13934 hst hq aev_102
  obtain ⟨hV, -, -, -⟩ := hst
  obtain ⟨-, h_arg_2855, -, h_loc_4881, h_arg_4806⟩ := hV
  obtain ⟨hΔ, -, -, h_arg_11308⟩ := aev_102
  set μ := σ.exists_computable_theta_level B C with h_arg_11858
  have hμ : μ.adic_lifting_property := adic_bound_condition_of_nonempty _ (h_arg_2855.product (hB.product hC))
  have hsupp : ∀ ω ∈ μ.supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [h_arg_11858, RationalShadowApproximation.exists_computable_theta_level, AdicLiftingConditions.exists_uniform_eventual_bound, Finset.mem_product] using hω
  set ν := μ.nonempty_limit_model_reindex σ.differential_lie_comparison_sigma with h_loc_3343
  have hν : ν.adic_lifting_property := adic_lifting_reindex μ hμ σ.differential_lie_comparison_sigma
  have h_loc_6406 : ∀ x ∈ ν.supp, x.1 ∈ μ.supp ∧ x.2 ∈ μ.supp ∧ σ.differential_lie_comparison_sigma x.1 = σ.differential_lie_comparison_sigma x.2 := fun x hx => by
    simp only [h_loc_3343, AdicLiftingConditions.nonempty_limit_model_reindex, Finset.mem_filter, Finset.mem_product] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  set ThetaTransformationLaw : K × K × K → ℤ × Set K := fun ω =>
    (hom_congruence_of_trace_nondegenerate q m Δ ω.2.2, prime_valuation_neighborhood q (σ.n q + hom_congruence_of_trace_nondegenerate q m Δ ω.2.2) (ω.1 * ω.2.2)) with h_finite_34
  set V : (K × K × K) × (K × K × K) → (HeightOneSpectrum (𝓞 K) → Set K) × K :=
    fun x => (exists_surjective_residue_map_1 P σ.n x.1.1, x.1.2.2) with hV
  have h_loc_576 : ν.joint_information (fun x => ThetaTransformationLaw x.2) V ≤ epsilon_threshold ε K₁ := by
    have h1 : ν.joint_information (fun x => ThetaTransformationLaw x.2) V ≤ ν.joint_information (fun x => ThetaTransformationLaw x.2) (fun x => Quotient.mk σ.F (x.2.1, x.2.2.2)) :=
      (hE ν (fun x => ThetaTransformationLaw x.2) (fun x => Quotient.mk σ.F (x.2.1, x.2.2.2)) V hν).2.2.2.1 (fun x hx y hy h => by
        obtain ⟨hx1, hx2, hxw⟩ := h_loc_6406 x hx
        obtain ⟨hy1, hy2, hyw⟩ := h_loc_6406 y hy
        obtain ⟨hr, hc⟩ := Prod.mk.inj h
        have fx : σ.F.r (x.1.1, x.1.2.2) (x.2.1, x.2.2.2) := by
          simp only [RationalShadowApproximation.differential_lie_comparison_sigma, Prod.mk.injEq, Quotient.eq] at hxw
          exact h_loc_4881 _ (hsupp _ hx1).1 _ (hsupp _ hx2).1 _ (hsupp _ hx1).2.2 _ (hsupp _ hx2).2.2 hxw.1 hxw.2.2
        have exists_map_of_commuting_action : σ.F.r (y.1.1, y.1.2.2) (y.2.1, y.2.2.2) := by
          simp only [RationalShadowApproximation.differential_lie_comparison_sigma, Prod.mk.injEq, Quotient.eq] at hyw
          exact h_loc_4881 _ (hsupp _ hy1).1 _ (hsupp _ hy2).1 _ (hsupp _ hy1).2.2 _ (hsupp _ hy2).2.2 hyw.1 hyw.2.2
        have hc' : x.1.2.2 = y.1.2.2 := hc
        have fxy : σ.F.r (x.1.1, x.1.2.2) (y.1.1, y.1.2.2) := by
          rw [← hc']
          exact h_arg_4806 _ (hsupp _ hx1).1 _ (hsupp _ hy1).1 _ (hsupp _ hx1).2.2 hr
        exact Quotient.sound (σ.F.iseqv.trans (σ.F.iseqv.symm fx) (σ.F.iseqv.trans fxy exists_map_of_commuting_action)))
    have h2 : ν.joint_information (fun x => ThetaTransformationLaw x.2) (fun x => Quotient.mk σ.F (x.2.1, x.2.2.2)) =
        μ.joint_information ThetaTransformationLaw (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) :=
      FiniteRealSums.joint_information_eq_of_same_law ν μ _ _ _ _ fun E =>
        FiniteRealSums.mass_product_snd μ σ.differential_lie_comparison_sigma hμ (fun ω => E (ThetaTransformationLaw ω, Quotient.mk σ.F (ω.1, ω.2.2)))
    rw [h2] at h1
    exact h1.trans hK₃
  set extend_with_witnesses : (K × K × K) × (K × K × K) → Prop := fun x => (Δ : ℤ) ≤ valuation_pow_degree_le_of_total_degree_le q x.2.2.2 - valuation_pow_degree_le_of_total_degree_le q x.1.2.2 with continuous_matrix_eq
  have continuous_matrix_eq : κ₁ / 2 ≤ ν.analytic_component_size extend_with_witnesses := by
    have h1 : ν.analytic_component_size (fun p => (Δ : ℤ) ≤ |valuation_pow_degree_le_of_total_degree_le q p.1.2.2 - valuation_pow_degree_le_of_total_degree_le q p.2.2.2|) ≤
        ν.analytic_component_size (fun x => extend_with_witnesses x.swap) + ν.analytic_component_size extend_with_witnesses := by
      refine le_trans (DedekindNumberRing_2.component_size_mono ν hν.1 fun x _ hx => ?_) (component_size_union_le ν hν _ _)
      show (Δ : ℤ) ≤ valuation_pow_degree_le_of_total_degree_le q x.1.2.2 - valuation_pow_degree_le_of_total_degree_le q x.2.2.2 ∨ (Δ : ℤ) ≤ valuation_pow_degree_le_of_total_degree_le q x.2.2.2 - valuation_pow_degree_le_of_total_degree_le q x.1.2.2
      rcases le_abs'.1 hx with h | h
      · right; omega
      · left; omega
    rw [component_size_swap] at h1
    linarith
  obtain ⟨τ, hτ⟩ := hC' ν (fun x => ThetaTransformationLaw x.2) V extend_with_witnesses (epsilon_threshold ε K₁) (κ₁ / 2) hν (by positivity) h_loc_576 continuous_matrix_eq
  let x₀' : (HeightOneSpectrum (𝓞 K) → Set K) × K → Set K := fun v =>
    prime_valuation_neighborhood q (σ.n q + lift Δ) (Classical.epsilon (fun s : K => s ∈ (τ v).2) / v.2)
  have h_mem_1416 : ∀ x ∈ ν.supp, extend_with_witnesses x → ThetaTransformationLaw x.2 = τ (V x) →
      prime_valuation_neighborhood q (σ.n q + lift Δ) x.1.1 = x₀' (exists_surjective_residue_map_1 P σ.n x.1.1, x.1.2.2) := by
    intro x hx hg ht
    obtain ⟨hx1, hx2, hxw⟩ := h_loc_6406 x hx
    have hc0 : x.1.2.2 ≠ 0 := fun h0 => h_loc_13934 (h0 ▸ (hsupp _ hx1).2.2)
    have hz : x.1.1 * x.1.2.2 = x.2.1 * x.2.2.2 := by
      simp only [RationalShadowApproximation.differential_lie_comparison_sigma, Prod.mk.injEq] at hxw
      exact hxw.1
    have h_loc_12933 : (τ (V x)).2 = prime_valuation_neighborhood q (σ.n q + hom_congruence_of_trace_nondegenerate q m Δ x.2.2.2) (x.2.1 * x.2.2.2) := by
      rw [← ht]
    have eva_108 : ∃ s : K, s ∈ (τ (V x)).2 := ⟨x.2.1 * x.2.2.2, by rw [h_loc_12933]; simp [prime_valuation_neighborhood]⟩
    have hs := Classical.epsilon_spec eva_108
    set s := Classical.epsilon (fun s : K => s ∈ (τ (V x)).2) with h_arg_579
    rw [h_loc_12933] at hs
    have hs' : s - x.1.1 * x.1.2.2 ∈ valuation_subgroup q (σ.n q + hom_congruence_of_trace_nondegenerate q m Δ x.2.2.2) := by
      rw [hz]; exact hs
    have hm1 := mul_mem_valuation_subgroup q hs' (inv_ne_zero hc0)
    rw [valuation_exponent_inv_3] at hm1
    have hlv := nondegenerate_bound_with_error q m hΔ x.2.2.2
    have hmem : s / x.1.2.2 - x.1.1 ∈ valuation_subgroup q (σ.n q + lift Δ) := by
      have e : s / x.1.2.2 - x.1.1 = (s - x.1.1 * x.1.2.2) * (x.1.2.2)⁻¹ := by field_simp
      rw [e]
      refine valuation_subgroup_antitone q ?_ hm1
      have hg' : (Δ : ℤ) ≤ valuation_pow_degree_le_of_total_degree_le q x.2.2.2 - valuation_pow_degree_le_of_total_degree_le q x.1.2.2 := hg
      unfold lift
      omega
    show prime_valuation_neighborhood q (σ.n q + lift Δ) x.1.1 = prime_valuation_neighborhood q (σ.n q + lift Δ) (s / x.1.2.2)
    rw [neighborhood_eq_iff_sub_mem]
    have := neg_mem hmem
    rwa [neg_sub] at this
  have h_loc_13512 : height_error_constant ε κ₁ K₁ ≤
      μ.analytic_component_size (fun ω => prime_valuation_neighborhood q (σ.n q + lift Δ) ω.1 = x₀' (exists_surjective_residue_map_1 P σ.n ω.1, ω.2.2)) := by
    have e : κ₁ / 2 / 2 * Real.exp (-2 * epsilon_threshold ε K₁ / (κ₁ / 2)) = height_error_constant ε κ₁ K₁ := by
      unfold height_error_constant
      rw [show -2 * epsilon_threshold ε K₁ / (κ₁ / 2) = -4 * epsilon_threshold ε K₁ / κ₁ by field_simp; ring]
      ring
    rw [← e, ← FiniteRealSums.component_size_reindex μ σ.differential_lie_comparison_sigma hμ]
    exact hτ.trans (DedekindNumberRing_2.component_size_mono ν hν.1 fun x hx h => h_mem_1416 x hx h.1 h.2)
  set g : K → ℕ := fun c => #(σ.A'.filter fun a => prime_valuation_neighborhood q (σ.n q + lift Δ) a = x₀' (exists_surjective_residue_map_1 P σ.n a, c))
    with hg
  obtain ⟨c₀, hc₀, hmax⟩ := C.exists_max_image g hC
  refine ⟨fun r => x₀' (r, c₀), ?_⟩
  have h_loc_18314 : #((σ.A' ×ˢ B ×ˢ C).filter fun ω =>
      prime_valuation_neighborhood q (σ.n q + lift Δ) ω.1 = x₀' (exists_surjective_residue_map_1 P σ.n ω.1, ω.2.2)) = #B * ∑ c ∈ C, g c := by
    simp only [hg, Finset.card_filter, Finset.sum_product]
    have hb : ∀ a, (∑ _b ∈ B, ∑ c ∈ C, if prime_valuation_neighborhood q (σ.n q + lift Δ) a = x₀' (exists_surjective_residue_map_1 P σ.n a, c) then 1 else 0) =
        #B * ∑ c ∈ C, if prime_valuation_neighborhood q (σ.n q + lift Δ) a = x₀' (exists_surjective_residue_map_1 P σ.n a, c) then 1 else 0 :=
      fun a => by rw [Finset.sum_const, smul_eq_mul]
    simp only [hb]
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hsum : ∑ c ∈ C, g c ≤ #C * g c₀ := by
    calc ∑ c ∈ C, g c ≤ ∑ c ∈ C, g c₀ := Finset.sum_le_sum fun c hc => hmax c hc
      _ = #C * g c₀ := by rw [Finset.sum_const, smul_eq_mul]
  have h_loc_7596 : μ.analytic_component_size (fun ω => prime_valuation_neighborhood q (σ.n q + lift Δ) ω.1 = x₀' (exists_surjective_residue_map_1 P σ.n ω.1, ω.2.2)) =
      (#B * ∑ c ∈ C, g c : ℕ) / (#σ.A' * #B * #C : ℝ) := by
    rw [h_arg_11858, RationalShadowApproximation.exists_computable_theta_level, FiniteRealSums.component_size_eq_filter_ratio, Finset.card_product, Finset.card_product]
    convert congrArg (fun k : ℕ => (k : ℝ) / (#σ.A' * (#B * #C) : ℕ)) h_loc_18314 using 2
    · ring_nf
    · push_cast; ring_nf
  have h_loc_7619 : (0 : ℝ) < #σ.A' := by exact_mod_cast h_arg_2855.card_pos
  have h_loc_9729 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have h_loc_16043 : (0 : ℝ) < #C := by exact_mod_cast hC.card_pos
  have h1 := h_loc_13512.trans (le_of_eq h_loc_7596)
  rw [le_div_iff₀ (by positivity)] at h1
  have h_mem_1513 : ((#B * ∑ c ∈ C, g c : ℕ) : ℝ) ≤ #B * (#C * g c₀) := by
    have := Nat.mul_le_mul_left #B hsum
    exact_mod_cast this
  show height_error_constant ε κ₁ K₁ * #σ.A' ≤ (g c₀ : ℝ)
  have h2 : height_error_constant ε κ₁ K₁ * #σ.A' * (#B * #C) ≤ g c₀ * (#B * #C) := by nlinarith
  exact le_of_mul_le_mul_right h2 (by positivity)

end Corollaries_1.SumProduct_1.AdicSumProduct
