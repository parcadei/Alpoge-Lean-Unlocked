module
public import P.PeriodRelationIdeal_M99757

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial Filter Topology ContinuousIntegrals

private theorem siegel_subset_period_matrix_set {g : ℕ} :
    {τ : Matrix (Fin g) (Fin g) ℂ | Siegel_1 τ} ⊆ period_matrix_set g := by
  intro τ hτ
  have hT : τᵀ = τ := hτ.1
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [hT, Matrix.map_add _ Complex.add_im]
  exact hτ.2.add hτ.2

private theorem siegel_diagonal_i (g : ℕ) :
    Siegel_1 (Matrix.diagonal fun _ : Fin g => Complex.I) := by
  refine ⟨Matrix.isSymm_diagonal _, ?_⟩
  rw [Matrix.diagonal_map (by simp)]
  convert (Matrix.PosDef.one : (1 : Matrix (Fin g) (Fin g) ℝ).PosDef) using 1
  simp [Matrix.diagonal_one]

variable {g : ℕ} {σ : Type}

private theorem aeval_siegel_restrict (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (P : MvPolynomial σ ℚ) (τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ}) :
    aeval (R := ℚ) (fun s (τ' : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ}) => F s τ'.1) P τ =
      aeval (fun s => F s τ.1) P := by
  change (Pi.evalAlgHom ℚ (fun _ => ℂ) τ) (aeval _ P) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  rfl

private theorem mem_relation_ideal_iff_vanishes (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (P : MvPolynomial σ ℚ) :
    P ∈ functional_relation_ideal F ↔ ∀ τ, Siegel_1 τ → aeval (fun s => F s τ) P = 0 := by
  unfold functional_relation_ideal
  rw [RingHom.mem_ker]
  constructor
  · intro h τ hτ
    have := congrFun h ⟨τ, hτ⟩
    rwa [aeval_siegel_restrict] at this
  · intro h
    funext τ
    rw [aeval_siegel_restrict]
    exact h τ.1 τ.2

private theorem matrix_regularity_aeval (h_arg_5857 : complex_lattice_continuous_derivative_condition)
    {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, matrix_function_regularity (F s) ∧ ContinuousOn (F s) (period_matrix_set g))
    (P : MvPolynomial σ ℚ) :
    matrix_function_regularity (fun τ => aeval (fun s => F s τ) P) ∧
      ContinuousOn (fun τ => aeval (fun s => F s τ) P) (period_matrix_set g) := by
  simpa only [aeval_map_algebraMap] using h_arg_5857 g σ F hF (MvPolynomial.map (algebraMap ℚ ℂ) P)

private theorem relation_of_eventually_vanishing (h_arg_5857 : complex_lattice_continuous_derivative_condition)
    (hSI : siegel_vanishing_of_eventually_zero) {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, matrix_function_regularity (F s) ∧ ContinuousOn (F s) (period_matrix_set g))
    (P : MvPolynomial σ ℚ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_loc_6163 : Siegel_1 τ₀)
    (h : ∀ᶠ τ in 𝓝[{τ | Siegel_1 τ}] τ₀, aeval (fun s => F s τ) P = 0) :
    P ∈ functional_relation_ideal F :=
  (mem_relation_ideal_iff_vanishes F P).2 (hSI g _ (matrix_regularity_aeval h_arg_5857 hF P).1 τ₀ h_loc_6163 h)

private theorem exists_nonzero_of_not_mem_relation_ideal (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ)
    {P : MvPolynomial σ ℚ} (hP : P ∉ functional_relation_ideal F) :
    ∃ τ, Siegel_1 τ ∧ aeval (fun s => F s τ) P ≠ 0 := by
  by_contra h
  push Not at h
  exact hP ((mem_relation_ideal_iff_vanishes F P).2 h)

private theorem siegel_evaluation_relation (h_arg_5857 : complex_lattice_continuous_derivative_condition)
    {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, matrix_function_regularity (F s) ∧ ContinuousOn (F s) (period_matrix_set g))
    (P : MvPolynomial σ ℚ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_loc_6163 : Siegel_1 τ₀)
    (h : aeval (fun s => F s τ₀) P ≠ 0) :
    ∀ᶠ τ in 𝓝[{τ | Siegel_1 τ}] τ₀, aeval (fun s => F s τ) P ≠ 0 :=
  Filter.Tendsto.eventually_ne
    (((matrix_regularity_aeval h_arg_5857 hF P).2.mono siegel_subset_period_matrix_set) τ₀ h_loc_6163) h

private theorem functional_relation_ideal_is_prime (h_arg_5857 : complex_lattice_continuous_derivative_condition)
    (hSI : siegel_vanishing_of_eventually_zero) {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, matrix_function_regularity (F s) ∧ ContinuousOn (F s) (period_matrix_set g)) :
    (functional_relation_ideal F).IsPrime := by
  refine ⟨?_, fun {P Q} hPQ => ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial σ ℚ) ∈ functional_relation_ideal F := htop ▸ Submodule.mem_top
    have := (mem_relation_ideal_iff_vanishes F 1).1 h1 _ (siegel_diagonal_i g)
    simp at this
  · by_contra hcon
    push Not at hcon
    obtain ⟨hP, hQ⟩ := hcon
    obtain ⟨τ₀, h_loc_6163, h_monic_37⟩ := exists_nonzero_of_not_mem_relation_ideal F hQ
    refine hP (relation_of_eventually_vanishing h_arg_5857 hSI hF P h_loc_6163 ?_)
    filter_upwards [siegel_evaluation_relation h_arg_5857 hF Q h_loc_6163 h_monic_37, self_mem_nhdsWithin] with τ hτ h_mem_1138
    have := (mem_relation_ideal_iff_vanishes F (P * Q)).1 hPQ τ h_mem_1138
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_right hτ

private theorem eval_fraction_of_nonrelation (h_arg_5857 : complex_lattice_continuous_derivative_condition)
    (hSI : siegel_vanishing_of_eventually_zero) {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, matrix_function_regularity (F s) ∧ ContinuousOn (F s) (period_matrix_set g))
    (Q : MvPolynomial σ ℚ) (hQ : Q ∉ functional_relation_ideal F) (τ : Matrix (Fin g) (Fin g) ℂ)
    (hτ : Siegel_1 τ) :
    τ ∈ closure {τ' | Siegel_1 τ' ∧ aeval (fun s => F s τ') Q ≠ 0} := by
  by_contra nonvanishing_on_closed_ball_of_frequently
  rw [mem_closure_iff_nhds] at nonvanishing_on_closed_ball_of_frequently
  push Not at nonvanishing_on_closed_ball_of_frequently
  obtain ⟨t, ht, hempty⟩ := nonvanishing_on_closed_ball_of_frequently
  refine hQ (relation_of_eventually_vanishing h_arg_5857 hSI hF Q hτ ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ht, self_mem_nhdsWithin] with τ' h1 h2
  by_contra h3
  have : τ' ∈ t ∩ {τ' | Siegel_1 τ' ∧ aeval (fun s => F s τ') Q ≠ 0} := ⟨h1, h2, h3⟩
  rw [hempty] at this
  exact this

private theorem fraction_relation_of_prime [Finite σ] (h_arg_1705 : differential_continuity_hypothesis_1)
    {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, matrix_function_regularity (F s) ∧ ContinuousOn (F s) (period_matrix_set g))
    (hprime : (functional_relation_ideal F).IsPrime) (P Q : MvPolynomial σ ℚ)
    (hQ : Q ∉ functional_relation_ideal F)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ functional_relation_ideal F)
      (algebraMap (MvPolynomial σ ℚ ⧸ functional_relation_ideal F)
          (FractionRing (MvPolynomial σ ℚ ⧸ functional_relation_ideal F))
          (Ideal.Quotient.mk _ P) /
        algebraMap (MvPolynomial σ ℚ ⧸ functional_relation_ideal F)
          (FractionRing (MvPolynomial σ ℚ ⧸ functional_relation_ideal F))
          (Ideal.Quotient.mk _ Q))) :
    ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | Siegel_1 τ} ∧ ∀ τ, Siegel_1 τ →
      aeval (fun s => F s τ) Q * v τ = aeval (fun s => F s τ) P := by
  have := hprime
  set I := functional_relation_ideal F
  set K := FractionRing (MvPolynomial σ ℚ ⧸ I)
  set φ : MvPolynomial σ ℚ →+* K :=
    (algebraMap (MvPolynomial σ ℚ ⧸ I) K).comp (Ideal.Quotient.mk I) with hφ
  obtain ⟨p, projection_intertwines_matrix, hp⟩ := hint
  obtain ⟨p₀, hp₀⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective p
  obtain ⟨local_property_of_uniform_presentations, is_unit_of_matrix_base_change, -, h_monic_17⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic (Polynomial.mem_lifts p |>.2 ⟨p₀, hp₀⟩) projection_intertwines_matrix
  have hpL : local_property_of_uniform_presentations.eval₂ φ (φ P / φ Q) = 0 := by
    rw [← is_unit_of_matrix_base_change, Polynomial.eval₂_map] at hp
    exact hp
  have exists_det_difference_representation : ∀ R, φ R = 0 → R ∈ I := fun R hR => by
    rw [hφ, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff] at hR
    exact Ideal.Quotient.eq_zero_iff_mem.1 hR
  have h_ne_zero_467 : φ Q ≠ 0 := fun h => hQ (exists_det_difference_representation Q h)
  have hrel : (local_property_of_uniform_presentations.scaleRoots Q).eval P ∈ I := by
    apply exists_det_difference_representation
    rw [← Polynomial.eval₂_at_apply, ← mul_div_cancel₀ (φ P) h_ne_zero_467, Polynomial.scaleRoots_eval₂_mul,
      hpL, mul_zero]
  have scaled_root_bound : ∀ τ, Siegel_1 τ → aeval (fun s => F s τ) Q ≠ 0 →
      local_property_of_uniform_presentations.eval₂ (aeval (fun s => F s τ)).toRingHom
        (aeval (fun s => F s τ) P / aeval (fun s => F s τ) Q) = 0 := by
    intro τ hτ h_mem_426
    set ψ : MvPolynomial σ ℚ →+* ℂ := (aeval (fun s => F s τ)).toRingHom with hψ
    have h0 : ψ ((local_property_of_uniform_presentations.scaleRoots Q).eval P) = 0 := (mem_relation_ideal_iff_vanishes F _).1 hrel τ hτ
    have h_ne_zero_705 : ψ Q ≠ 0 := h_mem_426
    rw [← Polynomial.eval₂_at_apply, ← mul_div_cancel₀ (ψ P) h_ne_zero_705,
      Polynomial.scaleRoots_eval₂_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ h_ne_zero_705)
  obtain ⟨τ₀, h_loc_6163, h_monic_37⟩ := exists_nonzero_of_not_mem_relation_ideal F hQ
  obtain ⟨v, wed_100, h_loc_18550⟩ := h_arg_1705 g σ F hF (MvPolynomial.map (algebraMap ℚ ℂ) P)
    (MvPolynomial.map (algebraMap ℚ ℂ) Q) (local_property_of_uniform_presentations.map (MvPolynomial.map (algebraMap ℚ ℂ)))
    (h_monic_17.map _) ⟨τ₀, h_loc_6163, by rwa [aeval_map_algebraMap]⟩ (fun τ hτ h_mem_426 => by
      rw [aeval_map_algebraMap] at h_mem_426
      rw [Polynomial.map_map, Polynomial.eval_map, aeval_map_algebraMap, aeval_map_algebraMap]
      convert scaled_root_bound τ hτ h_mem_426 using 2
      ext <;> simp)
  refine ⟨v, wed_100, fun τ hτ => ?_⟩
  simpa only [aeval_map_algebraMap] using h_loc_18550 τ hτ

private theorem weighted_component_monomial {α R : Type} [CommSemiring R]
    (w : α → ℕ) (m : ℕ) (d : α →₀ ℕ) (c : R) :
    weightedHomogeneousComponent w m (monomial d c) =
      if Finsupp.weight w d = m then monomial d c else 0 := by
  classical
  ext d'
  rw [coeff_weightedHomogeneousComponent, apply_ite (fun p : MvPolynomial α R => p.coeff d')]
  by_cases hd : d = d' <;> split_ifs <;> simp_all [coeff_monomial]

private theorem weight_map_domain_2 {α β : Type} (ρ : α → β) (w : β → ℕ) (d : α →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain ρ d) = Finsupp.weight (w ∘ ρ) d := by
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index] <;> simp [add_mul]

private theorem map_weighted_component {α β : Type} (ρ : α → β) (w : α → ℕ)
    (w' : β → ℕ) (hw : ∀ a, w' (ρ a) = w a) (m : ℕ) (P : MvPolynomial α ℚ) :
    rename ρ (MvPolynomial.map (algebraMap ℚ ℂ) (weightedHomogeneousComponent w m P)) =
      weightedHomogeneousComponent w' m (rename ρ (MvPolynomial.map (algebraMap ℚ ℂ) P)) := by
  have hw' : w' ∘ ρ = w := funext hw
  refine MvPolynomial.induction_on' P (fun d c => ?_) (fun p q hp hq => ?_)
  · by_cases h : Finsupp.weight w d = m
    · simp [weighted_component_monomial, h, weight_map_domain_2, hw', rename_monomial,
        map_monomial]
    · simp [weighted_component_monomial, h, weight_map_domain_2, hw', rename_monomial,
        map_monomial]
  · simp only [map_add, hp, hq]

variable {M : ℕ}

private theorem matrix_family_empty (τ : Matrix (Fin g) (Fin g) ℂ)
    (s : Der_100 g M ⊕ (Frame g M ⊕ Empty)) :
    period_frame_coordinates M τ (Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim) s) =
      extended_frame_functions M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s τ := by
  rcases s with c | f | e
  · rfl
  · rfl
  · exact e.elim

private theorem weight_family_empty (s : Der_100 g M ⊕ (Frame g M ⊕ Empty)) :
    frame_index_degree g M (Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim) s) =
      frame_index_weight g M (Empty.elim : Empty → ℕ) s := by
  rcases s with c | f | e
  · rfl
  · rfl
  · exact e.elim

private theorem weighted_component_empty (h_loc_8291 : polynomial_filtration_condition_1) (hg : 1 ≤ g)
    (h2 : 2 ∣ M) (hM : 0 < M) (P : MvPolynomial (Der_100 g M ⊕ (Frame g M ⊕ Empty)) ℚ)
    (hP : P ∈ ContinuousIntegrals.period_relation_ideal M
      (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ)) (m : ℕ) :
    weightedHomogeneousComponent (frame_index_weight g M (Empty.elim : Empty → ℕ)) m P ∈
      ContinuousIntegrals.period_relation_ideal M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) := by
  have com_102 : ∀ τ (G : MvPolynomial (Der_100 g M ⊕ (Frame g M ⊕ Empty)) ℚ),
      aeval (period_frame_coordinates M τ) (rename (Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim))
          (MvPolynomial.map (algebraMap ℚ ℂ) G)) =
        aeval (fun s => extended_frame_functions M
          (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s τ) G := by
    intro τ G
    rw [aeval_rename, aeval_map_algebraMap,
      show period_frame_coordinates M τ ∘ Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim) = _ from
        funext (matrix_family_empty τ)]
  have hP' := (mem_relation_ideal_iff_vanishes _ P).1 hP
  refine (mem_relation_ideal_iff_vanishes _ _).2 fun τ hτ => ?_
  rw [← com_102, map_weighted_component _ _ _ weight_family_empty]
  exact h_loc_8291 g M hg h2 hM _ (fun τ' hτ' => by rw [com_102]; exact hP' τ' hτ') m τ hτ

private theorem matrix_function_relation_empty (h_loc_24413 : derivation_divergence_regularity)
    (s : Der_100 g M ⊕ (Frame g M ⊕ Empty)) :
    matrix_function_regularity (extended_frame_functions M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s) ∧
      ContinuousOn (extended_frame_functions M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s)
        (period_matrix_set g) := by
  rcases s with c | f | e
  · exact (h_loc_24413 g M).1 c
  · exact (h_loc_24413 g M).2 f
  · exact e.elim

private theorem polynomial_relation_of_siegel_vanishing {f : Frame g M}
    {q : Polynomial (MvPolynomial (Der_100 g M) ℚ)}
    (hq : ∀ τ, Siegel_1 τ →
      (q.map (aeval (R := ℚ) (theta_value_at_level M τ)).toRingHom).eval (derivation_divergence M τ f) = 0) :
    q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr (Sum.inl f))) ∈
      ContinuousIntegrals.period_relation_ideal M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) := by
  refine (mem_relation_ideal_iff_vanishes _ _).2 fun τ hτ => ?_
  have h := hq τ hτ
  rw [Polynomial.eval_map] at h
  change (aeval (fun s => extended_frame_functions M
    (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s τ)).toRingHom _ = 0
  rw [Polynomial.hom_eval₂]
  convert h using 2
  · ext <;> simp [extended_frame_functions]
  · simp [extended_frame_functions]

public theorem continuous_integral_relation : continuous_integral_condition_12 := by
  intro h_loc_18529 h_loc_8291 hSI h_loc_24413 h_arg_5857 h_arg_1705 g hg
  obtain ⟨M₀, h_loc_3537, h_arg_2237⟩ := h_loc_18529 g hg
  refine ⟨M₀ * 2, by positivity, fun M hM hdvd => ?_⟩
  have h_loc_6378 : M₀ ∣ M := dvd_of_mul_right_dvd hdvd
  have h_loc_24995 : 2 ∣ M := dvd_of_mul_left_dvd hdvd
  have hF := matrix_function_relation_empty (g := g) (M := M) h_loc_24413
  have hprime := functional_relation_ideal_is_prime h_arg_5857 hSI hF
  refine ⟨hprime, fun P hP m => weighted_component_empty h_loc_8291 (by omega) h_loc_24995 hM P hP m,
    ?_, fun s => (hF s).2.mono siegel_subset_period_matrix_set,
    fun Q hQ τ hτ => eval_fraction_of_nonrelation h_arg_5857 hSI hF Q hQ τ hτ,
    fun P Q hQ hint => fraction_relation_of_prime h_arg_1705 hF hprime P Q hQ hint⟩
  rintro (f | e)
  · obtain ⟨q, hqm, -, hq⟩ := h_arg_2237 M hM h_loc_6378 f
    exact ⟨q, hqm, polynomial_relation_of_siegel_vanishing hq⟩
  · exact e.elim

end w_arith.AbelianHeights_1
