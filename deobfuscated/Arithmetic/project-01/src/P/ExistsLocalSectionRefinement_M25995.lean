module
public import P.DegreeAndCoeffLePow_M20771
public import P.Cone_M69962

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 Fintype

variable {g M s : ℕ} (T : FramedConeData g M) (f : Fin s → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (Δ : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (hf : ∀ j, ∃ d, (f j).IsWeightedHomogeneous T.cone.weighted_norm_mul_le d)
  (hq : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f))
  (h_mem_1469 : ∀ α i, T.cone.eqn α i ∈ Set.range f)
  (hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ α)
  (h_loc_8800 : ∀ α, (Matrix.of fun i j : T.cone.bound α =>
    pderiv (j : T.cone.θ ⊕ T.cone.η) (T.cone.eqn α i)).det ∣ Δ α)
  (hlo_136 : ∀ α j, Δ α * f j ∈ Ideal.span (Set.range (T.cone.eqn α)))

theorem degree_growth_of_factorial_scaling
    (h_exists_135 : ∀ F ∈ T.cone.I, ∃ a : ℕ, s.factorial ^ a • F ∈ Ideal.span (Set.range f))
    (hn : ∀ α, ∃ n a : ℕ, n ∣ s.factorial ^ a ∧ T.cone.Δ α = n • Δ α) {e b p₀ : ℕ} (hs : s ≤ p₀)
    (h : T.cone.polynomial_degree_growth_condition g e b fun _ => p₀) :
    (polynomial_cone T f Δ hf hq h_mem_1469 hΔ h_loc_8800 hlo_136).polynomial_degree_growth_condition g e b fun _ => p₀ := by
  intro d p _ hp x hx
  have hps : ¬ p ∣ s.factorial := fun hdvd =>
    absurd ((Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp hdvd) (not_le.mpr (hs.trans_lt hp))
  have h_loc_7363 : ∀ (S : Type) [CommRing S] [Algebra (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) S]
      (y : Ari_102.Pri_101.PolynomialElimination_2.WittCoordinateLift p (T.cone.θ ⊕ T.cone.η) S),
      (polynomial_cone T f Δ hf hq h_mem_1469 hΔ h_loc_8800 hlo_136).DifferentialGenericPoint y → T.cone.DifferentialGenericPoint y := by
    intro S _ _ y ⟨hy, α, hα⟩
    refine ⟨fun F hF => ?_, α, ?_⟩
    · obtain ⟨a, ha⟩ := h_exists_135 F hF
      refine ExplicitInequalities_1.witt_lift_ideal_vanishing (N := s.factorial) (n := a) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) hps hy ?_
      show (s.factorial : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) ^ a * F ∈ Ideal.span (Set.range f)
      rwa [← Nat.cast_pow, ← nsmul_eq_mul]
    · obtain ⟨n, a, hna, he⟩ := hn α
      have hpn : ¬ p ∣ n := fun hdvd =>
        hps ((Nat.Prime.prime (Fact.out : p.Prime)).dvd_of_dvd_pow (hdvd.trans hna))
      have hu := (ExplicitInequalities_1.is_unit_witt_nat_cast_of_not_dvd (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) S hpn).map
        (WittVector.constantCoeff (p := p) (R := S))
      rw [he, nsmul_eq_mul, map_mul, map_natCast, ← WittVector.constantCoeff_apply, map_mul]
      rw [← WittVector.constantCoeff_apply] at hα
      exact hu.mul hα
  obtain ⟨P, exists_weighted_homogeneous_monic_relation, eva_108, h_loc_11455⟩ := h d p hp x fun j => h_loc_7363 _ _ (hx j)
  exact ⟨P, exists_weighted_homogeneous_monic_relation, eva_108, fun S _ _ y hy => h_loc_11455 S y (h_loc_7363 S y hy)⟩

theorem exi_100 : weighted_polynomial_condition := by
  intro g M s T e b p₀ hT hs h
  obtain ⟨f, hf, h_exists_135, hqb, hch⟩ := hT.exists_curve_derivation_bound
  have h_loc_9530 := fun α => (hch α).2
  choose n Δ hna h_loc_2170 h_loc_12244 h_loc_8800 hlo_136 using h_loc_9530
  have hq : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f) :=
    fun y => (hqb y).imp fun _ h => ⟨h.1, h.2.2⟩
  have hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ α :=
    fun α => ⟨n α, (hna α).elim fun a ha => ne_zero_of_dvd_ne_zero
      (pow_ne_zero a (Nat.factorial_ne_zero s)) ha, h_loc_2170 α⟩
  exact ⟨polynomial_cone T f Δ (fun j => (hf j).2.2) hq (fun α => (hch α).1) hΔ h_loc_8800 hlo_136,
    lattice_theta_function_of_mem_ideal T f Δ _ hq _ hΔ h_loc_8800 hlo_136 fun j => (hf j).1,
    exists_monic_bounded_relation T f Δ _ hq _ hΔ h_loc_8800 hlo_136 hT (fun j => (hf j).2.1) h_loc_12244 hqb,
    degree_growth_of_factorial_scaling T f Δ _ hq _ hΔ h_loc_8800 hlo_136 h_exists_135
      (fun α => (hna α).elim fun a ha => ⟨n α, a, ha, h_loc_2170 α⟩) hs h⟩

end w_arith.AbelianHeights_1.PolynomialRelations_11
