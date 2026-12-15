module
public import P.ExistsSubstitutionDifference_M31310
public import P.ExistsLiftOfKerLe_M98438

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

theorem WeightedGenerators.cone_condition_of_prime_windows (P : WeightedGenerators g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) : ∃ v : P.η → ℂ, ∀ (G : MvPolynomial P.sta_100 ℤ) (F : polynomial_index_space_1 g),
      aeval P.standard_monomial G = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F → ∀ x : complex_coordinate_domain g, x.1 none = 1 →
        matrix_of_coordinates x.1 = τ → aeval (Sum.elim (theta_value_at_level M τ) v) G = F.1 x := by
  classical
  have hC : ∀ {σ S : Type} [CommRing S] (f f' : MvPolynomial σ ℤ →+* S) (n : ℤ), f (C n) = f' (C n) :=
    fun f f' n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n
  obtain ⟨x₀, h_arg_10531, h_arg_9899⟩ := exists_siegel_lift_with_value hτ 1
  let j := algebraMap (polynomial_index_space_1 g) (relative_polynomial g)
  have hj : Function.Injective j := IsFractionRing.injective (polynomial_index_space_1 g) (relative_polynomial g)
  let ι : MvPolynomial P.sta_100 ℤ ⧸ P.valuation_approximation_of_dedekind →+* relative_polynomial g :=
    Ideal.Quotient.lift P.valuation_approximation_of_dedekind (aeval P.standard_monomial).toRingHom fun a ha => ha
  have hι : Function.Injective ι := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have h_loc_4042 : ∀ G, ι (Ideal.Quotient.mk P.valuation_approximation_of_dedekind G) = aeval P.standard_monomial G := fun G => rfl
  let e : polynomial_index_space_1 g ≃+* j.range :=
    RingEquiv.ofBijective j.rangeRestrict
      ⟨fun a b h => hj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  let A : Subring (MvPolynomial P.sta_100 ℤ ⧸ P.valuation_approximation_of_dedekind) := j.range.comap ι
  let φ : A →+* ℂ := (w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 x₀).toRingHom.comp
    (e.symm.toRingHom.comp ((ι.comp A.subtype).codRestrict j.range fun a => a.2))
  have hφ : ∀ (r : A) (F : polynomial_index_space_1 g), ι r = j F → φ r = F.1 x₀ := by
    intro r F h
    have he : e.symm ⟨ι r, r.2⟩ = F := e.symm_apply_eq.mpr (Subtype.ext h)
    change w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 x₀ (e.symm ⟨ι r, r.2⟩) = F.1 x₀
    rw [he]
    rfl
  have mem_regular_away_iff : ∀ a, Ideal.Quotient.mk P.valuation_approximation_of_dedekind (X (Sum.inl a)) ∈ A := fun a =>
    ⟨theta_constant M a, by simp [h_loc_4042, WeightedGenerators.standard_monomial, relative_polynomial_of_rank, j]⟩
  let h_loc_22480 : MvPolynomial (Der_100 g M) ℤ →+* A :=
    eval₂Hom (Int.castRingHom A) fun a => ⟨_, mem_regular_away_iff a⟩
  have h_loc_5377 : ι.comp ((algebraMap A (MvPolynomial P.sta_100 ℤ ⧸ P.valuation_approximation_of_dedekind)).comp h_loc_22480) =
      eval₂Hom (Int.castRingHom (relative_polynomial g)) (relative_polynomial_of_rank M) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun a => ?_)
    · exact hC _ _ n
    · simp only [RingHom.comp_apply, h_loc_22480, eval₂Hom_X']
      exact (h_loc_4042 (X (Sum.inl a))).trans (by simp [WeightedGenerators.standard_monomial])
  have hX : ∀ i, Ideal.Quotient.mk P.valuation_approximation_of_dedekind (X i) ∈
      integralClosure A (MvPolynomial P.sta_100 ℤ ⧸ P.valuation_approximation_of_dedekind) := by
    rintro (a | y)
    · exact (integralClosure A _).algebraMap_mem ⟨_, mem_regular_away_iff a⟩
    · obtain ⟨q, hq, tan_101⟩ := P.integral y
      refine ⟨q.map h_loc_22480, hq.map h_loc_22480, hι ?_⟩
      rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, h_loc_5377, map_zero, h_loc_4042]
      simpa [WeightedGenerators.standard_monomial] using tan_101
  have : Algebra.IsIntegral A (MvPolynomial P.sta_100 ℤ ⧸ P.valuation_approximation_of_dedekind) := by
    refine ⟨fun r => ?_⟩
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    change Ideal.Quotient.mk P.valuation_approximation_of_dedekind G ∈ integralClosure A _
    induction G using MvPolynomial.induction_on with
    | C n =>
      rw [show Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C n) = (n : MvPolynomial P.sta_100 ℤ ⧸ P.valuation_approximation_of_dedekind) from
        eq_intCast ((Ideal.Quotient.mk P.valuation_approximation_of_dedekind).comp C) n]
      exact intCast_mem _ n
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (hX i)
  obtain ⟨ψ, hψ⟩ := w_arith.AnalyticHypotheses.exists_lift_of_ker_le
    (B := MvPolynomial P.sta_100 ℤ ⧸ P.valuation_approximation_of_dedekind) φ (by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    rw [show a = 0 from Subtype.ext ha, map_zero])
  refine ⟨fun y => ψ (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (X (Sum.inr y))), ?_⟩
  intro G F h_loc_23403 x hx1 h_loc_24550
  have hx : x = x₀ := by
    refine Subtype.ext (funext fun o => ?_)
    rcases o with _ | p
    · exact hx1.trans h_arg_9899.symm
    · exact congrFun (symmetric_matrix_of_upper_injective (h_loc_24550.trans h_arg_10531.symm)) p
  subst hx
  have h_loc_23242 : ∀ r : A, ψ r = φ r := fun r => RingHom.congr_fun hψ r
  have key : (aeval (Sum.elim (theta_value_at_level M τ) fun y =>
      ψ (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (X (Sum.inr y))))).toRingHom =
      ψ.comp (Ideal.Quotient.mk P.valuation_approximation_of_dedekind) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
    · exact hC _ _ n
    · rcases i with a | y
      · have h := h_loc_23242 ⟨_, mem_regular_away_iff a⟩
        rw [hφ _ (theta_constant M a) (by simp [h_loc_4042, WeightedGenerators.standard_monomial, relative_polynomial_of_rank, j]),
          theta_coordinate_apply, hx1, h_loc_24550, one_mul] at h
        simpa using h.symm
      · simp
  have hmem : Ideal.Quotient.mk P.valuation_approximation_of_dedekind G ∈ A := ⟨F, by rw [h_loc_4042, h_loc_23403]⟩
  exact (RingHom.congr_fun key G).trans ((h_loc_23242 ⟨_, hmem⟩).trans (hφ _ F (by rw [h_loc_4042, h_loc_23403])))

end w_arith.AbelianHeights_1
