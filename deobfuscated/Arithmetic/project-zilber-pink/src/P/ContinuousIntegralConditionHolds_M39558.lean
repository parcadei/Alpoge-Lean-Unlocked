module
public import P.PeriodRelationIdeal_M99757
public import P.ThetaCharacteristicExpansion_M51412

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial Filter Topology

namespace PolynomialChangeOfVariables_1

variable {g : ℕ}

theorem fourier_expansion_divergence {M : ℕ} (hM : 0 < M) (f : Frame g M) :
    ∃ e, has_fourier_expansion_2 (2 * M ^ 2) e (fun τ => derivation_divergence M τ f) := by
  have hentry : ∀ s t : Option (upper_triangular_indices g), ∃ e, has_fourier_expansion_2 (2 * M ^ 2) e
      (fun τ => (Matrix.of fun s t : Option (upper_triangular_indices g) =>
        t.elim (theta_value_at_level M τ (f s)) fun p => period_upper_entry M τ (f s) p) s t) := by
    intro s t
    cases t with
    | none => simpa using theta_value_has_fourier_expansion hM (f s)
    | some p => simpa using fourier_expansion_period_entry hM (f s) p
  have h := fourier_expansion_finset_sum (L := 2 * M ^ 2)
    (Finset.univ : Finset (Equiv.Perm (Option (upper_triangular_indices g))))
    (F := fun σ τ => ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i, (Matrix.of fun s t : Option (upper_triangular_indices g) =>
        t.elim (theta_value_at_level M τ (f s)) fun p => period_upper_entry M τ (f s) p) (σ i) i)
    (fun σ _ => has_fourier_expansion_const_mul (isAlgebraic_intCast _)
      (has_fourier_expansion_prod_1 Finset.univ (fun i _ => hentry (σ i) i)))
  simpa only [derivation_divergence, Matrix.det_apply'] using h

theorem fourier_expansion_frame_monomial {M : ℕ} (hM : 0 < M) (m : Der_100 g M ⊕ Frame g M →₀ ℕ) :
    ∃ e, has_fourier_expansion_2 (2 * M ^ 2) e
      (fun τ => aeval (period_frame_coordinates M τ) (monomial m (1 : ℂ))) := by
  have hgen : ∀ s : Der_100 g M ⊕ Frame g M,
      ∃ e, has_fourier_expansion_2 (2 * M ^ 2) e (fun τ => period_frame_coordinates M τ s) := by
    intro s
    cases s with
    | inl c => exact theta_value_has_fourier_expansion hM c
    | inr f => exact fourier_expansion_divergence hM f
  have h := has_fourier_expansion_prod_1 (L := 2 * M ^ 2) m.support
    (F := fun s τ => ∏ _k ∈ Finset.range (m s), period_frame_coordinates M τ s)
    (fun s _ => has_fourier_expansion_prod_1 _ (fun _ _ => hgen s))
  simpa [aeval_monomial, Finsupp.prod, Finset.prod_const, Finset.card_range] using h

end PolynomialChangeOfVariables_1

open PolynomialChangeOfVariables_1

theorem continuous_integral_condition_holds_1 : exists_period_frame_fourier_expansion := by
  intro g M hM
  refine ⟨2 * M ^ 2, by positivity, ?_⟩
  choose ψ hψ using fun m => fourier_expansion_frame_monomial (g := g) hM m
  let Φ := (basisMonomials (Der_100 g M ⊕ Frame g M) ℂ).constr ℂ ψ
  have h_loc_15185 : ∀ u a, Φ (monomial u a) = a • ψ u := by
    intro u a
    have : monomial u a = a • (basisMonomials (Der_100 g M ⊕ Frame g M) ℂ) u := by
      rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
    rw [this, map_smul, Module.Basis.constr_basis]
  have key : ∀ G : MvPolynomial (Der_100 g M ⊕ Frame g M) ℂ,
      (∀ T, Φ G T ≠ 0 → admissible_fourier_index T) ∧ ∀ τ, Siegel_1 τ →
        Summable (fun T => ‖Φ G T * fourier_term (2 * M ^ 2) T τ‖) ∧
        HasSum (fun T => Φ G T * fourier_term (2 * M ^ 2) T τ)
          (aeval (period_frame_coordinates M τ) G) := by
    intro G
    induction G using MvPolynomial.induction_on' with
    | monomial u a =>
      obtain ⟨h1, -, h3⟩ := hψ u
      refine ⟨fun T hT => h1 T ?_, fun τ hτ => ?_⟩
      · intro h0
        apply hT
        rw [h_loc_15185, Pi.smul_apply, h0, smul_zero]
      · obtain ⟨hs, hh⟩ := h3 τ hτ
        have e1 : aeval (period_frame_coordinates M τ) (monomial u a) =
            a * aeval (period_frame_coordinates M τ) (monomial u (1 : ℂ)) := by
          simp only [aeval_monomial, map_one, one_mul, Algebra.algebraMap_self, RingHom.id_apply]
        rw [h_loc_15185, e1]
        refine ⟨?_, ?_⟩
        · simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc, norm_mul] using hs.mul_left ‖a‖
        · simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hh.mul_left a
    | add p q hp hq =>
      refine ⟨fun T hT => ?_, fun τ hτ => ?_⟩
      · rw [map_add, Pi.add_apply] at hT
        by_cases h : Φ p T = 0
        · rw [h, zero_add] at hT
          exact hq.1 T hT
        · exact hp.1 T h
      · obtain ⟨hs1, h_le_3732⟩ := hp.2 τ hτ
        obtain ⟨det_eq_weight_two_minor, h_loc_110⟩ := hq.2 τ hτ
        rw [map_add, map_add]
        refine ⟨?_, ?_⟩
        · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun T => ?_) (hs1.add det_eq_weight_two_minor)
          simp only [Pi.add_apply, add_mul]
          exact norm_add_le _ _
        · simpa only [Pi.add_apply, add_mul] using h_le_3732.add h_loc_110
  refine ⟨Φ, fun G T hT => (key G).1 T hT, fun G τ hτ => ((key G).2 τ hτ).2, fun m T => ?_,
    fun G hG => ?_⟩
  · rw [h_loc_15185, one_smul]
    exact (hψ m).2.1 T
  · refine fourier_coefficients_vanish (L := 2 * M ^ 2) (by positivity) _
      (fun τ hτ => ((key G).2 τ hτ).1) (fun τ hτ => ?_)
    simpa only [hG τ hτ] using ((key G).2 τ hτ).2

end w_arith.AbelianHeights_1
