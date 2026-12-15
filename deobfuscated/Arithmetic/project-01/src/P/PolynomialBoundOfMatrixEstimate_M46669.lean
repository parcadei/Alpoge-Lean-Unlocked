module
public import P.DerivationRankConditions_M93282
public import P.ExistsIntegrallyClosedPolynomialQuotie_M05803

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.dedekind_fiber

open MvPolynomial

variable {g M : ℕ} {ε : Type}

def functional_relation_ideal {σ : Type} (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial σ ℚ) :=
  RingHom.ker (aeval (R := ℚ) fun s (τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ}) => F s τ.1)

def extended_frame_functions (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Der_100 g M ⊕ (Frame g M ⊕ ε) → Matrix (Fin g) (Fin g) ℂ → ℂ :=
  Sum.elim (fun c τ => theta_value_at_level M τ c) (Sum.elim (fun f τ => derivation_divergence M τ f) E)

def frame_index_weight (g M : ℕ) (h_mem_747 : ε → ℕ) : Der_100 g M ⊕ (Frame g M ⊕ ε) → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => matrix_size_bound_3 g) h_mem_747)

abbrev period_relation_ideal (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial (Der_100 g M ⊕ (Frame g M ⊕ ε)) ℚ) :=
  functional_relation_ideal (extended_frame_functions M E)

abbrev matrix_function_family (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) : Type :=
  MvPolynomial (Der_100 g M ⊕ (Frame g M ⊕ ε)) ℚ ⧸ period_relation_ideal M E

def matrix_function_bound_1 (g M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (h_mem_747 : ε → ℕ) : Prop :=
  ∃ _ : (period_relation_ideal M E).IsPrime,
    (∀ P ∈ period_relation_ideal M E, ∀ m,
      weightedHomogeneousComponent (frame_index_weight g M h_mem_747) m P ∈ period_relation_ideal M E) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (Der_100 g M) ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ period_relation_ideal M E) ∧
    (∀ s, ContinuousOn (extended_frame_functions M E s) {τ | Siegel_1 τ}) ∧
    (∀ Q ∉ period_relation_ideal M E, ∀ τ, Siegel_1 τ →
      τ ∈ closure {τ' | Siegel_1 τ' ∧ aeval (fun s => extended_frame_functions M E s τ') Q ≠ 0}) ∧
    ∀ P Q : MvPolynomial (Der_100 g M ⊕ (Frame g M ⊕ ε)) ℚ,
      Q ∉ period_relation_ideal M E →
      IsIntegral (matrix_function_family M E)
        (algebraMap (matrix_function_family M E) (FractionRing (matrix_function_family M E))
            (Ideal.Quotient.mk _ P) /
          algebraMap (matrix_function_family M E) (FractionRing (matrix_function_family M E))
            (Ideal.Quotient.mk _ Q)) →
      ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | Siegel_1 τ} ∧ ∀ τ, Siegel_1 τ →
        aeval (fun s => extended_frame_functions M E s τ) Q * v τ =
          aeval (fun s => extended_frame_functions M E s τ) P

def integral_period_condition (g M : ℕ) : Prop :=
  ∃ (η : Type) (_ : Fintype η) (_ : DecidableEq η) (wt : η → ℕ)
    (I : Ideal (MvPolynomial (Der_100 g M ⊕ η) ℤ))
    (W : Frame g M → MvPolynomial (Der_100 g M ⊕ η) ℤ)
    (value : η → Matrix (Fin g) (Fin g) ℂ → ℂ) (c : ℂ), c ≠ 0 ∧ I.IsPrime ∧
    (∀ G ∈ I, ∀ m, weightedHomogeneousComponent (Sum.elim (fun _ => 1) wt) m G ∈ I) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (Der_100 g M) ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ I) ∧
    (∀ f, (W f).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) (matrix_size_bound_3 g)) ∧
    (∀ G, G ∈ I ↔ ∀ τ, Siegel_1 τ →
      aeval (Sum.elim (fun a => theta_value_at_level M τ a) fun y => value y τ) G = 0) ∧
    (∀ τ, Siegel_1 τ → ∀ f,
      aeval (Sum.elim (fun a => theta_value_at_level M τ a) fun y => value y τ) (W f) =
        c * derivation_divergence M τ f) ∧
    IsIntegrallyClosed
      (MvPolynomial (Der_100 g M ⊕ η) ℚ ⧸ Ideal.map (map (Int.castRingHom ℚ)) I)

def level_integral_condition (g M : ℕ) : Prop :=
  ∃ (η : Type) (_ : Fintype η) (_ : DecidableEq η) (wt : η → ℕ)
    (J : Ideal (MvPolynomial (Der_100 g M ⊕ η) ℚ)) (polynomial_of_index : Frame g M → η)
    (value : η → Matrix (Fin g) (Fin g) ℂ → ℂ), J.IsPrime ∧
    (∀ G ∈ J, ∀ m, weightedHomogeneousComponent (Sum.elim (fun _ => 1) wt) m G ∈ J) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (Der_100 g M) ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ J) ∧
    (∀ f, wt (polynomial_of_index f) = matrix_size_bound_3 g) ∧
    (∀ G, G ∈ J ↔ ∀ τ, Siegel_1 τ →
      aeval (Sum.elim (fun a => theta_value_at_level M τ a) fun y => value y τ) G = 0) ∧
    (∀ τ, Siegel_1 τ → ∀ f, value (polynomial_of_index f) τ = derivation_divergence M τ f) ∧
    IsIntegrallyClosed (MvPolynomial (Der_100 g M ⊕ η) ℚ ⧸ J)

def continuous_integral_condition_7 : Prop :=
  exists_integrally_closed_polynomial_quotient_1 → ∀ (g M : ℕ) (ε : Type) [Finite ε]
    (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (h_mem_747 : ε → ℕ), matrix_function_bound_1 g M E h_mem_747 →
    level_integral_condition g M

def continuous_integral_condition_1 : Prop :=
  ∀ g M : ℕ, level_integral_condition g M → integral_period_condition g M

theorem polynomial_bound_of_matrix_estimate (h₁ : continuous_integral_condition_7) (h₂ : continuous_integral_condition_1)
    (hN : exists_integrally_closed_polynomial_quotient_1) (g M : ℕ) (ε : Type) [Finite ε]
    (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (h_mem_747 : ε → ℕ) (hA : matrix_function_bound_1 g M E h_mem_747) :
    integral_period_condition g M :=
  h₂ g M (h₁ hN g M ε E h_mem_747 hA)

end w_arith.AbelianHeights_1.dedekind_fiber
