module
public import P.AnalyticMatrixBoundTransfer_M01925

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial Filter Asymptotics Topology

variable {g : ℕ}

def period_coordinate_locus (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : Der_100 g M) :
    Set (Fin g → ℂ) :=
  {z | the_102 M τ z b ≠ 0}

def theta_coordinate_function (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b c : Der_100 g M) :
    period_coordinate_locus M τ b → ℂ :=
  fun z => the_102 M τ z c / the_102 M τ z b

def period_function_algebra (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : Der_100 g M) :
    Subalgebra ℂ (period_coordinate_locus M τ b → ℂ) :=
  Algebra.adjoin ℂ (Set.range (theta_coordinate_function M τ b))

def period_point_ideal (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : Der_100 g M)
    (z₀ : period_coordinate_locus M τ b) : Ideal (period_function_algebra M τ b) :=
  RingHom.ker ((Pi.evalRingHom (fun _ : period_coordinate_locus M τ b => ℂ) z₀).comp
    (period_function_algebra M τ b).val.toRingHom)

instance period_coordinate_ideal_prime (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (b : Der_100 g M) (z₀ : period_coordinate_locus M τ b) : (period_point_ideal M τ b z₀).IsPrime :=
  RingHom.ker_isPrime _

abbrev local_rank_chart (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : Der_100 g M)
    (z₀ : period_coordinate_locus M τ b) : Type :=
  Localization.AtPrime (period_point_ideal M τ b z₀)

def period_coordinate_function (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : Der_100 g M)
    (z₀ : period_coordinate_locus M τ b) (I : Fin g → Der_100 g M) (j : Fin g) :
    period_function_algebra M τ b :=
  ⟨theta_coordinate_function M τ b (I j), Algebra.subset_adjoin ⟨I j, rfl⟩⟩ -
    algebraMap ℂ (period_function_algebra M τ b) (theta_coordinate_function M τ b (I j) z₀)

def derivation_rank_coordinate (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : Der_100 g M)
    (I : Fin g → Der_100 g M) (z : Fin g → ℂ) : ℂ :=
  (Matrix.of fun j k : Fin g => fderiv ℂ
    (fun w => the_102 M τ w (I j) / the_102 M τ w b) z (Pi.single k 1)).det

def theta_ratio_derivative_polynomial : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ (b c : Der_100 g M) (k : Fin g),
      ∃ P : MvPolynomial (Der_100 g M) ℂ, ∀ z, the_102 M τ z b ≠ 0 →
        fderiv ℂ (fun w => the_102 M τ w c / the_102 M τ w b) z (Pi.single k 1) =
          eval (fun a => the_102 M τ z a / the_102 M τ z b) P

def period_function_algebra_trdeg_bound : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ b : Der_100 g M,
      Algebra.trdeg ℂ (period_function_algebra M τ b) ≤ Fintype.card (Fin g)

def period_coordinate_rank_condition (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : Der_100 g M)
    (z₀ : period_coordinate_locus M τ b) (I : Fin g → Der_100 g M) : Prop :=
  IsLocalRing.maximalIdeal (local_rank_chart M τ b z₀) =
    Ideal.span (Set.range fun j => algebraMap (period_function_algebra M τ b) (local_rank_chart M τ b z₀)
      (period_coordinate_function M τ b z₀ I j))

def period_coordinate_rank_of_nonvanishing : Prop :=
  theta_ratio_derivative_polynomial → period_function_algebra_trdeg_bound →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ (b : Der_100 g M)
        (z₀ : period_coordinate_locus M τ b) (I : Fin g → Der_100 g M),
        derivation_rank_coordinate M τ b I z₀ ≠ 0 → period_coordinate_rank_condition M τ b z₀ I

def period_locus_analytic_condition (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : Der_100 g M)
    (z₀ : period_coordinate_locus M τ b) : Prop :=
  (∀ (k : ℕ) (a : period_function_algebra M τ b),
    (fun z : period_coordinate_locus M τ b => (a : period_coordinate_locus M τ b → ℂ) z) =O[𝓝 z₀]
      (fun z : period_coordinate_locus M τ b => ‖(z : Fin g → ℂ) - z₀‖ ^ k) →
    algebraMap (period_function_algebra M τ b) (local_rank_chart M τ b z₀) a ∈
      IsLocalRing.maximalIdeal (local_rank_chart M τ b z₀) ^ k) ∧
  ∀ H : (Fin g → ℂ) → ℂ, AnalyticAt ℂ H z₀ → ∀ k : ℕ, ∃ a : period_function_algebra M τ b,
    (fun z : period_coordinate_locus M τ b => H z - (a : period_coordinate_locus M τ b → ℂ) z) =O[𝓝 z₀]
      (fun z : period_coordinate_locus M τ b => ‖(z : Fin g → ℂ) - z₀‖ ^ k)

def period_locus_analytic_of_rank : Prop :=
  matrix_function_bound_1 → ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ →
    ∀ (b : Der_100 g M) (z₀ : period_coordinate_locus M τ b) (I : Fin g → Der_100 g M),
      derivation_rank_coordinate M τ b I z₀ ≠ 0 → period_coordinate_rank_condition M τ b z₀ I →
        period_locus_analytic_condition M τ b z₀

def period_locus_local_condition (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : Der_100 g M)
    (z₀ : period_coordinate_locus M τ b) : Prop :=
  ∀ s t : period_function_algebra M τ b,
    (∃ H : (Fin g → ℂ) → ℂ, AnalyticAt ℂ H z₀ ∧
      ∀ᶠ z in 𝓝 z₀, (s : period_coordinate_locus M τ b → ℂ) z = (t : period_coordinate_locus M τ b → ℂ) z * H z) →
    ∃ u v : period_function_algebra M τ b, (u : period_coordinate_locus M τ b → ℂ) z₀ ≠ 0 ∧ s * u = t * v

def period_locus_local_of_analytic : Prop :=
  matrix_function_bound_1 → ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ →
    ∀ (b : Der_100 g M) (z₀ : period_coordinate_locus M τ b),
      period_locus_analytic_condition M τ b z₀ → period_locus_local_condition M τ b z₀

def analytic_field_condition_of_local_period_loci : Prop :=
  matrix_function_bound_1 → algebraic_linear_relation_condition →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ (b : Der_100 g M)
        (z₀ : period_coordinate_locus M τ b), period_locus_local_condition M τ b z₀) →
    analytic_number_field_condition_3

end w_arith.AbelianHeights_1
