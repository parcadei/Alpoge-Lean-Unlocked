module
public import P.UltrafilterBoxFamily_M11172
public import P.ExistsIntegralTraceDenominator_M82638

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.growth_duality_lift
open Module MvPolynomial number_field_extension_of_intermediate

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ}
  {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def exists_independent_subfamily_span_eq {n g : ℕ} (s : Fin n → Fin g) (j : Fin n) (a : Fin g) : k := if a = s j then 1 else 0

theorem dual_family_sum_eq_delta {n g : ℕ} (s : Fin n → Fin g) (e : Fin n → Fin g → k)
    (he : ∀ i j, e i (s j) = if i = j then 1 else 0) (j m : Fin n) :
    ∑ a, exists_independent_subfamily_span_eq s j a * e m a = if j = m then 1 else 0 := by
  simp only [exists_independent_subfamily_span_eq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, he m j]
  exact if_congr eq_comm rfl rfl

def eva_106 (Φ : ω.GeneratingPointData o ξ) (y : Fin Φ.n → K) : K :=
  (Matrix.of fun m t => Φ.D t (y m) / y m).det

def gen_100 (Φ : ω.GeneratingPointData o ξ) (lam : Fin Φ.n → Fin ω.g → k) (q : K)
    (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)) : Prop :=
  ∀ b β, ξ b ≠ 0 → (∀ l ∈ ω.Λ b, β l = false) →
    q = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, augmented_coordinate_array ω lam ξ b β (J m) (τ m)) *
      eva_106 Φ (fun m => derivation_minor_term ξ b β (u₀ b β) (τ m))

theorem generating_point_successor [CharZero k] (hρ : Homogeneous_1 ρ) (Φ : ω.GeneratingPointData o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (homogeneous_pred : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0)
    (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) : gen_100 Φ lam 1 u₀ Fin.succ :=
  fun b β hb hβ => generating_point_dual_coordinates hρ Φ lam homogeneous_pred hb β hβ (u₀ b β)

theorem generating_point_log_derivative [CharZero k] (hρ : Homogeneous_1 ρ) (Φ : ω.GeneratingPointData o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (homogeneous_pred : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0) (u : K) (i : Fin Φ.n) :
    gen_100 Φ lam (Φ.D i u / u) (fun _ _ => u) fun m => if m = i then 0 else m.succ :=
  fun b β hb hβ => dual_coordinate_selection hρ Φ lam homogeneous_pred hb β hβ u i

end Corollaries_1.LogCotangent_1.growth_duality_lift
