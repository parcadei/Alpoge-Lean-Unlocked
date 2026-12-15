import P.AdmissibleVertexLabels_M47063
import P.EncodingSizeBounds_M89925
import P.ExistsUniformRelationBounds_M72764
import P.PrimeIndexConditionHolds_M60053

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField ConstantTuple_1
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

section h_arg_10059
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
  (y : V → ι → witt_vector_ring p)

def local_weight_index : SevenIndexConstraint ι V → Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N)
  | .t z T θ => (weight_filtration_submodule dep _ (y z) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (θ * N)).comap (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).subtype
  | .c ω γ => (weight_filtration p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).subtype

def dual_lattice_submodule_1 : BoundedLatticePairs (SevenIndexConstraint ι V) → Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N)
  | .atom a => local_weight_index p dep N y a
  | .sup x x' => dual_lattice_submodule_1 x ⊓ dual_lattice_submodule_1 x'
  | .inf x x' => dual_lattice_submodule_1 x ⊔ dual_lattice_submodule_1 x'

def lattice_pair_distance_1 (x x' : BoundedLatticePairs (SevenIndexConstraint ι V)) : ℝ :=
  ((Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (dual_lattice_submodule_1 p dep N y x') : ℝ) -
    Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (dual_lattice_submodule_1 p dep N y x ⊓ dual_lattice_submodule_1 p dep N y x' : Submodule _ _)) /
    Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (height_parameter_space p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N)

def lattice_polynomial_condition (w : BoundedLatticePairs (SevenIndexConstraint ι V)) (Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep) : Prop :=
  ∃ h : Q ∈ uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N, (⟨Q, h⟩ : uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N) ∈ dual_lattice_submodule_1 p dep N y w
end h_arg_10059

def witt_polynomial_lift (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) :
    WittCoordinateLift p κ (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n) :=
  fun c => eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ c)

section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ} {p : ℕ} [Fact p.Prime]

open Classical in
def witt_level_entries (n : ℕ) (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι) :
    analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ Unit s → witt_vector_ring p
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => z (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : witt_vector_ring p)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : witt_vector_ring p)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : witt_vector_ring p)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : witt_vector_ring p) else 0
    | .inr (.inr (.inr (.inr _))) => 0

def witt_operator_eval (n : ℕ) (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι)
    (v : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k)) : CompatibleLevelOperators ι κ Unit s → witt_vector_ring p :=
  WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => n - summand_degree ι κ Unit n s l) (witt_level_entries (s := s) (k := k) n z ρ pl v)
end values

section polynomial_parts
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ}

open Classical in
def level_operator_entry_1 (n : ℕ) (y : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (pl : ℕ → ι) :
    analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ Unit s → 𝓞 F
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => y (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : 𝓞 F)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : 𝓞 F)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : 𝓞 F)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : 𝓞 F) else 0
    | .inr (.inr (.inr (.inr _))) => 0

open Classical in
def level_exponent (n : ℕ) (e : ι → ℕ) (pl : ℕ → ι) : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ Unit s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => e (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end polynomial_parts

end w_arith.AllDegreesForm_1.DifferentialHypotheses

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField ConstantTuple_1
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

def number_field_coefficient_condition_7 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → witt_vector_ring p) (x x' x'' : BoundedLatticePairs (SevenIndexConstraint ι V)),
  x.eval (constraint_submodule p dep N y) = (dual_lattice_submodule_1 p dep N y x).dualAnnihilator ∧
  lattice_pair_comparison p dep N y x x' = lattice_pair_distance_1 p dep N y x x' ∧
  0 ≤ lattice_pair_comparison p dep N y x x' ∧ lattice_pair_comparison p dep N y x x' ≤ 1 ∧
  (dual_lattice_submodule_1 p dep N y x' ≤ dual_lattice_submodule_1 p dep N y x → lattice_pair_comparison p dep N y x x' = 0) ∧
  lattice_pair_comparison p dep N y x x'' ≤ lattice_pair_comparison p dep N y x x' + lattice_pair_comparison p dep N y x' x'' ∧
  lattice_pair_comparison p dep N y x (x' ⊓ x'') ≤ lattice_pair_comparison p dep N y x x' + lattice_pair_comparison p dep N y x x'' ∧
  lattice_pair_comparison p dep N y (x ⊔ x') x'' ≤ lattice_pair_comparison p dep N y x x'' + lattice_pair_comparison p dep N y x' x''

def has_polynomial_parametrization : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → witt_vector_ring p) (v : V) (θ : ℝ) (x' : BoundedLatticePairs (SevenIndexConstraint ι V)) (F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep),
  ev (PrimeLocalAnalysis.padic_matrix_set_transform p) dep (y v) F ≠ 0 → 0 < θ →
  (∀ G ∈ weight_filtration p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (θ * N), ∃ h : F * G ∈ uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N,
      (⟨F * G, h⟩ : uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N) ∈ dual_lattice_submodule_1 p dep N y x') →
  (Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (weight_filtration p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (θ * N)) : ℝ) /
      Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (height_parameter_space p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N) ≤
    lattice_pair_comparison p dep N y (.atom (.t v Finset.univ θ)) x'

def weight_filtration_submodule_inclusion : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ)
    (y y' : ι → witt_vector_ring p) (T T' : Finset ι) (θ : ℝ),
        (∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) → T ⊆ T' →
  weight_filtration_submodule dep (PrimeLocalAnalysis.padic_matrix_set_transform p) y (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ ≤ weight_filtration_submodule dep (PrimeLocalAnalysis.padic_matrix_set_transform p) y' (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T') θ

end w_arith.AllDegreesForm_1.DifferentialHypotheses

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField ConstantTuple_1
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

def monomial_evaluation_membership : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι), 0 < n → 1 ≤ k → (∀ c, (ρ c).totalDegree ≤ k) →
  (∀ j, j < s → exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p n (disjoint_average_norm_dist_bounds p _ _ (X (pl j))) ∈
      weight_filtration_1 p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k) ∧
  ∀ B : Mat_100 (fun _ : κ => n), exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p n
      (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) (witt_polynomial_lift p n ρ) (monomial B 1)) ∈
    weight_filtration_1 p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k * finrank_adjoin_le_card_of_galois_labels p 1 B)

end w_arith.AllDegreesForm_1.DifferentialHypotheses

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField ConstantTuple_1
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

def uniform_ternary_bound (B : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (Ξ : ι → MvPolynomial (Fin d) (witt_vector_ring p))
        (e₀ : ℕ)
      (T : Finset ι) (N θ θ' : ℝ) (Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ →
          Q ∈ weight_filtration_1 p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ weight_filtration_submodule dep (PrimeLocalAnalysis.padic_matrix_set_transform p)
          (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => n - dep l) fun l => eval (fun i => ((ω i : ℤ) : witt_vector_ring p)) (Ξ l))
              (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (θ' + θ)) →
      ∀ z : Fin d → witt_vector_ring p,
        Q ∈ weight_filtration_submodule dep (PrimeLocalAnalysis.padic_matrix_set_transform p) (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => n - dep l) fun l => eval z (Ξ l))
            (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ'

end w_arith.AllDegreesForm_1.DifferentialHypotheses

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField ConstantTuple_1
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)
open translated_modular_norm

def integral_eval_height_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι]
    (k Q B : ℕ) (J : ℝ)
    (ρ : MvPolynomial ι (𝓞 F)) (x : ι → ℕ), Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) →
        integral_polynomial_height_condition k Q J ρ →
  lie_hom_of_commutator (eval (fun m => (x m : 𝓞 F)) ρ) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

def frobenius_level_entries_and_common_zero : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ)
    (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* witt_vector_ring p) (q : ℕ) (pl : ℕ → ι) (y : ι → 𝓞 F) (e : ι → ℕ)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (z : ι → witt_vector_ring p),
  q.Prime → p ≠ q → (∀ i, aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
  (∀ l, (q : witt_vector_ring p) ^ e l * z l = σ (y l)) →
  (∀ v l, (q : witt_vector_ring p) ^ level_exponent (s := s) (k := k) n e pl v l *
      witt_operator_eval (s := s) (k := k) n z (fun c => MvPolynomial.map σ (ρ c)) pl v l =
      (⇑(WittVector.frobenius (p := p) (R := PrimeLocalAnalysis.padic_matrix_set_transform p)))^[n - summand_degree ι κ Unit n s l]
        (σ (level_operator_entry_1 (s := s) (k := k) n y ρ pl v l))) ∧
  ∀ c, eval z (MvPolynomial.map σ (ρ c)) = 0

end w_arith.AllDegreesForm_1.DifferentialHypotheses

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField ConstantTuple_1
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

namespace number_field_coefficient_condition_7

section lin
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem finrank_sup_add_finrank_inf (U U' : Submodule K W) :
    (Module.finrank K ↥(U ⊔ U') : ℝ) + Module.finrank K ↥(U ⊓ U') =
      Module.finrank K U + Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U U'

theorem finrank_cast_mono {U U' : Submodule K W} (h : U ≤ U') :
    (Module.finrank K U : ℝ) ≤ Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_mono h

theorem subspace_distance_nonneg_1 (A B : Submodule K W) : 0 ≤ subspace_distance_3 A B := by
  have := finrank_cast_mono (le_sup_right : B ≤ A ⊔ B)
  unfold Ari_102.Pri_101.subspace_distance_3; linarith

theorem subspace_distance_le_finrank_1 (A B : Submodule K W) : subspace_distance_3 A B ≤ Module.finrank K W := by
  have h1 : (Module.finrank K ↥(A ⊔ B) : ℝ) ≤ Module.finrank K W := by
    exact_mod_cast Submodule.finrank_le (A ⊔ B)
  have h2 : (0 : ℝ) ≤ Module.finrank K B := Nat.cast_nonneg _
  unfold Ari_102.Pri_101.subspace_distance_3; linarith

omit [FiniteDimensional K W] in
theorem subspace_distance_eq_zero_of_le {A B : Submodule K W} (h : A ≤ B) : subspace_distance_3 A B = 0 := by
  unfold Ari_102.Pri_101.subspace_distance_3; rw [sup_eq_right.2 h, sub_self]

theorem subspace_distance_triangle (A B C : Submodule K W) : subspace_distance_3 A C ≤ subspace_distance_3 A B + subspace_distance_3 B C := by
  have h1 := finrank_sup_add_finrank_inf (A ⊔ B) (B ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (B ⊔ C)) :=
    finrank_cast_mono (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h3 : (Module.finrank K B : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (B ⊔ C)) :=
    finrank_cast_mono (le_inf le_sup_right le_sup_left)
  unfold Ari_102.Pri_101.subspace_distance_3; linarith

theorem subspace_distance_inf_le (A B C : Submodule K W) : subspace_distance_3 A (B ⊓ C) ≤ subspace_distance_3 A B + subspace_distance_3 A C := by
  have h1 := finrank_sup_add_finrank_inf (A ⊔ B) (A ⊔ C)
  have h2 := finrank_sup_add_finrank_inf B C
  have h3 : (Module.finrank K ↥(B ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (A ⊔ C)) :=
    finrank_cast_mono (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h4 : (Module.finrank K ↥(A ⊔ (B ⊓ C)) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (A ⊔ C)) :=
    finrank_cast_mono (sup_le (le_inf le_sup_left le_sup_left)
      (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)))
  unfold Ari_102.Pri_101.subspace_distance_3; linarith

theorem subspace_distance_sup_le_1 (A A' C : Submodule K W) : subspace_distance_3 (A ⊔ A') C ≤ subspace_distance_3 A C + subspace_distance_3 A' C := by
  have h1 := finrank_sup_add_finrank_inf (A ⊔ C) (A' ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ A' ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊔ (A' ⊔ C)) :=
    finrank_cast_mono (sup_le (sup_le (le_sup_left.trans le_sup_left)
        (le_sup_left.trans le_sup_right))
      (le_sup_right.trans le_sup_left))
  have h3 : (Module.finrank K C : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊓ (A' ⊔ C)) :=
    finrank_cast_mono (le_inf le_sup_right le_sup_right)
  unfold Ari_102.Pri_101.subspace_distance_3; linarith

theorem dual_annihilator_distance_eq_1 (A A' : Submodule K W) :
    subspace_distance_3 A.dualAnnihilator A'.dualAnnihilator =
      (Module.finrank K A' : ℝ) - Module.finrank K ↥(A ⊓ A') := by
  have e1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (A ⊓ A')
  have e2 := Subspace.finrank_add_finrank_dualAnnihilator_eq A'
  have h_loc_19995 : (Module.finrank K ↥(A ⊓ A') : ℝ) + Module.finrank K ↥(A ⊓ A').dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e1
  have h_loc_9570 : (Module.finrank K A' : ℝ) + Module.finrank K ↥A'.dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e2
  unfold Ari_102.Pri_101.subspace_distance_3
  rw [← Subspace.dualAnnihilator_inf_eq]
  linarith

theorem div_le_add_div_of_le_add_1 {a b c d : ℝ} (h : a ≤ b + c) (hd : 0 ≤ d) : a / d ≤ b / d + c / d := by
  rw [← add_div]; gcongr

theorem div_le_one_of_nonneg {a d : ℝ} (h : a ≤ d) (hd : 0 ≤ d) : a / d ≤ 1 := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one h0).2 h
end lin

theorem constraint_submodule_eq_dual_annihilator {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → witt_vector_ring p) (x : BoundedLatticePairs (SevenIndexConstraint ι V)) :
    x.eval (constraint_submodule p dep N y) = (dual_lattice_submodule_1 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a => cases a <;> rfl
  | sup x x' hx hx' =>
    show x.eval (constraint_submodule p dep N y) ⊔ x'.eval (constraint_submodule p dep N y) =
      (dual_lattice_submodule_1 p dep N y x ⊓ dual_lattice_submodule_1 p dep N y x').dualAnnihilator
    rw [hx, hx', Subspace.dualAnnihilator_inf_eq]
  | inf x x' hx hx' =>
    show x.eval (constraint_submodule p dep N y) ⊓ x'.eval (constraint_submodule p dep N y) =
      (dual_lattice_submodule_1 p dep N y x ⊔ dual_lattice_submodule_1 p dep N y x').dualAnnihilator
    rw [hx, hx', Submodule.dualAnnihilator_sup_eq]

end number_field_coefficient_condition_7

open number_field_coefficient_condition_7 in
theorem arithmetic_coefficient_condition_holds : number_field_coefficient_condition_7 := by
  intro ι V _ _ p _ dep N y x x' x''
  have hd : (0 : ℝ) ≤ Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (height_parameter_space p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N) :=
      Nat.cast_nonneg _
  have he : ∀ w : BoundedLatticePairs (SevenIndexConstraint ι V), w.eval (constraint_submodule p dep N y) =
      (dual_lattice_submodule_1 p dep N y w).dualAnnihilator :=
    constraint_submodule_eq_dual_annihilator p dep N y
  refine ⟨he x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold lattice_pair_comparison lattice_pair_distance_1; rw [he, he, dual_annihilator_distance_eq_1]
  · exact div_nonneg (subspace_distance_nonneg_1 _ _) hd
  · exact div_le_one_of_nonneg (subspace_distance_le_finrank_1 _ _) hd
  · intro h
    unfold lattice_pair_comparison
    rw [he, he, subspace_distance_eq_zero_of_le (Submodule.dualAnnihilator_anti h), zero_div]
  · unfold lattice_pair_comparison; exact div_le_add_div_of_le_add_1 (subspace_distance_triangle _ _ _) hd
  · unfold lattice_pair_comparison
    exact div_le_add_div_of_le_add_1 (by
      show subspace_distance_3 _ (x'.eval (constraint_submodule p dep N y) ⊓ x''.eval (constraint_submodule p dep N y)) ≤ _
      exact subspace_distance_inf_le _ _ _) hd
  · unfold lattice_pair_comparison
    exact div_le_add_div_of_le_add_1 (by
      show subspace_distance_3 (x.eval (constraint_submodule p dep N y) ⊔ x'.eval (constraint_submodule p dep N y)) _ ≤ _
      exact subspace_distance_sup_le_1 _ _ _) hd

end w_arith.AllDegreesForm_1.DifferentialHypotheses

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField ConstantTuple_1
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

namespace has_polynomial_parametrization
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → witt_vector_ring p}

omit [Fintype ι] in
theorem constraint_le_dual_annihilator (x : BoundedLatticePairs (SevenIndexConstraint ι V)) :
    x.eval (constraint_submodule p dep N y) ≤ (dual_lattice_submodule_1 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (constraint_submodule p dep N y) ⊔ x'.eval (constraint_submodule p dep N y) ≤
      (dual_lattice_submodule_1 p dep N y x ⊓ dual_lattice_submodule_1 p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (constraint_submodule p dep N y) ⊓ x'.eval (constraint_submodule p dep N y) ≤
      (dual_lattice_submodule_1 p dep N y x ⊔ dual_lattice_submodule_1 p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'

theorem constraint_eval_bound (x : BoundedLatticePairs (SevenIndexConstraint ι V)) :
    (dual_lattice_submodule_1 p dep N y x).map (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).subtype ≤
      homogeneous_dehomogenization_bound p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N (x.eval (constraint_submodule p dep N y)) := by
  have h := dehomogenization_bound_antitone.1 (constraint_le_dual_annihilator (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (dual_lattice_submodule_1 p dep N y x).dualAnnihilator =
      exists_bounded_integral_polynomial p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N ((dual_lattice_submodule_1 p dep N y x).map
              (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).subtype) := by
    rw [exists_bounded_integral_polynomial, Submodule.comap_map_eq_of_injective (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).injective_subtype]
  rw [e, polynomial_submodule_eq_inf]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)

theorem local_coefficient_bound_2 (v : V) (θ : ℝ) :
    (BoundedLatticePairs.atom (SevenIndexConstraint.t v Finset.univ θ) : BoundedLatticePairs (SevenIndexConstraint ι V)).eval (constraint_submodule p dep N y) =
      exists_bounded_integral_polynomial p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N (weight_filtration_submodule dep (PrimeLocalAnalysis.padic_matrix_set_transform p) (y v) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero Finset.univ) (θ * N)) :=
  rfl

end has_polynomial_parametrization

open has_polynomial_parametrization in
theorem polynomial_parametrization_exists : has_polynomial_parametrization := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ weight_filtration p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (θ * N),
      F * Q ∈ homogeneous_dehomogenization_bound p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N (x'.eval (constraint_submodule p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).subtype) hA
    exact constraint_eval_bound x' hm
  have key := weight_filtration_finrank_le (N := N) (b := x'.eval (constraint_submodule p dep N y)) (θ := θ * N) hF hb
  rw [← local_coefficient_bound_2 (N := N) (y := y) v θ] at key
  rw [lattice_pair_comparison]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end w_arith.AllDegreesForm_1.DifferentialHypotheses

end

end
