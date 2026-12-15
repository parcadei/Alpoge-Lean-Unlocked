module
public import Mathlib
public import Q.OneMatrixAction_M97701

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2
open MvPolynomial

def RelationTerm {ι : Type} (dep : ι → ℕ) : Type := {v : ι × ℕ // v.2 < dep v.1}

instance {ι : Type} [DecidableEq ι] (dep : ι → ℕ) : DecidableEq (RelationTerm dep) := Subtype.instDecidableEq

theorem finite_relation_term {ι : Type} [Finite ι] (dep : ι → ℕ) : Finite (RelationTerm dep) :=
  Finite.of_injective (fun v : RelationTerm dep => (⟨v.1.1, ⟨v.1.2, v.2⟩⟩ : Σ l, Fin (dep l))) fun v w h => by
    obtain ⟨⟨l, j⟩, wed_100⟩ := v
    obtain ⟨⟨l', j'⟩, hw⟩ := w
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have : j = j' := by simpa using h
    subst this; rfl

instance {ι : Type} [Finite ι] (dep : ι → ℕ) : Fintype (RelationTerm dep) := @Fintype.ofFinite _ (finite_relation_term dep)

abbrev Pol_101 (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) : Type := MvPolynomial (RelationTerm dep) K

abbrev Mat_100 {ι : Type} (dep : ι → ℕ) : Type := RelationTerm dep →₀ ℕ

abbrev WittCoordinateLift (p : ℕ) (ι : Type) (S : Type) : Type := ι → WittVector p S

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}

def exists_monic_division_degree_bound (v : RelationTerm dep) : ℝ := (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1

def finrank_adjoin_le_card_of_galois_labels (ω : ι → ℝ) (a : Mat_100 dep) : ℝ := Finsupp.weight (fun v => ω v.1.1 * exists_monic_division_degree_bound p v) a

def exists_ring_maps_with_nilpotent_images [DecidableEq ι] (a : Mat_100 dep) (l : ι) : ℕ := Finsupp.weight (fun v : RelationTerm dep => if v.1.1 = l then p ^ v.1.2 else 0) a

section h_arg_10059
variable (K : Type) [CommRing K] (dep)

def weight_filtration_1 (ω : ι → ℝ) (γ : ℝ) : Submodule K (Pol_101 K dep) := restrictSupport K {a | finrank_adjoin_le_card_of_galois_labels p ω a ≤ γ}
def weight_filtration (ω : ι → ℝ) (γ : ℝ) : Submodule K (Pol_101 K dep) := restrictSupport K {a | finrank_adjoin_le_card_of_galois_labels p ω a < γ}
def weighted_polynomial_submodule_1 (ω : ι → ℝ) (γ : ℝ) : Submodule K (Pol_101 K dep) := restrictSupport K {a | γ ≤ finrank_adjoin_le_card_of_galois_labels p ω a}
def weighted_polynomial_space (ω : ι → ℝ) (γ : ℝ) : Submodule K (Pol_101 K dep) := restrictSupport K {a | γ < finrank_adjoin_le_card_of_galois_labels p ω a}
def weighted_polynomial_subspace (ω : ι → ℝ) (γ : ℝ) : Submodule K (Pol_101 K dep) := restrictSupport K {a | finrank_adjoin_le_card_of_galois_labels p ω a = γ}

abbrev uniform_projective_property (T : ℝ) : Submodule K (Pol_101 K dep) := weight_filtration p dep K 1 T

abbrev height_parameter_space (T : ℝ) : Type := Module.Dual K (uniform_projective_property p dep K T)

def exists_bounded_integral_polynomial (T : ℝ) (N : Submodule K (Pol_101 K dep)) : Submodule K (height_parameter_space p dep K T) :=
  (N.comap (uniform_projective_property p dep K T).subtype).dualAnnihilator
end h_arg_10059

variable [Fact p.Prime]

section maps
variable {p} (K : Type) [CommRing K]

def ev (dep : ι → ℕ) {S : Type} [CommRing S] [Algebra K S] (z : WittCoordinateLift p ι S) : Pol_101 K dep →ₐ[K] S :=
  aeval fun v => (z v.1.1).coeff v.1.2

def WittCoordinateLift.map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (z : WittCoordinateLift p ι S) : WittCoordinateLift p ι S' :=
  fun l => WittVector.map f (z l)

variable (p dep) in
def exists_universal_support_polynomial : WittCoordinateLift p ι (Pol_101 K dep) := fun l =>
  WittVector.mk p fun j => if h : j < dep l then X (⟨(l, j), h⟩ : RelationTerm dep) else 0

variable (p dep) in
def eventually_distance_bound_of_rationality : Pol_101 K dep →ₐ[K] Pol_101 (Pol_101 K dep) dep :=
  ev K dep (WittCoordinateLift.map (C : Pol_101 K dep →+* Pol_101 (Pol_101 K dep) dep) (exists_universal_support_polynomial p dep K) + exists_universal_support_polynomial p dep (Pol_101 K dep))

variable (p) in
def D (I : Mat_100 dep) : Module.End K (Pol_101 K dep) :=
  ((lcoeff (Pol_101 K dep) I).restrictScalars K).comp (eventually_distance_bound_of_rationality p dep K).toLinearMap

variable (dep) in
def trdeg_of_independent_coordinate_polynomials (y : WittCoordinateLift p ι K) : Pol_101 K dep →ₐ[K] Pol_101 K dep :=
  ev K dep (WittCoordinateLift.map (C : K →+* Pol_101 K dep) y + exists_universal_support_polynomial p dep K)

variable (dep) in
def weight_filtration_submodule (y : WittCoordinateLift p ι K) (ω : ι → ℝ) (θ : ℝ) : Submodule K (Pol_101 K dep) :=
  (weighted_polynomial_space p dep K ω θ).comap (trdeg_of_independent_coordinate_polynomials dep K y).toLinearMap

variable (p) in
def integer_witt_lift (y : ι → ℤ) : WittCoordinateLift p ι K := fun l => (y l : WittVector p K)

def WittCoordinateLift.frobenius_scaling_of_pow_mem_subring {S : Type} [CommRing S] (i : ι → ℕ) (z : WittCoordinateLift p ι S) : WittCoordinateLift p ι S :=
  fun l => (⇑(WittVector.frobenius (p := p) (R := S)))^[i l] (z l)
end maps

def coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero [DecidableEq ι] (T : Finset ι) : ι → ℝ := fun l => if l ∈ T then 1 else 0

def seven_component_weight (n : ℕ) : Fin 7 → ℕ := fun l => if l = 6 then 1 else n

def six_row_relation_term {n : ℕ} (v : Fin 6 × Fin n) : RelationTerm (seven_component_weight n) :=
  ⟨(v.1.castSucc, v.2), by
    have : v.1.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last v.1).ne
    simp [seven_component_weight, this]⟩

def distinguished_relation_term_1 (n : ℕ) : RelationTerm (seven_component_weight n) := ⟨(6, 0), by simp [seven_component_weight]⟩

end Ari_102.Pri_101.PolynomialElimination_2
