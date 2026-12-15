import P.PolynomialSizeBounds_M22050
import P.WittConditionBaseChange_M11321

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberFieldPolynomials_7.local_taylor_congruence
  NumberFieldPolynomials_7.local_taylor_congruence.polynomial_degree_condition_4 NumberFieldPolynomials_7.local_taylor_congruence.PolynomialCoordinates
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace MvPolynomialToUnivariate

section Classes
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : LaurentExponentData Φ η ψ ζ)

theorem eval_laurent_term_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (v : Φ → R)
    (u : η → Rˣ)
    (μ : Φ × (η → ℤ)) :
    eval_laurent_term_1 (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) μ = φ (eval_laurent_term_1 v u μ) := by
  simp only [eval_laurent_term_1, map_mul]
  congr 1
  have h := Units.coe_map (φ : R →* R') (∏ j, u j ^ μ.2 j)
  rw [MonoidHom.coe_coe] at h
  rw [← h, map_prod]
  simp only [map_zpow]

theorem eval_laurent_term_mul {R : Type} [CommRing R] (v w : Φ → R) (u : η → Rˣ) (μ : Φ × (η → ℤ)) :
    eval_laurent_term_1 (v * w) u μ = eval_laurent_term_1 v u μ * eval_laurent_term_1 w 1 μ := by
  simp only [eval_laurent_term_1, Pi.mul_apply, Pi.one_apply, one_zpow, Finset.prod_const_one, Units.val_one,
      mul_one]
  ring

theorem map_eval_unit_relation {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ)
    (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) :
    𝒞.eval_unit_relation b D (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f =
        φ (𝒞.eval_unit_relation b D v u f) := by
  simp only [LaurentExponentData.eval_unit_relation, LaurentExponentData.local_exponent_sum_sub_correction, eval_laurent_term_map, map_mul, map_pow]

theorem eval_unit_relation_mul {R : Type} [CommRing R] (b D : ℕ) (v w : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.eval_unit_relation b D (v * w) u f = 𝒞.eval_unit_relation b D v u f * 𝒞.eval_unit_relation b D w 1 f := by
  simp only [LaurentExponentData.eval_unit_relation, LaurentExponentData.local_exponent_sum_sub_correction, eval_laurent_term_mul, Pi.mul_apply]
  ring

theorem eval_unit_relation_add_degree {R : Type} [CommRing R] (b D D' : ℕ) (v : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.eval_unit_relation b (D + D') v u f = 𝒞.eval_unit_relation b D v u f * v f.2 ^ D' := by
  simp only [LaurentExponentData.eval_unit_relation, pow_add]
  ring

theorem map_unit_assignment {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ)
    (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    𝒞.unit_coordinate_assignment inv (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f i =
      φ (𝒞.unit_coordinate_assignment inv v u f i) := by
  rcases i with i | (_ | g)
  · simp only [LaurentExponentData.unit_coordinate_assignment, Sum.elim_inl, LaurentExponentData.eval2_pderiv_sum_smul_map]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, eval_laurent_term_map]
  · simp [LaurentExponentData.unit_coordinate_assignment]
  · simp [LaurentExponentData.unit_coordinate_assignment]

theorem unit_coordinate_assignment_mul {R : Type} [CommRing R] (inv : Φ → Φ) (v w : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ)
    (i : ζ ⊕ Option Φ) :
    𝒞.unit_coordinate_assignment inv (v * w) u f i = 𝒞.unit_coordinate_assignment inv v u f i * 𝒞.unit_coordinate_assignment inv w 1 f i := by
  rcases i with i | (_ | g)
  · simp only [LaurentExponentData.unit_coordinate_assignment, Sum.elim_inl, LaurentExponentData.eval2_pderiv_sum_smul_map]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, eval_laurent_term_mul]
  · simp only [LaurentExponentData.unit_coordinate_assignment, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring
  · simp only [LaurentExponentData.unit_coordinate_assignment, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring

theorem unit_assignment_coeff_condition {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : MultivariatePolynomial_2.Mri_100 S} {m : ℕ}
    (inv : Φ → Φ) {w : Φ → WittVector p S} (hw : ∀ g, MultivariatePolynomial_2.witt_coefficient_condition Ψ 0 m (w g)) (f : ψ × Φ)
    (i : ζ ⊕ Option Φ) :
    MultivariatePolynomial_2.witt_coefficient_condition Ψ 0 m (𝒞.unit_coordinate_assignment inv w 1 f i) := by
  rcases i with i | (_ | g)
  · simp only [LaurentExponentData.unit_coordinate_assignment, Sum.elim_inl, LaurentExponentData.eval2_pderiv_sum_smul_map]
    cases 𝒞.z f.1 i with
    | none => exact fun j _ => by simp only [Option.elim, WittVector.zero_coeff]; exact zero_mem _
    | some μ =>
      simpa [eval_laurent_term_1] using hw μ.1
  · simpa [LaurentExponentData.unit_coordinate_assignment] using hw (inv f.2)
  · simpa [LaurentExponentData.unit_coordinate_assignment] using (hw g).mul (hw (inv f.2))

theorem unit_relation_coeff_condition {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : MultivariatePolynomial_2.Mri_100 S} {m : ℕ}
    {w : Φ → WittVector p S} (hw : ∀ g, MultivariatePolynomial_2.witt_coefficient_condition Ψ 0 m (w g)) (b D : ℕ) (f : ψ × Φ) :
    MultivariatePolynomial_2.witt_coefficient_condition Ψ 0 m (𝒞.eval_unit_relation b D w 1 f) := by
  simp only [LaurentExponentData.eval_unit_relation, LaurentExponentData.local_exponent_sum_sub_correction, eval_laurent_term_1, Pi.one_apply, one_zpow, Finset.prod_const_one,
    Units.val_one, mul_one]
  exact (((hw _).pow b).mul ((hw _).pow D)).ideal_morphism_transport (by ring)
end Classes

abbrev witt_parameter_space (p : ℕ) [Fact p.Prime] (Φ : Type) (s n : ℕ) : Type :=
  Pol_101 (Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n) fun _ : Fin s => n

abbrev prime_polynomial_space (p : ℕ) [Fact p.Prime] (Φ ι : Type) (s n : ℕ) : Type :=
  Pol_101 (Pol_101 (Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n) fun _ : ι => n) fun _ : Fin s => n

section Universal
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n : ℕ}

def extend_witt_lift (ι : Type) (ρ : WittCoordinateLift p Φ (witt_parameter_space p Φ s n)) :
    WittCoordinateLift p Φ (prime_polynomial_space p Φ ι s n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)

variable (p Φ s n) in
def universal_witt_lift (ι : Type) : WittCoordinateLift p ι (prime_polynomial_space p Φ ι s n) :=
  WittCoordinateLift.map C (exists_universal_support_polynomial p (fun _ : ι => n) (Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n))

theorem witt_filtration_of_coordinate_lift (hn : 0 < n) {N : ℝ} {ρ : WittCoordinateLift p Φ (witt_parameter_space p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (N * finrank_adjoin_le_card_of_galois_labels p 1 J)) (f : Φ) :
    MultivariatePolynomial_2.witt_coefficient_condition (local_taylor_congruence.PolynomialCoordinates.iterated_polynomial_filtration (K := padic_matrix_set_transform p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 0 (n
        - 1)
        (extend_witt_lift ι ρ f) :=
  MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer.add fun j hj => by
    rw [WittVector.map_coeff, zero_mul]
    exact local_taylor_congruence.PolynomialCoordinates.nested_variable_mem_filtration (hρ f j (by omega))

theorem witt_filtration_variable (hn : 0 < n) (N : ℝ) (i : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (local_taylor_congruence.PolynomialCoordinates.iterated_polynomial_filtration (K := padic_matrix_set_transform p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 1 (n
        - 1)
        (universal_witt_lift p Φ s n ι i) :=
  fun j hj => by
    rw [universal_witt_lift, WittCoordinateLift.map, WittVector.map_coeff, MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt (by omega : j < n),
        one_mul]
    exact local_taylor_congruence.PolynomialCoordinates.nested_variable_mem_weight_piece _

theorem witt_filtration_of_lift_condition (hn : 0 < n) (N : ℝ)
    {z : WittCoordinateLift p ι (prime_polynomial_space p Φ ι s n)}
    (hz : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition (local_taylor_congruence.PolynomialCoordinates.iterated_polynomial_filtration (K := padic_matrix_set_transform p) (Φ := Φ) (ι := ι) (κ := Fin s)
        p n N) 1 (n - 1) (z i))
    {k : ℕ} {R : Pol_101 (padic_matrix_set_transform p) fun _ : ι => n} (hR : R ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 k) :
    ev (padic_matrix_set_transform p) _ z R ∈
      (local_taylor_congruence.PolynomialCoordinates.iterated_polynomial_filtration (K := padic_matrix_set_transform p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  refine MultivariatePolynomial_2.Mri_100.aeval_mem_complexity_filtration _ local_taylor_congruence.PolynomialCoordinates.iterated_filtration_monotone
      local_taylor_congruence.PolynomialCoordinates.constant_mem_filtration_zero (fun v => (p : ℤ) ^ v.1.2) _ _ R
      (fun v _ => ?_)
    fun a ha => ?_
  · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
    rw [one_mul] at this
    exact this
  · have := (local_taylor_congruence.PolynomialCoordinates.normalized_weight_le_iff p hn a k).1 (mem_iff_support_weight_le.1 hR a ha)
    change local_taylor_congruence.PolynomialCoordinates.relation_term_weight_2 p a ≤ _
    exact_mod_cast this

variable (p Φ n) in
def flatten_polynomial_algebra : (Pol_101 (Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n) fun _ : Φ => n) →ₐ[padic_matrix_set_transform p] Pol_101 (padic_matrix_set_transform p) fun _ :
    Φ => n :=
  aevalTower (AlgHom.id (padic_matrix_set_transform p) _) X

theorem flatten_monomial (a : Mat_100 fun _ : Φ => n) (r : Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n) :
    flatten_polynomial_algebra p Φ n (monomial a r) = r * monomial a 1 := by
  change eval₂ (AlgHom.id (padic_matrix_set_transform p) (Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n)).toRingHom X (monomial a r) = _
  rw [eval₂_monomial, monomial_eq, C_1, one_mul]
  rfl

theorem flatten_of_weight_bound (hn : 0 < n) {c : ℝ} {k : ℕ}
    (H : Pol_101 (Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n) fun _ : Φ => n)
    (hH : ∀ a, H.coeff a ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < local_taylor_congruence.PolynomialCoordinates.relation_term_weight_2 p a → H.coeff a = 0)) :
    flatten_polynomial_algebra p Φ n H ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (c + k) := by
  classical
  rw [H.as_sum, map_sum]
  refine sum_mem fun a ha => ?_
  have hk : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ k := by
    rw [local_taylor_congruence.PolynomialCoordinates.normalized_weight_le_iff p hn]
    by_contra h'
    exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
  have h1 : (monomial a 1 : Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n) ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 k := by
    rw [mem_iff_support_weight_le]
    intro b hb
    simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
    rw [hb]
    exact hk
  rw [flatten_monomial]
  exact mul_mem_weight_filtration_add_2 (hH a).1 h1

variable (p s n) in
def transform_polynomial_atlas (ρ : WittCoordinateLift p Φ (witt_parameter_space p Φ s n)) (J : Mat_100 fun _ : Fin s => n)
    (P : Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n) : Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n :=
  flatten_polynomial_algebra p Φ n ((ev (padic_matrix_set_transform p) _ (universal_witt_lift p Φ s n Φ * extend_witt_lift Φ ρ) P).coeff J)

theorem elimination_bound_of_support (hn : 0 < n) {N : ℕ} {ρ : WittCoordinateLift p Φ (witt_parameter_space p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (N * finrank_adjoin_le_card_of_galois_labels p 1 J)) {t : ℕ}
    (J : Mat_100 fun _ : Fin s => n) (blo_104 : finrank_adjoin_le_card_of_galois_labels p 1 J ≤ t) {k : ℕ} {P : Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n}
    (hP : P ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 k) : transform_polynomial_atlas p s n ρ J P ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1
        (((N * t : ℕ) : ℝ) + k) := by
  have hW := witt_filtration_of_lift_condition hn (N : ℝ)
    (fun f => ((witt_filtration_variable (s := s) hn (N : ℝ) f).mul (witt_filtration_of_coordinate_lift (ι := Φ) hn hρ f)).ideal_morphism_transport
        (by ring)) hP
  refine flatten_of_weight_bound hn _ fun a => ⟨?_, (hW J a).2⟩
  exact mem_iff_support_weight_le.2 fun b hb => ((mem_iff_support_weight_le.1 (hW J a).1) b hb).trans (by
    push_cast
    exact mul_le_mul_of_nonneg_left blo_104 (Nat.cast_nonneg N))

variable (p s n) in
def extended_prime_polynomial {η ψ ζ : Type} [Fintype η] (𝒞 : LaurentExponentData Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ)
    (ρ : WittCoordinateLift p Φ (witt_parameter_space p Φ s n)) (f : ψ × Φ)
    (R : Pol_101 (padic_matrix_set_transform p) fun _ : ζ ⊕ Option Φ => n) :
    prime_polynomial_space p Φ (ζ ⊕ Option Φ) s n :=
  (𝒞.eval_unit_relation b E (extend_witt_lift (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) *
    ev (padic_matrix_set_transform p) _ (universal_witt_lift p Φ s n (ζ ⊕ Option Φ) * 𝒞.unit_coordinate_assignment inv
        (extend_witt_lift (ζ ⊕ Option Φ) ρ) 1 f) R

theorem laurent_witt_coefficient_bound (hn : 0 < n) {N : ℝ} {ρ : WittCoordinateLift p Φ (witt_parameter_space p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (N * finrank_adjoin_le_card_of_galois_labels p 1 J))
    {η ψ ζ : Type}
    [Fintype η] (𝒞 : LaurentExponentData Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ) (f : ψ × Φ) {k : ℕ}
    {R : Pol_101 (padic_matrix_set_transform p) fun _ : ζ ⊕ Option Φ => n} (hR : R ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 k) :
    extended_prime_polynomial p s n 𝒞 inv b E ρ f R ∈
      (local_taylor_congruence.PolynomialCoordinates.iterated_polynomial_filtration (K := padic_matrix_set_transform p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p n
          N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := local_taylor_congruence.PolynomialCoordinates.iterated_polynomial_filtration (K := padic_matrix_set_transform p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p
      n N
  have hw : ∀ g, MultivariatePolynomial_2.witt_coefficient_condition Ψ 0 (n - 1) (extend_witt_lift (ζ ⊕ Option Φ) ρ g) := witt_filtration_of_coordinate_lift hn hρ
  have h_loc_16210 : (𝒞.eval_unit_relation b E (extend_witt_lift (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    local_taylor_congruence.PolynomialCoordinates.pow_mem_filtration_zero Ψ
        (by simpa using unit_relation_coeff_condition 𝒞 hw b E f 0 (Nat.zero_le _)) _
  have exi_115 := witt_filtration_of_lift_condition hn N (z := universal_witt_lift p Φ s n (ζ ⊕ Option Φ) *
    𝒞.unit_coordinate_assignment inv (extend_witt_lift (ζ ⊕ Option Φ) ρ) 1 f)
    (fun i => ((witt_filtration_variable hn N i).mul (unit_assignment_coeff_condition 𝒞 inv hw f i)).ideal_morphism_transport (by ring)) hR
  unfold extended_prime_polynomial
  simpa only [zero_add] using Ψ.mul h_loc_16210 exi_115
end Universal

section Trunc
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n t : ℕ} {S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S]

variable (n) in
def nested_witt_eval (v : WittCoordinateLift p Φ S) (y : WittCoordinateLift p ι S) :
    (Pol_101 (Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n) fun _ : ι => n) →ₐ[padic_matrix_set_transform p] S :=
  aevalTower (ev (padic_matrix_set_transform p) _ v) fun x => (y x.1.1).coeff x.1.2

variable (s t) in
def witt_taylor_eval (v : WittCoordinateLift p Φ S) (y : WittCoordinateLift p ι S) :
    (prime_polynomial_space p Φ ι s n) →ₐ[padic_matrix_set_transform p] local_taylor_congruence.polynomial_degree_condition_4.polynomial_index_type_1 p S s n t :=
  (Ideal.Quotient.mkₐ (padic_matrix_set_transform p) _).comp (mapAlgHom (nested_witt_eval n v y))

theorem witt_taylor_eval_eq_mk (v : WittCoordinateLift p Φ S) (y : WittCoordinateLift p ι S)
    (P : prime_polynomial_space p Φ ι s n) :
    witt_taylor_eval s t v y P = Ideal.Quotient.mk (local_taylor_congruence.polynomial_degree_condition_4.atlas_relation_ideal p S s n t)
      (MvPolynomial.map (nested_witt_eval n v y : (Pol_101 (Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n) fun _ : ι => n) →+* S)
          P) := rfl

theorem witt_taylor_eval_constant (v : WittCoordinateLift p Φ S) (y : WittCoordinateLift p ι S) (P : witt_parameter_space p Φ s n) :
    witt_taylor_eval s t v y (MvPolynomial.map C P) =
      eval₂Hom (ev (padic_matrix_set_transform p) _
          fun f => WittVector.map (algebraMap S (local_taylor_congruence.polynomial_degree_condition_4.polynomial_index_type_1 p S s n t))
          (v f)).toRingHom
        (fun x : RelationTerm (fun _ : Fin s => n) =>
            (local_taylor_congruence.polynomial_degree_condition_4.finite_witt_coordinate_lift p S s n t x.1.1).coeff x.1.2) P := by
  have h : (witt_taylor_eval (ι := ι) s t v y).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev (padic_matrix_set_transform p) _
          fun f => WittVector.map (algebraMap S (local_taylor_congruence.polynomial_degree_condition_4.polynomial_index_type_1 p S s n t))
          (v f)).toRingHom
        (fun x : RelationTerm (fun _ : Fin s => n) =>
            (local_taylor_congruence.polynomial_degree_condition_4.finite_witt_coordinate_lift p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [witt_taylor_eval, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, nested_witt_eval,
        aevalTower_C, Ideal.Quotient.mkₐ_eq_mk, local_taylor_congruence.polynomial_degree_condition_4.quotient_constant_eq_algebra_map]
      exact (map_coordinate_eval (IsScalarTower.toAlgHom (padic_matrix_set_transform p) S (local_taylor_congruence.polynomial_degree_condition_4.polynomial_index_type_1 p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [witt_taylor_eval, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk,
        local_taylor_congruence.polynomial_degree_condition_4.finite_witt_coordinate_lift, WittCoordinateLift.map, WittVector.map_coeff, MultivariatePolynomialTheory.support_polynomial_top_coeff]
  exact DFunLike.congr_fun h P

theorem witt_coordinates_scalar_extension (v : WittCoordinateLift p Φ S) (y : WittCoordinateLift p ι S)
    (ρ : WittCoordinateLift p Φ (witt_parameter_space p Φ s n)) (f : Φ) :
    WittVector.map (witt_taylor_eval s t v y).toRingHom (extend_witt_lift ι ρ f) =
      local_taylor_congruence.polynomial_degree_condition_4.eval_witt_coordinates ρ
          (fun g => local_taylor_congruence.polynomial_degree_condition_4.witt_scalar_extension p S s n t (v g))
              (local_taylor_congruence.polynomial_degree_condition_4.finite_witt_coordinate_lift p S s n t) f := by
  rw [extend_witt_lift, map_add, map_one, local_taylor_congruence.polynomial_degree_condition_4.eval_witt_coordinates]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact witt_taylor_eval_constant v y _

theorem truncate_witt_scalar_extension (v : WittCoordinateLift p Φ S) (y : WittCoordinateLift p ι S) (i : ι) :
    WittVector.truncate n (WittVector.map (witt_taylor_eval s t v y).toRingHom
      (universal_witt_lift p Φ s n ι i)) = WittVector.truncate n (local_taylor_congruence.polynomial_degree_condition_4.witt_scalar_extension p S s n t (y
          i)) := by
  refine MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun j hj => ?_
  rw [WittVector.map_coeff, local_taylor_congruence.polynomial_degree_condition_4.witt_scalar_extension, WittVector.map_coeff, universal_witt_lift, WittCoordinateLift.map,
    WittVector.map_coeff, MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt (dep := fun _ : ι => n) hj,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, witt_taylor_eval, AlgHom.comp_apply, mapAlgHom_apply,
    map_C, RingHom.coe_coe, nested_witt_eval, aevalTower_X, Ideal.Quotient.mkₐ_eq_mk,
        local_taylor_congruence.polynomial_degree_condition_4.quotient_constant_eq_algebra_map]
  rfl

theorem witt_eval_of_coordinate_lift {ρ : WittCoordinateLift p Φ (witt_parameter_space p Φ s n)} (v : WittCoordinateLift p Φ S)
    {v' : WittCoordinateLift p Φ (local_taylor_congruence.polynomial_degree_condition_4.polynomial_index_type_1 p S s n t)}
    (hv' : ∀ g, IntegralPolynomialModel.witt_congruent n (v' g) (local_taylor_congruence.polynomial_degree_condition_4.witt_scalar_extension p S s n t (v g) *
      local_taylor_congruence.polynomial_degree_condition_4.eval_witt_coordinates ρ
          (fun g => local_taylor_congruence.polynomial_degree_condition_4.witt_scalar_extension p S s n t (v g))
              (local_taylor_congruence.polynomial_degree_condition_4.finite_witt_coordinate_lift p S s n t) g))
    (P : Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n) :
    ev (padic_matrix_set_transform p) _ v' P = witt_taylor_eval s t v v
        (ev (padic_matrix_set_transform p) _ (universal_witt_lift p Φ s n Φ * extend_witt_lift Φ ρ) P) := by
  rw [map_coordinate_eval]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun g => ?_) P
  rw [MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 (hv' g)]
  simp only [WittCoordinateLift.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
  rw [truncate_witt_scalar_extension, witt_coordinates_scalar_extension]

theorem nested_witt_eval_diagonal (v : WittCoordinateLift p Φ S)
    (H : Pol_101 (Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n) fun _ : Φ => n) :
    nested_witt_eval n v v H = ev (padic_matrix_set_transform p) _ v (flatten_polynomial_algebra p Φ n H) := by
  have h : nested_witt_eval n v v = (ev (padic_matrix_set_transform p) _ v).comp (flatten_polynomial_algebra p Φ n) := by
    refine AlgHom.coe_ringHom_injective (MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_)
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, nested_witt_eval, flatten_polynomial_algebra, aevalTower_C,
          AlgHom.id_apply]
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, nested_witt_eval, flatten_polynomial_algebra, aevalTower_X, ev_variable]
  exact DFunLike.congr_fun h H

theorem witt_taylor_unit_relation (hn : 0 < n) {η ψ ζ : Type} [Fintype η] (𝒞 : LaurentExponentData Φ η ψ ζ)
    (inv : Φ → Φ)
    (b E : ℕ) {ρ : WittCoordinateLift p Φ (witt_parameter_space p Φ s n)} (v : WittCoordinateLift p Φ S)
    (u : η → (WittVector p S)ˣ) {v' : WittCoordinateLift p Φ (local_taylor_congruence.polynomial_degree_condition_4.polynomial_index_type_1 p S s n t)}
    (hv' : ∀ g, IntegralPolynomialModel.witt_congruent n (v' g) (local_taylor_congruence.polynomial_degree_condition_4.witt_scalar_extension p S s n t (v g) *
      local_taylor_congruence.polynomial_degree_condition_4.eval_witt_coordinates ρ
          (fun g => local_taylor_congruence.polynomial_degree_condition_4.witt_scalar_extension p S s n t (v g))
              (local_taylor_congruence.polynomial_degree_condition_4.finite_witt_coordinate_lift p S s n t) g))
    (f : ψ × Φ) (R : Pol_101 (padic_matrix_set_transform p) fun _ : ζ ⊕ Option Φ => n) :
    padic_coordinate_eval (𝒞.eval_unit_relation b E v'
        (fun j => Units.map (local_taylor_congruence.polynomial_degree_condition_4.witt_scalar_extension p S s n t :
          WittVector p S →* WittVector p (local_taylor_congruence.polynomial_degree_condition_4.polynomial_index_type_1 p S s n t)) (u j)) f) R
        (𝒞.unit_coordinate_assignment inv v'
          (fun j => Units.map (local_taylor_congruence.polynomial_degree_condition_4.witt_scalar_extension p S s n t :
            WittVector p S →* WittVector p (local_taylor_congruence.polynomial_degree_condition_4.polynomial_index_type_1 p S s n t)) (u j)) f) =
      algebraMap S (local_taylor_congruence.polynomial_degree_condition_4.polynomial_index_type_1 p S s n t) ((𝒞.eval_unit_relation b E v u f).coeff 0 ^ p ^ (n
          - 1)) *
        witt_taylor_eval s t v (𝒞.unit_coordinate_assignment inv v u f) (extended_prime_polynomial p s n 𝒞 inv b E ρ f R) := by
  set Ψ := witt_taylor_eval s t v (𝒞.unit_coordinate_assignment inv v u f) with hΨ
  set w := local_taylor_congruence.polynomial_degree_condition_4.eval_witt_coordinates ρ
      (fun g => local_taylor_congruence.polynomial_degree_condition_4.witt_scalar_extension p S s n t (v g))
          (local_taylor_congruence.polynomial_degree_condition_4.finite_witt_coordinate_lift p S s n t) with h_arg_5646
  set u' := fun j =>
    Units.map (local_taylor_congruence.polynomial_degree_condition_4.witt_scalar_extension p S s n t : WittVector p S →* WittVector p
        (local_taylor_congruence.polynomial_degree_condition_4.polynomial_index_type_1 p S s n t))
        (u j) with hu'
  have hw : (fun g => WittVector.map Ψ.toRingHom (extend_witt_lift (ζ ⊕ Option Φ) ρ g)) = w :=
    funext fun g => witt_coordinates_scalar_extension v _ ρ g
  have h1 : (fun j => Units.map (WittVector.map (p := p) Ψ.toRingHom :
      WittVector p (prime_polynomial_space p Φ (ζ ⊕ Option Φ) s n) →*
        WittVector p (local_taylor_congruence.polynomial_degree_condition_4.polynomial_index_type_1 p S s n t)) ((1 : η → _) j)) = 1 :=
    funext fun j => by simp
  have hg : (𝒞.eval_unit_relation b E v' u' f).coeff 0 =
      algebraMap S _ ((𝒞.eval_unit_relation b E v u f).coeff 0) *
        Ψ ((𝒞.eval_unit_relation b E (extend_witt_lift (ζ ⊕ Option Φ) ρ) 1 f).coeff 0) := by
    have e : (𝒞.eval_unit_relation b E v' u' f).coeff 0 =
        (𝒞.eval_unit_relation b E
            ((fun g => local_taylor_congruence.polynomial_degree_condition_4.witt_scalar_extension p S s n t (v g)) * w) u' f).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply]
      rw [← map_eval_unit_relation, ← map_eval_unit_relation]
      refine congrArg (fun x => 𝒞.eval_unit_relation b E x _ f) (funext fun g => ?_)
      simp only [WittVector.constantCoeff_apply]
      exact hv' g 0 hn
    rw [e, eval_unit_relation_mul, WittVector.mul_coeff_zero, hu', map_eval_unit_relation, local_taylor_congruence.polynomial_degree_condition_4.witt_scalar_extension,
        WittVector.map_coeff,
      ← hw, ← h1, map_eval_unit_relation, WittVector.map_coeff]
    rfl
  have he : ev (padic_matrix_set_transform p) _ (𝒞.unit_coordinate_assignment inv v' u' f) R =
      Ψ (ev (padic_matrix_set_transform p) _ (universal_witt_lift p Φ s n (ζ ⊕ Option Φ) * 𝒞.unit_coordinate_assignment inv
          (extend_witt_lift (ζ ⊕ Option Φ) ρ) 1 f) R) := by
    rw [map_coordinate_eval]
    refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun i => ?_) R
    have e1 : WittVector.truncate n (𝒞.unit_coordinate_assignment inv v' u' f i) =
        WittVector.truncate n (𝒞.unit_coordinate_assignment inv
            ((fun g => local_taylor_congruence.polynomial_degree_condition_4.witt_scalar_extension p S s n t (v g)) * w) u' f i) := by
      rw [← map_unit_assignment, ← map_unit_assignment]
      refine congrArg (fun x => 𝒞.unit_coordinate_assignment inv x _ f i) (funext fun g => ?_)
      exact MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 (hv' g)
    rw [e1, unit_coordinate_assignment_mul, map_mul, hu', map_unit_assignment]
    simp only [WittCoordinateLift.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [truncate_witt_scalar_extension]
    congr 1
    all_goals first | rfl | rw [map_unit_assignment] | rw [← hw, ← h1, map_unit_assignment]
  rw [padic_coordinate_eval, hg, he, extended_prime_polynomial, map_mul, map_pow, mul_pow, map_pow]
  ring
end Trunc

section Clear
variable {p : ℕ} [Fact p.Prime] {Φ : Type} {n : ℕ}

variable (p n) in
def extended_padic_atlas (ζ : Type) : Pol_101 (padic_matrix_set_transform p) (fun _ : Option Φ => n) →ₐ[padic_matrix_set_transform p] Pol_101 (padic_matrix_set_transform p) fun _ :
    ζ ⊕ Option Φ => n :=
  ev (padic_matrix_set_transform p) _ fun o => exists_universal_support_polynomial p (fun _ : ζ ⊕ Option Φ => n) (padic_matrix_set_transform p) (Sum.inr o)

theorem eval_right_variable_embedding {ζ S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S] (z : WittCoordinateLift p (ζ ⊕ Option Φ) S)
    (X : Pol_101 (padic_matrix_set_transform p) fun _ : Option Φ => n) :
    ev (padic_matrix_set_transform p) _ z (extended_padic_atlas p n ζ X) = ev (padic_matrix_set_transform p) _ (fun o => z (Sum.inr o)) X := by
  have h : (ev (padic_matrix_set_transform p) _ z).comp (extended_padic_atlas p n ζ) = ev (padic_matrix_set_transform p) _ (fun o => z (Sum.inr o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, extended_padic_atlas, ev_variable]
    rw [MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt (dep := fun _ : ζ ⊕ Option Φ => n)
        (l := Sum.inr v.1.1) v.2, ev_variable]
    rfl
  exact DFunLike.congr_fun h X

theorem right_embedding_mem_filtration {ζ : Type} (hn : 0 < n) {X : Pol_101 (padic_matrix_set_transform p) fun _ : Option Φ => n} {c : ℝ}
    (hX : X ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 c) : extended_padic_atlas p n ζ X ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 c := by
  have h : aeval (fun v : RelationTerm (fun _ : Option Φ => n) =>
      (exists_universal_support_polynomial p (fun _ : ζ ⊕ Option Φ => n) (padic_matrix_set_transform p) (Sum.inr v.1.1)).coeff v.1.2) X ∈
      (MultivariatePolynomial_2.weighted_polynomial_filtration_1 (padic_matrix_set_transform p) fun v : RelationTerm (fun _ : ζ ⊕ Option Φ => n) => (p : ℤ) ^ v.1.2).F ⌊c *
          (p : ℝ) ^ (n - 1)⌋ := by
    refine MultivariatePolynomial_2.Mri_100.aeval_mem_complexity_filtration _ (MultivariatePolynomial_2.monotone_weight_filtration _)
      (fun a => by rw [MvPolynomial.algebraMap_eq]; exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ a)
      (fun v : RelationTerm (fun _ : Option Φ => n) => (p : ℤ) ^ v.1.2) _ _ X (fun v _ => ?_) fun a ha => ?_
    · rw [MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt v.2]
      exact MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration _ _
    · exact Int.le_floor.2
        (by exact_mod_cast (local_taylor_congruence.PolynomialCoordinates.normalized_weight_le_iff p hn a c).1 (mem_iff_support_weight_le.1 hX a ha))
  have e : extended_padic_atlas p n ζ X = aeval (fun v : RelationTerm (fun _ : Option Φ => n) =>
      (exists_universal_support_polynomial p (fun _ : ζ ⊕ Option Φ => n) (padic_matrix_set_transform p) (Sum.inr v.1.1)).coeff v.1.2) X := rfl
  rw [e, mem_iff_support_weight_le]
  intro b hb
  rw [local_taylor_congruence.PolynomialCoordinates.normalized_weight_le_iff p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)

theorem laurent_polynomial_degree_control [Finite Φ] (clear : PolynomialDifferential_3.polynomial_model_principle) (hn : 0 < n)
    {η ψ ζ : Type}
    [Fintype η]
    (𝒞 : LaurentExponentData Φ η ψ ζ) (inv : Φ → Φ) (f : ψ × Φ) (c k : ℕ)
    (H : Pol_101 (Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n) fun _ : ζ ⊕ Option Φ => n)
    (hH : ∀ a, H.coeff a ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < local_taylor_congruence.PolynomialCoordinates.relation_term_weight_2 p a → H.coeff a = 0)) :
    ∃ R' : Pol_101 (padic_matrix_set_transform p) (fun _ : ζ ⊕ Option Φ => n), R' ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (k + n * c : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (padic_matrix_set_transform p) S] (v : WittCoordinateLift p Φ S) (u : η → (WittVector p S)ˣ),
        ev (padic_matrix_set_transform p) _ (𝒞.unit_coordinate_assignment inv v u f) R' = ((v (inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * c) *
          nested_witt_eval n v (𝒞.unit_coordinate_assignment inv v u f) H := by
  classical
  have := Fintype.ofFinite Φ
  have hc := fun (h : Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n) (hh : h ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 c) =>
      clear p (padic_matrix_set_transform p) Φ n c h hn hh
  choose admissible_parameter_pair h_loc_23105 h_arg_4814 using hc
  refine ⟨∑ a ∈ H.support, monomial a 1 * extended_padic_atlas p n ζ (admissible_parameter_pair (H.coeff a) (hH a).1),
      sum_mem fun a ha => ?_, ?_⟩
  · have hk : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ k := by
      rw [local_taylor_congruence.PolynomialCoordinates.normalized_weight_le_iff p hn]
      by_contra h'
      exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
    have h1 : (monomial a 1 : Pol_101 (padic_matrix_set_transform p) fun _ : ζ ⊕ Option Φ => n) ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 k := by
      rw [mem_iff_support_weight_le]
      intro b hb
      simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
      rw [hb]
      exact hk
    have h2 := right_embedding_mem_filtration (ζ := ζ) hn (c := ((n * c : ℕ) : ℝ))
      (mem_iff_support_weight_le.2 fun b hb => le_of_eq (mem_weighted_polynomial_subspace_iff.1 (h_loc_23105 (H.coeff a) (hH a).1) b hb))
    simpa using mul_mem_weight_filtration_add_2 h1 h2
  · intro S _ _ v u
    have hm : ∀ (a : Mat_100 fun _ : ζ ⊕ Option Φ => n) (r : Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n),
        nested_witt_eval n v (𝒞.unit_coordinate_assignment inv v u f) (monomial a r) =
          ev (padic_matrix_set_transform p) _ v r * ev (padic_matrix_set_transform p) _ (𝒞.unit_coordinate_assignment inv v u f) (monomial a 1) := fun a r => by
      change eval₂ (ev (padic_matrix_set_transform p) (fun _ : Φ => n) v).toRingHom
          (fun x : RelationTerm (fun _ : ζ ⊕ Option Φ => n) =>
        (𝒞.unit_coordinate_assignment inv v u f x.1.1).coeff x.1.2) (monomial a r) = _
      simp only [eval₂_monomial, ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [map_sum]
    conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (fun o : Option Φ => 𝒞.unit_coordinate_assignment inv v u f (Sum.inr o)) = fun o =>
        o.elim 1 v * v (inv f.2) := rfl
    rw [map_mul, eval_right_variable_embedding, e, h_arg_4814 _ _ S (v (inv f.2)) v, hm]
    ring
end Clear

end MvPolynomialToUnivariate

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
