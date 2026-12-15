import P.PolynomialSizeBounds_M87570
import P.ScaledWeightEqWeights_M23085

section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.FiniteIndexData w_arith.V.local_taylor_congruence
open w_arith.V.local_taylor_congruence.polynomial_degree_condition_4 w_arith.V.local_taylor_congruence.PolynomialCoordinates
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion MonicPlaneModel)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section Classes
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : LaurentExponentData Φ η ψ ζ)

private theorem eval_laurent_term_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (v : Φ → R)
    (u : η → Rˣ)
    (μ : Φ × (η → ℤ)) :
    eval_laurent_term_1 (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) μ = φ (eval_laurent_term_1 v u μ) := by
  simp only [eval_laurent_term_1, map_mul]
  congr 1
  have h := Units.coe_map (φ : R →* R') (∏ j, u j ^ μ.2 j)
  rw [MonoidHom.coe_coe] at h
  rw [← h, map_prod]
  simp only [map_zpow]

private theorem eval_laurent_term_mul {R : Type} [CommRing R] (v w : Φ → R) (u : η → Rˣ) (μ : Φ × (η → ℤ)) :
    eval_laurent_term_1 (v * w) u μ = eval_laurent_term_1 v u μ * eval_laurent_term_1 w 1 μ := by
  simp only [eval_laurent_term_1, Pi.mul_apply, Pi.one_apply, one_zpow, Finset.prod_const_one, Units.val_one,
      mul_one]
  ring

private theorem map_eval_unit_relation {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ)
    (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) :
    𝒞.eval_unit_relation b D (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f =
        φ (𝒞.eval_unit_relation b D v u f) := by
  simp only [LaurentExponentData.eval_unit_relation, LaurentExponentData.local_exponent_sum_sub_correction, eval_laurent_term_map, map_mul, map_pow]

private theorem eval_unit_relation_mul {R : Type} [CommRing R] (b D : ℕ) (v w : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.eval_unit_relation b D (v * w) u f = 𝒞.eval_unit_relation b D v u f * 𝒞.eval_unit_relation b D w 1 f := by
  simp only [LaurentExponentData.eval_unit_relation, LaurentExponentData.local_exponent_sum_sub_correction, eval_laurent_term_mul, Pi.mul_apply]
  ring

private theorem eval_unit_relation_add_degree {R : Type} [CommRing R] (b D D' : ℕ) (v : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.eval_unit_relation b (D + D') v u f = 𝒞.eval_unit_relation b D v u f * v f.2 ^ D' := by
  simp only [LaurentExponentData.eval_unit_relation, pow_add]
  ring

private theorem map_unit_assignment {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ)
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

private theorem unit_coordinate_assignment_mul {R : Type} [CommRing R] (inv : Φ → Φ) (v w : Φ → R) (u : η → Rˣ)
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

private theorem unit_assignment_coeff_condition {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : MultivariatePolynomial_2.Mri_100 S} {m : ℕ}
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

private theorem unit_relation_coeff_condition {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : MultivariatePolynomial_2.Mri_100 S} {m : ℕ}
    {w : Φ → WittVector p S} (hw : ∀ g, MultivariatePolynomial_2.witt_coefficient_condition Ψ 0 m (w g)) (b D : ℕ) (f : ψ × Φ) :
    MultivariatePolynomial_2.witt_coefficient_condition Ψ 0 m (𝒞.eval_unit_relation b D w 1 f) := by
  simp only [LaurentExponentData.eval_unit_relation, LaurentExponentData.local_exponent_sum_sub_correction, eval_laurent_term_1, Pi.one_apply, one_zpow, Finset.prod_const_one,
      Units.val_one,
    mul_one]
  exact (((hw _).pow b).mul ((hw _).pow D)).ideal_morphism_transport (by ring)
end Classes

private abbrev witt_parameter_space (p : ℕ) [Fact p.Prime] (Φ : Type) (s n : ℕ) : Type :=
  Pol_101 (Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n) fun _ : Fin s => n

private abbrev prime_polynomial_space (p : ℕ) [Fact p.Prime] (Φ ι : Type) (s n : ℕ) : Type :=
  Pol_101 (Pol_101 (Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n) fun _ : ι => n) fun _ : Fin s => n

section Universal
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n : ℕ}

private def extend_witt_lift (ι : Type) (ρ : WittCoordinateLift p Φ (witt_parameter_space p Φ s n)) :
    WittCoordinateLift p Φ (prime_polynomial_space p Φ ι s n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)

variable (p Φ s n) in
private def universal_witt_lift (ι : Type) : WittCoordinateLift p ι (prime_polynomial_space p Φ ι s n) :=
  WittCoordinateLift.map C (exists_universal_support_polynomial p (fun _ : ι => n) (Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n))

private theorem witt_filtration_of_coordinate_lift (hn : 0 < n) {N : ℝ} {ρ : WittCoordinateLift p Φ (witt_parameter_space p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (N * finrank_adjoin_le_card_of_galois_labels p 1 J)) (f : Φ) :
    MultivariatePolynomial_2.witt_coefficient_condition (iterated_polynomial_filtration (K := padic_matrix_set_transform p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 0 (n - 1)
        (extend_witt_lift ι ρ f) :=
  MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer.add fun j hj => by
    rw [WittVector.map_coeff, zero_mul]
    exact nested_variable_mem_filtration (hρ f j (by omega))

private theorem witt_filtration_variable (hn : 0 < n) (N : ℝ) (i : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (iterated_polynomial_filtration (K := padic_matrix_set_transform p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 1 (n - 1)
        (universal_witt_lift p Φ s n ι i) :=
  fun j hj => by
    rw [universal_witt_lift, WittCoordinateLift.map, WittVector.map_coeff, MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt (by omega : j < n),
        one_mul]
    exact nested_variable_mem_weight_piece _

private theorem witt_filtration_of_lift_condition (hn : 0 < n) (N : ℝ)
    {z : WittCoordinateLift p ι (prime_polynomial_space p Φ ι s n)}
    (hz : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition (iterated_polynomial_filtration (K := padic_matrix_set_transform p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 1 (n - 1) (z i))
    {k : ℕ} {R : Pol_101 (padic_matrix_set_transform p) fun _ : ι => n} (hR : R ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 k) :
    ev (padic_matrix_set_transform p) _ z R ∈
      (iterated_polynomial_filtration (K := padic_matrix_set_transform p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  refine MultivariatePolynomial_2.Mri_100.aeval_mem_complexity_filtration _ iterated_filtration_monotone constant_mem_filtration_zero (fun v => (p : ℤ) ^ v.1.2) _ _ R
      (fun v _ => ?_)
    fun a ha => ?_
  · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
    rw [one_mul] at this
    exact this
  · have := (normalized_weight_le_iff p hn a k).1 (mem_iff_support_weight_le.1 hR a ha)
    change relation_term_weight_2 p a ≤ _
    exact_mod_cast this

variable (p Φ n) in
private def flatten_polynomial_algebra : (Pol_101 (Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n) fun _ : Φ => n) →ₐ[padic_matrix_set_transform p] Pol_101 (padic_matrix_set_transform p) fun _ :
    Φ => n :=
  aevalTower (AlgHom.id (padic_matrix_set_transform p) _) X

private theorem flatten_monomial (a : Mat_100 fun _ : Φ => n) (r : Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n) :
    flatten_polynomial_algebra p Φ n (monomial a r) = r * monomial a 1 := by
  change eval₂ (AlgHom.id (padic_matrix_set_transform p) (Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n)).toRingHom X (monomial a r) = _
  rw [eval₂_monomial, monomial_eq, C_1, one_mul]
  rfl

private theorem flatten_of_weight_bound (hn : 0 < n) {c : ℝ} {k : ℕ}
    (H : Pol_101 (Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n) fun _ : Φ => n)
    (hH : ∀ a, H.coeff a ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < relation_term_weight_2 p a → H.coeff a = 0)) :
    flatten_polynomial_algebra p Φ n H ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (c + k) := by
  classical
  rw [H.as_sum, map_sum]
  refine sum_mem fun a ha => ?_
  have hk : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ k := by
    rw [normalized_weight_le_iff p hn]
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
private def transform_polynomial_atlas (ρ : WittCoordinateLift p Φ (witt_parameter_space p Φ s n)) (J : Mat_100 fun _ : Fin s => n)
    (P : Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n) : Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n :=
  flatten_polynomial_algebra p Φ n ((ev (padic_matrix_set_transform p) _ (universal_witt_lift p Φ s n Φ * extend_witt_lift Φ ρ) P).coeff J)

private theorem elimination_bound_of_support (hn : 0 < n) {N : ℕ} {ρ : WittCoordinateLift p Φ (witt_parameter_space p Φ s n)}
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
private def extended_prime_polynomial {η ψ ζ : Type} [Fintype η] (𝒞 : LaurentExponentData Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ)
    (ρ : WittCoordinateLift p Φ (witt_parameter_space p Φ s n)) (f : ψ × Φ)
    (R : Pol_101 (padic_matrix_set_transform p) fun _ : ζ ⊕ Option Φ => n) :
    prime_polynomial_space p Φ (ζ ⊕ Option Φ) s n :=
  (𝒞.eval_unit_relation b E (extend_witt_lift (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) *
    ev (padic_matrix_set_transform p) _ (universal_witt_lift p Φ s n (ζ ⊕ Option Φ) * 𝒞.unit_coordinate_assignment inv
        (extend_witt_lift (ζ ⊕ Option Φ) ρ) 1 f) R

private theorem laurent_witt_coefficient_bound (hn : 0 < n) {N : ℝ} {ρ : WittCoordinateLift p Φ (witt_parameter_space p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (N * finrank_adjoin_le_card_of_galois_labels p 1 J))
    {η ψ ζ : Type}
    [Fintype η] (𝒞 : LaurentExponentData Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ) (f : ψ × Φ) {k : ℕ}
    {R : Pol_101 (padic_matrix_set_transform p) fun _ : ζ ⊕ Option Φ => n} (hR : R ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 k) :
    extended_prime_polynomial p s n 𝒞 inv b E ρ f R ∈
      (iterated_polynomial_filtration (K := padic_matrix_set_transform p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p n N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := iterated_polynomial_filtration (K := padic_matrix_set_transform p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p n N
  have hw : ∀ g, MultivariatePolynomial_2.witt_coefficient_condition Ψ 0 (n - 1) (extend_witt_lift (ζ ⊕ Option Φ) ρ g) := witt_filtration_of_coordinate_lift hn hρ
  have h_loc_16210 : (𝒞.eval_unit_relation b E (extend_witt_lift (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    pow_mem_filtration_zero Ψ (by simpa using unit_relation_coeff_condition 𝒞 hw b E f 0 (Nat.zero_le _)) _
  have exi_115 := witt_filtration_of_lift_condition hn N (z := universal_witt_lift p Φ s n (ζ ⊕ Option Φ) *
    𝒞.unit_coordinate_assignment inv (extend_witt_lift (ζ ⊕ Option Φ) ρ) 1 f)
    (fun i => ((witt_filtration_variable hn N i).mul (unit_assignment_coeff_condition 𝒞 inv hw f i)).ideal_morphism_transport (by ring)) hR
  unfold extended_prime_polynomial
  simpa only [zero_add] using Ψ.mul h_loc_16210 exi_115
end Universal

section Trunc
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n t : ℕ} {S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S]

variable (n) in
private def nested_witt_eval (v : WittCoordinateLift p Φ S) (y : WittCoordinateLift p ι S) :
    (Pol_101 (Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n) fun _ : ι => n) →ₐ[padic_matrix_set_transform p] S :=
  aevalTower (ev (padic_matrix_set_transform p) _ v) fun x => (y x.1.1).coeff x.1.2

variable (s t) in
private def witt_taylor_eval (v : WittCoordinateLift p Φ S) (y : WittCoordinateLift p ι S) :
    (prime_polynomial_space p Φ ι s n) →ₐ[padic_matrix_set_transform p] polynomial_index_type_1 p S s n t :=
  (Ideal.Quotient.mkₐ (padic_matrix_set_transform p) _).comp (mapAlgHom (nested_witt_eval n v y))

private theorem witt_taylor_eval_eq_mk (v : WittCoordinateLift p Φ S) (y : WittCoordinateLift p ι S)
    (P : prime_polynomial_space p Φ ι s n) :
    witt_taylor_eval s t v y P = Ideal.Quotient.mk (atlas_relation_ideal p S s n t)
      (MvPolynomial.map (nested_witt_eval n v y : (Pol_101 (Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n) fun _ : ι => n) →+* S)
          P) := rfl

private theorem witt_taylor_eval_constant (v : WittCoordinateLift p Φ S) (y : WittCoordinateLift p ι S) (P : witt_parameter_space p Φ s n) :
    witt_taylor_eval s t v y (MvPolynomial.map C P) =
      eval₂Hom (ev (padic_matrix_set_transform p) _ fun f => WittVector.map (algebraMap S (polynomial_index_type_1 p S s n t))
          (v f)).toRingHom
        (fun x : RelationTerm (fun _ : Fin s => n) => (finite_witt_coordinate_lift p S s n t x.1.1).coeff x.1.2) P := by
  have h : (witt_taylor_eval (ι := ι) s t v y).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev (padic_matrix_set_transform p) _ fun f => WittVector.map (algebraMap S (polynomial_index_type_1 p S s n t))
          (v f)).toRingHom
        (fun x : RelationTerm (fun _ : Fin s => n) => (finite_witt_coordinate_lift p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [witt_taylor_eval, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, nested_witt_eval,
          aevalTower_C,
        Ideal.Quotient.mkₐ_eq_mk, quotient_constant_eq_algebra_map]
      exact (map_coordinate_eval (IsScalarTower.toAlgHom (padic_matrix_set_transform p) S (polynomial_index_type_1 p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [witt_taylor_eval, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk,
          finite_witt_coordinate_lift, WittCoordinateLift.map,
        WittVector.map_coeff, MultivariatePolynomialTheory.support_polynomial_top_coeff]
  exact DFunLike.congr_fun h P

private theorem witt_coordinates_scalar_extension (v : WittCoordinateLift p Φ S) (y : WittCoordinateLift p ι S)
    (ρ : WittCoordinateLift p Φ (witt_parameter_space p Φ s n)) (f : Φ) :
    WittVector.map (witt_taylor_eval s t v y).toRingHom (extend_witt_lift ι ρ f) =
      eval_witt_coordinates ρ (fun g => witt_scalar_extension p S s n t (v g)) (finite_witt_coordinate_lift p S s n t) f := by
  rw [extend_witt_lift, map_add, map_one, eval_witt_coordinates]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact witt_taylor_eval_constant v y _

private theorem truncate_witt_scalar_extension (v : WittCoordinateLift p Φ S) (y : WittCoordinateLift p ι S) (i : ι) :
    WittVector.truncate n (WittVector.map (witt_taylor_eval s t v y).toRingHom
        (universal_witt_lift p Φ s n ι i)) =
      WittVector.truncate n (witt_scalar_extension p S s n t (y i)) := by
  refine MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun j hj => ?_
  rw [WittVector.map_coeff, witt_scalar_extension, WittVector.map_coeff, universal_witt_lift, WittCoordinateLift.map,
      WittVector.map_coeff,
    MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt (dep := fun _ : ι => n) hj, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    witt_taylor_eval, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, nested_witt_eval,
        aevalTower_X,
    Ideal.Quotient.mkₐ_eq_mk, quotient_constant_eq_algebra_map]
  rfl

private theorem witt_eval_of_coordinate_lift {ρ : WittCoordinateLift p Φ (witt_parameter_space p Φ s n)} (v : WittCoordinateLift p Φ S)
    {v' : WittCoordinateLift p Φ (polynomial_index_type_1 p S s n t)}
    (hv' : ∀ g, MonicPlaneModel n (v' g) (witt_scalar_extension p S s n t (v g) *
      eval_witt_coordinates ρ (fun g => witt_scalar_extension p S s n t (v g)) (finite_witt_coordinate_lift p S s n t) g))
    (P : Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n) :
    ev (padic_matrix_set_transform p) _ v' P = witt_taylor_eval s t v v
        (ev (padic_matrix_set_transform p) _ (universal_witt_lift p Φ s n Φ * extend_witt_lift Φ ρ) P) := by
  rw [map_coordinate_eval]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun g => ?_) P
  rw [MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 (hv' g)]
  simp only [WittCoordinateLift.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
  rw [truncate_witt_scalar_extension, witt_coordinates_scalar_extension]

private theorem nested_witt_eval_diagonal (v : WittCoordinateLift p Φ S)
    (H : Pol_101 (Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n) fun _ : Φ => n) :
    nested_witt_eval n v v H = ev (padic_matrix_set_transform p) _ v (flatten_polynomial_algebra p Φ n H) := by
  have h : nested_witt_eval n v v = (ev (padic_matrix_set_transform p) _ v).comp (flatten_polynomial_algebra p Φ n) := by
    refine AlgHom.coe_ringHom_injective (MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_)
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, nested_witt_eval, flatten_polynomial_algebra, aevalTower_C,
          AlgHom.id_apply]
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, nested_witt_eval, flatten_polynomial_algebra, aevalTower_X, ev_variable]
  exact DFunLike.congr_fun h H

private theorem witt_taylor_unit_relation (hn : 0 < n) {η ψ ζ : Type} [Fintype η] (𝒞 : LaurentExponentData Φ η ψ ζ)
    (inv : Φ → Φ)
    (b E : ℕ) {ρ : WittCoordinateLift p Φ (witt_parameter_space p Φ s n)} (v : WittCoordinateLift p Φ S)
    (u : η → (WittVector p S)ˣ) {v' : WittCoordinateLift p Φ (polynomial_index_type_1 p S s n t)}
    (hv' : ∀ g, MonicPlaneModel n (v' g) (witt_scalar_extension p S s n t (v g) *
      eval_witt_coordinates ρ (fun g => witt_scalar_extension p S s n t (v g)) (finite_witt_coordinate_lift p S s n t) g))
    (f : ψ × Φ) (R : Pol_101 (padic_matrix_set_transform p) fun _ : ζ ⊕ Option Φ => n) :
    padic_coordinate_eval (𝒞.eval_unit_relation b E v'
        (fun j => Units.map (witt_scalar_extension p S s n t :
            WittVector p S →* WittVector p (polynomial_index_type_1 p S s n t)) (u j)) f) R
        (𝒞.unit_coordinate_assignment inv v'
          (fun j => Units.map (witt_scalar_extension p S s n t :
              WittVector p S →* WittVector p (polynomial_index_type_1 p S s n t)) (u j)) f) =
      algebraMap S (polynomial_index_type_1 p S s n t) ((𝒞.eval_unit_relation b E v u f).coeff 0 ^ p ^ (n - 1)) *
        witt_taylor_eval s t v (𝒞.unit_coordinate_assignment inv v u f) (extended_prime_polynomial p s n 𝒞 inv b E ρ f R) := by
  set Ψ := witt_taylor_eval s t v (𝒞.unit_coordinate_assignment inv v u f) with hΨ
  set w := eval_witt_coordinates ρ (fun g => witt_scalar_extension p S s n t (v g)) (finite_witt_coordinate_lift p S s n t) with h_arg_5646
  set u' := fun j =>
    Units.map (witt_scalar_extension p S s n t : WittVector p S →* WittVector p (polynomial_index_type_1 p S s n t))
        (u j) with hu'
  have hw : (fun g => WittVector.map Ψ.toRingHom (extend_witt_lift (ζ ⊕ Option Φ) ρ g)) = w :=
    funext fun g => witt_coordinates_scalar_extension v _ ρ g
  have h1 : (fun j => Units.map (WittVector.map (p := p) Ψ.toRingHom :
      WittVector p (prime_polynomial_space p Φ (ζ ⊕ Option Φ) s n) →*
        WittVector p (polynomial_index_type_1 p S s n t)) ((1 : η → _) j)) = 1 :=
    funext fun j => by simp
  have hg : (𝒞.eval_unit_relation b E v' u' f).coeff 0 =
      algebraMap S _ ((𝒞.eval_unit_relation b E v u f).coeff 0) *
        Ψ ((𝒞.eval_unit_relation b E (extend_witt_lift (ζ ⊕ Option Φ) ρ) 1 f).coeff 0) := by
    have e : (𝒞.eval_unit_relation b E v' u' f).coeff 0 =
        (𝒞.eval_unit_relation b E ((fun g => witt_scalar_extension p S s n t (v g)) * w) u' f).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply]
      rw [← map_eval_unit_relation, ← map_eval_unit_relation]
      refine congrArg (fun x => 𝒞.eval_unit_relation b E x _ f) (funext fun g => ?_)
      simp only [WittVector.constantCoeff_apply]
      exact hv' g 0 hn
    rw [e, eval_unit_relation_mul, WittVector.mul_coeff_zero, hu', map_eval_unit_relation, witt_scalar_extension, WittVector.map_coeff,
        ← hw, ← h1,
      map_eval_unit_relation, WittVector.map_coeff]
    rfl
  have he : ev (padic_matrix_set_transform p) _ (𝒞.unit_coordinate_assignment inv v' u' f) R =
      Ψ (ev (padic_matrix_set_transform p) _ (universal_witt_lift p Φ s n (ζ ⊕ Option Φ) * 𝒞.unit_coordinate_assignment inv
          (extend_witt_lift (ζ ⊕ Option Φ) ρ) 1 f) R) := by
    rw [map_coordinate_eval]
    refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun i => ?_) R
    have e1 : WittVector.truncate n (𝒞.unit_coordinate_assignment inv v' u' f i) =
        WittVector.truncate n (𝒞.unit_coordinate_assignment inv
            ((fun g => witt_scalar_extension p S s n t (v g)) * w) u' f i) := by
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
private def extended_padic_atlas (ζ : Type) : Pol_101 (padic_matrix_set_transform p) (fun _ : Option Φ => n) →ₐ[padic_matrix_set_transform p] Pol_101 (padic_matrix_set_transform p) fun _ :
    ζ ⊕ Option Φ => n :=
  ev (padic_matrix_set_transform p) _ fun o => exists_universal_support_polynomial p (fun _ : ζ ⊕ Option Φ => n) (padic_matrix_set_transform p) (Sum.inr o)

private theorem eval_right_variable_embedding {ζ S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S] (z : WittCoordinateLift p (ζ ⊕ Option Φ) S)
    (X : Pol_101 (padic_matrix_set_transform p) fun _ : Option Φ => n) :
    ev (padic_matrix_set_transform p) _ z (extended_padic_atlas p n ζ X) = ev (padic_matrix_set_transform p) _ (fun o => z (Sum.inr o)) X := by
  have h : (ev (padic_matrix_set_transform p) _ z).comp (extended_padic_atlas p n ζ) = ev (padic_matrix_set_transform p) _ (fun o => z (Sum.inr o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, extended_padic_atlas, ev_variable]
    rw [MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt (dep := fun _ : ζ ⊕ Option Φ => n)
        (l := Sum.inr v.1.1) v.2, ev_variable]
    rfl
  exact DFunLike.congr_fun h X

private theorem right_embedding_mem_filtration {ζ : Type} (hn : 0 < n) {X : Pol_101 (padic_matrix_set_transform p) fun _ : Option Φ => n} {c : ℝ}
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
    · exact Int.le_floor.2 (by exact_mod_cast (normalized_weight_le_iff p hn a c).1 (mem_iff_support_weight_le.1 hX a ha))
  have e : extended_padic_atlas p n ζ X = aeval (fun v : RelationTerm (fun _ : Option Φ => n) =>
      (exists_universal_support_polynomial p (fun _ : ζ ⊕ Option Φ => n) (padic_matrix_set_transform p) (Sum.inr v.1.1)).coeff v.1.2) X := rfl
  rw [e, mem_iff_support_weight_le]
  intro b hb
  rw [normalized_weight_le_iff p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)

private theorem laurent_polynomial_degree_control [Finite Φ] (clear : mv_polynomial_degree_condition_3) (hn : 0 < n) {η ψ ζ : Type}
    [Fintype η]
    (𝒞 : LaurentExponentData Φ η ψ ζ) (inv : Φ → Φ) (f : ψ × Φ) (c k : ℕ)
    (H : Pol_101 (Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n) fun _ : ζ ⊕ Option Φ => n)
    (hH : ∀ a, H.coeff a ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < relation_term_weight_2 p a → H.coeff a = 0)) :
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
      rw [normalized_weight_le_iff p hn]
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

private theorem sum_sq_window_le {a : ℕ} {G G' : ℕ → ℕ} (h : SiegelGeneratorStep a G G') {g n t N : ℕ} (hN : N ≤ G g) :
    n * N * t ≤ G' (g + n + t) := by
  obtain ⟨⟨hmono, h_le_3110⟩, exists_strip_exp_power⟩ := h
  have hsq : ∀ y, y * y ≤ G y := fun y => by
    have h1 : y * y ≤ (a + y + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (a + y + 2) ^ 2 ≤ (a + y + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num : 2 ≤ 10 ^ 2)
          (Nat.pow_le_pow_left (by omega) 2))
    exact h1.trans (h2.trans (h_le_3110 y))
  have local_valuation_transfer_of_variable_family : id ≤ G := fun y => (Nat.le_mul_self y).trans (hsq y)
  have h1 : n * t ≤ G (g + n + t) :=
    (Nat.mul_le_mul (by omega : n ≤ g + n + t) (by omega : t ≤ g + n + t)).trans (hsq _)
  have h2 : N ≤ G (g + n + t) := hN.trans (hmono (by omega))
  have h4 : G (G (g + n + t)) ≤ G^[9] (g + n + t) := by
    rw [show G^[9] (g + n + t) = G^[7] (G^[2] (g + n + t)) by rw [← Function.iterate_add_apply]]
    exact Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 7 (G^[2] (g + n + t))
  calc n * N * t = (n * t) * N := by ring
    _ ≤ G (g + n + t) * G (g + n + t) := Nat.mul_le_mul h1 h2
    _ ≤ G (G (g + n + t)) := hsq _
    _ ≤ G^[9] (g + n + t) := h4
    _ ≤ G' (g + n + t) := exists_strip_exp_power _

section Shift
variable {p : ℕ} [Fact p.Prime] {s n t : ℕ} {S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S]

private theorem aeval_support_polynomial_1 (T : WittCoordinateLift p (Fin s) S) (N : Pol_101 (padic_matrix_set_transform p) fun _ : Fin s => n) :
    ev (padic_matrix_set_transform p) _ ((fun i => witt_scalar_extension p S s n t (T i)) + finite_witt_coordinate_lift p S s n t) N =
      Ideal.Quotient.mk _ (ev (padic_matrix_set_transform p) _ (WittCoordinateLift.map C T + exists_universal_support_polynomial p _ S) N) := by
  have e : (fun i => witt_scalar_extension p S s n t (T i)) + finite_witt_coordinate_lift p S s n t =
      WittCoordinateLift.map (Ideal.Quotient.mkₐ (padic_matrix_set_transform p) (atlas_relation_ideal p S s n t) :
        (Pol_101 S fun _ : Fin s => n) →+* polynomial_index_type_1 p S s n t) (WittCoordinateLift.map C T + exists_universal_support_polynomial p _ S) := by
    rw [WittCoordinateLift.witt_lift_map_add]
    congr 1
  rw [e, ← map_coordinate_eval, Ideal.Quotient.mkₐ_eq_mk]

private theorem taylor_coeff_eq_eval_derivative (T : WittCoordinateLift p (Fin s) S) (N : Pol_101 (padic_matrix_set_transform p) fun _ : Fin s => n)
    (J : Mat_100 fun _ : Fin s => n) :
    (ev (padic_matrix_set_transform p) _ (WittCoordinateLift.map C T + exists_universal_support_polynomial p _ S) N).coeff J = ev (padic_matrix_set_transform p) _ T (D p _ J N) := by
  classical
  rw [exists_eval_sub_eq_sum (WittCoordinateLift.map C T) (exists_universal_support_polynomial p _ S) N (s := insert J (eventually_distance_bound_of_rationality p _ (padic_matrix_set_transform p) N).support)
    (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
  · rw [universal_support_eval_eq_map, map_monomial, map_one, eval_map_const, coeff_C_mul, coeff_monomial]
    simp
  · intro I _ hI
    rw [universal_support_eval_eq_map, map_monomial, map_one, eval_map_const, coeff_C_mul, coeff_monomial]
    simp [hI]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h
end Shift

theorem arithmetic_polynomial_reduction_1 : arithmetic_polynomial_height := by
  intro clear a G G' exists_square_parameter_configuration witt_polynomial_lift_2 γ Φ _ _ s 𝓜 I n t g hvalid hn
  obtain ⟨valuation_transfer_of_weights, hcomp, noe_100⟩ := hvalid
  obtain ⟨N, h_loc_18399, hN⟩ := witt_polynomial_lift_2 γ Φ Unit s 𝓜 I g valuation_transfer_of_weights hcomp noe_100
  refine ⟨n * N * t, sum_sq_window_le exists_square_parameter_configuration h_loc_18399, fun p _ c hc => ?_⟩
  obtain ⟨ρ, hρ, h_loc_20176⟩ := hN p (padic_matrix_set_transform p) n (t + 1) c hn hc
  have h_loc_17569 : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 ((N : ℝ) * finrank_adjoin_le_card_of_galois_labels p 1 J) :=
    fun f j hj J => (hρ f j hj).2 J
  have h_loc_3585 : ∀ (S : Type) [CommRing S] [Algebra (padic_matrix_set_transform p) S] (T : WittCoordinateLift p (Fin s) S)
      (Θ : WittVector p S)
      (v : WittCoordinateLift p Φ S), WittCoordinatePoint 𝓜 p c T Θ v → ∃ (scale_eq_1 : WittVector p (polynomial_index_type_1 p S s n t))
        (v' : WittCoordinateLift p Φ (polynomial_index_type_1 p S s n t)),
        WittCoordinatePoint 𝓜 p c ((fun i => witt_scalar_extension p S s n t (T i)) + finite_witt_coordinate_lift p S s n t) scale_eq_1 v' ∧
        ∀ g, MonicPlaneModel n (v' g) (witt_scalar_extension p S s n t (v g) *
          eval_witt_coordinates ρ (fun g => witt_scalar_extension p S s n t (v g)) (finite_witt_coordinate_lift p S s n t) g) := by
    intro S _ _ T Θ v exists_ad_nilpotent_eigenvector_of_row_pairings
    have hc' : ∀ g, witt_scalar_extension p S s n t (WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)) =
        WittVector.map (algebraMap (padic_matrix_set_transform p) (polynomial_index_type_1 p S s n t)) (c g) := fun g => by
      ext j
      simp only [witt_scalar_extension, WittVector.map_coeff]
      exact (IsScalarTower.algebraMap_apply (padic_matrix_set_transform p) S (polynomial_index_type_1 p S s n t) _).symm
    have h_loc_4584 := polynomial_relation_map 𝓜 (witt_scalar_extension p S s n t) exists_ad_nilpotent_eigenvector_of_row_pairings
    simp only [hc'] at h_loc_4584
    have h_loc_9653 : ∀ J' : Mat_100 fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ finrank_adjoin_le_card_of_galois_labels p 1 J' →
        ev (padic_matrix_set_transform p) _ (finite_witt_coordinate_lift p S s n t) (monomial J' 1) = 0 := fun J' hJ' => by
      rw [quotient_coordinate_lift_eq, map_monomial, map_one]
      exact Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
    exact h_loc_20176 (polynomial_index_type_1 p S s n t) (fun i => witt_scalar_extension p S s n t (T i))
      (finite_witt_coordinate_lift p S s n t) (witt_scalar_extension p S s n t Θ) (fun f => witt_scalar_extension p S s n t (v f)) h_loc_4584 h_loc_9653
  refine ⟨fun J P => transform_polynomial_atlas p s n ρ J P, fun J blo_104 => ⟨fun k P hP => ?_, ?_, ?_⟩⟩
  · have h := elimination_bound_of_support hn h_loc_17569 J blo_104 hP
    refine mem_iff_support_weight_le.2 fun b hb => ((mem_iff_support_weight_le.1 h) b hb).trans ?_
    have hle : N * t ≤ n * N * t := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hn
    push_cast
    have hle' : ((N * t : ℕ) : ℝ) ≤ ((n * N * t : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hle'
    linarith
  · intro η ψ ζ _ _ 𝒞 b E k P hP f
    obtain ⟨R, hR, h_loc_22674⟩ := hP f
    have hY := laurent_witt_coefficient_bound (s := s) hn h_loc_17569 𝒞 𝓜.inv b E f hR
    have hH : ∀ a, ((extended_prime_polynomial p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a ∈
        weight_filtration_1 p _ (padic_matrix_set_transform p) 1 ((N * t : ℕ) : ℝ) ∧ ((k : ℤ) * (p : ℤ) ^ (n - 1) < relation_term_weight_2 p a →
          ((extended_prime_polynomial p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a = 0) :=
      fun a => ⟨mem_iff_support_weight_le.2 fun b hb => ((mem_iff_support_weight_le.1 (hY J a).1) b hb).trans (by
        push_cast
        exact mul_le_mul_of_nonneg_left blo_104 (Nat.cast_nonneg N)), (hY J a).2⟩
    obtain ⟨R', h_loc_12151, h_arg_9227⟩ := laurent_polynomial_degree_control clear hn 𝒞 𝓜.inv f (N * t) k _ hH
    refine ⟨R', by rwa [← Nat.mul_assoc] at h_loc_12151, ?_⟩
    intro S _ _ T Θ v u exists_ad_nilpotent_eigenvector_of_row_pairings
    obtain ⟨scale_eq_1, v', h_loc_14615, hv'⟩ := h_loc_3585 S T Θ v exists_ad_nilpotent_eigenvector_of_row_pairings
    have complex_function_pairing := h_loc_22674 (polynomial_index_type_1 p S s n t) _ scale_eq_1 v'
      (fun j => Units.map (witt_scalar_extension p S s n t :
          WittVector p S →* WittVector p (polynomial_index_type_1 p S s n t)) (u j)) h_loc_14615
    rw [witt_eval_of_coordinate_lift v hv', witt_taylor_unit_relation hn 𝒞 𝓜.inv b E v u hv' f R, witt_taylor_eval_eq_mk,
      witt_taylor_eval_eq_mk, ← quotient_constant_eq_algebra_map, ← map_mul] at complex_function_pairing
    have hcoeff := coeff_eq_of_weight_le complex_function_pairing blo_104
    rw [coeff_map, coeff_C_mul, coeff_map, RingHom.coe_coe, RingHom.coe_coe,
        nested_witt_eval_diagonal] at hcoeff
    have hh := (valuation_transfer_of_weights (WittVector p S) _ T Θ v (witt_condition_base_change _ hc) exists_ad_nilpotent_eigenvector_of_row_pairings.1 exists_ad_nilpotent_eigenvector_of_row_pairings.2.1 exists_ad_nilpotent_eigenvector_of_row_pairings.2.2).2.1 f.2
    have hinv : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
    have ten_101 : (v f.2 ^ (n * N * t)).coeff 0 = (v f.2).coeff 0 ^ (n * N * t) := by
      simp only [← WittVector.constantCoeff_apply, map_pow]
    have hab : ((v f.2).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
        ((v (𝓜.inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
      rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow,
          hinv, one_pow]
    change ev (padic_matrix_set_transform p) _ v (flatten_polynomial_algebra p Φ n _) = _
    rw [hcoeff, padic_coordinate_eval, h_arg_9227 S v u, eval_unit_relation_add_degree, WittVector.mul_coeff_zero, ten_101]
    linear_combination (-((𝒞.eval_unit_relation b E v u f).coeff 0 ^ p ^ (n - 1) *
      nested_witt_eval n v (𝒞.unit_coordinate_assignment 𝓜.inv v u f)
          ((extended_prime_polynomial p s n 𝒞 𝓜.inv b E ρ f R).coeff J))) * hab
  · intro bounded_range_condition P P' height_bound_prod S _ _ T Θ v exists_ad_nilpotent_eigenvector_of_row_pairings
    obtain ⟨scale_eq_1, v', h_loc_14615, hv'⟩ := h_loc_3585 S T Θ v exists_ad_nilpotent_eigenvector_of_row_pairings
    have h := height_bound_prod _ _ scale_eq_1 v' h_loc_14615
    rw [witt_eval_of_coordinate_lift v hv', witt_eval_of_coordinate_lift v hv', ← map_mul, aeval_support_polynomial_1, witt_taylor_eval_eq_mk] at h
    have hcoeff := coeff_eq_of_weight_le h blo_104
    rw [taylor_coeff_eq_eval_derivative, coeff_map, coeff_mul, map_sum] at hcoeff
    rw [hcoeff]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, RingHom.coe_coe, nested_witt_eval_diagonal, nested_witt_eval_diagonal]
    rfl

end w_arith.V.CoprimeSumHypotheses
