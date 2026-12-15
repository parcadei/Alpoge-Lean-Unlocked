module
public import P.ScaledWeightEqWeights_M66201

@[expose] public section

noncomputable section
namespace w_arith.V.local_taylor_congruence
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.ArithmeticReduction
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion MonicPlaneModel)

namespace polynomial_degree_condition_4
open PolynomialCoordinates

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B)

theorem polynomial_relation_map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S} {T : Fin s → S} {Θ : S}
    {v : Φ → S} (h : DifferentialGenericPoint 𝓜 c T Θ v) :
    DifferentialGenericPoint 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, eval_nested_mv_polynomial (fun g => f (c g)) (fun i => f (T i)) P = f (eval_nested_mv_polynomial c T P) := fun P => by
    rw [eval_nested_mv_polynomial, eval_nested_mv_polynomial, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, eval_polynomial_mv_polynomial (fun g => f (c g)) (fun i => f (T i)) (f Θ) a = f (eval_polynomial_mv_polynomial c T Θ a) := fun a => by
    rw [eval_polynomial_mv_polynomial, eval_polynomial_mv_polynomial, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero], fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem witt_condition_base_change {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → R} (h : graded_configuration_bound I c) : graded_configuration_bound I fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _


end Main

section Trunc
variable (p : ℕ) [Fact p.Prime]

theorem universal_support_eval_eq_map {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ} (Q : Pol_101 K dep) :
    ev K dep (exists_universal_support_polynomial p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (exists_universal_support_polynomial p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [ev_variable, MultivariatePolynomialTheory.support_polynomial_top_coeff (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem eval_map_const {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ} (z : WittCoordinateLift p ι S)
    (Q : Pol_101 K dep) : ev K dep (WittCoordinateLift.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (map_coordinate_eval (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def atlas_relation_ideal : Ideal (Pol_101 S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 J})

abbrev polynomial_index_type_1 : Type := Pol_101 S (fun _ : Fin s => n) ⧸ atlas_relation_ideal p S s n t

def finite_witt_coordinate_lift : WittCoordinateLift p (Fin s) (polynomial_index_type_1 p S s n t) := WittCoordinateLift.map (Ideal.Quotient.mk _) (exists_universal_support_polynomial p _ S)

def witt_scalar_extension : WittVector p S →+* WittVector p (polynomial_index_type_1 p S s n t) := WittVector.map (algebraMap S _)

variable {p S s n t}

theorem quotient_coordinate_lift_eq {K : Type} [CommRing K] [Algebra K S] (Q : Pol_101 K fun _ : Fin s => n) :
    ev K _ (finite_witt_coordinate_lift p S s n t) Q = Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← universal_support_eval_eq_map p]
  exact (map_coordinate_eval (Ideal.Quotient.mkₐ K (atlas_relation_ideal p S s n t)) (exists_universal_support_polynomial p _ S) Q).symm

theorem quotient_constant_eq_algebra_map (x : S) : Ideal.Quotient.mk (atlas_relation_ideal p S s n t) (C x) = algebraMap S (polynomial_index_type_1 p S s n t) x := rfl

theorem coeff_eq_of_weight_le {P P' : Pol_101 S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (atlas_relation_ideal p S s n t) P = Ideal.Quotient.mk _ P') {J : Mat_100 fun _ : Fin s => n}
    (blo_104 : finrank_adjoin_le_card_of_galois_labels p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, atlas_relation_ideal, mem_ideal_span_monomial_image] at h
  by_contra eva_108
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 eva_108)
  have : finrank_adjoin_le_card_of_galois_labels p 1 J' ≤ finrank_adjoin_le_card_of_galois_labels p 1 J := by
    rw [← add_tsub_cancel_of_le hle, support_partial_degree_add]
    exact le_add_of_nonneg_right (degree_nonneg_of_effective (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 J' := hJ'
  linarith
end Trunc

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {n t : ℕ}
variable {K : Type} [CommRing K] [Algebra K S] (κ : AdmissiblePolynomialFamily Φ B s)

variable (n) in
def witt_tower_eval (v : WittCoordinateLift p Φ S) (u : Bool → (WittVector p S)ˣ) :
    Pol_101 (Pol_101 K fun _ : Φ => n) (fun _ : Tow_100 Φ s => n) →ₐ[K] S :=
  aevalTower (ev K _ v) fun x => (κ.tower_1 𝓜 v u x.1.1).coeff x.1.2

variable (t) in
def witt_unit_substitution (v : WittCoordinateLift p Φ S) (u : Bool → (WittVector p S)ˣ) :
    (Pol_101 (Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : Tow_100 Φ s => n) fun _ : Fin s => n) →ₐ[K] polynomial_index_type_1 p S s n t :=
  (Ideal.Quotient.mkₐ K _).comp (mapAlgHom (witt_tower_eval 𝓜 n κ v u))

theorem eval_map_constant_witt (v : WittCoordinateLift p Φ S) (u : Bool → (WittVector p S)ˣ) (P : Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : Fin s => n) :
    witt_unit_substitution 𝓜 t κ v u (MvPolynomial.map C P) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (polynomial_index_type_1 p S s n t)) (v f)).toRingHom
        (fun x : RelationTerm (fun _ : Fin s => n) => (finite_witt_coordinate_lift p S s n t x.1.1).coeff x.1.2) P := by
  have h : (witt_unit_substitution (K := K) (n := n) 𝓜 t κ v u).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (polynomial_index_type_1 p S s n t)) (v f)).toRingHom
        (fun x : RelationTerm (fun _ : Fin s => n) => (finite_witt_coordinate_lift p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [witt_unit_substitution, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, witt_tower_eval, aevalTower_C,
        Ideal.Quotient.mkₐ_eq_mk, quotient_constant_eq_algebra_map]
      exact (map_coordinate_eval (IsScalarTower.toAlgHom K S (polynomial_index_type_1 p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [witt_unit_substitution, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk, finite_witt_coordinate_lift, WittCoordinateLift.map,
        WittVector.map_coeff, MultivariatePolynomialTheory.support_polynomial_top_coeff]
  exact DFunLike.congr_fun h P

def eval_witt_coordinates {A : Type} [CommRing A] [Algebra K A] (ρ : WittCoordinateLift p Φ (Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : Fin s => n))
    (w : WittCoordinateLift p Φ A) (ε : WittCoordinateLift p (Fin s) A) : WittCoordinateLift p Φ A := fun f =>
  1 + WittVector.map (eval₂Hom (ev K _ w).toRingHom fun x : RelationTerm (fun _ : Fin s => n) => (ε x.1.1).coeff x.1.2) (ρ f)

theorem witt_map_unit_substitution (v : WittCoordinateLift p Φ S) (u : Bool → (WittVector p S)ˣ)
    (ρ : WittCoordinateLift p Φ (Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : Fin s => n)) (f : Φ) :
    WittVector.map (witt_unit_substitution (K := K) (n := n) 𝓜 t κ v u).toRingHom (extend_witt_coordinate_lift p n ρ f) =
      eval_witt_coordinates ρ (fun g => witt_scalar_extension p S s n t (v g)) (finite_witt_coordinate_lift p S s n t) f := by
  rw [extend_witt_coordinate_lift, map_add, map_one, eval_witt_coordinates]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact eval_map_constant_witt 𝓜 κ v u _

theorem truncate_witt_unit_substitution (v : WittCoordinateLift p Φ S) (u : Bool → (WittVector p S)ˣ) (i : Tow_100 Φ s) :
    WittVector.truncate n (WittVector.map (witt_unit_substitution (K := K) (n := n) 𝓜 t κ v u).toRingHom
      (constant_witt_coordinate_lift p n i)) = WittVector.truncate n (witt_scalar_extension p S s n t (κ.tower_1 𝓜 v u i)) := by
  refine MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun j hj => ?_
  rw [WittVector.map_coeff, witt_scalar_extension, WittVector.map_coeff, constant_witt_coordinate_lift, WittCoordinateLift.map, WittVector.map_coeff,
    MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt (dep := fun _ : Tow_100 Φ s => n) hj, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, witt_unit_substitution, AlgHom.comp_apply,
    mapAlgHom_apply, map_C, RingHom.coe_coe, witt_tower_eval, aevalTower_X, Ideal.Quotient.mkₐ_eq_mk, quotient_constant_eq_algebra_map]
  rfl
end Main

end polynomial_degree_condition_4

open polynomial_degree_condition_4 PolynomialCoordinates in
theorem polynomial_system_estimate : degree_condition_of_interpolation_and_degree := by
  intro witt_polynomial_lift_2 clear γ Φ B _ s 𝓜 I valuation_transfer_of_weights hcomp n t hn
  obtain ⟨N, hN⟩ := witt_polynomial_lift_2 γ Φ B s 𝓜 I valuation_transfer_of_weights hcomp
  refine ⟨n * N * t, fun p _ c hc κ l E k Q R hR hF J blo_104 => ?_⟩
  obtain ⟨ρ, hρ, h_loc_20176⟩ := hN p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (t + 1) c hn hc
  have hG := polynomial_atlas_rank_bound 𝓜 (κ := κ) hn (N : ℝ) ρ (fun f j hj J => (hρ f j hj).2 J) l E k R hR
  have hH : ∀ a, ((witt_tower_polynomial p 𝓜 κ n l E ρ R).coeff J).coeff a ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((N * t : ℕ) : ℝ) ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < relation_term_weight_2 p a → ((witt_tower_polynomial p 𝓜 κ n l E ρ R).coeff J).coeff a = 0) :=
    fun a => ⟨mem_iff_support_weight_le.2 fun b hb => ((mem_iff_support_weight_le.1 (hG J a).1) b hb).trans (by
      push_cast
      exact mul_le_mul_of_nonneg_left blo_104 (Nat.cast_nonneg N)), (hG J a).2⟩
  obtain ⟨R', h_loc_12151, h_arg_9227⟩ := coefficient_vanishes_of_weight_bound (𝓜 := 𝓜) (κ := κ) clear hn (N * t) k _ hH
  refine ⟨R', by rwa [← Nat.mul_assoc] at h_loc_12151, ?_⟩
  intro S _ _ T Θ v u c' h1 h2 h3
  have hc' : ∀ g, witt_scalar_extension p S s n t (c' g) =
      WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_type_1 p S s n t)) (c g) := fun g => by
    ext j
    simp only [witt_scalar_extension, c', WittVector.map_coeff]
    exact (IsScalarTower.algebraMap_apply (PrimeLocalAnalysis.padic_matrix_set_transform p) S (polynomial_index_type_1 p S s n t) _).symm
  have exists_ad_nilpotent_eigenvector_of_row_pairings := polynomial_relation_map 𝓜 (witt_scalar_extension p S s n t) (c := c') ⟨h1, h2, h3⟩
  simp only [hc'] at exists_ad_nilpotent_eigenvector_of_row_pairings
  have h_loc_9653 : ∀ J' : Mat_100 fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ finrank_adjoin_le_card_of_galois_labels p 1 J' →
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (finite_witt_coordinate_lift p S s n t) (monomial J' 1) = 0 := fun J' hJ' => by
    rw [quotient_coordinate_lift_eq, map_monomial, map_one]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
  obtain ⟨scale_eq_1, v', h_loc_14615, hv'⟩ := h_loc_20176 (polynomial_index_type_1 p S s n t) (fun i => witt_scalar_extension p S s n t (T i))
    (finite_witt_coordinate_lift p S s n t) (witt_scalar_extension p S s n t Θ) (fun f => witt_scalar_extension p S s n t (v f)) exists_ad_nilpotent_eigenvector_of_row_pairings h_loc_9653
  have complex_function_pairing := hF (polynomial_index_type_1 p S s n t) ((fun i => witt_scalar_extension p S s n t (T i)) + finite_witt_coordinate_lift p S s n t) scale_eq_1 v'
    (fun b => Units.map (witt_scalar_extension p S s n t) (u b)) h_loc_14615.1 h_loc_14615.2.1 h_loc_14615.2.2
  have hv'' : ∀ f, MonicPlaneModel n (v' f) (((fun f => witt_scalar_extension p S s n t (v f)) *
      eval_witt_coordinates ρ (fun f => witt_scalar_extension p S s n t (v f)) (finite_witt_coordinate_lift p S s n t)) f) := hv'
  have hg0 : (κ.local_exponent_sum_sub_correction 𝓜 l E v' (fun b => Units.map (witt_scalar_extension p S s n t) (u b))).coeff 0 =
      algebraMap S _ ((κ.local_exponent_sum_sub_correction 𝓜 l E v u).coeff 0) *
        (κ.local_exponent_sum_sub_correction 𝓜 l E (eval_witt_coordinates ρ (fun f => witt_scalar_extension p S s n t (v f)) (finite_witt_coordinate_lift p S s n t)) 1).coeff 0 := by
    have e : (κ.local_exponent_sum_sub_correction 𝓜 l E v' (fun b => Units.map (witt_scalar_extension p S s n t) (u b))).coeff 0 =
        (κ.local_exponent_sum_sub_correction 𝓜 l E ((fun f => witt_scalar_extension p S s n t (v f)) *
          eval_witt_coordinates ρ (fun f => witt_scalar_extension p S s n t (v f)) (finite_witt_coordinate_lift p S s n t))
            (fun b => Units.map (witt_scalar_extension p S s n t) (u b))).coeff 0 := by
      rw [witt_constant_coeff_weight_formula, witt_constant_coeff_weight_formula, hv'' _ 0 hn, hv'' _ 0 hn]
    rw [e, weighted_lower_bound_mul, map_weighted_lower_bound, WittVector.mul_coeff_zero, witt_scalar_extension, WittVector.map_coeff]
  have h_le_893 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (κ.tower_1 𝓜 v' (fun b => Units.map (witt_scalar_extension p S s n t) (u b))) R =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun i => witt_scalar_extension p S s n t (κ.tower_1 𝓜 v u i) *
        κ.tower_1 𝓜 (eval_witt_coordinates ρ (fun f => witt_scalar_extension p S s n t (v f)) (finite_witt_coordinate_lift p S s n t)) 1 i) R := by
    have h := ev_eq_of_truncate_eq (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := fun _ : Tow_100 Φ s => n)
      (fun i => truncate_eq_of_truncate_eq 𝓜 κ n (fun b => Units.map (witt_scalar_extension p S s n t) (u b))
        (fun g => MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 (hv'' g)) i)
    rw [h, tower_mul, show κ.tower_1 𝓜 (fun f => witt_scalar_extension p S s n t (v f)) (fun b => Units.map (witt_scalar_extension p S s n t) (u b))
      = fun i => witt_scalar_extension p S s n t (κ.tower_1 𝓜 v u i) from funext (map_tower_entry 𝓜 κ _ v u)]
    rfl
  have h_loc_22800 : witt_unit_substitution 𝓜 t κ v u (witt_tower_polynomial p 𝓜 κ n l E ρ R) =
      (κ.local_exponent_sum_sub_correction 𝓜 l E (eval_witt_coordinates ρ (fun f => witt_scalar_extension p S s n t (v f)) (finite_witt_coordinate_lift p S s n t)) 1).coeff 0 ^
          p ^ (n - 1) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun i => witt_scalar_extension p S s n t (κ.tower_1 𝓜 v u i) *
        κ.tower_1 𝓜 (eval_witt_coordinates ρ (fun f => witt_scalar_extension p S s n t (v f)) (finite_witt_coordinate_lift p S s n t)) 1 i) R := by
    have hw : (fun f => WittVector.map (witt_unit_substitution (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (n := n) 𝓜 t κ v u).toRingHom (extend_witt_coordinate_lift p n ρ f)) =
        eval_witt_coordinates ρ (fun f => witt_scalar_extension p S s n t (v f)) (finite_witt_coordinate_lift p S s n t) :=
      funext fun f => witt_map_unit_substitution 𝓜 κ v u ρ f
    have h_loc_20071 : (fun b => Units.map (WittVector.map (p := p) (witt_unit_substitution (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (n := n) 𝓜 t κ v u).toRingHom :
        WittVector p (Pol_101 (Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Φ => n) fun _ : Tow_100 Φ s => n) fun _ : Fin s => n) →*
          WittVector p (polynomial_index_type_1 p S s n t))
        ((1 : Bool → (WittVector p (Pol_101 (Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Φ => n) fun _ : Tow_100 Φ s => n)
          fun _ : Fin s => n))ˣ) b)) = 1 := funext fun b => by simp
    have e1 : witt_unit_substitution 𝓜 t κ v u ((κ.local_exponent_sum_sub_correction 𝓜 l E (extend_witt_coordinate_lift p n ρ) 1).coeff 0) =
        (WittVector.map (witt_unit_substitution (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (n := n) 𝓜 t κ v u).toRingHom (κ.local_exponent_sum_sub_correction 𝓜 l E (extend_witt_coordinate_lift p n ρ) 1)).coeff 0 :=
      (WittVector.map_coeff _ _ _).symm
    rw [witt_tower_polynomial, map_mul, map_pow, e1, ← map_weighted_lower_bound, hw, h_loc_20071, map_coordinate_eval]
    congr 1
    refine DFunLike.congr_fun (ev_eq_of_truncate_eq (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := fun _ : Tow_100 Φ s => n) fun i => ?_) R
    simp only [WittCoordinateLift.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [truncate_witt_unit_substitution, ← map_tower_entry 𝓜 κ (WittVector.map (p := p)
      (witt_unit_substitution (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (n := n) 𝓜 t κ v u).toRingHom) (extend_witt_coordinate_lift p n ρ) 1 i, hw, h_loc_20071]
  have hL : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ ((fun i => witt_scalar_extension p S s n t (T i)) + finite_witt_coordinate_lift p S s n t) Q =
      Ideal.Quotient.mk _ (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (WittCoordinateLift.map C T + exists_universal_support_polynomial p _ S) Q) := by
    have e : (fun i => witt_scalar_extension p S s n t (T i)) + finite_witt_coordinate_lift p S s n t =
        WittCoordinateLift.map (Ideal.Quotient.mkₐ (PrimeLocalAnalysis.padic_matrix_set_transform p) (atlas_relation_ideal p S s n t) :
          (Pol_101 S fun _ : Fin s => n) →+* polynomial_index_type_1 p S s n t)
          (WittCoordinateLift.map C T + exists_universal_support_polynomial p _ S) := by
      rw [WittCoordinateLift.witt_lift_map_add]
      congr 1
    rw [e, ← map_coordinate_eval, Ideal.Quotient.mkₐ_eq_mk]
  have h_loc_1625 : (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (WittCoordinateLift.map C T + exists_universal_support_polynomial p _ S) Q).coeff J = ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ T (D p _ J Q) := by
    classical
    rw [exists_eval_sub_eq_sum (WittCoordinateLift.map C T) (exists_universal_support_polynomial p _ S) Q (s := insert J (eventually_distance_bound_of_rationality p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) Q).support)
      (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
    · rw [universal_support_eval_eq_map, map_monomial, map_one, eval_map_const, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
    · intro I _ hI
      rw [universal_support_eval_eq_map, map_monomial, map_one, eval_map_const, coeff_C_mul, coeff_monomial, if_neg hI, mul_zero]
    · intro h
      exact absurd (Finset.mem_insert_self _ _) h
  have uniform_intermediate_valuation_condition_1 : Ideal.Quotient.mk (atlas_relation_ideal p S s n t) (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (WittCoordinateLift.map C T + exists_universal_support_polynomial p _ S) Q) =
      Ideal.Quotient.mk _ (C ((κ.local_exponent_sum_sub_correction 𝓜 l E v u).coeff 0 ^ p ^ (n - 1)) *
        MvPolynomial.map (witt_tower_eval (K := PrimeLocalAnalysis.padic_matrix_set_transform p) 𝓜 n κ v u :
          (Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Φ => n) fun _ : Tow_100 Φ s => n) →+* S) (witt_tower_polynomial p 𝓜 κ n l E ρ R)) := by
    rw [← hL, complex_function_pairing, hg0, h_le_893, map_mul, quotient_constant_eq_algebra_map, map_pow, mul_pow, mul_assoc]
    congr 1
    rw [← h_loc_22800]
    rfl
  have hcoeff : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ T (D p _ J Q) = (κ.local_exponent_sum_sub_correction 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) *
      aevalTower (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ v) (fun x => (κ.tower_1 𝓜 v u x.1.1).coeff x.1.2)
        ((witt_tower_polynomial p 𝓜 κ n l E ρ R).coeff J) := by
    have := coeff_eq_of_weight_le uniform_intermediate_valuation_condition_1 blo_104
    rw [h_loc_1625, coeff_C_mul, coeff_map] at this
    exact this
  have hh := (valuation_transfer_of_weights (WittVector p S) c' T Θ v (witt_condition_base_change _ hc) h1 h2 h3).2.1 κ.top
  have hinv : (v κ.top).coeff 0 * (v (𝓜.inv κ.top)).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
  have ten_101 : (v κ.top ^ (n * N * t)).coeff 0 = (v κ.top).coeff 0 ^ (n * N * t) := by
    simp only [← WittVector.constantCoeff_apply, map_pow]
  have hab : ((v κ.top).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
      ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
    rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow, hinv, one_pow]
  rw [hcoeff, h_arg_9227 S v u, weighted_bound_add_degree, WittVector.mul_coeff_zero, ten_101]
  linear_combination (-((κ.local_exponent_sum_sub_correction 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) * aevalTower (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ v)
    (fun x => (κ.tower_1 𝓜 v u x.1.1).coeff x.1.2) ((witt_tower_polynomial p 𝓜 κ n l E ρ R).coeff J))) * hab

end w_arith.V.local_taylor_congruence
