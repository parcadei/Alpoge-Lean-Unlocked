import P.ExistsCountableCompatibleExtension_M08416
import P.MapCoordinateEval_M33298
import P.PolynomialDependenceConditionHolds_M46725
import P.MapUniversalWittPolynomial_M70694
import P.PrimeFieldConditionHolds_M57867
import P.PrimeFieldPolynomialLaw_M47393

open scoped BigOperators
noncomputable section
namespace w_arith.Flat
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition

namespace witt_span_polynomial_reduction

theorem imaginary_part_transform_identity {A Φ Ψ : Type} [CommRing A] [Fintype Φ] (use : Φ → Finset Ψ) (u M m a₀ P r₀ : A)
    (y B Λ s T : Φ → A) (Y C μ R r₁ r₂ : Φ → Ψ → A)
    (h₀ : r₀ = M * ∑ f, y f * Λ f - a₀ * u - ∑ f, B f * Λ f)
    (h₁ : ∀ f, ∀ ψ ∈ use f, r₁ f ψ = (1 + m * u) * Y f ψ - y f * μ f ψ)
    (h₂ : ∀ f, ∀ ψ ∈ use f, r₂ f ψ = B f * μ f ψ - C f ψ * u)
    (hT : ∀ f, T f = ∑ ψ ∈ use f, μ f ψ * R f ψ) (hs : ∀ f, s f = Λ f * P - T f) :
    M * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ =
      u * (a₀ * P + ∑ f, ∑ ψ ∈ use f, C f ψ * R f ψ - m * M * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ) +
        (r₀ * P + ∑ f, ∑ ψ ∈ use f, r₂ f ψ * R f ψ + ∑ f, ∑ ψ ∈ use f, r₁ f ψ * (M * R f ψ) +
          ∑ f, (B f - M * y f) * s f) := by
  have e₂ : ∑ f, ∑ ψ ∈ use f, r₂ f ψ * R f ψ =
      ∑ f, B f * T f - u * ∑ f, ∑ ψ ∈ use f, C f ψ * R f ψ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hT, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ψ hψ => by rw [h₂ f ψ hψ]; ring
  have e₀ : ∑ f, ∑ ψ ∈ use f, r₁ f ψ * (M * R f ψ) = M * ∑ f, ∑ ψ ∈ use f, r₁ f ψ * R f ψ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ψ _ => by ring
  have e₁ : ∑ f, ∑ ψ ∈ use f, r₁ f ψ * R f ψ =
      (1 + m * u) * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ - ∑ f, y f * T f := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hT, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ψ hψ => by rw [h₁ f ψ hψ]; ring
  have e₃ : ∑ f, (B f - M * y f) * s f =
      (∑ f, B f * Λ f) * P - ∑ f, B f * T f - M * ((∑ f, y f * Λ f) * P) + M * ∑ f, y f * T f := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ => by rw [hs f]; ring
  rw [e₀, e₁, e₂, e₃, h₀]
  ring

theorem exi_105 {K A Ψ : Type} [Field K] [CommRing A] [Algebra K A] (s : Finset Ψ) (a : Ψ → A)
    (S : Ψ → Submodule K A) (x : A) (hx : x ∈ ⨆ ψ ∈ s, Submodule.span K {a ψ} * S ψ) :
    ∃ R : Ψ → A, (∀ ψ ∈ s, R ψ ∈ S ψ) ∧ ∑ ψ ∈ s, a ψ * R ψ = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hx
    exact ⟨0, by simp, by simp [hx]⟩
  | insert b s hb ih =>
    rw [Finset.iSup_insert, Submodule.mem_sup] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
    obtain ⟨R, hR, rfl⟩ := ih z hz
    refine ⟨Function.update R b c, fun ψ hψ => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hψ with rfl | h
      · simpa using hc
      · rw [Function.update_of_ne (by rintro rfl; exact hb h)]
        exact hR ψ h
    · rw [Finset.sum_insert hb, Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun ψ h => by rw [Function.update_of_ne (by rintro rfl; exact hb h)]

theorem integer_polynomial_hom_ext_1 {σ S : Type} [CommRing S] {f g : MvPolynomial σ ℤ →+* S} (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun a => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) a) h

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem transform_variable (hn : 0 < n) {ι : Type} (l : ι) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X l) = X (σ := RelationTerm (fun _ : ι => n)) ⟨(l, 0), hn⟩ ^ p ^ (n - 1) := by
  rw [disjoint_average_norm_dist_bounds, aeval_X]
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, dif_pos hn]

theorem weight_single_prime_pow (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (v : RelationTerm (fun _ : ι => n)) (wed_100 : v.1.2 = 0) :
    finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.single v (p ^ (n - 1))) = ω v.1.1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [exists_monic_division_degree_bound, nsmul_eq_mul, Nat.cast_pow, wed_100, zero_add, Nat.add_sub_cancel]
  field_simp
  ring

theorem lifted_variable_mem_weight_filtration_one (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (l : ι) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X l) ∈ weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω (ω l) := by
  classical
  let v : RelationTerm (fun _ : ι => n) := ⟨(l, 0), hn⟩
  have hsupp : (X v ^ p ^ (n - 1) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n)).support =
      {Finsupp.single v (p ^ (n - 1))} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  rw [transform_variable hn]
  refine (mem_iff_support_weight_le (p := p)).2 fun a ha => ?_
  change a ∈ (X v ^ p ^ (n - 1) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n)).support at ha
  rw [hsupp, Finset.mem_singleton] at ha
  subst ha
  exact (weight_single_prime_pow hn ω _ rfl).le

theorem mem_weight_filtration_mono_2 {ι : Type} {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : NormalizedMomentBounds p n ι}
    (hQ : Q ∈ weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω γ) : Q ∈ weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω γ' :=
  (mem_iff_support_weight_le (p := p)).2 fun a ha => ((mem_iff_support_weight_le (p := p)).1 hQ a ha).trans h

theorem compatible_extension_types {ι Φ Ψ : Type} :
    exists_countable_compatible_extension p n (ι := ι) (Φ := Φ) (Ψ := Ψ) = rename_polynomial_variables (PrimeLocalAnalysis.padic_matrix_set_transform p) n Sum.inl := by
  refine algHom_ext fun v => ?_
  rw [exists_countable_compatible_extension, ev_variable, rename_polynomial_variables]
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, dif_pos v.2]
  symm
  exact rename_X _ _

theorem polynomial_extension_compatibility {ι Φ Ψ : Type} (f : MvPolynomial ι ℤ) :
    exists_countable_compatible_extension p n (Φ := Φ) (Ψ := Ψ) (padic_polynomial_hom p n f) = padic_polynomial_hom p n (rename Sum.inl f) := by
  have h : (exists_countable_compatible_extension p n (Φ := Φ) (Ψ := Ψ)).toRingHom.comp
        ((disjoint_average_norm_dist_bounds p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)).toRingHom.comp (map (Int.castRingHom _))) =
      ((disjoint_average_norm_dist_bounds p (fun _ : Ext ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)).toRingHom.comp (map (Int.castRingHom _))).comp
        (rename Sum.inl).toRingHom := by
    refine integer_polynomial_hom_ext_1 fun l => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_X, rename_X]
    rw [compatible_extension_types]
    exact prime_field_condition_holds p _ _ _ n Sum.inl l
  exact RingHom.congr_fun h f

theorem symbol_eq_eval_map_witt_vector {ι : Type} (f : MvPolynomial ι ℤ) :
    symbol p n f = eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p))
      (map (Int.castRingHom (witt_vector_ring p)) f) := by
  rw [symbol, eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

theorem padic_polynomial_hom_eq_coeff_pow {ι : Type} (f : MvPolynomial ι ℤ) :
    padic_polynomial_hom p n f = (symbol p n f).coeff 0 ^ p ^ (n - 1) := by
  haveI : CharP (PrimeLocalAnalysis.padic_matrix_set_transform p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  haveI : CharP (NormalizedMomentBounds p n ι) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ _) p
  haveI : ExpChar (NormalizedMomentBounds p n ι) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (disjoint_average_norm_dist_bounds p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)).toRingHom.comp (map (Int.castRingHom _)) =
      (iterateFrobenius (NormalizedMomentBounds p n ι) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp
          (eval₂Hom (Int.castRingHom _) (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)))) := by
    refine integer_polynomial_hom_ext_1 fun l => ?_
    simp [disjoint_average_norm_dist_bounds, iterateFrobenius_def, WittVector.constantCoeff_apply]
  have := RingHom.congr_fun h f
  simp only [RingHom.comp_apply, iterateFrobenius_def, WittVector.constantCoeff_apply, coe_eval₂Hom] at this
  exact this

theorem padic_symbol_transform (hn : 0 < n) {ι κ : Type} (k : ℕ) (hk : 1 ≤ k) (r : κ → MvPolynomial ι ℤ) (j : κ) :
    padic_polynomial_hom p n (r j) ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (fun i => symbol p n (r i)) := by
  classical
  let v : RelationTerm (fun _ : κ => n) := ⟨(j, 0), hn⟩
  have hsupp : (X v ^ p ^ (n - 1) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n)).support =
      {Finsupp.single v (p ^ (n - 1))} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p (1 : κ → ℝ) (Finsupp.single v (p ^ (n - 1))) = 1 := weight_single_prime_pow hn 1 v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_filtration_iff_support (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact exists_weighted_homogeneous_monic_relation.ge
  · refine (mem_iff_support_weight_le (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [exists_weighted_homogeneous_monic_relation]
    exact_mod_cast hk
  · rw [padic_polynomial_hom_eq_coeff_pow]
    simp only [AlgHom.toLinearMap_apply, map_pow, ev_variable]
    rfl

end witt_span_polynomial_reduction

open witt_span_polynomial_reduction in
theorem exists_weighted_polynomial_approximation (p : ℕ) [Fact p.Prime] (n k k' G E : ℕ) (ι κ Φ Ψ : Type) [Fintype Φ] (w : ι → ℕ)
    (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ) (lam : Φ → ℕ) (μ : Φ → Ψ → MvPolynomial ι ℤ)
    (mu : Φ → Ψ → ℕ) (use : Φ → Finset Ψ) (τ : Ext ι Φ Ψ → ℝ) (t : ℝ) (P : NormalizedMomentBounds p n ι) (hn : 0 < n)
    (hk : k + 3 ≤ k') (ht : 0 ≤ t) (h_loc_16258 : ∀ l, τ (.inl l) = w l * t) (h_loc_15601 : τ (.inr (.inl 1)) = t)
    (h_le_990 : ∀ f ψ, τ (.inr (.inr (.inr (f, ψ, false)))) ≤ ((G : ℝ) - E - lam f + mu f ψ) * t)
    (hP : P ∈ weight_filtration_1 p _ _ 1 k) (parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ f, weighted_moment_condition p n k ρ w (Λ f) (μ f) (mu f) (use f) (E + lam f) P) :
    ∃ R : Φ → Ψ → NormalizedMomentBounds p n ι,
      padic_polynomial_hom p n (X (.inr (.inl 1))) * ∑ f, ∑ ψ ∈ use f, padic_polynomial_hom p n (X (.inr (.inr (.inr (f, ψ, false))))) *
          exists_countable_compatible_extension p n (R f ψ) ∈
        weighted_poly_filtration p n k' (fun i => map (Int.castRingHom (witt_vector_ring p)) (extended_equations ρ Λ μ use i)) (fun _ => .inr (.inl 0))
          (fun _ => 1) τ (fun _ => (G + 1) * t) 1 ∧
      (∀ f, padic_polynomial_hom p n (Λ f) * P - ∑ ψ ∈ use f, padic_polynomial_hom p n (μ f ψ) * R f ψ ∈ witt_coordinate_span_1 p n k ρ) ∧
      ∀ f, ∀ ψ ∈ use f, R f ψ ∈ weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k := by
  classical
  have hR : ∀ f, ∃ R : Ψ → NormalizedMomentBounds p n ι, (∀ ψ ∈ use f, R ψ ∈ weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k ⊓
      weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun l => (w l : ℝ)) (((E + lam f : ℕ) : ℝ) - mu f ψ)) ∧
      padic_polynomial_hom p n (Λ f) * P - ∑ ψ ∈ use f, padic_polynomial_hom p n (μ f ψ) * R ψ ∈ witt_coordinate_span_1 p n k ρ := by
    intro f
    have h := parabolic_lie_automorphism_exp_of_nilpotent_ad f
    unfold weighted_moment_condition at h
    obtain ⟨x, hx, z, hz, hxz⟩ := Submodule.mem_sup.1 h
    obtain ⟨R, h_le_8075, rfl⟩ := exi_105 (use f) _ _ x hx
    exact ⟨R, h_le_8075, by rw [← hxz, add_sub_cancel_left]; exact hz⟩
  choose R h_le_8075 h_arg_13052 using hR
  refine ⟨R, ?_, h_arg_13052, fun f ψ hψ => (Submodule.mem_inf.1 (h_le_8075 f ψ hψ)).1⟩
  have val_151 : (k : ℝ) + 3 ≤ k' := by exact_mod_cast hk
  have hb1 : ∀ a : Ext ι Φ Ψ, padic_polynomial_hom p n (X a) ∈ weight_filtration_1 p (fun _ : Ext ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 :=
    fun a => by rw [padic_polynomial_hom, map_X]; exact lifted_variable_mem_weight_filtration_one hn 1 a
  have h_loc_13544 : ∀ a : Ext ι Φ Ψ, padic_polynomial_hom p n (X a) ∈ weight_filtration_1 p (fun _ : Ext ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) τ (τ a) :=
    fun a => by rw [padic_polynomial_hom, map_X]; exact lifted_variable_mem_weight_filtration_one hn τ a
  have h_loc_2422 := (polynomial_dependence_condition_holds p (PrimeLocalAnalysis.padic_matrix_set_transform p) ι (Ext ι Φ Ψ) n Sum.inl 1 1 1 k zero_le_one (fun l => by simp)).1
  have h_mem_2088 : ∀ x ∈ weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k,
      exists_countable_compatible_extension p n (Φ := Φ) (Ψ := Ψ) x ∈ weight_filtration_1 p (fun _ : Ext ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k := fun x hx => by
    have := h_loc_2422 (Submodule.mem_map_of_mem hx)
    rw [one_mul] at this
    rw [compatible_extension_types]
    exact this
  have h_loc_23653 : ∀ f, ∀ ψ ∈ use f, exists_countable_compatible_extension p n (Φ := Φ) (Ψ := Ψ) (R f ψ) ∈
      weight_filtration_1 p (fun _ : Ext ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k :=
    fun f ψ hψ => h_mem_2088 _ (Submodule.mem_inf.1 (h_le_8075 f ψ hψ)).1
  have h_loc_6280 := h_mem_2088 P hP
  have h_mem_498 : ∀ f, ∀ ψ ∈ use f, exists_countable_compatible_extension p n (Φ := Φ) (Ψ := Ψ) (R f ψ) ∈
      weight_filtration_1 p (fun _ : Ext ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) τ (t * (((E + lam f : ℕ) : ℝ) - mu f ψ)) := fun f ψ hψ => by
    have := (polynomial_dependence_condition_holds p (PrimeLocalAnalysis.padic_matrix_set_transform p) ι (Ext ι Φ Ψ) n Sum.inl (fun l => (w l : ℝ)) τ t _ ht
      (fun l => by rw [h_loc_16258, mul_comm])).1 (Submodule.mem_map_of_mem (Submodule.mem_inf.1 (h_le_8075 f ψ hψ)).2)
    rw [compatible_extension_types]
    exact this
  have hS : ∑ f, ∑ ψ ∈ use f, padic_polynomial_hom p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))) : Ext ι Φ Ψ)) *
      exists_countable_compatible_extension p n (R f ψ) ∈ weight_filtration_1 p (fun _ : Ext ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (1 + k) :=
    sum_mem fun f _ => sum_mem fun ψ hψ => mul_mem_weight_filtration_add_2 (hb1 _) (h_loc_23653 f ψ hψ)
  have map_zeta_ratio : _ ∈ weight_filtration_1 p (fun _ : Ext ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k' : ℝ) := mem_weight_filtration_mono_2 (by linarith) (mul_mem_weight_filtration_add_2 (hb1 (Sum.inr (Sum.inl 1))) hS)
  have h_mem_2110 : ∑ f, ∑ ψ ∈ use f, padic_polynomial_hom p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))) : Ext ι Φ Ψ)) *
      exists_countable_compatible_extension p n (R f ψ) ∈ weight_filtration_1 p (fun _ : Ext ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) τ (G * t) :=
    sum_mem fun f _ => sum_mem fun ψ hψ => mem_weight_filtration_mono_2 (le_of_eq (by push_cast; ring))
      (mul_mem_weight_filtration_add_2 (mem_weight_filtration_mono_2 (h_le_990 f ψ) (h_loc_13544 _)) (h_mem_498 f ψ hψ))
  have h_le_737 := h_loc_13544 (Sum.inr (Sum.inl 1))
  rw [h_loc_15601] at h_le_737
  have h_loc_4787 : _ ∈ weight_filtration_1 p (fun _ : Ext ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) τ (((G : ℝ) + 1) * t) :=
    mem_weight_filtration_mono_2 (le_of_eq (by ring)) (mul_mem_weight_filtration_add_2 h_le_737 h_mem_2110)
  have h_loc_13536 : weighted_poly_filtration p n k' (fun i => map (Int.castRingHom (witt_vector_ring p)) (extended_equations ρ Λ μ use i))
      (fun _ => (Sum.inr (Sum.inl 0) : Ext ι Φ Ψ)) (fun _ => 1) τ (fun _ => ((G : ℝ) + 1) * t) 1 =
      null (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k' (fun i => symbol p n (extended_equations ρ Λ μ use i)) τ
        (fun _ => ((G : ℝ) + 1) * t) (fun _ _ => padic_polynomial_hom p n (X (Sum.inr (Sum.inl 0)))) (0 + 1) := by
    simp only [weighted_poly_filtration, symbol_eq_eval_map_witt_vector, padic_polynomial_hom, map_X, pow_one]
  rw [h_loc_13536, null]
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨map_zeta_ratio, h_loc_4787⟩,
    (Submodule.mem_iInf _).2 fun _ => SetLike.le_def.1 (mul_le_mul' le_sup_left le_rfl) ?_⟩)
  have hlo_102 := imaginary_part_transform_identity use (padic_polynomial_hom p n (X (Sum.inr (Sum.inl 0)))) (padic_polynomial_hom p n (X (Sum.inr (Sum.inl 1))))
    (padic_polynomial_hom p n (X (Sum.inr (Sum.inl 2)))) (padic_polynomial_hom p n (X (Sum.inr (Sum.inl 3))))
    (exists_countable_compatible_extension p n (Φ := Φ) (Ψ := Ψ) P) (padic_polynomial_hom p n (extended_equations ρ Λ μ use (Sum.inr (Sum.inl ()))))
    (fun f => padic_polynomial_hom p n (X (Sum.inr (Sum.inr (Sum.inl (f, false))))))
    (fun f => padic_polynomial_hom p n (X (Sum.inr (Sum.inr (Sum.inl (f, true))))))
    (fun f => padic_polynomial_hom p n (rename Sum.inl (Λ f)))
    (fun f => exists_countable_compatible_extension p n (Φ := Φ) (Ψ := Ψ) (padic_polynomial_hom p n (Λ f) * P - ∑ ψ ∈ use f, padic_polynomial_hom p n (μ f ψ) * R f ψ))
    (fun f => ∑ ψ ∈ use f, padic_polynomial_hom p n (rename Sum.inl (μ f ψ)) * exists_countable_compatible_extension p n (Φ := Φ) (Ψ := Ψ) (R f ψ))
    (fun f ψ => padic_polynomial_hom p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))))))
    (fun f ψ => padic_polynomial_hom p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, true))))))
    (fun f ψ => padic_polynomial_hom p n (rename Sum.inl (μ f ψ)))
    (fun f ψ => exists_countable_compatible_extension p n (Φ := Φ) (Ψ := Ψ) (R f ψ))
    (fun f ψ => padic_polynomial_hom p n (extended_equations ρ Λ μ use (Sum.inr (Sum.inr (f, ψ, false)))))
    (fun f ψ => padic_polynomial_hom p n (extended_equations ρ Λ μ use (Sum.inr (Sum.inr (f, ψ, true)))))
    (by simp [extended_equations, padic_polynomial_hom]) (fun f ψ hψ => by simp [extended_equations, hψ, padic_polynomial_hom])
    (fun f ψ hψ => by simp [extended_equations, hψ, padic_polynomial_hom]) (fun _ => rfl)
    (fun f => by simp only [map_sub, map_mul, map_sum, polynomial_extension_compatibility])
  beta_reduce at hlo_102
  rw [hlo_102]
  have hrel : ∀ j, padic_polynomial_hom p n (extended_equations ρ Λ μ use j) ∈
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k' (fun i => symbol p n (extended_equations ρ Λ μ use i)) :=
    fun j => padic_symbol_transform hn k' (by omega) _ j
  have hN : ∀ {x y : NormalizedMomentBounds p n (Ext ι Φ Ψ)}, x ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k' (fun i => symbol p n (extended_equations ρ Λ μ use i)) →
      y ∈ weight_filtration_1 p (fun _ : Ext ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k' : ℝ) →
      x * y ∈ (Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) {padic_polynomial_hom p n (X (Sum.inr (Sum.inl 0) : Ext ι Φ Ψ))} ⊔
        associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k' (fun i => symbol p n (extended_equations ρ Λ μ use i))) *
          weight_filtration_1 p (fun _ : Ext ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k' : ℝ) :=
    fun hx hy => Submodule.mul_mem_mul (Submodule.mem_sup_right hx) hy
  have hW : padic_polynomial_hom p n (X (Sum.inr (Sum.inl 3))) * exists_countable_compatible_extension p n (Φ := Φ) (Ψ := Ψ) P +
      ∑ f, ∑ ψ ∈ use f, padic_polynomial_hom p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, true))))) * exists_countable_compatible_extension p n (R f ψ) -
      padic_polynomial_hom p n (X (Sum.inr (Sum.inl 2))) * padic_polynomial_hom p n (X (Sum.inr (Sum.inl 1))) *
        ∑ f, ∑ ψ ∈ use f, padic_polynomial_hom p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))))) * exists_countable_compatible_extension p n (R f ψ) ∈
      weight_filtration_1 p (fun _ : Ext ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k' : ℝ) :=
    sub_mem (add_mem (mem_weight_filtration_mono_2 (by linarith) (mul_mem_weight_filtration_add_2 (hb1 _) h_loc_6280))
      (sum_mem fun f _ => sum_mem fun ψ hψ => mem_weight_filtration_mono_2 (by linarith) (mul_mem_weight_filtration_add_2 (hb1 _) (h_loc_23653 f ψ hψ))))
      (mem_weight_filtration_mono_2 (by linarith) (mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2 (hb1 _) (hb1 _)) hS))
  have h_mem_795 : ∀ i, (fun i => symbol p n (extended_equations ρ Λ μ use i)) (Sum.inl i) =
      WittVector.map (rename_polynomial_variables (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Sum.inl : ι → Ext ι Φ Ψ)).toRingHom (symbol p n (ρ i)) := fun i => by
    show symbol p n (rename Sum.inl (ρ i)) = _
    rw [symbol_eq_eval_map_witt_vector, symbol_eq_eval_map_witt_vector, map_rename, polynomial_coefficient_condition_holds_4]
  have h_loc_11894 := polynomial_system_of_prime_field_conditions polynomial_dependence_condition_holds prime_field_polynomial_law p (PrimeLocalAnalysis.padic_matrix_set_transform p) ι (Ext ι Φ Ψ) κ _ n k k' Sum.inl Sum.inl
    (fun i => symbol p n (ρ i)) (fun i => symbol p n (extended_equations ρ Λ μ use i)) (by omega) h_mem_795
  have eval2_smul_of_is_homogeneous : ∀ f, exists_countable_compatible_extension p n (Φ := Φ) (Ψ := Ψ) (padic_polynomial_hom p n (Λ f) * P - ∑ ψ ∈ use f, padic_polynomial_hom p n (μ f ψ) * R f ψ) ∈
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k' (fun i => symbol p n (extended_equations ρ Λ μ use i)) *
        weight_filtration_1 p (fun _ : Ext ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((1 : ℝ) * k) := fun f => by
    rw [compatible_extension_types]
    have := Submodule.mem_map_of_mem (f := (rename_polynomial_variables (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Sum.inl : ι → Ext ι Φ Ψ)).toLinearMap) (h_arg_13052 f)
    rw [witt_coordinate_span_1, Submodule.map_mul] at this
    exact SetLike.le_def.1 (mul_le_mul' h_loc_11894 h_loc_2422) this
  have h_loc_16905 : weight_filtration_1 p (fun _ : Ext ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((1 : ℝ) * k) *
      weight_filtration_1 p (fun _ : Ext ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 2 ≤ weight_filtration_1 p (fun _ : Ext ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k' : ℝ) :=
    Submodule.mul_le.2 fun a ha b hb => mem_weight_filtration_mono_2 (by linarith) (mul_mem_weight_filtration_add_2 ha hb)
  refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) hW) ?_
  refine add_mem (add_mem (add_mem (hN (hrel _) (mem_weight_filtration_mono_2 (by linarith) h_loc_6280)) ?_) ?_) (sum_mem fun f _ => ?_)
  · exact sum_mem fun f _ => sum_mem fun ψ hψ => hN (hrel _) (mem_weight_filtration_mono_2 (by linarith) (h_loc_23653 f ψ hψ))
  · exact sum_mem fun f _ => sum_mem fun ψ hψ => hN (hrel _) (mem_weight_filtration_mono_2 (by linarith) (mul_mem_weight_filtration_add_2 (hb1 _) (h_loc_23653 f ψ hψ)))
  · rw [show ∀ a b : NormalizedMomentBounds p n (Ext ι Φ Ψ), a * b = b * a from fun a b => mul_comm a b]
    have h2 : padic_polynomial_hom p n (X (Sum.inr (Sum.inr (Sum.inl (f, true))))) - padic_polynomial_hom p n (X (Sum.inr (Sum.inl 1))) *
        padic_polynomial_hom p n (X (Sum.inr (Sum.inr (Sum.inl (f, false))))) ∈
        weight_filtration_1 p (fun _ : Ext ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 2 :=
      sub_mem (mem_weight_filtration_mono_2 (by norm_num) (hb1 _)) (mem_weight_filtration_mono_2 (by norm_num) (mul_mem_weight_filtration_add_2 (hb1 _) (hb1 _)))
    have h3 := Submodule.mul_mem_mul (eval2_smul_of_is_homogeneous f) h2
    rw [mul_assoc] at h3
    exact SetLike.le_def.1 (mul_le_mul' le_sup_right le_rfl) (SetLike.le_def.1 (mul_le_mul' le_rfl h_loc_16905) h3)

theorem ideal_factorization_condition_30 : witt_span_polynomial_reduction := by
  intro p _ n k k' G E ι κ Φ Ψ _ w ρ Λ lam μ mu use τ t P hn hk ht h_loc_16258 h_loc_15601 h_le_990 hP parabolic_lie_automorphism_exp_of_nilpotent_ad
  obtain ⟨R, h₁, h₂, -⟩ := exists_weighted_polynomial_approximation p n k k' G E ι κ Φ Ψ w ρ Λ lam μ mu use τ t P hn hk ht h_loc_16258 h_loc_15601 h_le_990 hP parabolic_lie_automorphism_exp_of_nilpotent_ad
  exact ⟨R, h₁, h₂⟩

end w_arith.Flat
