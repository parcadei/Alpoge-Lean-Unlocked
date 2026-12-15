import Mathlib
import P.ExistsIntermediateFieldWithIndepGenera_M07519
set_option autoImplicit false

open MvPolynomial

namespace SiegelGeometry.F

private lemma coeff_mul_mem_subfield {κ : Type} {K : Subfield ℂ} {P Q : MvPolynomial κ ℂ}
    (hP : ∀ m, P.coeff m ∈ K) (hQ : ∀ m, Q.coeff m ∈ K) (m : κ →₀ ℕ) : (P * Q).coeff m ∈ K := by
  classical
  rw [coeff_mul]
  exact sum_mem fun _ _ => mul_mem (hP _) (hQ _)

private lemma coeff_prod_mem_subfield {κ ι : Type} {K : Subfield ℂ} (s : Finset ι)
    (f : ι → MvPolynomial κ ℂ) (hf : ∀ i ∈ s, ∀ m, (f i).coeff m ∈ K) (m : κ →₀ ℕ) :
    (∏ i ∈ s, f i).coeff m ∈ K := by
  classical
  exact Finset.prod_induction f (fun P => ∀ m, P.coeff m ∈ K)
    (fun _ _ ha hb => coeff_mul_mem_subfield ha hb)
    (fun n => by rw [coeff_one]; split_ifs; exacts [one_mem _, zero_mem _]) hf m

private lemma coeff_var_mem_subfield {κ : Type} (K : Subfield ℂ) (i : κ) (m : κ →₀ ℕ) :
    (X i : MvPolynomial κ ℂ).coeff m ∈ K := by
  classical
  rw [X, coeff_monomial]
  split_ifs
  exacts [one_mem _, zero_mem _]

private lemma eval_binary_form_smul {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (a : ℂ) (y : κ → ℂ) :
    eval (fun i => a * y i) P = a ^ k * eval y P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdk : ∑ i ∈ d.support, d i = k := by
    rw [← hP (Finsupp.mem_support_iff.mp hd)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hdk]
  ring

private lemma normalized_frame_eval_eq_zero_iff {A κ : Type} {θ : A → κ → ℂ} {c₀ : κ} {τ : A}
    {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (hc₀ : θ τ c₀ ≠ 0) :
    eval (exists_intermediate_field_with_indep_generators θ c₀ τ) P = 0 ↔ eval (θ τ) P = 0 := by
  have h : exists_intermediate_field_with_indep_generators θ c₀ τ = fun c => (θ τ c₀)⁻¹ * θ τ c := by
    funext c
    simp [exists_intermediate_field_with_indep_generators, div_eq_inv_mul]
  rw [h, eval_binary_form_smul hP, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hc₀))]

private lemma frame_representative_ratio {A κ : Type} {θ : A → κ → ℂ} {c₀ : κ} {τ : A} (hc₀ : θ τ c₀ ≠ 0)
    (a b : κ) : exists_intermediate_field_with_indep_generators θ c₀ τ b / exists_intermediate_field_with_indep_generators θ c₀ τ a = θ τ b / θ τ a :=
  div_div_div_cancel_right₀ hc₀ _ _

private lemma ideal_degree_of_ratios_eq {κ : Type} {E : Subfield ℂ} {d : ℕ} {x y : κ → ℂ}
    (h : ∀ a b, y b / y a = x b / x a) (hx : complex_polynomial_ideal_degree_condition E d x) : complex_polynomial_ideal_degree_condition E d y := by
  obtain ⟨L, hL, hd, hmem⟩ := hx
  exact ⟨L, hL, hd, fun a b => h a b ▸ hmem a b⟩

private lemma exists_homogeneous_separator {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {S : Set A} {p : A}
    (hS : Closed_1 X (complex_point_set θ Alg_100) S) (hp : p ∈ X) (hpS : p ∉ S) :
    ∃ F : MvPolynomial κ ℂ, (∃ m, F.IsHomogeneous m) ∧ (∀ n, F.coeff n ∈ Alg_100) ∧
      (∀ τ ∈ S, eval (θ τ) F = 0) ∧ eval (θ p) F ≠ 0 := by
  obtain ⟨T, hT, rfl⟩ := hS
  have hf : ∃ f ∈ T, f p ≠ 0 := by
    by_contra h
    exact hpS ⟨hp, fun f hf => not_not.mp fun hfp => h ⟨f, hf, hfp⟩⟩
  obtain ⟨f, h_loc_21738, hfp⟩ := hf
  obtain ⟨m, F, h_loc_577, hFc, rfl⟩ := hT h_loc_21738
  exact ⟨F, ⟨m, h_loc_577⟩, hFc, fun τ hτ => hτ.2 _ h_loc_21738, hfp⟩

private lemma algebraic_numbers_alg_closed : IsAlgClosed Alg_100 :=
  IsAlgClosure.isAlgClosed (R := ℚ) (K := algebraicClosure ℚ ℂ)

end SiegelGeometry.F

theorem SiegelGeometry.F.height_bound_of_chordal_distance : SiegelGeometry.F.zilber_pink_height_bound → SiegelGeometry.F.projective_image_homogenization_principle → SiegelGeometry.F.prime_level_subgroup_1 → SiegelGeometry.F.scaled_corrections_mem_valuation_subring → SiegelGeometry.F.BinaryPolynomial_1 → SiegelGeometry.F.finite_place_chordal_distance_properties → SiegelGeometry.F.height_condition_finitely_generated_subfield := by
  intro hS2 hK2 h_loc_1336 _ hP2 _ A κ _ X θ 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ hM hSp h_loc_16694 s
  obtain ⟨c, k, h_loc_24255⟩ := h_loc_16694
  obtain ⟨e, he⟩ := hS2 s
  refine ⟨c * e ^ k, k, fun d p hp exists_weighted_homogeneous_monic_relation => ?_⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, θ p c₀ ≠ 0 := by
    by_contra h
    exact hM.ne p hp (funext fun c => not_not.mp fun hc => h ⟨c, hc⟩)
  set 𝒮 : Set (Set A) := {S | is_subalgebra_orbit_image S ∧ (∃ N ≤ c * (e * d) ^ k, BoundedCoefficientFamily S N) ∧ p ∉ S}
  have hfin : 𝒮.Finite := by
    refine ((Set.finite_le_nat (c * (e * d) ^ k)).biUnion fun N _ => hSp.fin N).subset ?_
    rintro S ⟨hS, ⟨N, hN, h_loc_15685⟩, -⟩
    exact Set.mem_iUnion₂.mpr ⟨N, hN, hS, h_loc_15685⟩
  have hF : ∀ S ∈ 𝒮, ∃ F : MvPolynomial κ ℂ, (∃ m, F.IsHomogeneous m) ∧
      (∀ n, F.coeff n ∈ SiegelGeometry.F.Alg_100) ∧ (∀ τ ∈ S, eval (θ τ) F = 0) ∧ eval (θ p) F ≠ 0 := by
    rintro S ⟨hS, -, hpS⟩
    obtain ⟨hsub, h_loc_20176⟩ := hSp.sub S hS
    exact SiegelGeometry.F.exists_homogeneous_separator (((h_loc_1336 A κ X θ).1 S hsub.1).2.1 _ h_loc_20176) hp hpS
  choose! F h_loc_577 hFc h_loc_4150 h_loc_15404 using hF
  obtain ⟨T, h_arg_11353, h_mem_894⟩ := hM.exists_bounded_eliminant_of_invariant_family p hp
  set G : MvPolynomial κ ℂ := (∏ i ∈ T, MvPolynomial.X i) * ∏ S ∈ hfin.toFinset, F S with hG
  have hco_100 : ∀ n, G.coeff n ∈ SiegelGeometry.F.Alg_100 :=
    SiegelGeometry.F.coeff_mul_mem_subfield
      (SiegelGeometry.F.coeff_prod_mem_subfield _ _ fun i _ => SiegelGeometry.F.coeff_var_mem_subfield _ i)
      (SiegelGeometry.F.coeff_prod_mem_subfield _ _ fun S hS => hFc S (hfin.mem_toFinset.mp hS))
  have h_loc_7014 : ∀ y : κ → ℂ,
      eval y G = (∏ i ∈ T, y i) * ∏ S ∈ hfin.toFinset, eval y (F S) := by
    intro y
    simp [hG, map_prod]
  set x := SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ p
  have hx₀ : x c₀ = 1 := div_self hc₀
  have h_loc_24809 : SiegelGeometry.F.complex_polynomial_ideal_degree_condition (Subfield.closure (s : Set ℂ)) d x :=
    SiegelGeometry.F.ideal_degree_of_ratios_eq (fun a b => SiegelGeometry.F.frame_representative_ratio hc₀ a b) exists_weighted_homogeneous_monic_relation
  have h_ne_zero_1114 : eval x G ≠ 0 := by
    rw [h_loc_7014]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun S hS => ?_)
    · refine Finset.prod_ne_zero_iff.mpr fun i hi => div_ne_zero ?_ hc₀
      exact Finset.prod_ne_zero_iff.mp h_mem_894 i hi
    · obtain ⟨m, hm⟩ := h_loc_577 S (hfin.mem_toFinset.mp hS)
      exact fun h => h_loc_15404 S (hfin.mem_toFinset.mp hS) ((SiegelGeometry.F.normalized_frame_eval_eq_zero_iff hm hc₀).1 h)
  obtain ⟨x', h_arg_6670, h_loc_21421, h_le_2070⟩ := he κ x c₀ d G hx₀ h_loc_24809 hco_100 h_ne_zero_1114
  rw [h_loc_7014] at h_loc_21421
  have := SiegelGeometry.F.algebraic_numbers_alg_closed
  have h_loc_3651 : SiegelGeometry.F.ideal_locus_condition θ SiegelGeometry.F.Alg_100 X := (hSp.sub X hSp.top).2
  have hle : SiegelGeometry.F.vanishing_of_homogeneous_saturation θ c₀ X ≤ SiegelGeometry.F.polynomial_relation_ideal SiegelGeometry.F.Alg_100 x :=
    le_trans (vanishingIdeal_anti_mono (Set.image_mono fun τ hτ => ⟨hτ.1.1, hτ.2⟩))
      (le_of_eq (((hP2 A κ X θ 𝒯 hM).2 h_loc_3651 SiegelGeometry.F.Alg_100 inferInstance p hp).2 c₀ hc₀).1)
  obtain ⟨p', h_arg_9237, h_arg_8924, h_arg_5623⟩ :=
    (((hK2 A κ X θ 𝒯 hM).2 c₀).2 _ hle).1 x' h_arg_6670 ⟨T, h_arg_11353, left_ne_zero_of_mul h_loc_21421⟩
  have h_mem_1206 : p' ∈ X := h_arg_9237.1
  have h_mem_162 : p' ∈ sp p := by
    obtain ⟨⟨h_loc_8273, h_arg_8131⟩, -⟩ := hSp.least p hp
    obtain ⟨hsub, h_loc_20176⟩ := hSp.sub _ h_loc_8273
    obtain ⟨T', hT', h_arg_12069⟩ := ((h_loc_1336 A κ X θ).1 _ hsub.1).2.1 _ h_loc_20176
    rw [h_arg_12069] at h_arg_8131 ⊢
    refine ⟨h_mem_1206, fun f hf => ?_⟩
    obtain ⟨m, P, h_loc_15897, hPc, rfl⟩ := hT' hf
    have hPx : eval x P = 0 := (SiegelGeometry.F.normalized_frame_eval_eq_zero_iff h_loc_15897 hc₀).2 (h_arg_8131.2 _ hf)
    exact h_arg_9237.2 P (Ideal.subset_span ⟨hPc, hPx⟩) m h_loc_15897
  have h_loc_12089 : SiegelGeometry.F.complex_polynomial_ideal_degree_condition ⊥ (e * d) (θ p') :=
    SiegelGeometry.F.ideal_degree_of_ratios_eq (fun a b => by rw [← h_arg_5623, SiegelGeometry.F.frame_representative_ratio h_arg_8924]) h_le_2070
  obtain ⟨N, hN, h_arg_9950⟩ := h_loc_24255 (e * d) p' h_mem_1206 h_loc_12089
  have h_mem_324 : p ∈ sp p' := by
    by_contra hpn
    have hmem : sp p' ∈ 𝒮 := ⟨(hSp.least p' h_mem_1206).1.1, ⟨N, hN, h_arg_9950⟩, hpn⟩
    obtain ⟨m, hm⟩ := h_loc_577 _ hmem
    have hz : eval x' (F (sp p')) = 0 := by
      rw [← h_arg_5623]
      exact (SiegelGeometry.F.normalized_frame_eval_eq_zero_iff hm h_arg_8924).2 (h_loc_4150 _ hmem p' (hSp.least p' h_mem_1206).1.2)
    exact right_ne_zero_of_mul h_loc_21421 (Finset.prod_eq_zero (hfin.mem_toFinset.mpr hmem) hz)
  have commuting_matrix_polynomial_relation : sp p' = sp p :=
    le_antisymm ((hSp.least p' h_mem_1206).2 ⟨(hSp.least p hp).1.1, h_mem_162⟩)
      ((hSp.least p hp).2 ⟨(hSp.least p' h_mem_1206).1.1, h_mem_324⟩)
  exact ⟨N, hN.trans_eq (by ring), commuting_matrix_polynomial_relation ▸ h_arg_9950⟩
