import Mathlib
import P.ExistsIntermediateFieldWithIndepGenera_M07519
set_option autoImplicit false

noncomputable section

namespace SiegelGeometry.F

open MvPolynomial

private theorem eval_smul_of_homogeneous_ternary {κ : Type} [Fintype κ] {P : MvPolynomial κ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = k := by
    rw [← hP (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.sum_fintype] <;> simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    exists_weighted_homogeneous_monic_relation]
  ring

private theorem polarization_symm {κ : Type} {x y : κ → ℂ} (h : HomogeneousEliminationData x y) : HomogeneousEliminationData y x := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s⁻¹, inv_ne_zero hs, by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]⟩

private theorem div_eq_of_homogeneous_elimination_1 {κ : Type} {x y z : κ → ℂ} (h : HomogeneousEliminationData x y) (h' : HomogeneousEliminationData y z) : HomogeneousEliminationData x z := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨t * s, mul_ne_zero ht hs, by rw [smul_smul]⟩

private theorem eq_zero_iff_of_homogeneous_elimination {A κ : Type} [Fintype κ] {θ : A → κ → ℂ} {K : Set ℂ}
    {f : A → ℂ} (hf : f ∈ complex_point_set θ K) {a b : A} (h : HomogeneousEliminationData (θ a) (θ b)) : f a = 0 ↔ f b = 0 := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, hs, hab⟩ := h
  show eval (θ a) P = 0 ↔ eval (θ b) P = 0
  rw [hab, eval_smul_of_homogeneous_ternary hP]
  simp [hs]

private theorem mem_closed_iff_of_homogeneous_elimination {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
    {K : Set ℂ} {V : Set A} (hV : Closed_1 X (complex_point_set θ K) V) {a b : A} (ha : a ∈ X) (hb : b ∈ X)
    (h : HomogeneousEliminationData (θ a) (θ b)) : a ∈ V ↔ b ∈ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact and_congr (iff_of_true ha hb) (forall₂_congr fun f hf => eq_zero_iff_of_homogeneous_elimination (hT hf) h)

private theorem homogeneous_eval_map_eq_zero_iff_1 {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
    {σ : ℂ ≃+* ℂ} {p p' : A} (h : FilteredMatrixExpansion X θ σ p p') {P : MvPolynomial κ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) : eval (θ p') (map σ.toRingHom P) = 0 ↔ eval (θ p) P = 0 := by
  obtain ⟨-, -, s, hs, hθ⟩ := h
  have hσ : eval (fun i => σ (θ p i)) (map σ.toRingHom P) = σ (eval (θ p) P) :=
    (map_eval σ.toRingHom (θ p) P).symm
  rw [hθ, eval_smul_of_homogeneous_ternary (hP.map _), hσ]
  simp [hs]

private theorem homogeneous_map_symm_cancel (σ : ℂ ≃+* ℂ) {κ : Type} (P : MvPolynomial κ ℂ) :
    map σ.toRingHom (map σ.symm.toRingHom P) = P := by
  ext m
  simp [coeff_map]

private theorem filtered_matrix_expansion_symm {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {σ : ℂ ≃+* ℂ}
    {a b : A} (h : FilteredMatrixExpansion X θ σ.symm a b) : FilteredMatrixExpansion X θ σ b a := by
  obtain ⟨ha, hb, s, hs, hθ⟩ := h
  have h_ne_zero_788 : σ s ≠ 0 := (map_ne_zero σ).mpr hs
  refine ⟨hb, ha, (σ s)⁻¹, inv_ne_zero h_ne_zero_788, ?_⟩
  funext i
  have hi := congrFun hθ i
  simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
  rw [hi, map_mul, RingEquiv.apply_symm_apply, inv_mul_cancel_left₀ h_ne_zero_788]

private theorem vanishing_iff_of_matrix_expansion {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
    {σ : ℂ ≃+* ℂ} {K : Set ℂ} (hK : ∀ y ∈ K, σ y = y) {f : A → ℂ} (hf : f ∈ complex_point_set θ K)
    {p p' : A} (h : FilteredMatrixExpansion X θ σ p p') : f p = 0 ↔ f p' = 0 := by
  obtain ⟨k, P, hP, hc, rfl⟩ := hf
  have is_unit_of_matrix_base_change : map σ.toRingHom P = P := by
    ext m
    simp [coeff_map, hK _ (hc m)]
  have key := homogeneous_eval_map_eq_zero_iff_1 h hP
  rw [is_unit_of_matrix_base_change] at key
  exact key.symm

private theorem algebraic_numbers_subset_of_is_alg_closed (K : Subfield ℂ) (hK : IsAlgClosed K) :
    (Alg_100 : Set ℂ) ⊆ K := by
  intro x hx
  have hxQ : IsIntegral ℚ x := mem_algebraicClosure_iff'.mp hx
  have hxK : IsIntegral K x := hxQ.tower_top
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one K x
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hxK))
  rw [← hy]
  exact y.2

private theorem algebraic_numbers_countable_1 : (Alg_100 : Set ℂ).Countable :=
  (Algebraic.countable ℚ ℂ).mono fun _ hx => mem_algebraicClosure_iff.mp hx

private theorem closed_subset_domain {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {W : Set A}
    (hW : Closed_1 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun _ h => h.1

private theorem ideal_locus_mono {A κ : Type} {θ : A → κ → ℂ} {K K' : Set ℂ} (h_le_7632 : K ⊆ K') {W : Set A}
    (hW : ideal_locus_condition θ K W) : ideal_locus_condition θ K' W := fun k P hP h_loc_19122 =>
  Submodule.span_mono (fun Q hQ => show Q.IsHomogeneous k ∧ (∀ m, Q.coeff m ∈ K') ∧ ∀ τ ∈ W, eval (θ τ) Q = 0 from
    ⟨hQ.1, fun m => h_le_7632 (hQ.2.1 m), hQ.2.2⟩) (hW k P hP h_loc_19122)

end SiegelGeometry.F

open MvPolynomial

theorem SiegelGeometry.F.chordal_properties_of_symplectic_action : SiegelGeometry.F.exists_symplectic_action_with_shift → SiegelGeometry.F.monomial_parameter_count_condition → SiegelGeometry.F.zilber_pink_height_conjecture → SiegelGeometry.F.prime_level_subgroup_1 → SiegelGeometry.F.BinaryPolynomial_1 → SiegelGeometry.F.finite_place_chordal_distance_properties := by
  intro hN1 hTR h_loc_5254 h_loc_1336 hP2 A κ _ X θ 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ hM hS
  have dimension_mono : ∀ W W', W ⊆ W' → dim X (exists_valuation_comparison_family θ) W ≤ dim X (exists_valuation_comparison_family θ) W' :=
    (hN1 A X (exists_valuation_comparison_family θ) (h_loc_5254 A κ X θ 𝒯 hM).1).2.2.2.1
  have h_loc_1095 : ∀ K : Set ℂ, (Alg_100 : Set ℂ) ⊆ K → ∀ p ∈ X, exists_column_choice_for_det_product X θ K p ⊆ sp p := by
    intro K hK p hp τ hτ
    have commuting_matrix_polynomial_relation := (hS.least p hp).1
    obtain ⟨hsub, h_loc_20176⟩ := hS.sub _ commuting_matrix_polynomial_relation.1
    obtain ⟨T, hT, h_loc_24518⟩ := ((h_loc_1336 A κ X θ).1 _ hsub.1).2.1 K (SiegelGeometry.F.ideal_locus_mono hK h_loc_20176)
    have hp' := commuting_matrix_polynomial_relation.2
    rw [h_loc_24518] at hp' ⊢
    exact ⟨hτ.1, fun f hf => hτ.2 f (hT hf) (hp'.2 f hf)⟩
  refine ⟨⟨fun S hS' => (hS.sub S hS').1, fun W hW => ?_⟩, fun K hK p hp => ?_, fun σ hσ => ?_⟩
  · obtain ⟨p, hpW, hWl⟩ := (hP2 A κ X θ 𝒯 hM).1 W Alg_100 hW SiegelGeometry.F.algebraic_numbers_countable_1
    have hpX : p ∈ X := SiegelGeometry.F.closed_subset_domain hW.1 hpW
    exact ⟨sp p, ⟨(hS.least p hpX).1.1, hWl.trans (h_loc_1095 _ subset_rfl p hpX)⟩,
      fun S hS' => (hS.least p hpX).2 ⟨hS'.1, hS'.2 hpW⟩⟩
  · have hloc := h_loc_1095 K (SiegelGeometry.F.algebraic_numbers_subset_of_is_alg_closed K hK) p hp
    refine ⟨hloc, fun W hpW hW => ?_⟩
    have hsub := hW.trans hloc
    have hinf : sInf {n | ∃ S, is_subalgebra_orbit_image S ∧ W ⊆ S ∧ dim X (exists_valuation_comparison_family θ) S = n} = dim X (exists_valuation_comparison_family θ) (sp p) := by
      refine le_antisymm (Nat.sInf_le ⟨sp p, (hS.least p hp).1.1, hsub, rfl⟩)
        (le_csInf ⟨_, sp p, (hS.least p hp).1.1, hsub, rfl⟩ ?_)
      rintro n ⟨S, hS', h_loc_8291, rfl⟩
      exact dimension_mono _ _ ((hS.least p hp).2 ⟨hS', h_loc_8291 hpW⟩)
    simp only [local_derivation_defect, hinf]
  · have hσ' : σ.symm ζ = ζ := σ.symm_apply_eq.mpr hσ.symm
    have h_loc_15141 : SubspaceCorrespondence X (exists_valuation_comparison_family θ) (FilteredMatrixExpansion X θ σ) := by
      refine ⟨fun τ τ' h => ⟨h.1, h.2.1⟩, fun τ hτ => ?_, fun τ' hτ' => ?_, ?_, ?_⟩
      · obtain ⟨τ', h, -⟩ := hS.exists_independent_descent σ hσ τ hτ
        exact ⟨τ', h⟩
      · obtain ⟨τ, h, -⟩ := hS.exists_independent_descent σ.symm hσ' τ' hτ'
        exact ⟨τ, SiegelGeometry.F.filtered_matrix_expansion_symm h⟩
      · rintro f ⟨k, P, hP, -, rfl⟩
        exact ⟨fun τ => eval (θ τ) (map σ.toRingHom P), ⟨k, _, hP.map _, fun _ => Set.mem_univ _, rfl⟩,
          fun τ τ' h => (SiegelGeometry.F.homogeneous_eval_map_eq_zero_iff_1 h hP).symm⟩
      · rintro f ⟨k, P, hP, -, rfl⟩
        refine ⟨fun τ => eval (θ τ) (map σ.symm.toRingHom P),
          ⟨k, _, hP.map _, fun _ => Set.mem_univ _, rfl⟩, fun τ τ' h => ?_⟩
        have key := SiegelGeometry.F.homogeneous_eval_map_eq_zero_iff_1 h (hP.map σ.symm.toRingHom)
        rw [SiegelGeometry.F.homogeneous_map_symm_cancel] at key
        exact key.symm
    have h_subset_142 : ∀ a b, a ∈ X → b ∈ X → HomogeneousEliminationData (θ a) (θ b) → sp a ⊆ sp b := by
      intro a b ha hb h
      have hb' := (hS.least b hb).1
      have ha' : a ∈ sp b :=
        (SiegelGeometry.F.mem_closed_iff_of_homogeneous_elimination (hS.sub _ hb'.1).1.1 ha hb h).2 hb'.2
      exact (hS.least a ha).2 ⟨hb'.1, ha'⟩
    have h_loc_5208 : ∀ p p', FilteredMatrixExpansion X θ σ p p' → dim X (exists_valuation_comparison_family θ) (sp p') = dim X (exists_valuation_comparison_family θ) (sp p) := by
      intro p p' h
      obtain ⟨p'', h'', hd⟩ := hS.exists_independent_descent σ hσ p h.1
      have to_homogeneous_elimination_data : HomogeneousEliminationData (θ p'') (θ p') := SiegelGeometry.F.div_eq_of_homogeneous_elimination_1 (SiegelGeometry.F.polarization_symm h''.2.2) h.2.2
      have heq : sp p'' = sp p' := (h_subset_142 _ _ h''.2.1 h.2.1 to_homogeneous_elimination_data).antisymm
        (h_subset_142 _ _ h.2.1 h''.2.1 (SiegelGeometry.F.polarization_symm to_homogeneous_elimination_data))
      rw [← heq, hd]
    refine ⟨h_loc_15141, fun p p' h => ⟨h_loc_5208 p p' h, fun K hK => ?_⟩⟩
    have mem_iff : ∀ V, Closed_1 X (complex_point_set θ K) V → ∀ a b, FilteredMatrixExpansion X θ σ a b → (a ∈ V ↔ b ∈ V) := by
      rintro V ⟨T, hT, rfl⟩ a b hab
      exact and_congr (iff_of_true hab.1 hab.2.1)
        (forall₂_congr fun f hf => SiegelGeometry.F.vanishing_iff_of_matrix_expansion hK (hT hf) hab)
    refine ⟨Set.ext fun τ => and_congr_right fun _ => forall₂_congr fun f hf =>
      imp_congr_left (SiegelGeometry.F.vanishing_iff_of_matrix_expansion hK hf h).symm, fun V hV => ⟨mem_iff V hV p p' h, ?_⟩⟩
    rintro ⟨W, hW, h_mem_7, hWV, hdim, commuting_matrix_polynomial_relation⟩
    have h_loc_17759 := (hTR A X (exists_valuation_comparison_family θ) _ h_loc_15141).1
    obtain ⟨-, hmem, -, h_arg_12310, h_arg_6940⟩ := (hTR A X (exists_valuation_comparison_family θ) _ h_loc_17759).2 W hW.1
    have h_loc_1048 : dim X (exists_valuation_comparison_family θ) (prime_degree_bounds_map_cast_int_matrix (flip (FilteredMatrixExpansion X θ σ)) W) = dim X (exists_valuation_comparison_family θ) W := by
      simp only [dim, h_arg_6940]
    refine ⟨prime_degree_bounds_map_cast_int_matrix (flip (FilteredMatrixExpansion X θ σ)) W, h_arg_12310 hW, (hmem p' p h).mp h_mem_7, ?_, h_loc_1048.symm ▸ hdim, ?_⟩
    · rintro τ ⟨y, hy, hR⟩
      exact (mem_iff V hV τ y hR).mpr (hWV hy)
    · rintro τ ⟨y, hy, hR⟩
      rw [h_loc_1048, ← h_loc_5208 τ y hR, ← h_loc_5208 p p' h]
      exact commuting_matrix_polynomial_relation y hy
