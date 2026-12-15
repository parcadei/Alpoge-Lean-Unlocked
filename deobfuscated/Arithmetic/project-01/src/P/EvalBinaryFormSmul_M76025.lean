import Mathlib
import P.ExistsIntermediateFieldWithIndepGenera_M07519
set_option autoImplicit false

namespace SiegelGeometry.F

open MvPolynomial

variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ}

private lemma eval_binary_form_smul {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k)
    (a : ℂ) (x : κ → ℂ) : eval (fun i => a * x i) P = a ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : d.degree = k := by
    by_contra h
    exact (mem_support_iff.1 hd) (hP.coeff_eq_zero h)
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← exists_weighted_homogeneous_monic_relation, Finsupp.degree_apply]
  ring

private lemma exists_finite_field_of_definition [Finite κ] {W : Set A} (hW : Closed_1 X (exists_valuation_comparison_family θ) W) :
    ∃ s : Finset ℂ, Closed_1 X (complex_point_set θ (Subfield.closure (s : Set ℂ))) W := by
  classical
  obtain ⟨T, hT, rfl⟩ := hW
  let S : Set (MvPolynomial κ ℂ) := {P | ∃ k, P.IsHomogeneous k ∧ (fun τ => eval (θ τ) P) ∈ T}
  obtain ⟨F, h_mem_2241, hF⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset S).1 (IsNoetherian.noetherian (Submodule.span (MvPolynomial κ ℂ) S))
  refine ⟨F.biUnion fun P => P.support.image P.coeff, {f | ∃ P ∈ F, f = fun τ => eval (θ τ) P}, ?_, ?_⟩
  · rintro f ⟨P, h_loc_22416, rfl⟩
    obtain ⟨k, hk, -⟩ := h_mem_2241 h_loc_22416
    refine ⟨k, P, hk, fun m => ?_, rfl⟩
    by_cases hm : m ∈ P.support
    · exact Subfield.subset_closure (Finset.mem_biUnion.2 ⟨P, h_loc_22416, Finset.mem_image_of_mem _ hm⟩)
    · rw [notMem_support_iff.1 hm]
      exact zero_mem _
  · ext τ
    refine and_congr_right fun _ => ⟨fun h f hf => ?_, fun h f hf => ?_⟩
    · obtain ⟨P, h_loc_22416, rfl⟩ := hf
      obtain ⟨k, -, h_le_7061⟩ := h_mem_2241 h_loc_22416
      exact h _ h_le_7061
    · obtain ⟨k, P, hP, -, rfl⟩ := hT hf
      have h_loc_14536 : P ∈ Submodule.span (MvPolynomial κ ℂ) (F : Set (MvPolynomial κ ℂ)) := by
        rw [← hF]
        exact Submodule.subset_span ⟨k, hP, hf⟩
      have hle : Submodule.span (MvPolynomial κ ℂ) (F : Set (MvPolynomial κ ℂ)) ≤
          RingHom.ker (eval (θ τ)) :=
        Ideal.span_le.2 fun Q hQ => h _ ⟨Q, hQ, rfl⟩
      exact hle h_loc_14536

private lemma closed_of_ideal_locus {K : Set ℂ} {W : Set A} (hW : Closed_1 X (exists_valuation_comparison_family θ) W)
    (hK : ideal_locus_condition θ K W) : Closed_1 X (complex_point_set θ K) W := by
  obtain ⟨T, hT, h_le_8599⟩ := hW
  refine ⟨{f | f ∈ complex_point_set θ K ∧ ∀ τ ∈ W, f τ = 0}, fun f hf => hf.1, ?_⟩
  apply Set.Subset.antisymm
  · intro τ hτ
    have hX : τ ∈ X := by
      rw [h_le_8599] at hτ
      exact hτ.1
    exact ⟨hX, fun f hf => hf.2 τ hτ⟩
  · rintro τ ⟨hX, hτ⟩
    rw [h_le_8599]
    refine ⟨hX, fun f hf => ?_⟩
    obtain ⟨k, P, hP, -, rfl⟩ := hT hf
    have h_loc_19122 : ∀ σ ∈ W, eval (θ σ) P = 0 := by
      intro σ hσ
      rw [h_le_8599] at hσ
      exact hσ.2 _ hf
    have hle : Submodule.span ℂ {Q : MvPolynomial κ ℂ | Q.IsHomogeneous k ∧ (∀ m, Q.coeff m ∈ K) ∧
        ∀ σ ∈ W, eval (θ σ) Q = 0} ≤ LinearMap.ker (aeval (θ τ)).toLinearMap := by
      rw [Submodule.span_le]
      rintro Q ⟨hQ, h_ne_zero_467, hQW⟩
      simpa [coe_aeval_eq_eval] using hτ _ ⟨⟨k, Q, hQ, h_ne_zero_467, rfl⟩, hQW⟩
    simpa [coe_aeval_eq_eval] using hle (hK k P hP h_loc_19122)

private lemma exists_homogeneous_separator_1 {T : Set (A → ℂ)} (hT : T ⊆ exists_valuation_comparison_family θ) {w : A}
    (hw : w ∈ {τ ∈ X | ∀ f ∈ T, f τ = 0}) {τ : A} (h_loc_22393 : τ ∈ X)
    (hτ : τ ∉ {τ ∈ X | ∀ f ∈ T, f τ = 0}) :
    ∃ (k : ℕ) (P : MvPolynomial κ ℂ), 0 < k ∧ P.IsHomogeneous k ∧
      (∀ σ ∈ {τ ∈ X | ∀ f ∈ T, f τ = 0}, eval (θ σ) P = 0) ∧ eval (θ τ) P ≠ 0 := by
  simp only [Set.mem_ofPred_eq, not_and, not_forall] at hτ
  obtain ⟨f, h_loc_21738, hfτ⟩ := hτ h_loc_22393
  obtain ⟨k, P, hP, -, rfl⟩ := hT h_loc_21738
  refine ⟨k, P, Nat.pos_of_ne_zero fun hk => hfτ ?_, hP, fun σ hσ => hσ.2 _ h_loc_21738, hfτ⟩
  subst hk
  have hC := totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hP)
  have hconst : ∀ x, eval x P = P.coeff 0 := fun x => by
    conv_lhs => rw [hC]
    exact eval_C _
  have hw' : eval (θ w) P = 0 := hw.2 _ h_loc_21738
  show eval (θ τ) P = 0
  rw [hconst, ← hconst (θ w)]
  exact hw'

private lemma exists_separator_finset {W : Set A} (hW : Closed_1 X (exists_valuation_comparison_family θ) W) (E : Finset A)
    (hE : ∀ τ ∈ E, τ ∈ X ∧ τ ∉ W) : ∃ f ∈ exists_valuation_comparison_family θ, (∀ τ ∈ W, f τ = 0) ∧ ∀ τ ∈ E, f τ ≠ 0 := by
  classical
  obtain ⟨T, hT, rfl⟩ := hW
  rcases Set.eq_empty_or_nonempty {τ ∈ X | ∀ f ∈ T, f τ = 0} with h0 | ⟨w, hw⟩
  · refine ⟨fun _ => 1, ⟨0, 1, isHomogeneous_one _ _, fun _ => trivial, by simp⟩, ?_, fun _ _ => one_ne_zero⟩
    rw [h0]
    exact fun _ h => h.elim
  suffices h : ∃ (k : ℕ) (P : MvPolynomial κ ℂ), 0 < k ∧ P.IsHomogeneous k ∧
      (∀ σ ∈ {τ ∈ X | ∀ f ∈ T, f τ = 0}, eval (θ σ) P = 0) ∧ ∀ τ ∈ E, eval (θ τ) P ≠ 0 by
    obtain ⟨k, P, -, hP, h_loc_19122, h_ne_zero_828⟩ := h
    exact ⟨fun τ => eval (θ τ) P, ⟨k, P, hP, fun _ => trivial, rfl⟩, h_loc_19122, h_ne_zero_828⟩
  induction E using Finset.induction_on with
  | empty => exact ⟨1, 0, one_pos, isHomogeneous_zero _ _ _, by simp, by simp⟩
  | insert τ₀ E h_loc_6163 ih =>
    obtain ⟨D, F, hD, hF, h_le_891, hFE⟩ := ih fun τ hτ => hE τ (Finset.mem_insert_of_mem hτ)
    obtain ⟨h_arg_9533, h_arg_10226⟩ := hE τ₀ (Finset.mem_insert_self _ _)
    obtain ⟨D', G, hD', hG, h_loc_8218, h_arg_13332⟩ := exists_homogeneous_separator_1 hT hw h_arg_9533 h_arg_10226
    by_cases h_arg_4475 : eval (θ τ₀) F = 0
    · obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
        (insert 0 (E.image fun τ => -(eval (θ τ) F) ^ D' / (eval (θ τ) G) ^ D))
      have hc0 : c ≠ 0 := fun h => hc (h ▸ Finset.mem_insert_self _ _)
      refine ⟨D * D', F ^ D' + C c * G ^ D, Nat.mul_pos hD hD', (hF.pow D').add ?_, ?_, ?_⟩
      · have h := (hG.pow D).C_mul c
        rwa [Nat.mul_comm] at h
      · intro σ hσ
        simp [h_le_891 σ hσ, h_loc_8218 σ hσ, zero_pow hD.ne', zero_pow hD'.ne']
      · intro τ hτ
        rcases Finset.mem_insert.1 hτ with rfl | h_le_3157
        · simp [h_arg_4475, zero_pow hD'.ne', hc0, h_arg_13332]
        · have h_loc_1880 := pow_ne_zero D' (hFE τ h_le_3157)
          simp only [map_add, map_pow, map_mul, eval_C]
          by_cases h_loc_4488 : eval (θ τ) G ^ D = 0
          · rw [h_loc_4488, mul_zero, add_zero]
            exact h_loc_1880
          · intro h
            apply hc
            refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨τ, h_le_3157, ?_⟩)
            rw [eq_comm, eq_div_iff h_loc_4488]
            linear_combination h
    · refine ⟨D, F, hD, hF, h_le_891, fun τ hτ => ?_⟩
      rcases Finset.mem_insert.1 hτ with rfl | h_le_3157
      · exact h_arg_4475
      · exact hFE τ h_le_3157

private lemma ideal_locus_of_vanishing {K : Subfield ℂ} {W Y : Set A} (hYW : Y ⊆ W)
    (hY : ∀ τ ∈ Y, θ τ ≠ 0 ∧ ∀ c₀ c, exists_intermediate_field_with_indep_generators θ c₀ τ c ∈ K)
    (hfm : ∀ f ∈ exists_valuation_comparison_family θ, (∀ τ ∈ Y, f τ = 0) → ∀ τ ∈ W, f τ = 0) : ideal_locus_condition θ (K : Set ℂ) W := by
  classical
  intro k P hP h_loc_19122
  let b := Module.Basis.ofVectorSpace K ℂ
  let Q : _ → MvPolynomial κ ℂ := fun i =>
    ∑ m ∈ P.support, monomial m ((b.coord i (P.coeff m) : K) : ℂ)
  have hQ : ∀ i m, (Q i).coeff m = ((b.coord i (P.coeff m) : K) : ℂ) := by
    intro i m
    simp only [Q, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, ite_not]
    split_ifs with h
    · simp [h]
    · rfl
  let S := P.support.biUnion fun m => (b.repr (P.coeff m)).support
  have hsum : P = ∑ i ∈ S, b i • Q i := by
    ext m
    rw [coeff_sum]
    simp only [coeff_smul, hQ, smul_eq_mul, Module.Basis.coord_apply]
    have hsub : (b.repr (P.coeff m)).support ⊆ S := by
      by_cases hm : m ∈ P.support
      · exact Finset.subset_biUnion_of_mem (fun m => (b.repr (P.coeff m)).support) hm
      · simp [notMem_support_iff.1 hm]
    conv_lhs => rw [← b.linearCombination_repr (P.coeff m)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsub _ (by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Subfield.smul_def, smul_eq_mul]
    exact mul_comm _ _
  have h_loc_23769 : ∀ i ∈ S, ∀ τ ∈ Y, eval (θ τ) (Q i) = 0 := by
    intro i hi τ hτ
    obtain ⟨hθ, log_height_rat_cast_le_1⟩ := hY τ hτ
    obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 hθ
    replace hc₀ : θ τ c₀ ≠ 0 := hc₀
    have eval_weighted_homogeneous_smul_1 : θ τ = fun c => θ τ c₀ * exists_intermediate_field_with_indep_generators θ c₀ τ c := by
      funext c
      simp only [exists_intermediate_field_with_indep_generators]
      field_simp
    have hQi : ∀ j, (Q j).IsHomogeneous k := fun j m hm => hP fun h => hm (by rw [hQ, h]; simp)
    have hmem : ∀ j, eval (exists_intermediate_field_with_indep_generators θ c₀ τ) (Q j) ∈ K := fun j =>
      eval_mem (fun m _ => by rw [hQ]; exact (b.coord j (P.coeff m)).2) (log_height_rat_cast_le_1 c₀)
    have hP0 : eval (exists_intermediate_field_with_indep_generators θ c₀ τ) P = 0 := by
      have h := h_loc_19122 τ (hYW hτ)
      rw [eval_weighted_homogeneous_smul_1, eval_binary_form_smul hP] at h
      exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hc₀)
    have coefficient_linear_map_3 : ∑ j ∈ S, (⟨eval (exists_intermediate_field_with_indep_generators θ c₀ τ) (Q j), hmem j⟩ : K) • b j = 0 := by
      rw [hsum] at hP0
      simp only [map_sum, smul_eval] at hP0
      rw [← hP0]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Subfield.smul_def, smul_eq_mul]
      exact mul_comm _ _
    have h := linearIndependent_iff'.1 b.linearIndependent S _ coefficient_linear_map_3 i hi
    rw [eval_weighted_homogeneous_smul_1, eval_binary_form_smul (hQi i)]
    simp only [Subtype.ext_iff] at h
    simp [h]
  rw [hsum]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨fun m hm => hP fun h => hm (by rw [hQ, h]; simp), fun m => ?_, fun τ hτ => ?_⟩
  · rw [hQ]
    exact (b.coord i (P.coeff m)).2
  · exact hfm (fun σ => eval (θ σ) (Q i)) ⟨k, Q i, fun m hm => hP fun h => hm (by rw [hQ, h]; simp),
      fun _ => trivial, rfl⟩ (h_loc_23769 i hi) τ hτ

end SiegelGeometry.F

theorem SiegelGeometry.F.siegel_prime_level_subgroup : SiegelGeometry.F.prime_level_subgroup_1 := by
  intro A κ _ X θ
  exact ⟨fun W hW => ⟨SiegelGeometry.F.exists_finite_field_of_definition hW,
    fun K hK => SiegelGeometry.F.closed_of_ideal_locus hW hK, SiegelGeometry.F.exists_separator_finset hW⟩,
    fun K W Y hYW hY hfm => SiegelGeometry.F.ideal_locus_of_vanishing hYW hY hfm⟩
