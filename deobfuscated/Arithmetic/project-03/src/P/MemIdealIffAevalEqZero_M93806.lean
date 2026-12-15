module
public import P.QuotientTrdegLe_M62933
public import P.ExistsRatioOfLinearCombinations_M53397
public import P.PolynomialFamilyOverFractionField_M82799

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

namespace WeightedGenerators

variable (P : WeightedGenerators g M)

abbrev exists_factor_cyclic_quotient : Type := MvPolynomial P.sta_100 ℤ ⧸ P.valuation_approximation_of_dedekind

theorem mem_ideal_iff_aeval_eq_zero (G : MvPolynomial P.sta_100 ℤ) : G ∈ P.valuation_approximation_of_dedekind ↔ aeval P.standard_monomial G = 0 :=
  RingHom.mem_ker

private theorem aeval_mem_intermediate_field (G : MvPolynomial P.sta_100 ℤ) {S : Set (relative_polynomial g)}
    (hS : Set.range P.standard_monomial ⊆ S) : aeval P.standard_monomial G ∈ Algebra.adjoin ℚ S := by
  induction G using MvPolynomial.induction_on with
  | C n =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp => rw [map_mul, aeval_X]; exact mul_mem hp (Algebra.subset_adjoin (hS ⟨v, rfl⟩))

private theorem algebra_map_mem_adjoin_of_generators {F : polynomial_index_space_1 g} (hF : F ∈ rational_polynomial_subalgebra g M) {S : Set (relative_polynomial g)}
    (hS : Set.range P.standard_monomial ⊆ S) : algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F ∈ Algebra.adjoin ℚ S := by
  obtain ⟨n, G, hn, hG⟩ := P.exists_substitution_difference hF
  have h := P.aeval_mem_intermediate_field G hS
  rw [hG] at h
  have hn' : (n : ℚ)⁻¹ • ((n : relative_polynomial g) * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F) =
      algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F := by
    rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ (relative_polynomial g)) n, ← map_mul,
      inv_mul_cancel₀ (by exact_mod_cast hn.ne'), map_one, one_mul]
  rw [← hn']
  exact Subalgebra.smul_mem _ h _

private theorem derivation_matrix_update_col (f : Frame g M) (i : polynomial_grid g) {F : polynomial_index_space_1 g}
    (hF : F ∈ rational_polynomial_subalgebra g M) {S : Set (relative_polynomial g)} (hS : Set.range P.standard_monomial ⊆ S) :
    ((Matrix.of fun a j : polynomial_grid g => relative_derivation a (P.standard_monomial (Sum.inl (f j)))).updateCol i
      fun a => relative_derivation a (algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F)).det ∈ Algebra.adjoin ℚ S := by
  have heq : (Matrix.of fun a j : polynomial_grid g => relative_derivation a (P.standard_monomial (Sum.inl (f j)))).updateCol i
      (fun a => relative_derivation a (algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F)) =
      Matrix.of fun a j => relative_derivation a (algebraMap (polynomial_index_space_1 g) (relative_polynomial g)
        (Function.update (fun s => theta_constant M (f s)) i F j)) := by
    ext a j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, standard_monomial]
  rw [heq, combine_indices_algebra_map]
  exact P.algebra_map_mem_adjoin_of_generators (theta_update_mem_subalgebra hF f i) hS

private theorem frame_injective_of_nonvanishing {c : ℕ} (W : Frame g M → MvPolynomial P.sta_100 ℤ)
    (hW : ∀ f, aeval P.standard_monomial (W f) = c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (frame_index M f))
    {f : Frame g M} (hf : W f ∉ P.valuation_approximation_of_dedekind) : Function.Injective f := by
  intro i j hij
  by_contra eva_108
  apply hf
  rw [mem_ideal_iff_aeval_eq_zero, hW]
  have h := combine_indices_algebra_map (fun s => theta_constant M (f s))
  rw [Matrix.det_zero_of_column_eq eva_108 (fun a => by simp only [Matrix.of_apply, hij])] at h
  change (c : relative_polynomial g) * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (combine_polynomial_indices fun s => theta_constant M (f s)) = 0
  rw [← h, mul_zero]

private theorem etale_of_subsingleton_target {R S : Type*} [CommRing R] [CommRing S] [Subsingleton S]
    (f : R →+* S) : f.Etale := by
  let := f.toAlgebra
  exact RingHom.etale_algebraMap.2 inferInstance

private theorem exists_reindexed_equations {V : Type*} [DecidableEq V] [Fintype V] {s s' : Finset V} (h : s = s')
    (e : (sᶜ : Finset V) → MvPolynomial V ℤ) :
    ∃ e' : (s'ᶜ : Finset V) → MvPolynomial V ℤ, Set.range e' = Set.range e ∧
      (Matrix.of fun i j : (s'ᶜ : Finset V) => pderiv (j : V) (e' i)).det =
        (Matrix.of fun i j : (sᶜ : Finset V) => pderiv (j : V) (e i)).det := by
  subst h
  exact ⟨e, rfl, rfl⟩

theorem exists_affine_ratio_cover (hfin : field_level_condition g M) (trace_bound_of_entry_bounds : level_algebraic_relation_condition g M)
    (h_loc_1568 : rank_parameter_condition g M) {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.sta_100 ℤ)
    (h_loc_9690 : ∀ f, (W f).IsWeightedHomogeneous P.weighted_norm_mul_le (matrix_size_bound_3 g))
    (hW : ∀ f, aeval P.standard_monomial (W f) = c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (frame_index M f))
    (D : (Fin g → Der_100 g M) → MvPolynomial P.sta_100 ℤ)
    (h_loc_17854 : ∀ E, (D E).IsWeightedHomogeneous P.weighted_norm_mul_le (g + 2))
    (hD : ∀ E, aeval P.standard_monomial (D E) = c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_index_polynomial M E))
    {r : ℕ} (ch : Fin r → MvPolynomial P.sta_100 ℤ)
    (h_le_8577 : ∀ k, (ch k).IsWeightedHomogeneous P.weighted_norm_mul_le (4 ^ g))
    (hch : ∀ k, ∃ n : (Der_100 g 2 → Der_100 g M) → ℤ,
      (∀ σ, n σ ≠ 0 → derivation_index_compatibility σ) ∧
        aeval P.standard_monomial (ch k) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiplicities M n)) :
    ∃ (a : ℤ) (m : ℕ) (exists_chart_for_parameter_fiber : Fin m → Fin r × Frame g M × (Fin g → Der_100 g M))
      (eqn : ∀ α, ((Finset.univ.image fun i => (Sum.inl ((exists_chart_for_parameter_fiber α).2.1 i) : P.sta_100))ᶜ : Finset P.sta_100) →
        MvPolynomial P.sta_100 ℤ)
      (Δ : Fin m → MvPolynomial P.sta_100 ℤ), a ≠ 0 ∧
      (∀ α i, eqn α i ∈ P.valuation_approximation_of_dedekind) ∧ (∀ α, ∃ e, (Δ α).IsWeightedHomogeneous P.weighted_norm_mul_le e) ∧
      (∀ α, (Matrix.of fun i j :
        ((Finset.univ.image fun i => (Sum.inl ((exists_chart_for_parameter_fiber α).2.1 i) : P.sta_100))ᶜ : Finset P.sta_100) =>
          pderiv (j : P.sta_100) (eqn α i)).det ∣ Δ α) ∧
      (∀ α, ∀ G ∈ P.valuation_approximation_of_dedekind, Δ α * G ∈ Ideal.span (Set.range (eqn α))) ∧
      (∀ α, W (exists_chart_for_parameter_fiber α).2.1 ∉ P.valuation_approximation_of_dedekind ∧ D (exists_chart_for_parameter_fiber α).2.2 ∉ P.valuation_approximation_of_dedekind ∧
        C a * (ch (exists_chart_for_parameter_fiber α).1 * D (exists_chart_for_parameter_fiber α).2.2 * W (exists_chart_for_parameter_fiber α).2.1) ∣ Δ α) ∧
      (∀ k f E, C a * (ch k * D E * W f) ∈ (P.valuation_approximation_of_dedekind ⊔ Ideal.span (Set.range Δ)).radical) ∧
      ∀ k f E, (aeval fun i : polynomial_grid g => algebraMap P.exists_factor_cyclic_quotient
          (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C a * (ch k * D E * W f))))
          (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (X (Sum.inl (f i)))) :
        MvPolynomial (polynomial_grid g) ℤ →ₐ[ℤ]
          Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C a * (ch k * D E * W f)))).toRingHom.Etale := by
  classical
  let t : Fin r × Frame g M × (Fin g → Der_100 g M) → MvPolynomial P.sta_100 ℤ :=
    fun x => ch x.1 * D x.2.2 * W x.2.1
  let Φ := {x : Fin r × Frame g M × (Fin g → Der_100 g M) // t x ∉ P.valuation_approximation_of_dedekind}
  have h_loc_17608 : ∀ l : Φ, W l.1.2.1 ∉ P.valuation_approximation_of_dedekind := fun l h => l.2 (P.valuation_approximation_of_dedekind.mul_mem_left _ h)
  have h_loc_14651 : ∀ l : Φ, D l.1.2.2 ∉ P.valuation_approximation_of_dedekind := fun l h =>
    l.2 (P.valuation_approximation_of_dedekind.mul_mem_right (W l.1.2.1) (P.valuation_approximation_of_dedekind.mul_mem_left (ch l.1.1) h))
  let fr : Φ → polynomial_grid g ↪ P.sta_100 := fun l =>
    ⟨fun i => Sum.inl (l.1.2.1 i), Sum.inl_injective.comp (P.frame_injective_of_nonvanishing W hW (h_loc_17608 l))⟩
  have com_102 : ∀ l : Φ, aeval P.standard_monomial (t l.1) ≠ 0 := fun l h => l.2 ((P.mem_ideal_iff_aeval_eq_zero _).2 h)
  let t' : Φ → relative_polynomial g := fun l => (aeval P.standard_monomial (t l.1))⁻¹
  have ht' : ∀ l, aeval P.standard_monomial (t l.1) * t' l = 1 := fun l => mul_inv_cancel₀ (com_102 l)
  let S : Φ → Set (relative_polynomial g) := fun l => insert (t' l) (Set.range P.standard_monomial)
  have hsub : ∀ l, Set.range P.standard_monomial ⊆ S l := fun l => Set.subset_insert _ _
  let w : Φ → relative_polynomial g := fun l =>
    (c : relative_polynomial g) * aeval P.standard_monomial (ch l.1.1) * aeval P.standard_monomial (D l.1.2.2) * t' l
  have hw : ∀ l, w l ∈ Algebra.adjoin ℚ (S l) := fun l =>
    mul_mem (mul_mem (mul_mem (natCast_mem _ c) (P.aeval_mem_intermediate_field _ (hsub l)))
      (P.aeval_mem_intermediate_field _ (hsub l))) (Algebra.subset_adjoin (Set.mem_insert _ _))
  have h_loc_21243 : ∀ l : Φ, (Matrix.of fun a j => relative_derivation a (P.standard_monomial (fr l j))) =
      Matrix.of fun a j : polynomial_grid g => relative_derivation a (P.standard_monomial (Sum.inl (l.1.2.1 j))) :=
    fun l => rfl
  have dif_105 : ∀ l, w l * (Matrix.of fun a j => relative_derivation a (P.standard_monomial (fr l j))).det = 1 := by
    intro l
    have hm : (Matrix.of fun a j : polynomial_grid g => relative_derivation a (P.standard_monomial (Sum.inl (l.1.2.1 j)))) =
        Matrix.of fun a j => relative_derivation a
          (algebraMap (polynomial_index_space_1 g) (relative_polynomial g) ((fun s => theta_constant M (l.1.2.1 s)) j)) := by
      ext a j; simp [standard_monomial]
    rw [h_loc_21243, hm, combine_indices_algebra_map]
    have hf : algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (combine_polynomial_indices fun s => theta_constant M (l.1.2.1 s)) =
        algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (frame_index M l.1.2.1) := rfl
    have h1 := ht' l
    simp only [t, map_mul, hW] at h1
    rw [hf]
    simp only [w]
    linear_combination h1
  have hinv : ∀ l : Φ, (aeval P.standard_monomial (ch l.1.1))⁻¹ ∈ Algebra.adjoin ℚ (S l) := by
    intro l
    have h1 := ht' l
    simp only [t, map_mul] at h1
    have h2 : (aeval P.standard_monomial (D l.1.2.2) * aeval P.standard_monomial (W l.1.2.1) * t' l) *
        aeval P.standard_monomial (ch l.1.1) = 1 := by linear_combination h1
    rw [← eq_inv_of_mul_eq_one_left h2]
    exact mul_mem (mul_mem (P.aeval_mem_intermediate_field _ (hsub l)) (P.aeval_mem_intermediate_field _ (hsub l)))
      (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hs : ∀ l v i, ((Matrix.of fun a j => relative_derivation a (P.standard_monomial (fr l j))).updateCol i
      fun a => relative_derivation a (P.standard_monomial v)).det ∈ Algebra.adjoin ℚ (S l) := by
    intro l v i
    rw [h_loc_21243]
    rcases v with b | y
    · exact P.derivation_matrix_update_col l.1.2.1 i (derivation_matrix_mem M b) (hsub l)
    · obtain ⟨nn, hnn, h_loc_20200⟩ := hch l.1.1
      obtain ⟨h_loc_7392, hint⟩ := P.standard_evaluation_integral (X (Sum.inr y))
      rw [aeval_X] at h_loc_7392 hint
      obtain ⟨m, hm⟩ := integral_element_multiple_mem hfin trace_bound_of_entry_bounds h_loc_1568 hnn h_loc_7392 hint
      obtain ⟨F, hF, h_lt_1145⟩ := Subalgebra.mem_map.1 hm
      set χ := algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiplicities M nn) with h_arg_2246
      have hF' : algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F = P.standard_monomial (Sum.inr y) * χ ^ m := by
        rw [← h_lt_1145]; rfl
      have hχ : χ ≠ 0 := by
        intro h0
        apply com_102 l
        simp only [t, map_mul, h_loc_20200, h0, zero_mul]
      have h_mem_31 : χ ∈ Algebra.adjoin ℚ (S l) := h_loc_20200 ▸ P.aeval_mem_intermediate_field _ (hsub l)
      have h_loc_255 : χ⁻¹ ∈ Algebra.adjoin ℚ (S l) := h_loc_20200 ▸ hinv l
      have h_monic_49 : χ⁻¹ ^ m * χ ^ m = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hχ)]
      have hcol : (fun a => relative_derivation a (P.standard_monomial (Sum.inr y))) =
          (χ⁻¹ ^ m) • (fun a => relative_derivation a (algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F)) +
          (-(χ⁻¹ ^ m * ((m : relative_polynomial g) * P.standard_monomial (Sum.inr y) * χ ^ (m - 1)))) •
            (fun a => relative_derivation a χ) := by
        funext a
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hF', Derivation.leibniz, Derivation.leibniz_pow,
          nsmul_eq_mul]
        linear_combination (-(relative_derivation a (P.standard_monomial (Sum.inr y)))) * h_monic_49
      rw [hcol, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, Matrix.det_updateCol_smul]
      refine add_mem (mul_mem (pow_mem h_loc_255 m) (P.derivation_matrix_update_col _ i hF (hsub l)))
        (mul_mem (neg_mem (mul_mem (pow_mem h_loc_255 m) (mul_mem (mul_mem (natCast_mem _ m)
          (Algebra.subset_adjoin (hsub l ⟨_, rfl⟩))) (pow_mem h_mem_31 _))))
          (P.derivation_matrix_update_col _ i (multiplicity_polynomial_mem_subalgebra M nn) (hsub l)))
  obtain ⟨a, n, frame, eqn, Δ, ha, h_mem_1469, hhom, h_arg_1727, hlo_136, hdvd, h_loc_7723, het⟩ :=
    CoordinateRings.polynomial_family_over_fraction_field (K := ℚ) (H := relative_polynomial g) (ι := polynomial_grid g) P.weighted_norm_mul_le P.standard_monomial
      P.valuation_approximation_of_dedekind P.mem_ideal_iff_aeval_eq_zero (fun G hG m => P.weighted_homogeneous_component_mem hG m) fr
      (fun l => t l.1) (fun l => ⟨_, ((h_le_8577 l.1.1).mul (h_loc_17854 l.1.2.2)).mul (h_loc_9690 l.1.2.1)⟩) t' ht'
      (fun _ a => relative_derivation a) w hw dif_105 hs (P.quotient_trdeg_le trace_bound_of_entry_bounds)
  have h_exists_7 : ∀ α, ∃ e' : ((Finset.univ.image fun i => (Sum.inl ((frame α).1.2.1 i) : P.sta_100))ᶜ :
      Finset P.sta_100) → MvPolynomial P.sta_100 ℤ, Set.range e' = Set.range (eqn α) ∧
      (Matrix.of fun i j : ((Finset.univ.image fun i => (Sum.inl ((frame α).1.2.1 i) : P.sta_100))ᶜ :
        Finset P.sta_100) => pderiv (j : P.sta_100) (e' i)).det =
      (Matrix.of fun i j : ((Finset.univ.map (fr (frame α)))ᶜ : Finset P.sta_100) =>
        pderiv (j : P.sta_100) (eqn α i)).det :=
    fun α => exists_reindexed_equations (by rw [Finset.map_eq_image]; rfl) (eqn α)
  choose h_arg_1743 hrange hdet' using h_exists_7
  refine ⟨a, n, fun α => (frame α).1, h_arg_1743, Δ, ha, ?_, hhom, ?_, ?_, ?_, ?_, ?_⟩
  · intro α i
    obtain ⟨j, hj⟩ : h_arg_1743 α i ∈ Set.range (eqn α) := hrange α ▸ ⟨i, rfl⟩
    rw [← hj]
    exact h_mem_1469 α j
  · intro α
    rw [hdet' α]
    exact h_arg_1727 α
  · intro α G hG
    rw [hrange α]
    exact hlo_136 α G hG
  · intro α
    exact ⟨h_loc_17608 _, h_loc_14651 _, hdvd α⟩
  · intro k f E
    by_cases hx : t (k, f, E) ∈ P.valuation_approximation_of_dedekind
    · exact Ideal.le_radical (Ideal.mem_sup_left (P.valuation_approximation_of_dedekind.mul_mem_left _ hx))
    · exact h_loc_7723 ⟨(k, f, E), hx⟩
  · intro k f E
    by_cases hx : t (k, f, E) ∈ P.valuation_approximation_of_dedekind
    · have h0 : Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C a * (ch k * D E * W f)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (P.valuation_approximation_of_dedekind.mul_mem_left _ hx)
      have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C a * (ch k * D E * W f)))) :=
        IsLocalization.subsingleton (M := Submonoid.powers (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C a * (ch k * D E * W f))))
          (by rw [h0]; exact Submonoid.mem_powers 0)
      exact etale_of_subsingleton_target _
    · exact het ⟨(k, f, E), hx⟩

end WeightedGenerators

end w_arith.AbelianHeights_1
