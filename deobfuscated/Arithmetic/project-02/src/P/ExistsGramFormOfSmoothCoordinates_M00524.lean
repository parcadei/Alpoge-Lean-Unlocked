module
public import P.GeneratingPointData_M79251
public import P.ExistsChartForParameterFiber_M04861
public import P.RelationsOfTrdeg_M33687
public import P.ExistsNormalizedDerivation_M31657

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.PolynomialFieldExtension_2
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

private theorem linear_independent_of_identity_minor {L : Type} [Field L] {m g : ℕ} {e : Fin m → Fin g → L}
    {σ : Fin m → Fin g} (h : ∀ s s', e s (σ s') = if s = s' then 1 else 0) : LinearIndependent L e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  have := congrFun hc (σ s)
  simpa [Finset.sum_apply, h] using this

theorem linear_independent_map_functions {L : Type} [Field L] [Algebra k L] {n g : ℕ} {e : Fin n → Fin g → k}
    (he : LinearIndependent k e) : LinearIndependent L fun i a => algebraMap k L (e i a) := by
  classical
  obtain ⟨m, e', σ, lie_bracket_eq_zero_of_ne, hδ, commuting_matrix_polynomial_relation⟩ := IntegralExtensions_2.exists_laurent_spanning_family (Submodule.span k (Set.range e))
  have hli : LinearIndependent k e' := linear_independent_of_identity_minor hδ
  have hlo_136 : Submodule.span k (Set.range e') = Submodule.span k (Set.range e) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨s, rfl⟩
      exact lie_bracket_eq_zero_of_ne s
    · rintro _ ⟨i, rfl⟩
      rw [commuting_matrix_polynomial_relation _ (Submodule.subset_span ⟨i, rfl⟩)]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have hmn : m = n := by
    have h1 := finrank_span_eq_card hli
    have h2 := finrank_span_eq_card he
    rw [hlo_136, h2] at h1
    simpa using h1.symm
  have h_linIndep_29 : LinearIndependent L fun s a => algebraMap k L (e' s a) :=
    linear_independent_of_identity_minor (σ := σ) fun s s' => by rw [hδ]; split_ifs <;> simp
  have hN : Submodule.span L (Set.range fun s a => algebraMap k L (e' s a)) ≤
      Submodule.span L (Set.range fun i a => algebraMap k L (e i a)) := by
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (lie_bracket_eq_zero_of_ne s)
    have : (fun a => algebraMap k L (e' s a)) = ∑ i, algebraMap k L (c i) • fun a => algebraMap k L (e i a) := by
      rw [← hc]
      funext a
      simp [Finset.sum_apply, Algebra.smul_def]
    show (fun a => algebraMap k L (e' s a)) ∈ _
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  refine le_antisymm ?_ ((finrank_range_le_card _).trans (by simp))
  calc n = m := hmn.symm
    _ = Module.finrank L (Submodule.span L (Set.range fun s a => algebraMap k L (e' s a))) := by
      rw [finrank_span_eq_card h_linIndep_29, Fintype.card_fin]
    _ ≤ _ := Submodule.finrank_mono hN

theorem exists_gram_form_of_smooth_coordinates (Φ : ω.GeneratingPointData o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅) :
    ∃ d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k,
      ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l) := by
  have h : ∀ i l, ∃ p, aeval (fun j => ξ j / ξ b) p = Φ.D i (ξ l / ξ b) := fun i l => by
    have := Φ.regular b hb i l
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨p, hp⟩ := this
    exact ⟨p, hp⟩
  choose d hd using h
  exact ⟨d, fun i l => (hd i l).symm⟩

theorem coordinate_derivation_polynomial (hρ : Homogeneous_1 ρ) (Φ : ω.GeneratingPointData o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅)
    (h_mem_1352 : ξ b ≠ 0) {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l)) (i : Fin Φ.n) (a : Fin ω.g) :
    aeval (fun j => ξ j / ξ b) (∑ l, ω.c a b l * d i l - C (Φ.e i a)) = 0 := by
  have h := (HomogeneousCoefficientSystem.value_eq_affine_derivative_sum hρ Φ.reindex_auxiliary_polynomial h_mem_1352 a (Φ.D i)).symm.trans (Φ.value_eq_sum_over_extensions i a)
  simp only [hb, Finset.notMem_empty, if_false, hd] at h
  simp [map_sub, map_sum, map_mul, h]

theorem homogeneous_coordinate_derivatives (hρ : Homogeneous_1 ρ) (Φ : ω.GeneratingPointData o ξ) {b : Fin (r + 1)}
    (hb : ω.Λ b = ∅) (h_mem_1352 : ξ b ≠ 0) {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l)) {L : Type} [Field L] [Algebra k L]
    {x : Fin (r + 1) → L} (hx : is_specialization_over k (fun j => ξ j / ξ b) x) :
    LinearIndependent L fun i l => aeval x (d i l) := by
  rw [Fintype.linearIndependent_iff]
  intro α hα
  have hl : ∀ l, ∑ i, α i * aeval x (d i l) = 0 := fun l => by
    have := congrFun hα l
    simpa [Finset.sum_apply] using this
  have key : ∑ i, α i • (fun a => algebraMap k L (Φ.e i a)) = 0 := by
    funext a
    have hx' : ∀ i, algebraMap k L (Φ.e i a) = ∑ l, aeval x (ω.c a b l) * aeval x (d i l) := fun i => by
      have := hx _ (coordinate_derivation_polynomial hρ Φ hb h_mem_1352 hd i a)
      simp only [map_sub, map_sum, map_mul, aeval_C, sub_eq_zero] at this
      exact this.symm
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hx', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    calc ∑ i, α i * (aeval x (ω.c a b l) * aeval x (d i l))
        = aeval x (ω.c a b l) * ∑ i, α i * aeval x (d i l) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hl l, mul_zero]
  have hind : LinearIndependent L fun i a => algebraMap k L (Φ.e i a) :=
    linear_independent_map_functions (L := L) Φ.independent
  exact Fintype.linearIndependent_iff.1 hind α key

theorem coordinate_derivation_closure [CharZero k] (hρ : Homogeneous_1 ρ) (Φ : ω.GeneratingPointData o ξ) {b : Fin (r + 1)}
    (hb : ω.Λ b = ∅) (h_mem_1352 : ξ b ≠ 0) {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l))
    (J : Ideal (MvPolynomial (Fin (r + 1)) k)) [J.IsPrime]
    (blo_104 : RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ≤ J)
    (hst : ∀ i, ∀ s ∈ J, ∑ l, d i l * pderiv l s ∈ J) :
    (Φ.n : Cardinal) ≤ Algebra.trdeg k (IntermediateField.adjoin k (Set.range (augmented_substitution J))) := by
  have hx : is_specialization_over k (fun j => ξ j / ξ b) (augmented_substitution J) := fun q hq =>
    (augmented_eval_eq_zero_iff J q).2 (blo_104 (RingHom.mem_ker.2 hq))
  have h := card_le_transcendence_degree J (fun i l => aeval (augmented_substitution J) (d i l))
    (homogeneous_coordinate_derivatives hρ Φ hb h_mem_1352 hd hx) fun i s hs => by
      have := (augmented_eval_eq_zero_iff J _).2 (hst i s hs)
      simpa [map_sum, map_mul, mul_comm] using this
  simpa using h

theorem homogeneous_derivation_rank_bound [CharZero k] (hρ : Homogeneous_1 ρ) (Φ : ω.GeneratingPointData o ξ) {b : Fin (r + 1)}
    (hb : ω.Λ b = ∅) (h_mem_1352 : ξ b ≠ 0) {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l))
    (J : Ideal (MvPolynomial (Fin (r + 1)) k)) [J.IsPrime]
    (blo_104 : RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ≤ J)
    (hst : ∀ i, ∀ s ∈ J, ∑ l, d i l * pderiv l s ∈ J) :
    J ≤ RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) := by
  classical
  obtain ⟨t, y', hy'⟩ := IntegralExtensions_2.exists_fin_transcendence_basis_of_adjoin_eq_top (C := K) Φ.adjoin
  obtain ⟨b', -⟩ := IntegralExtensions_2.exists_coordinate_derivation_basis_1 (K := K) hy'
  have height_comparison_of_auxiliary_hypotheses : t = Φ.n := by
    have := (Module.finrank_eq_card_basis b').symm.trans (Module.finrank_eq_card_basis Φ.D)
    simpa using this
  have h_loc_23709 : ξ o = 1 := Φ.reindex_auxiliary_polynomial.2.1
  have h_loc_23865 : IntermediateField.adjoin k (Set.range fun j => ξ j / ξ b) = ⊤ := by
    refine eq_top_iff.2 (Φ.adjoin ▸ IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨l, rfl⟩
    have hl : ξ l = (ξ l / ξ b) / (ξ o / ξ b) := by
      rw [h_loc_23709]
      field_simp
    rw [hl]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩)
  have ht : Algebra.trdeg k (IntermediateField.adjoin k (Set.range fun j => ξ j / ξ b)) ≤
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range (augmented_substitution J))) := by
    rw [h_loc_23865, IntermediateField.topEquiv.trdeg_eq, ← hy'.cardinalMk_eq_trdeg, Cardinal.mk_fin, height_comparison_of_auxiliary_hypotheses]
    exact coordinate_derivation_closure hρ Φ hb h_mem_1352 hd J blo_104 hst
  intro q hq
  exact RingHom.mem_ker.2 (intermediate_field_condition_108.relations_of_trdeg _ _
    (fun q' hq' => (augmented_eval_eq_zero_iff J q').2 (blo_104 (RingHom.mem_ker.2 hq'))) ht q
    ((augmented_eval_eq_zero_iff J q).2 hq))

end Corollaries_1.LogCotangent_1.PolynomialFieldExtension_2
