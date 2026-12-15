module

public import P.UniformIdealGrowth_M87805

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial Module

private theorem aeval_int_weighted_homogeneous_scale {σ : Type*} {w : σ → ℕ} {m : ℕ} {P : MvPolynomial σ ℤ}
    (hP : P.IsWeightedHomogeneous w m) (s : ℂ) (z : σ → ℂ) :
    aeval (fun v => s ^ w v * z v) P = s ^ m * aeval z P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hP (mem_support_iff.mp hd)
  have h1 : ∏ i ∈ d.support, (s ^ w i * z i) ^ d i =
      s ^ Finsupp.weight w d * ∏ i ∈ d.support, z i ^ d i := by
    rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, smul_eq_mul, mul_comm (d i)]
  rw [h1, hw]
  ring

private theorem aeval_smul_eq_zero_of_mem_ideal {σ : Type*} (w : σ → ℕ) (I : Ideal (MvPolynomial σ ℤ))
    (hI : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent w m G ∈ I) (z : σ → ℂ)
    (hz : ∀ G ∈ I, aeval z G = 0) (s : ℂ) {G : MvPolynomial σ ℤ} (hG : G ∈ I) :
    aeval (fun v => s ^ w v * z v) G = 0 := by
  rw [← sum_weightedHomogeneousComponent w G,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp G), map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [aeval_int_weighted_homogeneous_scale (weightedHomogeneousComponent_isWeightedHomogeneous m G),
    hz _ (hI G hG m), mul_zero]

private theorem map_aeval_int {σ A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (z : σ → A) (P : MvPolynomial σ ℤ) : φ (aeval z P) = aeval (φ ∘ z) P := by
  change φ (eval₂ (algebraMap ℤ A) z P) = eval₂ (algebraMap ℤ B) (φ ∘ z) P
  rw [eval₂_comp_left, Subsingleton.elim (φ.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

private theorem finrank_adjoin_roots_le {K E ι : Type*} [Field K] [Field E] [Algebra K E]
    (v : ι → E) (d : ι → ℕ)
    (h : ∀ j, ∃ p : Polynomial K, p.Monic ∧ p.natDegree ≤ d j ∧ Polynomial.aeval (v j) p = 0)
    (s : Finset ι) : finrank K (IntermediateField.adjoin K (v '' s)) ≤ ∏ j ∈ s, d j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty,
      IntermediateField.finrank_bot, Finset.prod_empty]
  | insert j s hj ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, IntermediateField.adjoin_union,
      Finset.prod_insert hj]
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ ih)
    obtain ⟨p, hp, hpd, hpx⟩ := h j
    rw [IntermediateField.adjoin.finrank ⟨p, hp, by rwa [Polynomial.aeval_def] at hpx⟩]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min K (v j) hp hpx)).trans hpd

private theorem computable_succ_pow_self : Computable fun N : ℕ => (N + 1) ^ N :=
  ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp Primrec.succ Primrec.id).to_comp

theorem number_field_extension_computability : computable_theta_lift_degree_bound := by
  refine ⟨fun N => (N + 1) ^ N, computable_succ_pow_self, ?_⟩
  intro 𝒞 g M N hT hS
  obtain ⟨-, index_equiv_3, frame_equiv, value, c, hc, H⟩ := hT
  obtain ⟨-, q, -, -, -, hq, -, hη, -⟩ := hS
  have hqm : ∀ j, (q j).Monic := fun j => (hq j).1
  have h_mem_1049 : ∀ j, (q j).eval₂ (rename Sum.inl).toRingHom (X (.inr j)) ∈ 𝒞.I := fun j => (hq j).2.1
  have h_loc_3709 : ∀ j, (q j).natDegree ≤ N := fun j => (hq j).2.2.1
  rintro τ hτ ⟨f₀, hf₀⟩ L _ _ i y ⟨h_arg_13448, h_le_8249⟩
  obtain ⟨hrel, ⟨α, hα⟩, -, hW⟩ := H τ hτ
  have hθ : theta_value_at_level M τ ≠ 0 := by
    intro h0
    apply hf₀
    refine Matrix.det_eq_zero_of_column_eq_zero none fun s => ?_
    simp [h0]
  have h_loc_8506 : h_arg_13448 ≠ 0 := by
    rintro rfl
    exact hθ (by rw [h_le_8249, zero_smul])
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply hθ
    rw [h_le_8249]
    ext
    simp
  obtain ⟨bounded_complexity_polynomial_locus, hzs⟩ : ∃ bounded_complexity_polynomial_locus : 𝒞.θ ⊕ 𝒞.η → ℂ, bounded_complexity_polynomial_locus = fun u =>
      h_arg_13448⁻¹ ^ Sum.elim (fun _ => 1) 𝒞.wt u * 𝒞.period_coordinate_family index_equiv_3 (fun j => value j τ) τ u := ⟨_, rfl⟩
  have h_loc_7778 : bounded_complexity_polynomial_locus ∘ Sum.inl = i ∘ (y ∘ index_equiv_3) := by
    funext a
    rw [hzs]
    simp only [Function.comp_apply, Sum.elim_inl, pow_one, Cone.period_coordinate_family, h_le_8249, Pi.smul_apply,
      smul_eq_mul]
    exact inv_mul_cancel_left₀ h_loc_8506 _
  have h_mem_795 : ∀ G ∈ 𝒞.I, aeval bounded_complexity_polynomial_locus G = 0 := fun G hG => by
    rw [hzs]
    exact aeval_smul_eq_zero_of_mem_ideal _ 𝒞.I 𝒞.eventually_filtration_succ_eq _ hrel _ hG
  have h_ne_zero_918 : aeval bounded_complexity_polynomial_locus (𝒞.Δ α) ≠ 0 := by
    obtain ⟨m, hm⟩ := 𝒞.polynomial_family_spec α
    rw [hzs, aeval_int_weighted_homogeneous_scale hm]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h_loc_8506)) hα
  have h_loc_8291 : ∀ f, aeval bounded_complexity_polynomial_locus (𝒞.W f) = h_arg_13448⁻¹ ^ 𝒞.k₁ * (c * derivation_divergence M τ (frame_equiv f)) := fun f => by
    rw [hzs, aeval_int_weighted_homogeneous_scale (𝒞.weighted_homogeneous_2 f), hW f]
  let _ : Algebra L ℂ := i.toAlgebra
  have h_loc_16179 : (aeval (R := ℤ) bounded_complexity_polynomial_locus).toRingHom.comp (rename Sum.inl).toRingHom =
      i.comp (aeval (R := ℤ) (y ∘ index_equiv_3)).toRingHom := by
    refine RingHom.ext fun P => ?_
    change aeval bounded_complexity_polynomial_locus (rename Sum.inl P) = i (aeval (y ∘ index_equiv_3) P)
    rw [aeval_rename, map_aeval_int, h_loc_7778]
  have scaled_root_bound : ∀ j, Polynomial.aeval (bounded_complexity_polynomial_locus (Sum.inr j))
      ((q j).map (aeval (R := ℤ) (y ∘ index_equiv_3)).toRingHom) = 0 := by
    intro j
    have h1 : (aeval (R := ℤ) bounded_complexity_polynomial_locus).toRingHom
        ((q j).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr j))) = 0 := h_mem_795 _ (h_mem_1049 j)
    rw [Polynomial.hom_eval₂, h_loc_16179] at h1
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] at h1
    exact h1
  let L' := IntermediateField.adjoin L (Set.range fun j => bounded_complexity_polynomial_locus (Sum.inr j))
  have : FiniteDimensional L L' := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨j, rfl⟩; exact ⟨_, (hqm j).map _, by rw [← Polynomial.aeval_def]; exact scaled_root_bound j⟩)
  have : NumberField L' := NumberField.of_module_finite L L'
  let i' : L' →+* ℂ := L'.val.toRingHom
  let y' : 𝒞.η → L' := fun j => ⟨bounded_complexity_polynomial_locus (Sum.inr j), IntermediateField.subset_adjoin L _ ⟨j, rfl⟩⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings : i' ∘ 𝒞.extend_coordinates (y ∘ index_equiv_3) y' = bounded_complexity_polynomial_locus := by
    funext u
    rcases u with a | j
    · exact (congrFun h_loc_7778 a).symm
    · rfl
  refine ⟨L', inferInstance, inferInstance, inferInstance, i', index_equiv_3, frame_equiv, y', c * h_arg_13448⁻¹ ^ 𝒞.k₁,
    rfl, ?_, mul_ne_zero hc (pow_ne_zero _ (inv_ne_zero h_loc_8506)), hy0, ?_, ⟨α, ?_⟩, ?_⟩
  · have hL := finrank_adjoin_roots_le (K := L) (fun j => bounded_complexity_polynomial_locus (Sum.inr j))
      (fun j => (q j).natDegree)
      (fun j => ⟨_, (hqm j).map _, Polynomial.natDegree_map_le, scaled_root_bound j⟩) Finset.univ
    rw [Finset.coe_univ, Set.image_univ] at hL
    refine hL.trans ((Finset.prod_le_pow_card _ _ (N + 1)
      fun j _ => (h_loc_3709 j).trans N.le_succ).trans ?_)
    rw [Finset.card_univ]
    exact Nat.pow_le_pow_right N.succ_pos hη
  · intro G hG
    refine (map_eq_zero_iff i' i'.injective).mp ?_
    rw [map_aeval_int, exists_ad_nilpotent_eigenvector_of_row_pairings]
    exact h_mem_795 G hG
  · intro h
    apply h_ne_zero_918
    rw [← exists_ad_nilpotent_eigenvector_of_row_pairings, ← map_aeval_int, h, map_zero]
  · intro f
    rw [map_aeval_int, exists_ad_nilpotent_eigenvector_of_row_pairings, h_loc_8291 f]
    ring

end w_arith.AbelianHeights_1
