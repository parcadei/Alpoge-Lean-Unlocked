module
public import P.ExtendedTripleWeights_M96165
public import P.IdealMorphismTransport_M17470

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section Degrees
variable {p : ℕ} [Fact p.Prime] {ι ι' : Type} {dep : ι → ℕ} {h_loc_2562 : ι' → ℕ} {K : Type} [CommRing K]

theorem weighted_degree_eq_sum (ω : ι → ℝ) (a : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * exists_monic_division_degree_bound p v) := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

theorem galois_label_rank_mono {ν ω ω' : ι → ℝ} (hν : ∀ l, 0 ≤ ν l) (h : ∀ l, ν l = 0 → ω l ≤ ω' l)
    {a : Mat_100 dep} (ha : finrank_adjoin_le_card_of_galois_labels p ν a = 0) : finrank_adjoin_le_card_of_galois_labels p ω a ≤ finrank_adjoin_le_card_of_galois_labels p ω' a := by
  rw [weighted_degree_eq_sum] at ha
  rw [weighted_degree_eq_sum, weighted_degree_eq_sum]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
    mul_nonneg (Nat.cast_nonneg (a v)) (mul_nonneg (hν v.1.1) (monic_division_degree_bound_pos (p := p) v).le)).1 ha
  refine Finset.sum_le_sum fun v wed_100 => ?_
  have hav : (0 : ℝ) < a v := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 wed_100))
  have h0 : ν v.1.1 = 0 := by
    rcases mul_eq_zero.1 (hz v wed_100) with h1 | h1
    · exact absurd h1 hav.ne'
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact h2
      · exact absurd h2 (monic_division_degree_bound_pos (p := p) v).ne'
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _ h0) (monic_division_degree_bound_pos (p := p) v).le) hav.le

theorem weight_scale (c : ℝ) (ω : ι → ℝ) (a : Mat_100 dep) : finrank_adjoin_le_card_of_galois_labels p (fun l => c * ω l) a = c * finrank_adjoin_le_card_of_galois_labels p ω a := by
  rw [weighted_degree_eq_sum, weighted_degree_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem variable_mem_weight_filtration_3 {ω : ι → ℝ} {v : RelationTerm dep} {γ : ℝ} (h : ω v.1.1 * exists_monic_division_degree_bound p v ≤ γ) :
    (X v : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω γ :=
  mem_iff_support_weight_le.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    rw [this, finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, one_smul]
    exact h

theorem variable_mem_weighted_submodule_1 {ω : ι → ℝ} {v : RelationTerm dep} {γ : ℝ} (h : γ ≤ ω v.1.1 * exists_monic_division_degree_bound p v) :
    (X v : Pol_101 K dep) ∈ weighted_polynomial_submodule_1 p dep K ω γ :=
  mem_filtration_iff_support.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    rw [this, finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, one_smul]
    exact h

theorem aeval_mem_weight_filtration_1 {ω : ι → ℝ} {ω' : ι' → ℝ} {g : RelationTerm dep → Pol_101 K h_loc_2562}
    (hg : ∀ v, g v ∈ weight_filtration_1 p h_loc_2562 K ω' (ω v.1.1 * exists_monic_division_degree_bound p v)) {Q : Pol_101 K dep} {γ : ℝ}
    (hQ : Q ∈ weight_filtration_1 p dep K ω γ) : aeval g Q ∈ weight_filtration_1 p h_loc_2562 K ω' γ := by
  classical
  have height_bound_prod : ∀ (a : Mat_100 dep) (s : Finset (RelationTerm dep)),
      ∏ v ∈ s, g v ^ a v ∈ weight_filtration_1 p h_loc_2562 K ω' (∑ v ∈ s, (a v : ℝ) * (ω v.1.1 * exists_monic_division_degree_bound p v)) := by
    intro a s
    induction s using Finset.induction_on with
    | empty => simpa using pow_mem_weight_filtration_4 (Submodule.zero_mem (weight_filtration_1 p h_loc_2562 K ω' 0)) 0
    | insert v s wed_100 ih =>
      rw [Finset.prod_insert wed_100, Finset.sum_insert wed_100]
      exact mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (hg v) (a v)) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_iff_support_weight_le.2 fun b hb => ?_)
  rw [Finsupp.prod] at hb
  exact (mem_iff_support_weight_le.1 (height_bound_prod a a.support) b hb).trans
    ((weighted_degree_eq_sum ω a).symm.trans_le (mem_iff_support_weight_le.1 hQ a ha))

theorem aeval_mem_weighted_submodule {ω : ι → ℝ} {ω' : ι' → ℝ} {g : RelationTerm dep → Pol_101 K h_loc_2562}
    (hg : ∀ v, g v ∈ weighted_polynomial_submodule_1 p h_loc_2562 K ω' (ω v.1.1 * exists_monic_division_degree_bound p v)) {Q : Pol_101 K dep} {γ : ℝ}
    (hQ : Q ∈ weighted_polynomial_submodule_1 p dep K ω γ) : aeval g Q ∈ weighted_polynomial_submodule_1 p h_loc_2562 K ω' γ := by
  classical
  have height_bound_prod : ∀ (a : Mat_100 dep) (s : Finset (RelationTerm dep)),
      ∏ v ∈ s, g v ^ a v ∈ weighted_polynomial_submodule_1 p h_loc_2562 K ω' (∑ v ∈ s, (a v : ℝ) * (ω v.1.1 * exists_monic_division_degree_bound p v)) := by
    intro a s
    induction s using Finset.induction_on with
    | empty => simpa using pow_mem_weighted_submodule (Submodule.zero_mem (weighted_polynomial_submodule_1 p h_loc_2562 K ω' 0)) 0
    | insert v s wed_100 ih =>
      rw [Finset.prod_insert wed_100, Finset.sum_insert wed_100]
      exact mul_mem_weighted_submodule (pow_mem_weighted_submodule (hg v) (a v)) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_filtration_iff_support.2 fun b hb => ?_)
  rw [Finsupp.prod] at hb
  exact (mem_filtration_iff_support.1 hQ a ha).trans
    ((weighted_degree_eq_sum ω a).trans_le (mem_filtration_iff_support.1 (height_bound_prod a a.support) b hb))

theorem refined_weight_formula {n : ℕ} (ω : Option (Fin 3) → ℝ) (a : Mat_100 fun _ : Option (Fin 3) => n) :
    finrank_adjoin_le_card_of_galois_labels p ω a = ω none * ((exists_ring_maps_with_nilpotent_images p a none : ℝ) * p / (p : ℝ) ^ n)
      + ω (some 0) * ((exists_ring_maps_with_nilpotent_images p a (some 0) : ℝ) * p / (p : ℝ) ^ n)
      + ω (some 1) * ((exists_ring_maps_with_nilpotent_images p a (some 1) : ℝ) * p / (p : ℝ) ^ n)
      + ω (some 2) * ((exists_ring_maps_with_nilpotent_images p a (some 2) : ℝ) * p / (p : ℝ) ^ n) := by
  rw [adjoint_weight_one_eq_sum, Fintype.sum_option, Fin.sum_univ_three]
  ring

end Degrees

section Relation

def level_polynomial_degree (d R : ℕ) : level_polynomial_data R → ℕ := fun l =>
  if l = Sum.inl 2 then d else if l = Sum.inl 0 ∨ l = Sum.inl 1 then 1 else 0

def level_polynomial_size (R : ℕ) : level_polynomial_data R → ℕ := fun l =>
  if l = Sum.inl 0 ∨ l = Sum.inl 1 ∨ l = Sum.inl 2 then 0 else 1

theorem level_index_of_weight_zero {R : ℕ} {l : level_polynomial_data R} (h : (level_polynomial_size R l : ℝ) = 0) :
    l = Sum.inl 0 ∨ l = Sum.inl 1 ∨ l = Sum.inl 2 := by
  by_contra hc
  simp only [level_polynomial_size, if_neg hc] at h
  norm_num at h

theorem weighted_homogeneous_rename_binary {R c e : ℕ} (w : level_polynomial_data R → ℕ)
    (hxy : ∀ i, w (binary_variable_index R i) = c) {F : MvPolynomial (Fin 2) ℤ}
    (hF : IsWeightedHomogeneous (fun _ => c) F e) : IsWeightedHomogeneous w (rename (binary_variable_index R) F) e := by
  classical
  have hinj : Function.Injective (binary_variable_index R) := fun i j h => by
    simp only [binary_variable_index, Sum.inl.injEq, Fin.castSucc_inj] at h
    exact h
  intro b hb
  have hb' : b ∈ (rename (binary_variable_index R) F).support := mem_support_iff.2 hb
  rw [support_rename_of_injective hinj, Finset.mem_image] at hb'
  obtain ⟨a, ha, rfl⟩ := hb'
  rw [Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (fun b => zero_smul ℕ (w b)) (fun b m₁ m₂ => add_smul m₁ m₂ (w b)),
    ← hF (mem_support_iff.1 ha), Finsupp.weight_apply]
  exact Finsupp.sum_congr fun i _ => by rw [hxy i]

theorem weighted_homogeneous_lift_1 {R c e : ℕ} (w : level_polynomial_data R → ℕ) (hm : w (Sum.inl 2) = e)
    (hxy : ∀ i, w (binary_variable_index R i) = c) {F : MvPolynomial (Fin 2) ℤ}
    (hF : IsWeightedHomogeneous (fun _ => c) F e) :
    IsWeightedHomogeneous w (level_polynomial F R (Sum.inl 0)) e := by
  have h0 : level_polynomial F R (Sum.inl 0) = X (Sum.inl 2) - rename (binary_variable_index R) F := rfl
  rw [h0]
  have hX : IsWeightedHomogeneous w (X (Sum.inl 2) : MvPolynomial (level_polynomial_data R) ℤ) e := by
    rw [← hm]
    exact isWeightedHomogeneous_X ℤ w _
  exact hX.sub (weighted_homogeneous_rename_binary w hxy hF)

theorem coeff_support_weight_bound {p : ℕ} [Fact p.Prime] {n d R j : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (hj : j < n) {a : Mat_100 fun _ : level_polynomial_data R => n}
    (ha : a ∈ ((bivariate_witt_lift p n R F (Sum.inl 0)).coeff j).support) :
    finrank_adjoin_le_card_of_galois_labels p (fun l => (level_polynomial_degree d R l : ℝ)) a = (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ∧
      finrank_adjoin_le_card_of_galois_labels p (fun l => (level_polynomial_size R l : ℝ)) a = 0 := by
  have hx : ∀ i, level_polynomial_degree d R (binary_variable_index R i) = 1 := by
    intro i
    fin_cases i <;> simp [level_polynomial_degree, binary_variable_index]
  have hx0 : ∀ i, level_polynomial_size R (binary_variable_index R i) = 0 := by
    intro i
    fin_cases i <;> simp [level_polynomial_size, binary_variable_index]
  have hF0 : IsWeightedHomogeneous (fun _ => (0 : ℕ)) F 0 := fun b _ => by
    simp [Finsupp.weight_apply, Finsupp.sum]
  have h1 := polynomial_transform_condition_holds p (level_polynomial_data R) (level_polynomial_degree d R) n d j (level_polynomial F R (Sum.inl 0))
    (weighted_homogeneous_lift_1 (level_polynomial_degree d R) (by simp [level_polynomial_degree]) hx hF) hj
  have h2 := polynomial_transform_condition_holds p (level_polynomial_data R) (level_polynomial_size R) n 0 j (level_polynomial F R (Sum.inl 0))
    (weighted_homogeneous_lift_1 (level_polynomial_size R) (by simp [level_polynomial_size]) hx0 hF0) hj
  refine ⟨mem_weighted_polynomial_subspace_iff.1 h1 a ha, ?_⟩
  have := mem_weighted_polynomial_subspace_iff.1 h2 a ha
  simpa using this

end Relation

theorem polynomial_weight_estimate : weighted_relation_condition := by
  classical
  intro p _ n d t R F Q E lam s M τ hd hF homogeneous_pred hM h_le_367 h_loc_18371 h_le_6863 hQ
  obtain ⟨h_loc_9518, hg⟩ := Submodule.mem_inf.1 hQ
  obtain ⟨hE, exists_homogeneous_specialization⟩ := Submodule.mem_inf.1 h_loc_9518
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hw0, hw1, exists_norm_reduction, h_le_4175⟩ : extended_triple_weights d none = d ∧ extended_triple_weights d (some 0) = 1 ∧ extended_triple_weights d (some 1) = 1 ∧
      extended_triple_weights d (some 2) = d := by simp [extended_triple_weights]
  obtain ⟨hm0, hm1, par_101, thr_100⟩ : extended_triple_weight none = 1 ∧ extended_triple_weight (some 0) = 0 ∧ extended_triple_weight (some 1) = 0 ∧
      extended_triple_weight (some 2) = 1 := by simp [extended_triple_weight]
  obtain ⟨hg0, hg1, hg2, hg3⟩ : augmented_weights_1 none = 1 ∧ augmented_weights_1 (some 0) = 0 ∧ augmented_weights_1 (some 1) = 0 ∧
      augmented_weights_1 (some 2) = 0 := by simp [augmented_weights_1]
  have hr0 : (level_polynomial_degree d R (Sum.inl 0) : ℝ) = 1 := by simp [level_polynomial_degree]
  have hr1 : (level_polynomial_degree d R (Sum.inl 1) : ℝ) = 1 := by simp [level_polynomial_degree]
  have rea_104 : (level_polynomial_degree d R (Sum.inl 2) : ℝ) = d := by simp [level_polynomial_degree]
  have h_mem_588 : ∀ l, (0 : ℝ) ≤ level_polynomial_size R l := fun l => Nat.cast_nonneg _
  have hx0 : level_coordinate R 0 = Sum.inl 0 := rfl
  have hx1 : level_coordinate R 1 = Sum.inl 1 := rfl
  have hx2 : level_coordinate R 2 = Sum.inl 2 := rfl
  have h_monic_17 : ∀ a ∈ Q.support, ∃ automorphy_factor_submodule adjoint_relation_of_local_coordinates T1 adjoint_translation_formula : ℝ, 0 ≤ automorphy_factor_submodule ∧ 0 ≤ adjoint_relation_of_local_coordinates ∧ 0 ≤ T1 ∧ 0 ≤ adjoint_translation_formula ∧
      E = d * automorphy_factor_submodule + adjoint_relation_of_local_coordinates + T1 + d * adjoint_translation_formula ∧ (t : ℝ) ≤ automorphy_factor_submodule + adjoint_translation_formula ∧ automorphy_factor_submodule < 1 ∧
      ∀ ω : Option (Fin 3) → ℝ, finrank_adjoin_le_card_of_galois_labels p ω a = ω none * automorphy_factor_submodule + ω (some 0) * adjoint_relation_of_local_coordinates + ω (some 1) * T1 + ω (some 2) * adjoint_translation_formula := by
    intro a ha
    have hT : ∀ ω : Option (Fin 3) → ℝ, _ := fun ω => refined_weight_formula (p := p) ω a
    have h1 := mem_weighted_polynomial_subspace_iff.1 hE a ha
    have h2 := mem_filtration_iff_support.1 exists_homogeneous_specialization a ha
    have h3 := mem_weighted_submodule_iff_support.1 hg a ha
    rw [hT, hw0, hw1, exists_norm_reduction, h_le_4175] at h1
    rw [hT, hm0, hm1, par_101, thr_100] at h2
    rw [hT, hg0, hg1, hg2, hg3] at h3
    refine ⟨_, _, _, _, by positivity, by positivity, by positivity, by positivity, by linarith, by linarith,
      by linarith, hT⟩
  have hrel : ∀ (j : ℕ) (hj : j < n) (a : Mat_100 fun _ : level_polynomial_data R => n),
      a ∈ ((bivariate_witt_lift p n R F (Sum.inl 0)).coeff j).support →
      finrank_adjoin_le_card_of_galois_labels p (fun l => (level_polynomial_degree d R l : ℝ)) a = (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ∧
        finrank_adjoin_le_card_of_galois_labels p (fun l => (level_polynomial_size R l : ℝ)) a = 0 :=
    fun j hj a ha => coeff_support_weight_bound hF hj ha
  rw [padic_polynomial_substitution]
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  ·
    refine aeval_mem_weight_filtration_1 (ω := extended_triple_weights d) ?_ (mem_iff_support_weight_le.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 hE a ha).le)
    rintro ⟨⟨_ | i, j⟩, hj⟩
    · refine mem_iff_support_weight_le.2 fun a ha => ?_
      obtain ⟨h1, h2⟩ := hrel j hj a ha
      have hle := galois_label_rank_mono (ω := 1) (ω' := fun l => (level_polynomial_degree d R l : ℝ)) h_mem_588
        (fun l hl => by
          rcases level_index_of_weight_zero hl with rfl | rfl | rfl
          · rw [hr0]; rfl
          · rw [hr1]; rfl
          · rw [rea_104]; exact hd') h2
      rw [h1] at hle
      refine hle.trans (le_of_eq ?_)
      show (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = extended_triple_weights d none * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)
      rw [hw0]
      ring
    · refine variable_mem_weight_filtration_3 (mul_le_mul_of_nonneg_right ?_ (monic_division_degree_bound_pos _).le)
      show (1 : ℝ) ≤ extended_triple_weights d (some i)
      have a2 : (1 : ℝ) ≤ extended_triple_weights d (some 2) := by rw [h_le_4175]; exact hd'
      fin_cases i <;> first | exact hw1.ge | exact exists_norm_reduction.ge | exact a2
  ·
    refine aeval_mem_weight_filtration_1 (ω := fun l => (1 + s) * lam * extended_triple_weights d l - lam * ((1 + s) * d - M) * extended_triple_weight l +
      lam * ((1 + s) * d - M) * augmented_weights_1 l) ?_ (mem_iff_support_weight_le.2 fun a ha => ?_)
    · rintro ⟨⟨_ | i, j⟩, hj⟩
      · refine mem_iff_support_weight_le.2 fun a ha => ?_
        obtain ⟨h1, h2⟩ := hrel j hj a ha
        have hle := galois_label_rank_mono (ω := τ) (ω' := fun l => (1 + s) * lam * (level_polynomial_degree d R l : ℝ)) h_mem_588
          (fun l hl => by
            rcases level_index_of_weight_zero hl with rfl | rfl | rfl
            · rw [hr0, mul_one]; exact h_le_367
            · rw [hr1, mul_one]; exact h_loc_18371
            · rw [rea_104]; nlinarith) h2
        rw [weight_scale, h1] at hle
        refine hle.trans (le_of_eq ?_)
        show (1 + s) * lam * ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) =
          ((1 + s) * lam * extended_triple_weights d none - lam * ((1 + s) * d - M) * extended_triple_weight none +
            lam * ((1 + s) * d - M) * augmented_weights_1 none) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)
        rw [hw0, hm0, hg0]
        ring
      · refine variable_mem_weight_filtration_3 (mul_le_mul_of_nonneg_right ?_ (monic_division_degree_bound_pos _).le)
        show τ (level_coordinate R i) ≤ (1 + s) * lam * extended_triple_weights d (some i) - lam * ((1 + s) * d - M) * extended_triple_weight (some i) +
            lam * ((1 + s) * d - M) * augmented_weights_1 (some i)
        have exi_122 : τ (level_coordinate R 0) ≤ (1 + s) * lam * extended_triple_weights d (some 0) - lam * ((1 + s) * d - M) * extended_triple_weight (some 0) +
            lam * ((1 + s) * d - M) * augmented_weights_1 (some 0) := by rw [hx0, hw1, hm1, hg1]; linarith
        have evr_100 : τ (level_coordinate R 1) ≤ (1 + s) * lam * extended_triple_weights d (some 1) - lam * ((1 + s) * d - M) * extended_triple_weight (some 1) +
            lam * ((1 + s) * d - M) * augmented_weights_1 (some 1) := by rw [hx1, exists_norm_reduction, par_101, hg2]; linarith
        have blm_100 : τ (level_coordinate R 2) ≤ (1 + s) * lam * extended_triple_weights d (some 2) - lam * ((1 + s) * d - M) * extended_triple_weight (some 2) +
            lam * ((1 + s) * d - M) * augmented_weights_1 (some 2) := by rw [hx2, h_le_4175, thr_100, hg3]; linarith
        fin_cases i <;> first | exact exi_122 | exact evr_100 | exact blm_100
    · obtain ⟨automorphy_factor_submodule, adjoint_relation_of_local_coordinates, T1, adjoint_translation_formula, h_loc_13634, adj_101, pol_110, polynomial_relation_iff, h_loc_5482, ht, h1, hT⟩ := h_monic_17 a ha
      rw [hT]
      simp only [hw0, hw1, exists_norm_reduction, h_le_4175, hm0, hm1, par_101, thr_100, hg0, hg1, hg2, hg3]
      have hc : 0 ≤ lam * ((1 + s) * d - M) := mul_nonneg homogeneous_pred (by linarith)
      have nor_101 : 0 ≤ adjoint_translation_formula - ((t : ℝ) - 1) := by linarith
      subst h_loc_5482
      nlinarith [mul_nonneg hc nor_101]
  ·
    refine aeval_mem_weighted_submodule (ω := fun l => extended_triple_weight l - augmented_weights_1 l) ?_ (mem_filtration_iff_support.2 fun a ha => ?_)
    · rintro ⟨⟨_ | i, j⟩, hj⟩
      · refine mem_filtration_iff_support.2 fun a _ => ?_
        show (extended_triple_weight none - augmented_weights_1 none) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ _
        rw [hm0, hg0, sub_self, zero_mul]
        exact degree_nonneg_of_effective (fun l => by unfold level_height; split_ifs <;> norm_num) a
      · refine variable_mem_weighted_submodule_1 (mul_le_mul_of_nonneg_right ?_ (monic_division_degree_bound_pos _).le)
        show extended_triple_weight (some i) - augmented_weights_1 (some i) ≤ level_height R (level_coordinate R i)
        have c0 : extended_triple_weight (some 0) - augmented_weights_1 (some 0) ≤ level_height R (level_coordinate R 0) := by rw [hx0, hm1, hg1]; simp [level_height]
        have c1 : extended_triple_weight (some 1) - augmented_weights_1 (some 1) ≤ level_height R (level_coordinate R 1) := by rw [hx1, par_101, hg2]; simp [level_height]
        have c2 : extended_triple_weight (some 2) - augmented_weights_1 (some 2) ≤ level_height R (level_coordinate R 2) := by rw [hx2, thr_100, hg3]; simp [level_height]
        fin_cases i <;> first | exact c0 | exact c1 | exact c2
    · obtain ⟨automorphy_factor_submodule, adjoint_relation_of_local_coordinates, T1, adjoint_translation_formula, h_loc_13634, adj_101, pol_110, polynomial_relation_iff, h_loc_5482, ht, h1, hT⟩ := h_monic_17 a ha
      rw [hT]
      simp only [hm0, hm1, par_101, thr_100, hg0, hg1, hg2, hg3]
      linarith

end w_arith.Roth_1
