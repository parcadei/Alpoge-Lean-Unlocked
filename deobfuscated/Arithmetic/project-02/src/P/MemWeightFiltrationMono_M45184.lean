module

public import P.BoundedIntegralPolynomialData_M76093

public section
namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData pull GrowthDualityHypotheses polynomial_elimination_condition_8)

section degrees
variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K] {dep : L → ℕ} {ω : L → ℝ}

private theorem mem_weight_filtration_mono_2 {g g' : ℝ} (h : g ≤ g') : weight_filtration_1 p dep K ω g ≤ weight_filtration_1 p dep K ω g' :=
  fun _ hQ => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

private theorem one_mem_weight_filtration_zero_1 {g : ℝ} (hg : 0 ≤ g) : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω g := by
  have h := pow_mem_weight_filtration_4 (p := p) (ω := ω) (Submodule.zero_mem (weight_filtration_1 p dep K ω 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  exact mem_weight_filtration_mono_2 hg h

private theorem mem_mul_weight_filtration_1 {H : Submodule K (Pol_101 K dep)} {g : ℝ} (hg : 0 ≤ g) {x : Pol_101 K dep}
    (hx : x ∈ H) : x ∈ H * weight_filtration_1 p dep K ω g := by
  simpa using Submodule.mul_mem_mul hx (one_mem_weight_filtration_zero_1 (p := p) (ω := ω) hg)

private theorem mul_weight_filtration_mono {H : Submodule K (Pol_101 K dep)} {g g' : ℝ} (h : g ≤ g') :
    H * weight_filtration_1 p dep K ω g ≤ H * weight_filtration_1 p dep K ω g' :=
  mul_le_mul' le_rfl (mem_weight_filtration_mono_2 h)

private theorem mul_mem_mul_weight_filtration {H : Submodule K (Pol_101 K dep)} {x y : Pol_101 K dep} {g g' : ℝ}
    (hx : x ∈ H * weight_filtration_1 p dep K ω g) (hy : y ∈ weight_filtration_1 p dep K ω g') :
    x * y ∈ H * weight_filtration_1 p dep K ω (g + g') := by
  have h : H * weight_filtration_1 p dep K ω g * weight_filtration_1 p dep K ω g' ≤ H * weight_filtration_1 p dep K ω (g + g') := by
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun _ ha _ hb => mul_mem_weight_filtration_add_2 ha hb)
  exact h (Submodule.mul_mem_mul hx hy)

private theorem fin_prod_mem_weight_filtration_mul {c : ℝ} :
    ∀ {m : ℕ} {a : Fin m → Pol_101 K dep}, (∀ i, a i ∈ weight_filtration_1 p dep K ω c) →
      ∏ i, a i ∈ weight_filtration_1 p dep K ω (m * c)
  | 0, _, _ => by
    rw [Fin.prod_univ_zero, Nat.cast_zero, zero_mul]
    exact one_mem_weight_filtration_zero_1 le_rfl
  | m + 1, a, ha => by
    rw [Fin.prod_univ_succ, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact mul_mem_weight_filtration_add_2 (ha 0) (fin_prod_mem_weight_filtration_mul fun i => ha i.succ)

private theorem prod_mem_and_sub_prod_mem {H : Submodule K (Pol_101 K dep)} {c : ℝ} :
    ∀ {m : ℕ} {a b : Fin m → Pol_101 K dep},
      (∀ i, a i ∈ weight_filtration_1 p dep K ω c ∧ b i ∈ weight_filtration_1 p dep K ω c ∧ a i - b i ∈ H * weight_filtration_1 p dep K ω c) →
        ∏ i, a i - ∏ i, b i ∈ H * weight_filtration_1 p dep K ω (m * c)
  | 0, _, _, _ => by simp
  | m + 1, a, b, h => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Nat.cast_succ, add_mul, one_mul]
    have key : a 0 * ∏ i : Fin m, a i.succ - b 0 * ∏ i : Fin m, b i.succ =
        (a 0 - b 0) * ∏ i : Fin m, a i.succ +
          (∏ i : Fin m, a i.succ - ∏ i : Fin m, b i.succ) * b 0 := by ring
    rw [key]
    refine Submodule.add_mem _ ?_ ?_
    · rw [add_comm]
      exact mul_mem_mul_weight_filtration (h 0).2.2 (fin_prod_mem_weight_filtration_mul fun i => (h i.succ).1)
    · exact mul_mem_mul_weight_filtration (prod_mem_and_sub_prod_mem fun i => h i.succ) (h 0).2.1

end degrees

section prime_measure_data_1
variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K]

omit [Fact p.Prime] in
private theorem eval_universal_coeff_zero {S : Type} [CommRing S] [Algebra K S] (z : WittCoordinateLift p L S) (l : L) :
    ev K (fun _ : L => 2) z ((exists_universal_support_polynomial p _ K l).coeff 0) = (z l).coeff 0 :=
  ev_variable z ⟨(l, 0), two_pos⟩

omit [Fact p.Prime] in
private theorem transform_variable (l : L) :
    disjoint_average_norm_dist_bounds p (fun _ : L => 2) K (X l) = (exists_universal_support_polynomial p (fun _ : L => 2) K l).coeff 0 ^ p := by
  simp [disjoint_average_norm_dist_bounds]

private theorem galois_label_of_support (ω : L → ℝ) (l : L) {a : Mat_100 fun _ : L => 2}
    (ha : a ∈ ((exists_universal_support_polynomial p (fun _ : L => 2) K l).coeff 0 ^ p).support) : finrank_adjoin_le_card_of_galois_labels p ω a = ω l := by
  obtain ⟨v, wed_100⟩ : ∃ v : RelationTerm (fun _ : L => 2), v = ⟨(l, 0), two_pos⟩ := ⟨_, rfl⟩
  have hu : (exists_universal_support_polynomial p (fun _ : L => 2) K l).coeff 0 = X v := by
    subst wed_100
    rfl
  rw [hu, X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  unfold finrank_adjoin_le_card_of_galois_labels
  rw [Finsupp.weight_single, nsmul_eq_mul]
  subst wed_100
  simp only [exists_monic_division_degree_bound]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  field_simp
  ring

private theorem lifted_variable_mem_weight_filtration_one (ω : L → ℝ) (l : L) :
    disjoint_average_norm_dist_bounds p (fun _ : L => 2) K (X l) ∈ weight_filtration_1 p _ K ω (ω l) := by
  rw [transform_variable]
  exact mem_iff_support_weight_le.2 fun a ha => (galois_label_of_support ω l ha).le

private theorem constant_power_mem_submodule {κ : Type} (r : WittCoordinateLift p κ (Pol_101 K fun _ : L => 2)) (q : κ)
    {k : ℕ} (hk : 1 ≤ k) : (r q).coeff 0 ^ p ∈ associated_submodule_2 p K 2 k r := by
  have hle : (exists_universal_support_polynomial p (fun _ : κ => 2) K q).coeff 0 ^ p ∈ weight_filtration_1 p _ K 1 k :=
    mem_iff_support_weight_le.2 fun a ha => (galois_label_of_support 1 q ha).trans_le
      (by rw [Pi.one_apply]; exact_mod_cast hk)
  have has_independent_restrictions : (exists_universal_support_polynomial p (fun _ : κ => 2) K q).coeff 0 ^ p ∈ weighted_polynomial_submodule_1 p _ K 1 1 :=
    mem_filtration_iff_support.2 fun a ha => (galois_label_of_support 1 q ha).ge
  refine Submodule.mem_map.2 ⟨_, Submodule.mem_inf.2 ⟨has_independent_restrictions, hle⟩, ?_⟩
  rw [AlgHom.toLinearMap_apply, map_pow, eval_universal_coeff_zero]

private theorem witt_associated_submodule_mono {κ : Type} (r : WittCoordinateLift p κ (Pol_101 K fun _ : L => 2)) {k k' : ℕ} (h : k ≤ k') :
    associated_submodule_2 p K 2 k r ≤ associated_submodule_2 p K 2 k' r :=
  Submodule.map_mono (inf_le_inf_left _ (mem_weight_filtration_mono_2 (by exact_mod_cast h)))

variable [CharP K p]

private theorem mapped_polynomial_mem_weight_filtration (hCF : polynomial_section_condition) (F : MvPolynomial L ℤ) :
    disjoint_average_norm_dist_bounds p (fun _ : L => 2) K (map (Int.castRingHom K) F) ∈ weight_filtration_1 p _ K 1 F.totalDegree := by
  obtain ⟨exists_weighted_homogeneous_monic_relation, h_loc_16210, -⟩ := hCF p K L F
  have h := pow_mem_weight_filtration_4 (exists_weighted_homogeneous_monic_relation F.totalDegree 1 1 le_rfl zero_le_one fun _ => le_rfl).1 p
  rw [← h_loc_16210]
  change (aeval_witt_coordinates p K F).coeff 0 ^ p ∈ _
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  convert h using 1
  field_simp

end prime_measure_data_1

private theorem genus_polynomial_le_lift {G G' : ℕ → ℕ} (hL : w_arith.V.EffectiveForm_1.Lift G G') (g : ℕ) :
    g * (g * (1 + g) + g + g + 1) + g + 1 ≤ G' g := by
  have local_valuation_transfer_of_variable_family : id ≤ G := fun b => (Nat.le_add_right b 2).trans
    ((Nat.le_self_pow (by omega) _).trans (hL.1.2 b))
  have ten_101 : g + 1 ≤ (g + 2) ^ g :=
    (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left (by omega) g)
  calc g * (g * (1 + g) + g + g + 1) + g + 1 ≤ (g + 1) * (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ g * (g + 2) ^ 2 := Nat.mul_le_mul_right _ ten_101
    _ = (g + 2) ^ (g + 2) := (pow_add _ _ _).symm
    _ ≤ G g := hL.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hL.2 g

section exp_bound_of_based_comparison
variable {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem weight_filtration_of_coordinate_bounds_1 {Q : Type} {dep : Q → ℕ} {H : Submodule K (Pol_101 K dep)}
    {a e k block_matrix_complexity_bound : ℕ} {IndependentResidueFamily symplectic_comparison_of_auxiliary_bounds is_compatible_embedding U nilpotent_ad_exp Y B : Pol_101 K dep}
    (h_le_3485 : IndependentResidueFamily ∈ weight_filtration_1 p dep K 1 1) (h_le_5623 : symplectic_comparison_of_auxiliary_bounds ∈ weight_filtration_1 p dep K 1 1) (hxu : nilpotent_ad_exp ∈ weight_filtration_1 p dep K 1 1)
    (h_loc_18705 : is_compatible_embedding ∈ weight_filtration_1 p dep K 1 block_matrix_complexity_bound) (hY : Y ∈ weight_filtration_1 p dep K 1 k) (hB : B ∈ weight_filtration_1 p dep K 1 k)
    (h₀ : IndependentResidueFamily - symplectic_comparison_of_auxiliary_bounds * is_compatible_embedding ∈ H) (h₁ : U - nilpotent_ad_exp ^ a * IndependentResidueFamily ^ e ∈ H)
    (hK : is_compatible_embedding ^ e * (Y - nilpotent_ad_exp ^ a * B) ∈ H * weight_filtration_1 p dep K 1 k) :
    IndependentResidueFamily ^ e * Y - U * B ∈ H * weight_filtration_1 p dep K 1 (e * (1 + block_matrix_complexity_bound) + a + k + 1) := by
  have hc : (0 : ℝ) ≤ 1 + block_matrix_complexity_bound := by positivity
  have hE : (e : ℝ) ≤ e * (1 + block_matrix_complexity_bound) := by nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e),
    (Nat.cast_nonneg block_matrix_complexity_bound : (0 : ℝ) ≤ block_matrix_complexity_bound)]
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have ten_101 : IndependentResidueFamily ^ e - (symplectic_comparison_of_auxiliary_bounds * is_compatible_embedding) ^ e ∈ H * weight_filtration_1 p dep K 1 (e * (1 + block_matrix_complexity_bound)) := by
    have h := prod_mem_and_sub_prod_mem (m := e) (a := fun _ => IndependentResidueFamily) (b := fun _ => symplectic_comparison_of_auxiliary_bounds * is_compatible_embedding) fun _ =>
      ⟨mem_weight_filtration_mono_2 (by linarith [(Nat.cast_nonneg block_matrix_complexity_bound : (0 : ℝ) ≤ block_matrix_complexity_bound)]) h_le_3485, mul_mem_weight_filtration_add_2 h_le_5623 h_loc_18705,
        mem_mul_weight_filtration_1 hc h₀⟩
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  have hdiff : Y - nilpotent_ad_exp ^ a * B ∈ weight_filtration_1 p dep K 1 (a + k) := by
    refine Submodule.sub_mem _ (mem_weight_filtration_mono_2 (by linarith) hY) ?_
    simpa using mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hxu a) hB
  have key : IndependentResidueFamily ^ e * Y - U * B = (IndependentResidueFamily ^ e - (symplectic_comparison_of_auxiliary_bounds * is_compatible_embedding) ^ e) * (Y - nilpotent_ad_exp ^ a * B) +
      is_compatible_embedding ^ e * (Y - nilpotent_ad_exp ^ a * B) * symplectic_comparison_of_auxiliary_bounds ^ e - (U - nilpotent_ad_exp ^ a * IndependentResidueFamily ^ e) * B := by ring
  rw [key]
  refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact mul_weight_filtration_mono (by linarith) (mul_mem_mul_weight_filtration ten_101 hdiff)
  · exact mul_weight_filtration_mono (by linarith) (mul_mem_mul_weight_filtration hK (pow_mem_weight_filtration_4 h_le_5623 e))
  · exact mul_weight_filtration_mono (by linarith) (mul_mem_mul_weight_filtration (mem_mul_weight_filtration_1 le_rfl h₁) hB)

variable [CharP K p]

private theorem witt_lift_of_injective_reindexing [Finite ι] (hCF : polynomial_section_condition) (h_loc_22416 : polynomial_elimination_condition_8 p K 2)
    {Q κ' : Type} [Finite Q] {ρ : κ → MvPolynomial ι ℤ} {f : ι → Q} (hf : Function.Injective f)
    {f' : κ → κ'} (hf' : Function.Injective f') (r' : WittCoordinateLift p κ' (AnalyticCoordinateData K 2 Q))
    (hr' : ∀ b, r' (f' b) = aeval (fun l => exists_universal_support_polynomial p _ K (f l)) (ρ b)) (k : ℕ) :
    (analytic_coordinate_submodule p K ρ k).map (pull p K 2 f).toLinearMap ≤ associated_submodule_2 p K 2 k r' * weight_filtration_1 p _ K 1 k := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite Q
  rw [analytic_coordinate_submodule, Submodule.map_mul]
  refine mul_le_mul' ((h_loc_22416 f hf).2.2.2.2 f' _ r' k hf' fun b j hj => ?_)
    (Submodule.map_le_iff_le_comap.2 fun A hA => (h_loc_22416 f hf).1 1 k A hA)
  rw [WittVector.map_coeff, hr']
  exact (hCF p K ι (ρ b)).2.2 _ (fun l => exists_universal_support_polynomial p _ K (f l)) j hj

private theorem exists_universal_evaluation (hCF : polynomial_section_condition) {d : ℕ} {ρ : κ → MvPolynomial ι ℤ}
    {E : MvPolynomial ι ℤ} {u : ι} {a e : ℕ}
    (r' : WittCoordinateLift p ((κ ⊕ Fin 2) × Fin d) (AnalyticCoordinateData K 2 ((ι ⊕ Fin 3) × Fin d)))
    (hr' : ∀ q, r' q = aeval (fun l => exists_universal_support_polynomial p _ K (l, q.2)) (witt_rational_substitution ρ E u a e q.1))
    (q : κ ⊕ Fin 2) (i : Fin d) :
    (r' (q, i)).coeff 0 ^ p =
      disjoint_average_norm_dist_bounds p _ K (map (Int.castRingHom K) (rename (fun l => (l, i)) (witt_rational_substitution ρ E u a e q))) := by
  rw [hr', show (fun l => exists_universal_support_polynomial p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (l, i)) =
    exists_universal_support_polynomial p _ K ∘ fun l => (l, i) from rfl, ← aeval_rename]
  exact (hCF p K _ _).2.1

private theorem witt_lift_finite_coordinate_estimate [Finite ι] (hCF : polynomial_section_condition) (h_loc_22416 : polynomial_elimination_condition_8 p K 2) {d : ℕ}
    {ρ : κ → MvPolynomial ι ℤ} {E : MvPolynomial ι ℤ} {u : ι} {a e k k' : ℕ}
    (r' : WittCoordinateLift p ((κ ⊕ Fin 2) × Fin d) (AnalyticCoordinateData K 2 ((ι ⊕ Fin 3) × Fin d)))
    (hr' : ∀ q, r' q = aeval (fun l => exists_universal_support_polynomial p _ K (l, q.2)) (witt_rational_substitution ρ E u a e q.1))
    (hk : k + 1 ≤ k') (i : Fin d) {Y B : AnalyticCoordinateData K 2 ι}
    (hY : Y ∈ weight_filtration_1 p _ K 1 k) (hB : B ∈ weight_filtration_1 p _ K 1 k)
    (hK : padic_polynomial_hom p K E ^ e * (Y - padic_polynomial_hom p K (X u) ^ a * B) ∈ analytic_coordinate_submodule p K ρ k) :
    disjoint_average_norm_dist_bounds p _ K (X (.inr 1, i)) ^ e * pull p K 2 (fun l => (.inl l, i)) Y -
            disjoint_average_norm_dist_bounds p _ K (X (.inr 2, i)) * pull p K 2 (fun l => (.inl l, i)) B ∈
      associated_submodule_2 p K 2 k' r' * weight_filtration_1 p _ K 1 (e * (1 + E.totalDegree) + a + k + 1) := by
  have := Fintype.ofFinite ι
  set f : ι → (ι ⊕ Fin 3) × Fin d := fun l => (.inl l, i) with h_arg_849
  have hf : Function.Injective f := fun l l' h => Sum.inl_injective (congrArg Prod.fst h)
  have hP := h_loc_22416 f hf
  have h_loc_18705 : pull p K 2 f (disjoint_average_norm_dist_bounds p _ K (map (Int.castRingHom K) E)) =
      disjoint_average_norm_dist_bounds p _ K (map (Int.castRingHom K) (rename (fun l => (l, i)) (rename Sum.inl E))) := by
    rw [hP.2.2.2.1, rename_rename, map_rename]
    rfl
  have hxu : pull p K 2 f (disjoint_average_norm_dist_bounds p _ K (X u)) = disjoint_average_norm_dist_bounds p _ K (X (.inl u, i)) := by
    rw [hP.2.2.2.1, rename_X]
  have bounded_field_representation_one : ∀ l, disjoint_average_norm_dist_bounds p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (X l) ∈ weight_filtration_1 p _ K 1 1 :=
    fun l => lifted_variable_mem_weight_filtration_one 1 l
  have val_151 : 1 ≤ k' := by omega
  rw [(hCF p K ι E).2.1, (hCF p K ι (X u)).2.1, map_X] at hK
  refine weight_filtration_of_coordinate_bounds_1 (bounded_field_representation_one _) (bounded_field_representation_one (.inr 0, i)) (hxu ▸ bounded_field_representation_one _)
    (hP.1 1 _ _ (mapped_polynomial_mem_weight_filtration hCF E)) (hP.1 1 _ _ hY) (hP.1 1 _ _ hB) ?_ ?_ ?_
  · rw [h_loc_18705]
    convert constant_power_mem_submodule r' (.inr 0, i) val_151 using 1
    rw [exists_universal_evaluation hCF r' hr']
    simp [witt_rational_substitution]
  · rw [hxu]
    convert constant_power_mem_submodule r' (.inr 1, i) val_151 using 1
    rw [exists_universal_evaluation hCF r' hr']
    simp [witt_rational_substitution]
  · have h := witt_lift_of_injective_reindexing hCF h_loc_22416 hf (f' := fun b => (.inl b, i))
      (fun b b' h => Sum.inl_injective (congrArg Prod.fst h)) r'
      (fun b => by rw [hr']; exact aeval_rename _ _ _) k (Submodule.mem_map_of_mem hK)
    simp only [AlgHom.toLinearMap_apply, map_mul, map_pow, map_sub] at h
    exact mul_le_mul' (witt_associated_submodule_mono r' (by omega)) le_rfl h

end exp_bound_of_based_comparison

section product
variable {ι κ : Type} [Finite ι] {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem witt_lift_coordinate_estimate (hCF : polynomial_section_condition) (h_loc_22416 : polynomial_elimination_condition_8 p K 2) {d : ℕ}
    {ρ : κ → MvPolynomial ι ℤ} {E : MvPolynomial ι ℤ} {u : ι} {a e k k' : ℕ}
    (r' : WittCoordinateLift p ((κ ⊕ Fin 2) × Fin d) (AnalyticCoordinateData K 2 ((ι ⊕ Fin 3) × Fin d)))
    (hr' : ∀ q, r' q = aeval (fun l => exists_universal_support_polynomial p _ K (l, q.2)) (witt_rational_substitution ρ E u a e q.1))
    (hk' : d * (e * (1 + E.totalDegree) + a + k + 1) + k + 1 ≤ k')
    (τ : ι ⊕ Fin 3 → ℝ) (γ' γ₀ : ℝ) (Y B : Fin d → AnalyticCoordinateData K 2 ι)
    (h_loc_22259 : ∀ i, Y i ∈ weight_filtration_1 p _ K (τ ∘ .inl) γ' ∧ Y i ∈ weight_filtration_1 p _ K 1 k ∧ B i ∈ weight_filtration_1 p _ K 1 k ∧
      padic_polynomial_hom p K E ^ e * (Y i - padic_polynomial_hom p K (X u) ^ a * B i) ∈ analytic_coordinate_submodule p K ρ k)
    (hγ : d * (γ' + e * τ (.inr 1)) ≤ γ₀) :
    ∏ i, disjoint_average_norm_dist_bounds p _ K (X (.inr 1, i)) ^ e * pull p K 2 (fun l => (.inl l, i)) (Y i) ∈
      weight_filtration_1 p _ K 1 k' ⊓ weight_filtration_1 p _ K (fun q : (ι ⊕ Fin 3) × Fin d => τ q.1) γ₀ ⊓
        (Submodule.span K {(∏ i, disjoint_average_norm_dist_bounds p _ K (X (.inr 2, i))) ^ 1} ⊔ associated_submodule_2 p K 2 k' r') *
          weight_filtration_1 p _ K 1 k' := by
  have := Fintype.ofFinite ι
  set f : Fin d → ι → (ι ⊕ Fin 3) × Fin d := fun i l => (.inl l, i) with h_arg_849
  have hf : ∀ i, Function.Injective (f i) :=
    fun i l l' h => Sum.inl_injective (congrArg Prod.fst h)
  set c : ℝ := e * (1 + E.totalDegree) + a + k + 1 with hc
  have hk'' : (d : ℝ) * c + k + 1 ≤ k' := by
    have h := (Nat.cast_le (α := ℝ)).2 hk'
    push_cast at h
    linarith
  have he1 : (e : ℝ) ≤ e * (1 + E.totalDegree) := by
    nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e),
      (Nat.cast_nonneg E.totalDegree : (0 : ℝ) ≤ E.totalDegree)]
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have bounded_field_representation_one : ∀ l, disjoint_average_norm_dist_bounds p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (X l) ∈ weight_filtration_1 p _ K 1 1 :=
    fun l => lifted_variable_mem_weight_filtration_one 1 l
  have hY' : ∀ i, pull p K 2 (f i) (Y i) ∈ weight_filtration_1 p _ K 1 k :=
    fun i => (h_loc_22416 _ (hf i)).1 1 _ _ (h_loc_22259 i).2.1
  have hB' : ∀ i, pull p K 2 (f i) (B i) ∈ weight_filtration_1 p _ K 1 k :=
    fun i => (h_loc_22416 _ (hf i)).1 1 _ _ (h_loc_22259 i).2.2.1
  have hA : ∀ i, disjoint_average_norm_dist_bounds p _ K (X (.inr 1, i)) ^ e * pull p K 2 (f i) (Y i) ∈ weight_filtration_1 p _ K 1 c :=
    fun i => mem_weight_filtration_mono_2 (g := e + k) (by linarith)
      (by simpa using mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (bounded_field_representation_one (.inr 1, i)) e) (hY' i))
  have h_loc_7283 : ∀ i, disjoint_average_norm_dist_bounds p _ K (X (.inr 2, i)) * pull p K 2 (f i) (B i) ∈ weight_filtration_1 p _ K 1 c :=
    fun i => mem_weight_filtration_mono_2 (by linarith) (mul_mem_weight_filtration_add_2 (bounded_field_representation_one _) (hB' i))
  have hdiff := prod_mem_and_sub_prod_mem (H := associated_submodule_2 p K 2 k' r') fun i => ⟨hA i, h_loc_7283 i,
    witt_lift_finite_coordinate_estimate hCF h_loc_22416 r' hr' (by omega) i (h_loc_22259 i).2.1 (h_loc_22259 i).2.2.1 (h_loc_22259 i).2.2.2⟩
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact mem_weight_filtration_mono_2 (by nlinarith) (fin_prod_mem_weight_filtration_mul hA)
  · have h_loc_12027 : ∀ i, (fun q : (ι ⊕ Fin 3) × Fin d => τ q.1) ∘ f i = τ ∘ Sum.inl := fun _ => rfl
    have h := fin_prod_mem_weight_filtration_mul (c := e * τ (.inr 1) + γ') fun i =>
      mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (lifted_variable_mem_weight_filtration_one (fun q : (ι ⊕ Fin 3) × Fin d => τ q.1) (.inr 1, i)) e)
        ((h_loc_22416 _ (hf i)).1 (fun q => τ q.1) _ _ ((h_loc_12027 i).symm ▸ (h_loc_22259 i).1))
    exact mem_weight_filtration_mono_2 (by linarith) h
  · have h₁ : ∏ i, disjoint_average_norm_dist_bounds p _ K (X (.inr 2, i)) * pull p K 2 (f i) (B i) ∈
        (Submodule.span K {(∏ i, disjoint_average_norm_dist_bounds p _ K (X (.inr 2, i))) ^ 1} ⊔ associated_submodule_2 p K 2 k' r') *
          weight_filtration_1 p _ K 1 k' := by
      rw [Finset.prod_mul_distrib]
      have hle : Submodule.span K {(∏ i, disjoint_average_norm_dist_bounds p _ K (X (.inr 2, i))) ^ 1} *
          weight_filtration_1 p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K 1 (d * k) ≤
          (Submodule.span K {(∏ i, disjoint_average_norm_dist_bounds p _ K (X (.inr 2, i))) ^ 1} ⊔ associated_submodule_2 p K 2 k' r') *
            weight_filtration_1 p _ K 1 k' :=
        mul_le_mul' le_sup_left (mem_weight_filtration_mono_2 (by nlinarith))
      exact hle (Submodule.mul_mem_mul (by rw [pow_one]; exact Submodule.mem_span_singleton_self _)
        (fin_prod_mem_weight_filtration_mul hB'))
    have h₂ := mul_le_mul' (le_sup_right (a := Submodule.span K
      {(∏ i, disjoint_average_norm_dist_bounds p _ K (X (.inr 2, i))) ^ 1})) (mem_weight_filtration_mono_2 (g' := (k' : ℝ)) (by nlinarith)) hdiff
    convert Submodule.add_mem _ h₁ h₂ using 1
    ring

end product

theorem polynomial_section_elimination : polynomial_evaluation_condition_1 := by
  intro hT hCF G G' hL ι κ _ _ ρ E u d a e k g hg hE k' hk' p _ K _ _ τ γ' γ Y B h_loc_22259 hγ
  have h_loc_22416 : polynomial_elimination_condition_8 p K 2 := (hT p K 2).2.2.2.1
  have hsize : d * (e * (1 + E.totalDegree) + a + k + 1) + k + 1 ≤ k' := by
    refine le_trans ?_ ((genus_polynomial_le_lift hL g).trans hk')
    gcongr <;> omega
  simp only [w_arith.null, bot_sup_eq, sup_bot_eq, iInf_const]
  exact witt_lift_coordinate_estimate hCF h_loc_22416 _ (fun _ => rfl) hsize τ γ' (γ 0) Y B h_loc_22259 hγ

end w_arith.scalar_extension_condition_1.EffectiveForm_1
