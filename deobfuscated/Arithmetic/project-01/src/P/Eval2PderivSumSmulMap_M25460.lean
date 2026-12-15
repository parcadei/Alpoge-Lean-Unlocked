import P.ComputableThetaLevelPredicate_M08656

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Eff_100 ind_102.val_166 IntermediateField polynomial_degree_condition

theorem exists_nonzero_polynomial_coordinates {X : Type} {m m' d : ℕ} (P : List X) (o : Fin m → Alg_100) (v : Fin m → X → Alg_100)
    (v' : Fin m' → X → Alg_100) : (∃ G : Fin m' → (Fin d → Fin m) → Alg_100, (∃ i, ∑ μ, G i μ * ∏ t, o (μ t) ≠ 0) ∧
      ∀ p ∈ P, ∀ i j, (∑ μ, G i μ * ∏ t, v (μ t) p) * v' j p = (∑ μ, G j μ * ∏ t, v (μ t) p) * v' i p) ↔
    ∃ i, (fun b : Fin m' × (Fin d → Fin m) => (if b.1 = i then 1 else 0) * ∏ t, o (b.2 t)) ∉ Submodule.span Alg_100
      {r | ∃ p ∈ P, ∃ i j, (fun b : Fin m' × (Fin d → Fin m) =>
        ((if b.1 = i then v' j p else 0) - if b.1 = j then v' i p else 0) * ∏ t, v (b.2 t) p) = r} := by
  have e (G : Fin m' × (Fin d → Fin m) → Alg_100) (i) (c : Alg_100) (f : (Fin d → Fin m) → Alg_100) :
      (G ⬝ᵥ fun b => (if b.1 = i then c else 0) * f b.2) = (∑ μ, G (i, μ) * f μ) * c := by
    simp [dotProduct, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc, mul_comm c]
  have e' (G : Fin m' × (Fin d → Fin m) → Alg_100) (i j) (c c' : Alg_100) (f : (Fin d → Fin m) → Alg_100) :
      (G ⬝ᵥ fun b => ((if b.1 = i then c else 0) - if b.1 = j then c' else 0) * f b.2) =
        (∑ μ, G (i, μ) * f μ) * c - (∑ μ, G (j, μ) * f μ) * c' := by
    rw [← e, ← e, ← dotProduct_sub]
    exact congrArg _ (funext fun b => sub_mul _ _ _)
  simp only [mem_span_iff_orthogonal, not_forall, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  refine ⟨fun ⟨G, ⟨i, z⟩, h⟩ => ⟨i, fun b => G b.1 b.2, ?_, by rwa [e _ _ _ fun μ => ∏ t, o (μ t), mul_one]⟩,
    fun ⟨i, G, h, z⟩ => ⟨fun i μ => G (i, μ), ⟨i, by rwa [e _ _ _ fun μ => ∏ t, o (μ t), mul_one] at z⟩,
      fun p m i j => ?_⟩⟩
  · rintro _ p m i j rfl
    rw [e' _ _ _ _ _ fun μ => ∏ t, v (μ t) p, h p m, sub_self]
  · exact sub_eq_zero.1 ((e' G i j _ _ fun μ => ∏ t, v (μ t) p).symm.trans (h _ p m i j rfl))

noncomputable def eval2_pderiv_sum_smul_map (V : List (List Alg_100)) (i l : ℕ) : Alg_100 := (V.getD i []).getD l 0

theorem matrix_entries_mem_graded_piece (V : List (List Alg_100)) (i l : ℕ) : eval2_pderiv_sum_smul_map V i l ∈ 0 :: V.flatten := by
  unfold eval2_pderiv_sum_smul_map
  rcases lt_or_ge l (V.getD i []).length with h | h
  · rcases lt_or_ge i V.length with k | k
    · refine .tail _ (List.mem_flatten.2 ⟨V.getD i [], ?_, List.getD_eq_getElem _ _ h ▸ List.getElem_mem h⟩)
      exact List.getD_eq_getElem _ _ k ▸ List.getElem_mem k
    · rw [List.getD_eq_default _ _ k] at h
      exact absurd h (Nat.not_lt_zero _)
  · exact List.getD_eq_default _ _ h ▸ .head _

section
variable {g s : ℕ} {P : List (ℕ × ℕ)} (h : P ⊆ List.range (s ^ g * s ^ g) ×ˢ List.range (s ^ g * s ^ g))
  {φ : ℕ × ℕ → Prop}

def encard_bounded_polynomial_pairs_le (g s : ℕ) (P : List (ℕ × ℕ)) : Set (FiniteRelationWitnesses (Fin g) s × FiniteRelationWitnesses (Fin g) s) :=
  {p | ((relation_witness_equiv_fin g s p.1 : ℕ), (relation_witness_equiv_fin g s p.2 : ℕ)) ∈ P}

include h

theorem polynomial_pairs_induction : (∀ p ∈ encard_bounded_polynomial_pairs_le g s P, φ (relation_witness_equiv_fin g s p.1, relation_witness_equiv_fin g s p.2)) ↔ ∀ p ∈ P, φ p := by
  refine ⟨fun k p m => ?_, fun k p m => k _ m⟩
  obtain ⟨a, b⟩ := List.mem_product.1 (h m)
  simpa using k ((relation_witness_equiv_fin g s).symm ⟨_, List.mem_range.1 a⟩, (relation_witness_equiv_fin g s).symm ⟨_, List.mem_range.1 b⟩)
    (by simpa [encard_bounded_polynomial_pairs_le] using m)

theorem exists_reindexed_pair_iff : (∃ p ∈ encard_bounded_polynomial_pairs_le g s P, φ (relation_witness_equiv_fin g s p.1, relation_witness_equiv_fin g s p.2)) ↔ ∃ p ∈ P, φ p := by
  simpa using (polynomial_pairs_induction h (φ := fun p => ¬ φ p)).not

end

theorem theta_table_origin_compatibility {g k m m' q d : ℕ} (C C' W W' V V' F F' ν ν' O O') {P : List (ℕ × ℕ)}
    (h : P ⊆ List.range ((16 * k * extension_degree_bound g k) ^ g * (16 * k * extension_degree_bound g k) ^ g) ×ˢ
      List.range ((16 * k * extension_degree_bound g k) ^ g * (16 * k * extension_degree_bound g k) ^ g)) :
    (theta_table_of_lists g k m C W ν V O F).graded_pair_condition (theta_table_of_lists g k m' C' W' ν' V' O' F') q d (encard_bounded_polynomial_pairs_le _ _ P) ↔
      (∀ x ∈ List.range ((16 * k * extension_degree_bound g k) ^ g * (16 * k * extension_degree_bound g k) ^ g),
        (∃ t, lift g (16 * k * extension_degree_bound g k) x = q • t) → ∃ p ∈ P, p.1 = x) ∧
      ∃ G : Fin m' → (Fin d → Fin m) → Alg_100, (∃ i, ∑ μ, G i μ * ∏ t, O.getD (μ t) 0 ≠ 0) ∧ ∀ p ∈ P, ∀ i j : Fin m',
        (∑ μ, G i μ * ∏ t, eval2_pderiv_sum_smul_map V (μ t) p.1) * eval2_pderiv_sum_smul_map V' j p.2 = (∑ μ, G j μ * ∏ t, eval2_pderiv_sum_smul_map V (μ t) p.1) * eval2_pderiv_sum_smul_map V' i p.2 := by
  refine and_congr ?_ (exists_congr fun G => and_congr_right' (polynomial_pairs_induction h (φ := fun p => ∀ i j : Fin m',
    (∑ μ, G i μ * ∏ t, eval2_pderiv_sum_smul_map V (μ t) p.1) * eval2_pderiv_sum_smul_map V' j p.2 = (∑ μ, G j μ * ∏ t, eval2_pderiv_sum_smul_map V (μ t) p.1) * eval2_pderiv_sum_smul_map V' i p.2)))
  simp only [← forall_equiv_range (relation_witness_equiv_fin _ _), ← polarized_period_transport, ← exists_reindexed_pair_iff h]
  exact forall₂_congr fun l _ => ⟨fun ⟨_, m⟩ => ⟨_, m, rfl⟩,
    fun ⟨p, m, e⟩ => ⟨p.2, (relation_witness_equiv_fin _ _).injective (Fin.ext e) ▸ m⟩⟩

variable [Primcodable Alg_100] [ComputableAlgebraicArithmetic] {α : Type} [Primcodable α] {g k m m' q d s : α → ℕ} {β : α → Alg_100}
  {C C' : α → List ℕ} {W W' V V' F F' : α → List (List Alg_100)} {ν ν' O O' : α → List Alg_100} {P : α → List (ℕ × ℕ)}

omit [Primcodable Alg_100] [ComputableAlgebraicArithmetic] in
theorem geodesic_functional_estimate {σ : Type} [Primcodable σ] {l : α → List σ} {p : α × σ → Prop} (hp : ComputablePred p)
    (hl : Computable l) : ComputablePred fun a => ∃ b ∈ l a, p (a, b) := computable_pred_exists_mem_list (r := fun a b => p (a, b)) hp hl

omit [ComputableAlgebraicArithmetic] in
theorem computable_coordinate_factor_data {i l : α → ℕ} (hV : Computable V) (hi : Computable i) (hl : Computable l) :
    Computable fun a => eval2_pderiv_sum_smul_map (V a) (i a) (l a) := computable_list_get_default (computable_list_get_default hV hi (const [])) hl (const 0)

theorem computable_pred_exists_finite_family (hm : Computable m) (hm' : Computable m') (hd : Computable d) (hV : Computable V)
    (hV' : Computable V') (hO : Computable O) (hP : Computable P) : ComputablePred fun a =>
      ∃ G : Fin (m' a) → (Fin (d a) → Fin (m a)) → Alg_100, (∃ i, ∑ μ, G i μ * ∏ t, (O a).getD (μ t) 0 ≠ 0) ∧
        ∀ p ∈ P a, ∀ i j : Fin (m' a), (∑ μ, G i μ * ∏ t, eval2_pderiv_sum_smul_map (V a) (μ t) p.1) * eval2_pderiv_sum_smul_map (V' a) j p.2 =
          (∑ μ, G j μ * ∏ t, eval2_pderiv_sum_smul_map (V a) (μ t) p.1) * eval2_pderiv_sum_smul_map (V' a) i p.2 := by
  classical
  have n := pow hm hd
  have t := mul hm' n
  have one {σ : Type} [Primcodable σ] {π : σ → α} {i : σ → ℕ} {x : σ → Alg_100} (hπ : Computable π) (hi : Computable i)
      (hx : Computable x) : Computable fun y : σ × ℕ => if y.2 / m (π y.1) ^ d (π y.1) = i y.1 then x y.1 else 0 :=
    ind_102.val_166.computable_ite (computable_pred_eq (hol_100 .snd (n.comp (hπ.comp .fst))) (hi.comp .fst)) (hx.comp .fst) (const 0)
  have admissible_ray_of_local_bounds {σ : Type} [Primcodable σ] {π : σ → α} (hπ : Computable π) : Computable fun y : (σ × ℕ) × ℕ =>
      filtered_sign_index (m (π y.1.1)) (y.1.2 % m (π y.1.1) ^ d (π y.1.1)) y.2 :=
    computable_filtered_sign_index (hm.comp (hπ.comp (exists_level_three_translate .fst))) (is_integral_quotient_of_prime_tests (snd .fst) (n.comp (hπ.comp (exists_level_three_translate .fst)))) .snd
  have w := computable_list_map_3 (exists_preimage_of_polynomial_relation (t.comp (Computable.fst (β := ℕ)))) (normalized_inverse_mul (one .fst .snd (const 1)) (quot_size_prod (computable_list_map_3
    (exists_preimage_of_polynomial_relation (hd.comp (exists_level_three_translate .fst))) (computable_list_get_default (hO.comp (exists_level_three_translate (exists_level_three_translate .fst))) (admissible_ray_of_local_bounds .fst) (const 0)))))
  have x : Computable fun y : α × (ℕ × ℕ) × ℕ × ℕ => y.2.2 := snd .snd
  have R := computable_list_map_3 (computable_list_product hP (computable_list_product (exists_preimage_of_polynomial_relation hm') (exists_preimage_of_polynomial_relation hm')))
    (computable_list_map_3 (exists_preimage_of_polynomial_relation (t.comp .fst)) (normalized_inverse_mul (computable_sub_1
      (one .fst (exists_level_three_translate x) (computable_coordinate_factor_data (hV'.comp .fst) (snd x) (snd (exists_level_three_translate .snd))))
      (one .fst (snd x) (computable_coordinate_factor_data (hV'.comp .fst) (exists_level_three_translate x) (snd (exists_level_three_translate .snd))))) (quot_size_prod (computable_list_map_3
        (exists_preimage_of_polynomial_relation (hd.comp (exists_level_three_translate .fst))) (computable_coordinate_factor_data (hV.comp (exists_level_three_translate (exists_level_three_translate .fst))) (admissible_ray_of_local_bounds .fst) (exists_level_three_translate (exists_level_three_translate (snd (exists_level_three_translate .fst)))))))))
  refine (geodesic_functional_estimate (smul_add_mem_span (t.comp .fst) w (R.comp .fst)).not (exists_preimage_of_polynomial_relation hm')).of_eq fun a => ?_
  let e : Fin (m' a) × (Fin (d a) → Fin (m a)) ≃ Fin (m' a * m a ^ d a) :=
    (Equiv.prodCongr (.refl _) finFunctionFinEquiv).trans finProdFinEquiv
  have e₁ (b) : (e b : ℕ) / m a ^ d a = b.1 :=
    congrArg (fun x : Fin _ × Fin _ => (x.1 : ℕ)) (finProdFinEquiv.symm_apply_apply (b.1, finFunctionFinEquiv b.2))
  have e₂ (b) : (e b : ℕ) % m a ^ d a = finFunctionFinEquiv b.2 :=
    congrArg (fun x : Fin _ × Fin _ => (x.2 : ℕ)) (finProdFinEquiv.symm_apply_apply (b.1, finFunctionFinEquiv b.2))
  have p : ∀ f : ℕ → Alg_100, ((List.range (d a)).map f).prod = ∏ j : Fin (d a), f j := fun f => Finset.prod_range f
  refine .trans ?_ (exists_nonzero_polynomial_coordinates (P a) (fun i => (O a).getD i 0) (fun i p => eval2_pderiv_sum_smul_map (V a) i p.1)
    fun i p => eval2_pderiv_sum_smul_map (V' a) i p.2).symm
  rw [← exists_fin_iff_mem_range (Equiv.refl _)]
  refine exists_congr fun i => not_congr ((exists_bounded_weight_representative e).symm.trans (iff_of_eq (congrArg₂ (fun S v => v ∈ Submodule.span Alg_100 S) ?_ ?_)))
  · ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map, exists_exists_and_eq_and]
    simp only [Prod.exists, List.mem_product, and_assoc, exists_and_left,
      ← exists_fin_iff_mem_range (Equiv.refl (Fin (m' a))), Equiv.refl_apply]
    refine exists₂_congr fun x y => and_congr_right' (exists₂_congr fun i j => Eq.congr_left (funext fun b => ?_))
    simp only [polynomial_degree_condition.relative_differential_annulus_bound, get_default_map_range_1, e₁, e₂, p, decode_fin_function, Fin.val_inj]
  · funext b
    simp only [Function.comp, smul_one_add_smul_apply, get_default_map_range_1, e₁, e₂, p, decode_fin_function, Fin.val_inj, Equiv.refl_apply]

omit [Primcodable Alg_100] [ComputableAlgebraicArithmetic] in
theorem exists_representative_of_divisible_lift (hg : Computable g) (hs : Computable s) (hq : Computable q) (hP : Computable P) :
    ComputablePred fun a => ∀ x ∈ List.range (s a ^ g a * s a ^ g a),
      (∃ t, lift (g a) (s a) x = q a • t) → ∃ p ∈ P a, p.1 = x :=
  computable_pred_forall_mem (computable_pred_imp (computable_pred_lift_is_multiple (hg.comp .fst) (hs.comp .fst) .snd (hq.comp .fst))
    (geodesic_functional_estimate (computable_pred_eq (exists_level_three_translate .snd) (snd .fst)) (hP.comp .fst))) (computable_power_square_range hg hs)

theorem galois_stable_point_family (hm : Computable m) (hm' : Computable m') (hβ : Computable β) (hV : Computable V)
    (hV' : Computable V') (hP : Computable P) : ComputablePred fun a => ∀ σ : compatible_group_actions ℚ⟮β a⟯, ∀ p ∈ P a, ∃ p' ∈ P a,
      (∀ i j : Fin (m a), σ.1 (eval2_pderiv_sum_smul_map (V a) i p.1) * eval2_pderiv_sum_smul_map (V a) j p'.1 = σ.1 (eval2_pderiv_sum_smul_map (V a) j p.1) * eval2_pderiv_sum_smul_map (V a) i p'.1) ∧
      ∀ i j : Fin (m' a),
        σ.1 (eval2_pderiv_sum_smul_map (V' a) i p.2) * eval2_pderiv_sum_smul_map (V' a) j p'.2 = σ.1 (eval2_pderiv_sum_smul_map (V' a) j p.2) * eval2_pderiv_sum_smul_map (V' a) i p'.2 := by
  obtain ⟨I, hI, image⟩ := ind_102.PolynomialExtensions.exists_automorphism_fixing_set ind_102.computable_ring_of_algebraic_arithmetic
  have f {V : α → List (List Alg_100)} (h : Computable V) : Computable fun a => (0 : Alg_100) :: (V a).flatten :=
    bound_of_adjoint_spectral_condition ((computable_flat_map_2 h .snd).of_eq fun _ => List.flatMap_id') (const 0)
  have Z := boundary_relation_append (f hV) (f hV')
  have π : Computable fun y : ((((α × List Alg_100) × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ => y.1.1.1.1.1 := exists_level_three_translate (exists_level_three_translate (exists_level_three_translate (exists_level_three_translate .fst)))
  have one {m : α → ℕ} {V : α → List (List Alg_100)} (hm : Computable m) (hV : Computable V) {c : ℕ × ℕ → ℕ}
      (hc : Computable c) := computable_pred_forall_mem (computable_pred_forall_mem (computable_pred_eq
        (normalized_inverse_mul (computable_height_family_estimate (Z.comp π) (snd (exists_level_three_translate (exists_level_three_translate (exists_level_three_translate .fst))))
          (computable_coordinate_factor_data (hV.comp π) (snd .fst) (hc.comp (snd (exists_level_three_translate (exists_level_three_translate .fst))))))
          (computable_coordinate_factor_data (hV.comp π) .snd (hc.comp (snd (exists_level_three_translate .fst)))))
        (normalized_inverse_mul (computable_height_family_estimate (Z.comp π) (snd (exists_level_three_translate (exists_level_three_translate (exists_level_three_translate .fst))))
          (computable_coordinate_factor_data (hV.comp π) .snd (hc.comp (snd (exists_level_three_translate (exists_level_three_translate .fst))))))
          (computable_coordinate_factor_data (hV.comp π) (snd .fst) (hc.comp (snd (exists_level_three_translate .fst))))))
      (exists_preimage_of_polynomial_relation (hm.comp (exists_level_three_translate (exists_level_three_translate (exists_level_three_translate .fst)))))) (exists_preimage_of_polynomial_relation (hm.comp (exists_level_three_translate (exists_level_three_translate .fst))))
  refine (computable_pred_forall_mem (computable_pred_forall_mem (geodesic_functional_estimate (eventually_mono (one hm hV .fst) (one hm' hV' .snd)) (hP.comp (exists_level_three_translate .fst)))
    (hP.comp .fst)) (hI.comp (exi_114 (bound_of_adjoint_spectral_condition (const []) hβ) Z))).of_eq fun a => ?_
  have fix (γ : RingAut Alg_100) (h : γ (β a) = β a) : ∀ x ∈ ℚ⟮β a⟯, γ x = x := fun x hx => by
    induction hx using adjoin_induction <;> simp_all
  have l (γ : RingAut Alg_100) (i x) := mapped_list_estimate_eq_image γ (List.mem_append_left (0 :: (V' a).flatten) (matrix_entries_mem_graded_piece (V a) i x))
  have l' (γ : RingAut Alg_100) (i x) := mapped_list_estimate_eq_image γ (List.mem_append_right (0 :: (V a).flatten) (matrix_entries_mem_graded_piece (V' a) i x))
  simp only [image, forall_exists_index, and_imp, List.forall_mem_singleton, ← forall_equiv_range (Equiv.refl (Fin _)),
    Equiv.refl_apply]
  refine ⟨fun h σ => ?_, ?_⟩
  · simpa only [l, l'] using h _ σ.1 (σ.2 _ (mem_adjoin_simple_self ℚ _)) rfl
  · rintro h _ γ o rfl
    simpa only [l, l'] using h ⟨γ, fix γ o⟩

theorem computable_matrix_data (hg : Computable g) (hk : Computable k) (hm : Computable m) (hm' : Computable m')
    (hq : Computable q) (hd : Computable d) (hβ : Computable β) (hV : Computable V) (hV' : Computable V')
    (hO : Computable O) (h_loc_12522 : Computable O') : ComputablePred fun a =>
      (theta_table_of_lists (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).ValuationExtensionAxioms
        (theta_table_of_lists (g a) (k a) (m' a) (C' a) (W' a) (ν' a) (V' a) (O' a) (F' a)) ℚ⟮β a⟯ (q a) (d a) := by
  classical
  have M := computable_extension_degree_bound_1 hg hk
  have T := mul (mul (const 16) hk) M
  have n := computable_power_square_range hg T
  have π : Computable fun x : α × List (ℕ × ℕ) => x.1 := .fst
  have τ : Computable fun x : ((α × List (ℕ × ℕ)) × ℕ × ℕ) × ℕ × ℕ => x.1.1.1 := exists_level_three_translate (exists_level_three_translate .fst)
  have Q : Computable fun x : α × List (ℕ × ℕ) => x.2.map Prod.swap := computable_list_map_3 .snd (exi_114 (snd .snd) (exists_level_three_translate .snd))
  have zero := geodesic_functional_estimate (eventually_mono (computable_lift_eq_zero (hg.comp (exists_level_three_translate .fst)) (T.comp (exists_level_three_translate .fst)) (exists_level_three_translate .snd))
    (computable_lift_eq_zero (hg.comp (exists_level_three_translate .fst)) (T.comp (exists_level_three_translate .fst)) (snd .snd)))
    (Computable.snd (α := α) (β := List (ℕ × ℕ)))
  have c := (mul (mul (const 8) hk) M).comp τ
  have double := computable_pred_forall_mem (geodesic_functional_estimate (eventually_mono
    (computable_pred_lift_congruence (hg.comp τ) (T.comp τ) (T.comp τ) (exists_level_three_translate .snd) (exists_level_three_translate (snd .fst)) (const 2) c)
    (computable_pred_lift_congruence (hg.comp τ) (T.comp τ) (T.comp τ) (snd .snd) (snd (snd .fst)) (const 2) c)) (snd .fst)) .snd
  refine (geodesic_functional_estimate (eventually_mono (eventually_mono zero double) (eventually_mono
    (galois_stable_point_family (hm.comp π) (hm'.comp π) (hβ.comp π) (hV.comp π) (hV'.comp π) .snd) (eventually_mono
      (eventually_mono (exists_representative_of_divisible_lift (hg.comp π) (T.comp π) (hq.comp π) .snd) (computable_pred_exists_finite_family (hm.comp π)
        (hm'.comp π) (hd.comp π) (hV.comp π) (hV'.comp π) (hO.comp π) .snd))
      (eventually_mono (exists_representative_of_divisible_lift (hg.comp π) (T.comp π) (hq.comp π) Q) (computable_pred_exists_finite_family (hm'.comp π)
        (hm.comp π) (hd.comp π) (hV'.comp π) (hV.comp π) (h_loc_12522.comp π) Q)))))
    (computable_sublists (computable_list_product n n))).of_eq fun a => ?_
  dsimp only
  generalize hs : 16 * k a * extension_degree_bound (g a) (k a) = s
  generalize hL : List.range (s ^ g a * s ^ g a) ×ˢ List.range (s ^ g a * s ^ g a) = L
  subst hs
  have h_loc_23683 {m m' : ℕ} (C C' W W' V V' F F' ν ν' O O') {P : List (ℕ × ℕ)} (h : P ⊆ L) :=
    theta_table_origin_compatibility (m := m) (m' := m') (q := q a) (d := d a) C C' W W' V V' F F' ν ν' O O' (hL ▸ h)
  have swap (P : List (ℕ × ℕ)) : Prod.swap ⁻¹' encard_bounded_polynomial_pairs_le (g a) (16 * k a * extension_degree_bound (g a) (k a)) P =
      encard_bounded_polynomial_pairs_le _ _ (P.map Prod.swap) := Set.ext fun p => by simp [encard_bounded_polynomial_pairs_le]
  have ope_100 {P : List (ℕ × ℕ)} (h : P ⊆ L) : P.map Prod.swap ⊆ L := fun _ m => by
    obtain ⟨p, o, rfl⟩ := List.mem_map.1 m
    have := h o
    rw [← hL, List.mem_product] at this ⊢
    exact this.symm
  refine .trans (exists_congr fun P => and_congr List.mem_sublists' Iff.rfl) ⟨fun ⟨P, h, ⟨z, t⟩, u, v, w⟩ => ?_, fun ⟨S, l⟩ => ?_⟩
  · have h := h.subset
    refine ⟨encard_bounded_polynomial_pairs_le _ _ P, ?_, ?_, fun σ => ?_, (h_loc_23683 _ _ _ _ _ _ _ _ _ _ _ _ h).2 v,
      swap P ▸ (h_loc_23683 _ _ _ _ _ _ _ _ _ _ _ _ (ope_100 h)).2 w⟩
    · simpa only [← exists_reindexed_pair_iff (hL ▸ h), ← polarized_period_transport] using z
    · simpa only [← polynomial_pairs_induction (hL ▸ h), ← exists_reindexed_pair_iff (hL ▸ h), ← polarized_period_transport] using t
    · have := u σ
      simp only [← polynomial_pairs_induction (hL ▸ h), ← exists_reindexed_pair_iff (hL ▸ h)] at this
      exact this
  · obtain ⟨P, h, rfl⟩ : ∃ P : List (ℕ × ℕ), P.Sublist L ∧ encard_bounded_polynomial_pairs_le _ _ P = S :=
      ⟨L.filter fun x => ∃ p ∈ S, ((relation_witness_equiv_fin _ _ p.1 : ℕ), (relation_witness_equiv_fin _ _ p.2 : ℕ)) = x, List.filter_sublist,
        Set.ext fun p => by
          simp only [encard_bounded_polynomial_pairs_le, Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq, ← hL, List.mem_product, List.mem_range,
            Fin.is_lt, true_and, Prod.mk.injEq, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq, ← Prod.ext_iff, exists_eq_right]⟩
    refine ⟨P, h, ⟨?_, ?_⟩, fun σ => ?_, (h_loc_23683 _ _ _ _ _ _ _ _ _ _ _ _ h.subset).1 l.forward,
      (h_loc_23683 _ _ _ _ _ _ _ _ _ _ _ _ (ope_100 h.subset)).1 (swap P ▸ l.backward)⟩
    · simpa only [← exists_reindexed_pair_iff (hL ▸ h.subset), ← polarized_period_transport] using l.zero
    · simpa only [← polynomial_pairs_induction (hL ▸ h.subset), ← exists_reindexed_pair_iff (hL ▸ h.subset), ← polarized_period_transport] using l.double
    · simp only [← polynomial_pairs_induction (hL ▸ h.subset), ← exists_reindexed_pair_iff (hL ▸ h.subset)]
      exact l.der_100 σ

end NumberFieldEmbeddings_1
