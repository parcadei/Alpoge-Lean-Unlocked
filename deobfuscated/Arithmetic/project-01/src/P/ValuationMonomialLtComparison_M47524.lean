import P.ComputableExtensionDegreeBound_M79535

namespace NumberFieldEmbeddings_1.polynomial_degree_condition

open ComplexArithmetic.K Eff_100 ind_102.val_166 ind_102.FieldCoordinates IntermediateField

abbrev Sea_100 : Type := (ℕ × ℕ) × (List ℕ × List (List Alg_100) × List Alg_100) × List (List Alg_100) × List Alg_100 × List (List Alg_100)

noncomputable def prime_level_slice (g : ℕ) (x : Sea_100) : The_100 g x.1.1 x.1.2 :=
  theta_table_of_lists g x.1.1 x.1.2 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2

def algebraic_search_list (g k m j T d : ℕ) (S : List Alg_100) : List Sea_100 := [(k, m)] ×ˢ ((List.range (k ^ g * k ^ g)).sublists' ×ˢ
  lists_of_length_1 (lists_of_length_1 S ((16 * k) ^ g * (16 * k) ^ g)) T ×ˢ lists_of_length_1 S (8 ^ g * 8 ^ g)) ×ˢ
    lists_of_length_1 (lists_of_length_1 S T) m ×ˢ lists_of_length_1 S m ×ˢ lists_of_length_1 (lists_of_length_1 S (m ^ d)) j

noncomputable def valuation_monomial_lt_comparison (d m : ℕ) (Q : List Alg_100) : List (Alg_100 × List ℕ) :=
  (List.range (m ^ d)).map fun c => (Q.getD c 0, (List.range d).map (filtered_sign_index m c))

theorem compatible_presentation_of_gap_basis {g n : ℕ} {x : Sea_100} {K : Equ_100} (l : x.2.2.2.1.length = x.1.2) (v : (prime_level_slice g x).theta_value_entry_nonvanishing K n)
    (A : Abe_100 K) (h : (prime_level_slice g x).Isw_100 A) :
    CompatiblePolynomialPresentation (x.2.2.2.1, x.2.2.2.2.map (valuation_monomial_lt_comparison (polynomial_level_bound g (16 * x.1.1)) x.1.2)) A := by
  obtain ⟨⟨k, m⟩, c, V, O, F⟩ := x
  obtain rfl : O.length = m := l
  have o : O.get = fun i => O.getD i.1 0 := funext fun i => by simp
  obtain ⟨ch, p, q⟩ := h
  refine ⟨List.forall_mem_iff_get.2 (o ▸ v.exists_bounded_rational_representation.1), List.forall_mem_map.2 fun Q m => List.forall_mem_map.2
    ((forall_equiv_range finFunctionFinEquiv).1 (List.forall_mem_map.1 v.exists_bounded_rational_representation.2 Q m)), ch, o ▸ p, fun y =>
      (q y).trans (and_congr_right' (List.forall_mem_map.trans (Iff.symm (List.forall_mem_map.trans
        (forall₂_congr fun Q _ => Eq.congr_left (.symm ?_))))))⟩
  have s : ∀ t (f : ℕ → Alg_100), ((List.range t).map f).sum = ∑ i : Fin t, f i := fun _ => Finset.sum_range
  have s' : ∀ t (f : ℕ → Alg_100), ((List.range t).map f).prod = ∏ i : Fin t, f i := fun _ => Finset.prod_range
  simp only [valuation_monomial_lt_comparison, List.map_map, s, s', Function.comp_apply]
  exact Fintype.sum_equiv finFunctionFinEquiv _ _ fun μ => by
    simp only [decode_fin_function]
    simp [relative_differential_annulus_bound]

theorem exists_finset_encoder_decoder {g k m n : ℕ} {K : Equ_100} {c : The_100 g k m} (v : c.theta_value_entry_nonvanishing K n) {S : List Alg_100}
    (h : ∀ z, (∃ l b, c.table l b = z) ∨ (∃ i l, c.value i l = z) ∨ (∃ Q ∈ c.filtered_piece_le_homogeneous_image, ∃ μ, Q μ = z) → z ∈ S) :
    ∃ y, ((k, m), y) ∈ algebraic_search_list g k m c.filtered_piece_le_homogeneous_image.length ((16 * k * extension_degree_bound g k) ^ g * (16 * k * extension_degree_bound g k) ^ g)
      (polynomial_level_bound g (16 * k)) S ∧ prime_level_slice g ((k, m), y) = c := by
  classical
  have r {ι : Type} {t : ℕ} (e : ι ≃ Fin t) {w : ι → Alg_100} (o : ∀ b, w b ∈ S) : ∃ u ∈ lists_of_length_1 S t, relative_differential_annulus_bound e u = w :=
    derivation_embedding_induction e (ρ := id) 0 fun b => ⟨_, o b, rfl⟩
  have : NeZero (16 * k * extension_degree_bound g k) := ⟨by simp [extension_degree_bound, polynomial_level_bound, v.ne_zero]⟩
  obtain ⟨z₁, z₂⟩ := v.zero 0 rfl
  have b {i : Fin 8} : 2 * k * i < 16 * k := by nlinarith [i.2, Nat.pos_of_ne_zero v.ne_zero]
  obtain ⟨W, w₁, w₂⟩ := derivation_embedding_induction (relation_witness_equiv_fin _ _) [] fun l => r (relation_witness_equiv_fin _ _) fun b => h _ (.inl ⟨l, b, rfl⟩)
  obtain ⟨ν, n₁, n₂⟩ := r (relation_witness_equiv_fin g 8) fun a => h _ (.inl ⟨_, _, z₂ a (fun i => ⟨_, b (i := a.1 i)⟩,
    fun i => ⟨_, b (i := a.2 i)⟩) (by simp [AdjointGeneratingTriple.up, funext_iff])⟩)
  obtain ⟨V, v₁, v₂⟩ := derivation_embedding_induction (.refl _) [] fun i => r (relation_witness_equiv_fin _ _) fun l => h _ (.inr (.inl ⟨i, l, rfl⟩))
  obtain ⟨O, o₁, o₂⟩ := r (.refl _) fun i => h _ (.inr (.inl ⟨i, _, z₁ i⟩))
  choose! f f₁ f₂ using fun Q (o : Q ∈ c.filtered_piece_le_homogeneous_image) => r finFunctionFinEquiv fun μ => h _ (.inr (.inr ⟨Q, o, μ, rfl⟩))
  refine ⟨(((List.range (k ^ g * k ^ g)).filter fun x => ∃ a ∈ c.classes, (relation_witness_equiv_fin g k a : ℕ) = x, W, ν), V, O,
    c.filtered_piece_le_homogeneous_image.map f), ?_, ?_⟩
  · simp only [algebraic_search_list, List.mem_product, List.mem_singleton, List.mem_sublists', List.filter_sublist, w₁, n₁, v₁, o₁,
      true_and]
    exact mem_lists_of_length_1.2 ⟨List.length_map _, List.forall_mem_map.2 f₁⟩
  · cases c
    rw [prime_level_slice, theta_table_of_lists, The_100.mk.injEq]
    exact ⟨by simp [Fin.val_inj, -Prod.exists], w₂, n₂, v₂, o₂,
      List.map_map.trans ((List.map_congr_left f₂).trans (List.map_id' _))⟩

variable {α : Type} [Primcodable α]

theorem computable_list_product {β γ : Type} [Primcodable β] [Primcodable γ] {l : α → List β} {l' : α → List γ}
    (h : Computable l) (h' : Computable l') : Computable fun a => l a ×ˢ l' a :=
  com_100 h (h := fun a b => (l' a).map (Prod.mk b)) (by fun_prop)

variable [Primcodable Alg_100] {g k m j T d : α → ℕ}

theorem computable_algebraic_search_list {S : α → List Alg_100} (hg : Computable g) (hk : Computable k) (hm : Computable m)
    (hj : Computable j) (hT : Computable T) (hd : Computable d) (hS : Computable S) :
    Computable fun a => algebraic_search_list (g a) (k a) (m a) (j a) (T a) (d a) (S a) :=
  have N := pow (mul (const 16) hk) hg
  (computable_list_product (bound_of_adjoint_spectral_condition (const []) (exi_114 hk hm)) (computable_list_product (computable_list_product
    (computable_sublists (computable_power_square_range hg hk)) (computable_list_product (computable_lists_of_length (computable_lists_of_length hS (mul N N)) hT)
      (computable_lists_of_length hS (mul (pow (const 8) hg) (pow (const 8) hg))))) (computable_list_product
        (computable_lists_of_length (computable_lists_of_length hS hT) hm) (computable_list_product (computable_lists_of_length hS hm)
          (computable_lists_of_length (computable_lists_of_length hS (pow hm hd)) hj))))).of_eq fun _ => (algebraic_search_list.eq_1 ..).symm

theorem computable_polynomial_map {F : α → List (List Alg_100)} (hd : Computable d) (hm : Computable m) (hF : Computable F) :
    Computable fun a => (F a).map (valuation_monomial_lt_comparison (d a) (m a)) := by
  have := pow hm hd
  unfold valuation_monomial_lt_comparison
  refine map hF (map (exists_preimage_of_polynomial_relation (this.comp .fst)) ?_)
  fun_prop

end polynomial_degree_condition

open polynomial_degree_condition Eff_100 ind_102.val_166 IntermediateField

theorem computable_list_of_decidable_algebraic_tables (h : ∀ [Primcodable Alg_100], algebraic_numbers_coding_condition → DecidableAlgebraicTables) : algebraic_coding_condition := by
  intro _ c
  classical
  have : ComputableAlgebraicArithmetic := ⟨c.1, c.2⟩
  obtain ⟨S, hS, s⟩ := ind_102.PolynomialExtensions.exists_computable_algebraic_enumeration
  have π : Computable fun x : ((Alg_100 × ℕ) × ℕ × ℕ) × ℕ × ℕ × ℕ => x.1.2.1 := exists_level_three_translate (snd .fst)
  have T := pow (mul (mul (const 16) (exists_level_three_translate .snd)) (computable_extension_degree_bound_1 π (exists_level_three_translate .snd))) π
  have H := exists_preimage_of_polynomial_relation (add (snd (Computable.snd (α := Alg_100 × ℕ) (β := ℕ × ℕ))) (const 1))
  have L := computable_flat_map_2 (computable_list_product H (computable_list_product H H)) (computable_algebraic_search_list π
    (exists_level_three_translate .snd) (exists_level_three_translate (snd .snd)) (snd (snd .snd)) (mul T T) (computable_polynomial_level_bound_1 π (exists_level_three_translate .snd)) (hS.comp (snd (snd .fst))))
  have x : Computable fun x : ((Alg_100 × ℕ) × ℕ × ℕ) × Sea_100 => x.2.2 := snd .snd
  have v : ComputablePred fun x : ((Alg_100 × ℕ) × ℕ × ℕ) × Sea_100 => (prime_level_slice x.1.2.1 x.2).theta_value_entry_nonvanishing ℚ⟮x.1.1.1⟯ x.1.1.2 :=
    normalized_gap_basis_of_search (h c) (exists_level_three_translate (snd .fst)) (exists_level_three_translate (exists_level_three_translate .snd)) (snd (exists_level_three_translate .snd)) (snd (exists_level_three_translate .fst)) (exists_level_three_translate (exists_level_three_translate x))
      (exists_level_three_translate (snd (exists_level_three_translate x))) (exists_level_three_translate (snd x)) (snd (snd (snd x))) (snd (snd (exists_level_three_translate x))) (exists_level_three_translate (snd (snd x))) (exists_level_three_translate (exists_level_three_translate .fst))
  refine ⟨_, computable_list_map_3 (computable_filter_of_computable_pred L (eventually_mono v (computable_pred_eq (tuple_height (exists_level_three_translate (snd (snd x)))) (snd (exists_level_three_translate .snd)))))
    (exi_114 (exists_level_three_translate (snd (snd x))) (computable_polynomial_map (computable_polynomial_level_bound_1 (exists_level_three_translate (snd .fst))
      (exists_level_three_translate (exists_level_three_translate .snd))) (snd (exists_level_three_translate .snd)) (snd (snd (snd x))))), fun α n g H => ?_⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, exists_exists_and_eq_and]
  refine ⟨?_, fun k m c v o => ?_⟩
  · rintro _ ⟨y, ⟨-, v, l⟩, rfl⟩
    exact ⟨_, _, _, v, compatible_presentation_of_gap_basis l v⟩
  · obtain ⟨y, p, rfl⟩ := exists_finset_encoder_decoder v fun z q => (s H z).2 (o.2 z q)
    have l := (ind_102.FieldCoordinates.mem_lists_of_length_1.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
      (List.mem_product.1 p).2).2).2).1).1
    have := o.1
    exact ⟨_, ⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩, v, l⟩,
      compatible_presentation_of_gap_basis l v⟩

end NumberFieldEmbeddings_1
