module
public import P.SpecializationAtMarkedPoint_M99642
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_condition_17
open MvPolynomial Module AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1

namespace IntermediateFieldPolynomials_4

private theorem prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem le_iterate_of_growth {G : ℕ → ℕ} (hG : Num_100 G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (prime_power_window_bounds_1 hG _)

private theorem iterate_le_size_add_mul {G : ℕ → ℕ} (hG : Num_100 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (le_iterate_of_growth hG k b)

private theorem period_series_relation {G : ℕ → ℕ} (hG : Num_100 G) {m a : ℕ} (hm : 2 ≤ m)
    (ha : a ≤ 5 * m ^ 3 + (m ^ 3) ^ m) : a ≤ G^[2] m := by
  show a ≤ G (G m)
  have hX : (m + 2) ^ (m + 2) ≤ G m := hG.2 m
  have h3 : m ^ 3 ≤ G m := (Nat.pow_le_pow_left (by omega) 3).trans
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans hX)
  have h_loc_7353 : m ≤ G m := prime_power_window_bounds_1 hG m
  have hX1 : 1 ≤ G m := by omega
  have h_loc_12064 : G m ≤ G m ^ G m := Nat.le_self_pow (by omega) _
  have ten_101 : (m ^ 3) ^ m ≤ G m ^ G m :=
    (Nat.pow_le_pow_left h3 m).trans (Nat.pow_le_pow_right hX1 h_loc_7353)
  have abv_100 : 6 ≤ (G m + 2) ^ 2 := by nlinarith
  calc a ≤ 6 * G m ^ G m := by linarith
    _ ≤ (G m + 2) ^ 2 * (G m + 2) ^ G m := Nat.mul_le_mul abv_100 (Nat.pow_le_pow_left (by omega) _)
    _ = (G m + 2) ^ (G m + 2) := by rw [← pow_add, Nat.add_comm 2 (G m)]
    _ ≤ G (G m) := hG.2 _

private theorem card_union_insert_le_sum {α : Type} {_ : DecidableEq α} (A B D E F : Finset α) (c : α) :
    (A ∪ B ∪ D ∪ {c} ∪ E ∪ F).card ≤ A.card + B.card + D.card + 1 + E.card + F.card := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (Finset.card_union_le _ _).trans ?_
  rw [Finset.card_singleton]
  refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)) _
  exact Finset.card_union_le _ _

private theorem card_image_le_1 {α β : Type} {_ : DecidableEq β} (s : Finset α) (f : α → β) :
    (s.image f).card ≤ s.card :=
  Finset.card_image_le

private theorem mem_finset_image_iff {α β : Type} {_ : DecidableEq β} {s : Finset α} {f : α → β} {b : β} :
    b ∈ s.image f ↔ ∃ a ∈ s, f a = b :=
  Finset.mem_image

private theorem mem_finset_union_iff {α : Type} {_ : DecidableEq α} {s t : Finset α} {a : α} : a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t :=
  Finset.mem_union

private theorem two_mul_add_one_le_prime_window {G : ℕ → ℕ} (hG : Num_100 G) (m : ℕ) : 2 * m + 1 ≤ G m := by
  have h : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 m]

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : Alg_102 g y x)
    (hg : g ≤ g') : Alg_102 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := h
  exact ⟨H, h0, (bombieri_lang_height_conjecture_holds_1 (Option τ) (Option τ) g g' H 0).1 hg hb, he⟩

private theorem alg_of_size_iterate_succ {G : ℕ → ℕ} {k m : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : Alg_102 (G (G^[k] m)) y x) : Alg_102 (G^[k + 1] m) y x := by
  rwa [Function.iterate_succ_apply']

private theorem zero_alg_of_size {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : Alg_102 g y 0 :=
  ⟨X none, X_ne_zero _, (bombieri_lang_height_conjecture_holds_1 (Option τ) (Option τ) 1 g (X none) 0).1 hg
    ((bombieri_lang_height_conjecture_holds_1 (Option τ) (Option τ) 1 g (X none) 0).2.2.1 none), by simp⟩

private theorem alg_103 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 2 ≤ g) : Alg_102 g y 1 := by
  have hL := bombieri_lang_height_conjecture_holds_1 (Option τ) (Option τ) 1 g (X none) (C (-1))
  have h2 : Bounded_1 2 (X none + C (-1) : MvPolynomial (Option τ) ℤ) :=
    hL.2.2.2.2.2.1 (hL.2.2.1 none) (hL.2.2.2.1 (-1) (by norm_num))
  have e : (X none - 1 : MvPolynomial (Option τ) ℤ) = X none + C (-1) := by simp [sub_eq_add_neg]
  refine ⟨X none - 1, fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun _ => (0 : ℤ)) h
    simp at this
  · rw [e]
    exact (bombieri_lang_height_conjecture_holds_1 (Option τ) (Option τ) 2 g (X none + C (-1)) 0).1 hg h2

variable {C : Type} [Field C] [CharZero C] {ι : Type} [Fintype ι]

private def value_1 (W : ι → C) (i : ι) : gen W := ⟨W i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

private def enumerated_generator (W : ι → C) (T₀ : Finset ι) (s : Fin T₀.card) : gen W := value_1 W (T₀.equivFin.symm s)

private theorem indexed_value_eq_enumerated_generator (W : ι → C) (T₀ : Finset ι) (h0 : ∀ t : T₀, W t ≠ 0) (s : Fin T₀.card) :
    exists_embedding_tensor_retraction W (height_index_map T₀ s) = enumerated_generator W T₀ s :=
  Subtype.ext (by simp [exists_embedding_tensor_retraction, extend_finite_family, height_index_map, enumerated_generator, value_1, indexed_coordinate, h0 (T₀.equivFin.symm s)])

private theorem contraction_succ_variable (W : ι → C) (i : ι) (h : W i ≠ 0) :
    exists_embedding_tensor_retraction W (Fintype.equivFin ι i).succ = value_1 W i :=
  Subtype.ext (by simp [exists_embedding_tensor_retraction, extend_finite_family, indexed_coordinate, h, value_1])

private theorem algebraic_independent_enumerated_generator (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) :
    AlgebraicIndependent ℚ (enumerated_generator W T₀) :=
  AlgebraicIndependent.of_comp (gen W).val (hind.comp _ T₀.equivFin.symm.injective)

private theorem place_aeval (W : ι → C) {σ : Type} (f : σ → gen W) (p : MvPolynomial σ ℤ) :
    ((aeval f p : gen W) : C) = aeval (fun o => (f o : C)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => simp [hp]

private theorem alg_of_size_enumerated (W : ι → C) (T₀ : Finset ι) {m g : ℕ} (exists_homogeneous_specialization : m ≤ g) (i : ι)
    (h : Alg_102 m (fun t : T₀ => W t) (W i)) : Alg_102 g (enumerated_generator W T₀) (value_1 W i) := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, hH⟩ := h
  refine ⟨rename (Option.map T₀.equivFin) H, fun h0 => h_ne_zero_173 ?_, ?_, ?_⟩
  · exact rename_injective _ (Option.map_injective T₀.equivFin.injective) (by rw [h0, map_zero])
  · exact (bombieri_lang_height_conjecture_holds_1 (Option (Fin T₀.card)) (Option (Fin T₀.card)) m g _ 0).1 exists_homogeneous_specialization
      ((bombieri_lang_height_conjecture_holds_1 (Option T₀) (Option (Fin T₀.card)) m m H 0).2.2.2.2.2.2.2.2.2.1 h_loc_24104 _)
  · apply Subtype.val_injective
    rw [aeval_rename, place_aeval]
    refine (congrArg (fun f => aeval f H) (funext fun o => ?_)).trans (hH.trans rfl)
    cases o <;> simp [enumerated_generator, value_1]

private def reconstruction_field (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) : FinitelyIndexedField where
  K := gen W
  τ := Fin T₀.card
  y := enumerated_generator W T₀
  indep := algebraic_independent_enumerated_generator W T₀ hind

private theorem derivation_basis_consequence {G : ℕ → ℕ} (hL : Pol_100.EquivariantRadialContraction G) (hG : Num_100 G) (W : ι → C) (T₀ : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (aev_100 : Basis (Fin T₀.card) (gen W) (Derivation ℚ (gen W) (gen W)))
    (h_loc_16134 : GeometricAuxiliaryHypotheses.admissible_multi_index (pair_of_derivation_basis W aev_100) (height_index_map T₀)) {m : ℕ} (hm : Fintype.card ι + 2 ≤ m)
    (β : Fin T₀.card → gen W) (hβ : ∀ i, Alg_102 (G^[4] m) (enumerated_generator W T₀) (β i)) :
    Alg_102 (G^[7] m) (enumerated_generator W T₀) ((pair_of_derivation_basis W aev_100).der_117 β) := by
  have hT : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by omega)
  have uniform_intermediate_valuation_condition_1 : ∀ k, T₀.card ≤ G^[k] m := fun k => hT.trans (le_iterate_of_growth hG k m)
  have h2 : 2 ≤ G^[4] m := (by omega : 2 ≤ m).trans (le_iterate_of_growth hG 4 m)
  have extended_function_family : ∀ s, (reconstruction_field W T₀ hind).Inv_100 (G^[4] m) fun l => aev_100 s ((reconstruction_field W T₀ hind).y l) := by
    intro s
    refine ⟨(Eq.le (by convert Fintype.card_fin T₀.card <;> rfl)).trans (uniform_intermediate_valuation_condition_1 4),
      (Eq.le (by convert Fintype.card_fin T₀.card <;> rfl)).trans (uniform_intermediate_valuation_condition_1 4), fun l => ?_⟩
    have h := h_loc_16134 l s
    change aev_100 s (exists_embedding_tensor_retraction W (height_index_map T₀ l)) = _ at h
    change Alg_102 _ (enumerated_generator W T₀) (aev_100 s (enumerated_generator W T₀ l))
    rw [← indexed_value_eq_enumerated_generator W T₀ (fun t => hind.ne_zero t) l, h]
    split_ifs
    · exact alg_103 _ h2
    · exact zero_alg_of_size _ (by omega)
  have hD : ∀ i s, Alg_102 (G^[5] m) (enumerated_generator W T₀) (aev_100 s (β i)) := fun i s =>
    alg_of_size_iterate_succ (hL.2.2.2.2.2.2.2.1 (reconstruction_field W T₀ hind) (G^[4] m) (aev_100 s) (β i) (extended_function_family s) (hβ i))
  have hI : ∀ i, Alg_102 (G^[5] m) (enumerated_generator W T₀) (β i)⁻¹ := fun i =>
    alg_of_size_iterate_succ (hL.1 (reconstruction_field W T₀ hind) (G^[4] m) _ _ (hβ i) (hβ i)).2.2.2.1
  have hE : ∀ i s, Alg_102 (G^[6] m) (enumerated_generator W T₀) (aev_100 s (β i) / β i) := fun i s => by
    rw [div_eq_mul_inv]
    exact alg_of_size_iterate_succ (hL.1 (reconstruction_field W T₀ hind) (G^[5] m) _ _ (hD i s) (hI i)).2.1
  exact alg_of_size_iterate_succ ((hL.2.1 (reconstruction_field W T₀ hind) (G^[6] m) (Fin T₀.card)).2
    (Matrix.of fun i j => aev_100 j (β i) / β i) (by simpa using uniform_intermediate_valuation_condition_1 6) fun i j => hE i j)

end IntermediateFieldPolynomials_4

namespace IntermediateFieldPolynomials_4

variable (S : SmoothHomogeneousPresentation) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

private theorem aeval_specialise {k K : Type} [Field k] [CommRing K] [Algebra k K] {r : ℕ} (t : k)
    (f : Fin (r + 1) → K) (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval f (GeneratedCotangent_1.specialise_1 t q) = aeval (fun o => o.elim (algebraMap k K t) f) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [GeneratedCotangent_1.specialise_1]
  | add p q hp hq => simp_all [GeneratedCotangent_1.specialise_1]
  | mul_X p o hp => cases o <;> simp_all [GeneratedCotangent_1.specialise_1]

private theorem quotient_size_coordinate_ratio (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2) :
    Quo_100 2 (exists_embedding_tensor_retraction (theta_coordinate_products θ lam y)) (thr_101 S θ lam y j b l ε) := by
  classical
  let σ := Fin (Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1)
  let e : Fin N × Fin (S.r + 1) → σ := fun symmetric_lift_of_box => (Fintype.equivFin _ (some (Sum.inr symmetric_lift_of_box))).succ
  have hε : ((ε : ℕ) : ℤ).natAbs ≤ 2 ^ 0 := by
    have := ε.isLt
    simp only [Int.natAbs_natCast, pow_zero]
    omega
  have hC : Bounded_1 0 (MvPolynomial.C ((ε : ℕ) : ℤ) : MvPolynomial σ ℤ) := (bombieri_lang_height_conjecture_holds_1 σ σ 0 0 0 0).2.2.2.1 _ hε
  have bounded_field_representation_one : Bounded_1 2 (1 : MvPolynomial σ ℤ) := by
    simpa using (bombieri_lang_height_conjecture_holds_1 σ σ 2 2 0 0).2.2.2.1 1 (by norm_num)
  by_cases h0 : y (j, l) = 0 ∨ y (j, b) = 0
  · have h_loc_24867 : thr_101 S θ lam y j b l ε =
        aeval (exists_embedding_tensor_retraction (theta_coordinate_products θ lam y)) (MvPolynomial.C ((ε : ℕ) : ℤ) : MvPolynomial σ ℤ) := by
      apply Subtype.ext
      rcases h0 with h0 | h0 <;> simp [thr_101, exi_109, h0]
    exact ⟨MvPolynomial.C ((ε : ℕ) : ℤ), 1, (bombieri_lang_height_conjecture_holds_1 σ σ 0 2 _ 0).1 (by norm_num) hC, bounded_field_representation_one, by simp,
      by rw [map_one, one_mul, h_loc_24867]⟩
  · push_neg at h0
    obtain ⟨hl, hb⟩ := h0
    have hxl : exists_embedding_tensor_retraction (theta_coordinate_products θ lam y) (e (j, l)) = exi_109 S θ lam y j l := contraction_succ_variable _ _ hl
    have hxb : exists_embedding_tensor_retraction (theta_coordinate_products θ lam y) (e (j, b)) = exi_109 S θ lam y j b := contraction_succ_variable _ _ hb
    have hb' : exi_109 S θ lam y j b ≠ 0 := fun h => hb (congrArg Subtype.val h)
    have hX : ∀ v : σ, Bounded_1 1 (X v : MvPolynomial σ ℤ) := (bombieri_lang_height_conjecture_holds_1 σ σ 1 1 0 0).2.2.1
    have hCX : Bounded_1 1 (MvPolynomial.C ((ε : ℕ) : ℤ) * X (e (j, b)) : MvPolynomial σ ℤ) := by
      simpa using (bombieri_lang_height_conjecture_holds_1 σ σ 0 1 (MvPolynomial.C ((ε : ℕ) : ℤ)) (X (e (j, b)))).2.2.2.2.2.2.1 hC (hX _)
    refine ⟨X (e (j, l)) + MvPolynomial.C ((ε : ℕ) : ℤ) * X (e (j, b)), X (e (j, b)),
      (bombieri_lang_height_conjecture_holds_1 σ σ 1 1 (X (e (j, l))) _).2.2.2.2.2.1 (hX _) hCX,
      (bombieri_lang_height_conjecture_holds_1 σ σ 1 2 (X (e (j, b))) 0).1 (by norm_num) (hX _), ?_, ?_⟩
    · rw [aeval_X, hxb]
      exact hb'
    · rw [map_add, map_mul, aeval_X, aeval_X, aeval_C, hxl, hxb]
      simp only [thr_101, algebraMap_int_eq, eq_intCast, Int.cast_natCast]
      field_simp

private theorem theta_product_size_bound {G : ℕ → ℕ} (hL : Pol_100.EquivariantRadialContraction G) (hG : Num_100 G)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => theta_coordinate_products θ lam y t) {m : ℕ}
    (log_height_le_of_size_bound : ∀ i, Alg_102 m (fun t : T₀ => theta_coordinate_products θ lam y t) (theta_coordinate_products θ lam y i)) (j : Fin N) (b l : Fin (S.r + 1)) :
    Alg_102 (G^[2] m) (enumerated_generator (theta_coordinate_products θ lam y) T₀) (exi_109 S θ lam y j l / exi_109 S θ lam y j b) := by
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ l, Alg_102 m (enumerated_generator (theta_coordinate_products θ lam y) T₀) (exi_109 S θ lam y j l) := fun l =>
    alg_of_size_enumerated _ T₀ le_rfl (some (.inr (j, l))) (log_height_le_of_size_bound _)
  have hinv : Alg_102 (G m) (enumerated_generator (theta_coordinate_products θ lam y) T₀) (exi_109 S θ lam y j b)⁻¹ :=
    (hL.1 (reconstruction_field _ T₀ hind) m _ _ (exists_ad_nilpotent_eigenvector_of_row_pairings b) (exists_ad_nilpotent_eigenvector_of_row_pairings b)).2.2.2.1
  rw [div_eq_mul_inv]
  exact alg_of_size_iterate_succ (k := 1) (hL.1 (reconstruction_field _ T₀ hind) (G m) _ _ (alg_111 (exists_ad_nilpotent_eigenvector_of_row_pairings l) (prime_power_window_bounds_1 hG m)) hinv).2.1

private theorem theta_product_size_bound_1 {G : ℕ → ℕ} (hL : Pol_100.EquivariantRadialContraction G) (hG : Num_100 G)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => theta_coordinate_products θ lam y t) {m : ℕ}
    (log_height_le_of_size_bound : ∀ i, Alg_102 m (fun t : T₀ => theta_coordinate_products θ lam y t) (theta_coordinate_products θ lam y i)) (j : Fin N) (b l : Fin (S.r + 1))
    (ε : Fin 2) : Alg_102 (G^[4] m) (enumerated_generator (theta_coordinate_products θ lam y) T₀) (thr_101 S θ lam y j b l ε) := by
  have hq := theta_product_size_bound S θ lam y hL hG T₀ hind log_height_le_of_size_bound j b l
  have hε : Alg_102 (G^[3] m) (enumerated_generator (theta_coordinate_products θ lam y) T₀) (((ε : ℕ) : ℤ) : gen (theta_coordinate_products θ lam y)) :=
    alg_of_size_iterate_succ ((hL.1 (reconstruction_field _ T₀ hind) (G^[2] m) _ _ hq hq).2.2.2.2.2 _
      (by rw [Int.natAbs_natCast]; exact (Nat.le_of_lt_succ ε.isLt).trans Nat.one_le_two_pow))
  have h : Alg_102 (G^[4] m) (enumerated_generator (theta_coordinate_products θ lam y) T₀)
      (exi_109 S θ lam y j l / exi_109 S θ lam y j b + (((ε : ℕ) : ℤ) : gen (theta_coordinate_products θ lam y))) :=
    alg_of_size_iterate_succ (hL.1 (reconstruction_field _ T₀ hind) (G^[3] m) _ _ (alg_111 hq (prime_power_window_bounds_1 hG _)) hε).1
  rw [Int.cast_natCast] at h
  exact h

private theorem independent_coordinate_size_of_contraction {G : ℕ → ℕ} (hL : Pol_100.EquivariantRadialContraction G) (hG : Num_100 G) {g : ℕ} (hS : S.homogeneous_chart_data g θ)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => theta_coordinate_products θ lam y t) {m : ℕ} (hgm : g ≤ m)
    (log_height_le_of_size_bound : ∀ i, Alg_102 m (fun t : T₀ => theta_coordinate_products θ lam y t) (theta_coordinate_products θ lam y i)) (j : Fin N) (b : Fin (S.r + 1))
    (i : Fin p) (l : Fin (S.r + 1)) :
    Alg_102 (G^[3] m) (enumerated_generator (theta_coordinate_products θ lam y) T₀) (theta_product_generator_2 S θ lam y hθ j b i l) := by
  classical
  obtain ⟨_, hD, -⟩ := hS
  choose q hqb h_loc_5649 using fun a => hD.2.2.2.2.2.2.2 a b l
  have h_le_6218 : S.ω.g ≤ g := hD.2.2.2.2.2.1
  let κ := Fin S.ω.g ⊕ Option (Fin (S.r + 1))
  let w : κ → gen (theta_coordinate_products θ lam y) := Sum.elim (fun a => theta_product_generator_1 S θ lam y (i, a))
    fun o => o.elim (theta_product_generator S θ lam y hθ) fun l' => exi_109 S θ lam y j l' / exi_109 S θ lam y j b
  let P : MvPolynomial κ ℤ := ∑ a, X (Sum.inl a) * rename Sum.inr (q a)
  have h_loc_5629 : ∀ a ∈ (Finset.univ : Finset (Fin S.ω.g)), Bounded_1 (1 + g) (X (Sum.inl a) * rename Sum.inr (q a) :
      MvPolynomial κ ℤ) := fun a _ =>
    (bombieri_lang_height_conjecture_holds_1 κ κ 1 g (X (Sum.inl a)) (rename Sum.inr (q a))).2.2.2.2.2.2.1
      ((bombieri_lang_height_conjecture_holds_1 κ κ 1 1 0 0).2.2.1 _)
      ((bombieri_lang_height_conjecture_holds_1 (Option (Fin (S.r + 1))) κ g g (q a) 0).2.2.2.2.2.2.2.2.2.1 (hqb a) _)
  have hP0 : Bounded_1 (1 + g + S.ω.g) P := by
    simpa using ((bombieri_lang_height_conjecture_holds_1 κ (Fin S.ω.g) (1 + g) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ h_loc_5629).1
  have h_loc_6888 : 1 + g + S.ω.g ≤ G^[2] m :=
    (by omega : 1 + g + S.ω.g ≤ 2 * m + 1).trans ((two_mul_add_one_le_prime_window hG m).trans (prime_power_window_bounds_1 hG _))
  have hP : Bounded_1 (G^[2] m) P := (bombieri_lang_height_conjecture_holds_1 κ κ _ _ P 0).1 h_loc_6888 hP0
  have bounded_field_representation_one : Bounded_1 (G^[2] m) (1 : MvPolynomial κ ℤ) := by
    simpa using (bombieri_lang_height_conjecture_holds_1 κ κ (G^[2] m) 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have par_101 : m ≤ G^[2] m := le_iterate_of_growth hG 2 m
  have hw : ∀ v, Alg_102 (G^[2] m) (enumerated_generator (theta_coordinate_products θ lam y) T₀) (w v) := by
    rintro (a | _ | l')
    · exact alg_of_size_enumerated _ T₀ par_101 (some (.inl (i, a))) (log_height_le_of_size_bound _)
    · exact alg_of_size_enumerated _ T₀ par_101 none (log_height_le_of_size_bound _)
    · exact theta_product_size_bound S θ lam y hL hG T₀ hind log_height_le_of_size_bound j b l'
  have h_loc_2631 : aeval w P = theta_product_generator_2 S θ lam y hθ j b i l := by
    apply Subtype.ext
    rw [place_aeval]
    simp only [P, map_sum, map_mul, aeval_X, aeval_rename]
    change _ = ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m) / y (j, b)) (S.ω.c a b l)
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← h_loc_5649 a, aeval_specialise]
    refine congrArg₂ (· * ·) rfl (congrArg (fun f => aeval f (q a)) (funext fun o => ?_))
    cases o <;> simp [w, theta_product_generator, exi_109]
  exact alg_of_size_iterate_succ ((hL.2.1 (reconstruction_field _ T₀ hind) (G^[2] m) κ).1 w _ hw ⟨P, 1, hP, bounded_field_representation_one, by simp, by rw [map_one]; exact (one_mul _).trans h_loc_2631.symm⟩)

end IntermediateFieldPolynomials_4

open Classical IntermediateFieldPolynomials_4 in
theorem homogeneous_size_bound_of_contraction {G : ℕ → ℕ} (hL : Pol_100.EquivariantRadialContraction G) (hG : Num_100 G) (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k)
    (hS : S.homogeneous_chart_data g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (C : Type) [Field C] [CharZero C]
    [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] (N p : ℕ) (n : Fin N → ℕ)
    (o : Fin N → Fin (S.r + 1)) (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E)
    (homogeneous_pred : ∀ i, Exceptional_1 g fun _ : Unit => lam i)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.projective_chart_condition_1 (o j) (fun l => y (j, l))) (m : ℕ) (hgm : g ≤ m)
    (hcard : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 2 ≤ m)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => theta_coordinate_products θ lam y t)
    (log_height_le_of_size_bound : ∀ i, Alg_102 m (fun t : T₀ => theta_coordinate_products θ lam y t) (theta_coordinate_products θ lam y i))
    (aev_100 : Basis (Fin T₀.card) (gen (theta_coordinate_products θ lam y)) (Derivation ℚ (gen (theta_coordinate_products θ lam y)) (gen (theta_coordinate_products θ lam y))))
    (h_loc_16134 : GeometricAuxiliaryHypotheses.admissible_multi_index (pair_of_derivation_basis (theta_coordinate_products θ lam y) aev_100) (height_index_map T₀)) :
    (frames S θ lam y aev_100).card ≤ G^[20] m ∧
      (∀ β ∈ frames S θ lam y aev_100, ∀ i, Quo_100 2 (pair_of_derivation_basis (theta_coordinate_products θ lam y) aev_100).x (β i)) ∧
      Field.subgroup_growth_condition (G^[20] m) ((pair_of_derivation_basis (theta_coordinate_products θ lam y) aev_100).x ∘ height_index_map T₀) (specialization_at_marked_point S θ lam y hθ n aev_100) := by
  have hc := hcard
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hc
  have hm : 2 ≤ m := by omega
  have hr : S.r + 1 ≤ m := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1.trans hgm
  have hT : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by omega)
  have log_size_le : N * (S.r + 1) ≤ m := by omega
  have hpg : p * S.ω.g ≤ m := by omega
  have thr_100 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  have h_loc_2018 : m * m * 2 ≤ m ^ 3 := by nlinarith
  have h_loc_3638 : (derivation_minor_term S θ lam y).card ≤ m ^ 3 := by
    unfold derivation_minor_term
    refine Finset.card_image_le.trans ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    calc N * ((S.r + 1) * ((S.r + 1) * 2)) = N * (S.r + 1) * (S.r + 1) * 2 := by ring
      _ ≤ m * m * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul log_size_le hr)
      _ ≤ m ^ 3 := h_loc_2018
  have hframes : (frames S θ lam y aev_100).card ≤ (m ^ 3) ^ m := by
    unfold frames
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (Nat.pow_le_pow_left h_loc_3638 _).trans (Nat.pow_le_pow_right (by positivity) hT)
  have h_le_6587 : ∀ k ≤ 20, G^[k] m ≤ G^[20] m := fun k hk => iterate_le_size_add_mul hG hk m
  have hx : (pair_of_derivation_basis (theta_coordinate_products θ lam y) aev_100).x ∘ height_index_map T₀ = enumerated_generator (theta_coordinate_products θ lam y) T₀ :=
    funext (indexed_value_eq_enumerated_generator _ T₀ fun t => hind.ne_zero t)
  have hmem : ∀ β ∈ frames S θ lam y aev_100, ∀ i, ∃ j b l ε, thr_101 S θ lam y j b l ε = β i := by
    intro β hβ i
    unfold frames at hβ
    have h := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hβ).1 i
    unfold derivation_minor_term at h
    obtain ⟨q, -, hq⟩ := mem_finset_image_iff.1 h
    exact ⟨_, _, _, _, hq⟩
  refine ⟨(period_series_relation hG hm (by linarith [hframes])).trans (h_le_6587 2 (by norm_num)), fun β hβ i => ?_, ?_, ?_⟩
  · obtain ⟨j, b, l, ε, h⟩ := hmem β hβ i
    rw [← h]
    exact quotient_size_coordinate_ratio S θ lam y j b l ε
  · refine (period_series_relation hG hm ?_).trans (h_le_6587 2 (by norm_num))
    unfold specialization_at_marked_point
    refine (card_union_insert_le_sum _ _ _ _ _ _).trans (le_trans (b := m ^ 3 + m ^ 3 + m + 1 + m + (m ^ 3) ^ m) ?_ ?_)
    · refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h_loc_3638 ?_)
        ((card_image_le_1 _ _).trans ?_)) 1) ((card_image_le_1 _ _).trans ?_)) ((card_image_le_1 _ _).trans hframes)
      · by_cases hg0 : S.ω.g = 0
        · haveI : IsEmpty (Fin S.ω.g) := ⟨fun a => by have := a.isLt; omega⟩
          refine (Finset.card_le_one.2 fun a ha b hb => ?_).trans (by omega)
          obtain ⟨q, -, rfl⟩ := mem_finset_image_iff.1 ha
          obtain ⟨q', -, rfl⟩ := mem_finset_image_iff.1 hb
          apply Subtype.ext
          simp [theta_product_generator_2]
        · have hp : p ≤ m := (Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hg0)).trans hpg
          refine (card_image_le_1 _ _).trans ?_
          simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
          calc N * ((S.r + 1) * (p * (S.r + 1))) = N * (S.r + 1) * (S.r + 1) * p := by ring
            _ ≤ m * m * m := Nat.mul_le_mul (Nat.mul_le_mul log_size_le hr) hp
            _ = m ^ 3 := by ring
      · rw [Finset.card_univ, Fintype.card_fin]
        exact (Nat.le_mul_of_pos_right N (Nat.succ_pos _)).trans log_size_le
      · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        exact hpg
    · have h1 : 1 ≤ m ^ 3 := by omega
      linarith
  · rw [hx]
    intro v wed_100
    unfold specialization_at_marked_point at wed_100
    rcases mem_finset_union_iff.1 wed_100 with wed_100 | wed_100
    swap
    · obtain ⟨β, hβ, rfl⟩ := mem_finset_image_iff.1 wed_100
      refine alg_111 (derivation_basis_consequence hL hG _ T₀ hind aev_100 h_loc_16134 hcard β fun i => ?_) (h_le_6587 7 (by norm_num))
      obtain ⟨j, b, l, ε, h⟩ := hmem β hβ i
      rw [← h]
      exact theta_product_size_bound_1 S θ lam y hL hG T₀ hind log_height_le_of_size_bound j b l ε
    rcases mem_finset_union_iff.1 wed_100 with wed_100 | wed_100
    swap
    · obtain ⟨ia, -, rfl⟩ := mem_finset_image_iff.1 wed_100
      exact alg_of_size_enumerated _ T₀ (le_iterate_of_growth hG 20 m) (some (.inl ia)) (log_height_le_of_size_bound _)
    rcases mem_finset_union_iff.1 wed_100 with wed_100 | wed_100
    swap
    · obtain rfl := Finset.mem_singleton.1 wed_100
      exact alg_of_size_enumerated _ T₀ (le_iterate_of_growth hG 20 m) none (log_height_le_of_size_bound none)
    rcases mem_finset_union_iff.1 wed_100 with wed_100 | wed_100
    swap
    · obtain ⟨j, -, rfl⟩ := mem_finset_image_iff.1 wed_100
      have h1 : Alg_102 m (enumerated_generator (theta_coordinate_products θ lam y) T₀) 1 := alg_103 _ hm
      have hn : Alg_102 (G^[1] m) (enumerated_generator (theta_coordinate_products θ lam y) T₀) (((n j : ℕ) : ℤ) : gen (theta_coordinate_products θ lam y)) :=
        alg_of_size_iterate_succ (k := 0) ((hL.1 (reconstruction_field _ T₀ hind) m _ _ h1 h1).2.2.2.2.2 _ (by
          rw [Int.natAbs_natCast]
          exact ((hy j).2.1.trans hgm).trans (Nat.lt_two_pow_self (n := m)).le))
      have h := alg_of_size_iterate_succ (k := 1) (hL.1 (reconstruction_field _ T₀ hind) (G^[1] m) _ _ hn hn).2.2.2.1
      rw [Int.cast_natCast] at h
      exact alg_111 h (h_le_6587 2 (by norm_num))
    rcases mem_finset_union_iff.1 wed_100 with wed_100 | wed_100
    · unfold derivation_minor_term at wed_100
      obtain ⟨q, -, rfl⟩ := mem_finset_image_iff.1 wed_100
      exact alg_111 (theta_product_size_bound_1 S θ lam y hL hG T₀ hind log_height_le_of_size_bound _ _ _ _) (h_le_6587 4 (by norm_num))
    · obtain ⟨q, -, rfl⟩ := mem_finset_image_iff.1 wed_100
      exact alg_111 (independent_coordinate_size_of_contraction S θ lam y hL hG hS hθ T₀ hind hgm log_height_le_of_size_bound _ _ _ _) (h_le_6587 3 (by norm_num))

end Corollaries_1.LogCotangent_1.number_field_valuation_condition_17
