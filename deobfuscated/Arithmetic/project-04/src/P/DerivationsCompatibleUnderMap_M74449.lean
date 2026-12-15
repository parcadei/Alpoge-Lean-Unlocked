module

public import P.ExistsSectionDerivativeMatrix_M69096

@[expose] public section

noncomputable section

namespace w_arith.MonotoneChainCompleteness

open IsLocalRing

namespace local_degree_bound_1

theorem map_iterated_derivation {A B ι κ : Type} [CommRing A] [CommRing B] (φ : A →+* B) (d : ι → Derivation ℤ A A)
    (δ : ι → Derivation ℤ B B) (hδ : ∀ l a, δ l (φ a) = φ (d l a)) (c : κ → ι) (L : List κ) (h : A) :
    φ (apply_derivation_list d (L.map c) h) = apply_derivation_list (δ ∘ c) L (φ h) := by
  induction L with
  | nil => simp [apply_derivation_list]
  | cons i L ih =>
    simp only [apply_derivation_list, List.map_cons, List.foldr_cons, Function.comp_apply] at ih ⊢
    rw [← ih, hδ]

theorem derivations_compatible_under_map {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (φ : A →+* B) (d : Fin n → Derivation ℤ A A)
    (δ : Fin n → Derivation ℤ B B) (hδ : ∀ l a, δ l (φ a) = φ (d l a)) (p : Fin n → A) :
    φ (exists_section_derivative_matrix d p) = exists_section_derivative_matrix δ fun i => φ (p i) := by
  simp only [exists_section_derivative_matrix, RingHom.map_det]
  congr 1
  ext i j
  simp [hδ]

def split_two_coordinates_equiv {r n : ℕ} (l : Fin r ↪ Fin n) : Fin r ⊕ {i // i ∉ Set.range l} ≃ Fin n :=
  haveI := Classical.decPred (· ∈ Set.range l)
  (Equiv.sumCongr (Equiv.ofInjective l l.injective) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range l))

@[simp] theorem split_equiv_left {r n : ℕ} (l : Fin r ↪ Fin n) (m : Fin r) : split_two_coordinates_equiv l (Sum.inl m) = l m := by
  simp [split_two_coordinates_equiv]

@[simp] theorem split_equiv_right {r n : ℕ} (l : Fin r ↪ Fin n) (c : {i // i ∉ Set.range l}) :
    split_two_coordinates_equiv l (Sum.inr c) = c.1 := by
  simp [split_two_coordinates_equiv]

theorem jacobian_of_coordinate_extension {B : Type} [CommRing B] {r n : ℕ} (l : Fin r ↪ Fin n) (δ : Fin n → Derivation ℤ B B)
    (u : Fin n → B) (g : Fin r → B) (hu : ∀ m, u (l m) = g m)
    (hw : ∀ i, i ∉ Set.range l → ∀ j, δ j (u i) = if i = j then 1 else 0) : exists_section_derivative_matrix δ u = exists_section_derivative_matrix (δ ∘ l) g := by
  unfold exists_section_derivative_matrix
  rw [← Matrix.det_submatrix_equiv_self (split_two_coordinates_equiv l)]
  have h_loc_3813 : (Matrix.of fun i j => δ j (u i)).submatrix (split_two_coordinates_equiv l) (split_two_coordinates_equiv l) =
      Matrix.fromBlocks (Matrix.of fun m m' => (δ ∘ l) m' (g m)) (Matrix.of fun m c => δ c.1 (g m)) 0 1 := by
    ext (s | s) (t | t)
    · simp [hu]
    · simp [hu]
    · have eva_108 : s.1 ≠ l t := fun h => s.2 ⟨t, h.symm⟩
      simp [hw s.1 s.2, eva_108]
    · simp [hw s.1 s.2, Matrix.one_apply, Subtype.ext_iff]
  rw [h_loc_3813, Matrix.det_fromBlocks_zero₂₁]
  simp

end local_degree_bound_1

open local_degree_bound_1 in
theorem local_degree_estimate_1 : local_degree_bound_1 := by
  intro hB hS hC hV hP A K _ _ _ ρ O n d y p h hdom hy hp h_loc_2086 h_le_1549 hN
  obtain ⟨R, _, _, _, _, exists_chain_preimage, eval2_smul_of_is_homogeneous, hmax, r, z, hz, h_loc_20502⟩ := hN
  let B := AdicCompletion (maximalIdeal R) R
  let _ : Algebra ℤ B := Ring.toIntAlgebra B
  let φ : A →+* B := algebraMap A B
  have hφ : ∀ a, φ a = algebraMap R B (algebraMap A R a) := fun a => IsScalarTower.algebraMap_apply A R B a
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin n → Derivation ℤ B B, ∀ l a, δ l (φ a) = φ (d l a) := by
    choose coordinate_derivations h_le_8008 using fun l => hS A R (d l)
    choose h_loc_5413 h_loc_22406 using fun l => hC R (maximalIdeal R) (coordinate_derivations l)
    exact ⟨h_loc_5413, fun l a => by rw [hφ, hφ, ← h_le_8008]; exact h_loc_22406 l _⟩
  have : Module.Flat A B := Module.Flat.trans A R B
  have : IsLocalHom φ := by
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    have h1 : algebraMap A R a ∈ maximalIdeal R :=
      hmax ▸ Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal _).2 hna)
    rw [hφ] at ha
    exact (IsLocalRing.mem_maximalIdeal _).1 h1 (isUnit_of_map_unit _ _ ha)
  obtain ⟨F, _, O', ι, ρ', hcomm, h_loc_17313, hcomap⟩ := hV A B K ρ O hdom
  have h_loc_17569 : ∀ a, ρ' (φ a) = ι (ρ a) := fun a => RingHom.congr_fun hcomm a
  have hlo_136 : Ideal.span (Set.range fun i => φ (p i)) = maximalIdeal B := by
    have h_le_1496 : Ideal.map φ (maximalIdeal A) = maximalIdeal B := by
      rw [AdicCompletion.maximalIdeal_eq_map, ← congrArg (Ideal.map (algebraMap R B)) hmax, Ideal.map_map,
        ← IsScalarTower.algebraMap_eq]
    rw [← h_le_1496, ← hp, Ideal.map_span, ← Set.range_comp]
    rfl
  have hunit : IsUnit (exists_section_derivative_matrix δ fun i => φ (p i)) := by
    have := h_loc_2086.map φ
    rwa [derivations_compatible_under_map φ d δ hδ] at this
  obtain ⟨l, hl⟩ := hP B n r δ (fun i => φ (p i)) z hlo_136 hunit hz
  let v := O'.valuation.comap ρ'
  have h_loc_6110 : Associated (φ h) (∏ i, z i) := by rw [hφ]; exact h_loc_20502
  have hv1 : ∀ a, v a ≤ 1 := fun a => (O'.valuation_le_one_iff _).2 (h_loc_17313.1 a)
  have hz' : ∀ i, v (z i) ≠ 0 ∧ v (z i) < 1 := by
    intro i
    refine ⟨?_, h_loc_17313.2 (z i) (hz.1 i)⟩
    obtain ⟨w, hw⟩ := h_loc_6110
    have height_bound_prod : ρ' (∏ i, z i) ≠ 0 := by
      rw [← hw, map_mul, h_loc_17569]
      exact mul_ne_zero ((map_ne_zero ι).2 h_le_1549) ((w.isUnit.map ρ').ne_zero)
    rw [map_prod, Finset.prod_ne_zero_iff] at height_bound_prod
    exact (Valuation.ne_zero_iff O'.valuation).2 (height_bound_prod i (Finset.mem_univ i))
  obtain ⟨iterated_ratio_closure, hlen, eva_108, hineq⟩ := hB B O'.ValueGroup v r (δ ∘ l) z (φ h) hv1 hz' hl h_loc_6110
  let u : Fin n → A := fun i => Sum.elim (fun m => apply_derivation_list d ((iterated_ratio_closure m).map l) h) (fun c => y c.1)
    ((split_two_coordinates_equiv l).symm i)
  have hul : ∀ m, u (l m) = apply_derivation_list d ((iterated_ratio_closure m).map l) h := by
    intro m
    simp only [u, ← split_equiv_left l m, Equiv.symm_apply_apply, Sum.elim_inl]
  have huc : ∀ c : {i // i ∉ Set.range l}, u c.1 = y c.1 := by
    intro c
    simp only [u, ← split_equiv_right l c, Equiv.symm_apply_apply, Sum.elim_inr]
  have blo_104 : φ (exists_section_derivative_matrix d u) = exists_section_derivative_matrix (δ ∘ l) fun m => apply_derivation_list (δ ∘ l) (iterated_ratio_closure m) (φ h) := by
    rw [derivations_compatible_under_map φ d δ hδ]
    refine jacobian_of_coordinate_extension l δ _ _ (fun m => by rw [hul, map_iterated_derivation φ d δ hδ]) ?_
    intro i hi j
    rw [show i = (⟨i, hi⟩ : {i // i ∉ Set.range l}).1 from rfl, huc, hδ, hy]
    split_ifs <;> simp
  have hrn : r ≤ n := by simpa using Fintype.card_le_of_embedding l
  refine ⟨u, fun i => ?_, fun h0 => eva_108 ?_, ?_⟩
  · rcases hs : (split_two_coordinates_equiv l).symm i with m | c
    · exact Or.inr ⟨(iterated_ratio_closure m).map l, by simpa using (hlen m).trans_le hrn, by simp [u, hs]⟩
    · exact Or.inl ⟨c.1, by simp [u, hs]⟩
  · change O'.valuation (ρ' _) = 0
    rw [← blo_104, h_loc_17569, h0, map_zero, map_zero]
  · have hequiv : (O'.valuation.comap ι).IsEquiv O.valuation :=
      Valuation.isEquiv_of_val_le_one fun x => by
        rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff,
          ValuationSubring.valuation_le_one_iff, ← hcomap, ValuationSubring.mem_comap]
    rw [← map_prod O.valuation, ← map_prod ρ, ← map_mul O.valuation, ← map_mul ρ]
    refine (hequiv _ _).1 ?_
    simp only [Valuation.comap_apply, map_mul, ← h_loc_17569, blo_104]
    change v (φ (∏ i, u i)) ≤ v (φ h) * v (exists_section_derivative_matrix (δ ∘ l) fun m => apply_derivation_list (δ ∘ l) (iterated_ratio_closure m) (φ h))
    rw [map_prod, map_prod, ← (split_two_coordinates_equiv l).prod_comp, Fintype.prod_sum_type]
    simp only [split_equiv_left, split_equiv_right, hul, huc, map_iterated_derivation φ d δ hδ]
    calc _ ≤ ∏ m, v (apply_derivation_list (δ ∘ l) (iterated_ratio_closure m) (φ h)) :=
          mul_le_of_le_one_right' (Finset.prod_le_one fun c _ => hv1 _)
      _ ≤ _ := hineq

end w_arith.MonotoneChainCompleteness
