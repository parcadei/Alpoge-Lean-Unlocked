module
public import P.GrowthDualityHypotheses_M86291
public import P.Jump_M35996
public import P.ExistsHomogeneousRelation_M12021
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open MvPolynomial w_arith.V.EffectiveForm_1

section CommonModulusApproximation_1
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem effective_form_bound_mono (h : g ≤ g') (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P 0).1 h hP

private theorem degree_coeff_bound_variable (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ 0 0 0 0).2.2.1 i

private theorem mv_polynomial_mul_bounded_add (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) : Bounded_1 (g + g') (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_pow_1 (hP : Bounded_1 g P) (k : ℕ) : Bounded_1 (k * g) (P ^ k) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g 0 P 0).2.2.2.2.2.2.2.1 hP k

private theorem bounded_pderiv_3 (hP : Bounded_1 g P) (i : σ) : Bounded_1 (2 * g) (pderiv i P) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g 0 P 0).2.2.2.2.2.2.2.2.1 hP i

private theorem bounded_rename_of_le (f : σ → τ) (hP : Bounded_1 g P) : Bounded_1 g (rename f P) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g 0 P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem bounded_sum_of_card_le_pow_two {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, Bounded_1 g (f i)) :
    Bounded_1 (g + s.card) (∑ i ∈ s, f i) :=
  ((bombieri_lang_height_conjecture_holds_1 σ ι g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem iterated_pderiv_degree_and_bound (hP : Bounded_1 g P) (ℓ : List σ) :
    Bounded_1 (2 ^ ℓ.length * g) (ℓ.foldr (fun i R => pderiv i R) P) := by
  induction ℓ with
  | nil => simpa using hP
  | cons i ℓ ih =>
    have := bounded_pderiv_3 ih i
    simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using this

end CommonModulusApproximation_1

section OneVariable
variable {θ η : Type} [DecidableEq θ] [DecidableEq η]

private theorem pderiv_inr_rename_inl (y : η) (c : MvPolynomial θ ℤ) :
    pderiv (Sum.inr y) (rename (Sum.inl : θ → θ ⊕ η) c) = 0 := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp => simp [Derivation.leibniz, hp, pderiv_X]

private theorem pderiv_eval_fresh_variable (y : η) (p : Polynomial (MvPolynomial θ ℤ)) :
    pderiv (Sum.inr y) (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) =
      (Polynomial.derivative p).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.derivative_add, Polynomial.eval₂_add]
  | monomial n c =>
    rcases n with _ | n
    · simp [pderiv_inr_rename_inl]
    · simp [Polynomial.derivative_monomial, Derivation.leibniz, Derivation.leibniz_pow, pderiv_inr_rename_inl,
        pderiv_X]
      ring

private theorem pderiv_eval_other_eq_zero {y y' : η} (h : y' ≠ y) (p : Polynomial (MvPolynomial θ ℤ)) :
    pderiv (Sum.inr y') (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, add_zero]
  | monomial n c =>
    simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_inr_rename_inl, pderiv_X, Pi.single_apply, h]

private theorem aeval_polynomial_inr {F : Type} [CommRing F] (x : θ ⊕ η → F) (y : η) (p : Polynomial (MvPolynomial θ ℤ)) :
    aeval x (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) =
      (p.map (aeval (x ∘ Sum.inl)).toRingHom).eval (x (Sum.inr y)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | monomial n c => simp [aeval_rename]

private theorem standard_monomial_map_variable {s : ℕ} (y : η) {p : Polynomial (MvPolynomial θ ℤ)} (hp : height_polynomial_bound s p) :
    Bounded_1 (3 * s + 1) (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine effective_form_bound_mono ?_ (bounded_sum_of_card_le_pow_two _ _ fun i hi => effective_form_bound_mono (g := s + i * 1) (g' := 2 * s) ?_
    (mv_polynomial_mul_bounded_add (bounded_rename_of_le Sum.inl (hp.2 i)) (bounded_pow_1 (degree_coeff_bound_variable _) i)))
  · rw [Finset.card_range]; have := hp.1; omega
  · have := Finset.mem_range.mp hi; have := hp.1; omega

end OneVariable

private theorem exists_last_vanishing_derivative {F : Type} [Field F] [CharZero F] (z : F) :
    ∀ p : Polynomial F, p ≠ 0 → p.eval z = 0 → ∃ k < p.natDegree,
      (Polynomial.derivative^[k] p).eval z = 0 ∧ (Polynomial.derivative^[k + 1] p).eval z ≠ 0 := by
  intro p
  obtain ⟨d, hd⟩ : ∃ d, p.natDegree = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    intro hp hz
    have exists_weighted_homogeneous_monic_relation : p.natDegree ≠ 0 := by
      intro h
      rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.eval_C] at hz
      exact hp (by rw [Polynomial.eq_C_of_natDegree_eq_zero h, hz, map_zero])
    by_cases h0 : (Polynomial.derivative p).eval z = 0
    · have eva_108 : Polynomial.derivative p ≠ 0 :=
        fun h => exists_weighted_homogeneous_monic_relation (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
      have hlt : (Polynomial.derivative p).natDegree < d := hd ▸ Polynomial.natDegree_derivative_lt exists_weighted_homogeneous_monic_relation
      obtain ⟨k, hk, h1, h2⟩ := ih _ hlt _ rfl eva_108 h0
      exact ⟨k + 1, by omega, by rwa [Function.iterate_succ_apply],
        by rwa [Function.iterate_succ_apply]⟩
    · exact ⟨0, Nat.pos_of_ne_zero exists_weighted_homogeneous_monic_relation, hz, h0⟩

private theorem exists_bounded_monic_relations {θ η F : Type} [Fintype θ] [Fintype η] [DecidableEq θ] [DecidableEq η]
    [Field F] [CharZero F] (I : Ideal (MvPolynomial (θ ⊕ η) ℤ)) (s : ℕ)
    (hI : ∀ y, ∃ q : Polynomial (MvPolynomial θ ℤ), q.Monic ∧ height_polynomial_bound s q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ I)
    (x : θ ⊕ η → F) (hx : ∀ G ∈ I, aeval x G = 0) :
    ∃ ρ : θ ⊕ η → MvPolynomial (θ ⊕ η) ℤ, (∀ i, Bounded_1 (2 ^ s * (3 * s + 1)) (ρ i)) ∧
      polynomial_coordinate_family_condition (Finset.univ.filter fun t => t.isLeft) ρ x := by
  choose q h_monic_17 hq h_mem_1049 using hI
  have root : ∀ y, ∃ k ≤ s, aeval x ((Polynomial.derivative^[k] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) = 0 ∧
      aeval x ((Polynomial.derivative^[k + 1] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) ≠ 0 := by
    intro y
    have hz : ((q y).map (aeval (x ∘ Sum.inl)).toRingHom).eval (x (Sum.inr y)) = 0 := by
      rw [← aeval_polynomial_inr]; exact hx _ (h_mem_1049 y)
    obtain ⟨k, hk, h0, h1⟩ := exists_last_vanishing_derivative (x (Sum.inr y)) _ ((h_monic_17 y).map _).ne_zero hz
    refine ⟨k, (hk.le.trans Polynomial.natDegree_map_le).trans (hq y).1, ?_, ?_⟩
    · rw [aeval_polynomial_inr, ← Polynomial.iterate_derivative_map]; exact h0
    · rw [aeval_polynomial_inr, ← Polynomial.iterate_derivative_map]; exact h1
  choose k galois_compatibility_of_surjective_hom matrix_comparison_of_local_data val_151 using root
  have h_loc_11490 : ∀ y j, (Polynomial.derivative^[j] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) =
      (pderiv (Sum.inr y))^[j] ((q y).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) := by
    intro y j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, pderiv_eval_fresh_variable]
  have hbound : ∀ y j, Bounded_1 (2 ^ j * (3 * s + 1)) ((pderiv (Sum.inr y))^[j] ((q y).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)))) := by
    intro y j
    induction j with
    | zero => simpa using standard_monomial_map_variable y (hq y)
    | succ j ih =>
      rw [Function.iterate_succ_apply', pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
      exact bounded_pderiv_3 ih _
  refine ⟨Sum.elim (fun _ => 0) fun y => (Polynomial.derivative^[k y] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)), ?_, ?_, ?_⟩
  · rintro (a | y)
    · exact (bombieri_lang_height_conjecture_holds_1 (θ ⊕ η) (θ ⊕ η) (2 ^ s * (3 * s + 1)) 0 0 0).2.1
    · simp only [Sum.elim_inr]
      rw [h_loc_11490]
      exact effective_form_bound_mono (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (galois_compatibility_of_surjective_hom y))) (hbound y (k y))
  · rintro (a | y) hi
    · simp at hi
    · exact matrix_comparison_of_local_data y
  · intro v wed_100 hsum
    funext i
    rcases i with a | y
    · exact wed_100 _ (by simp)
    · have h := hsum (Sum.inr y) (by simp)
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun a _ => by rw [wed_100 (Sum.inl a) (by simp), zero_mul]),
        zero_add, Finset.sum_eq_single y (fun y' _ hy' => by
          simp only [Sum.elim_inr]; rw [pderiv_eval_other_eq_zero hy', map_zero, mul_zero]) (by simp)] at h
      simp only [Sum.elim_inr] at h
      rw [pderiv_eval_fresh_variable, ← Function.iterate_succ_apply' Polynomial.derivative] at h
      exact (mul_eq_zero.mp h).resolve_right (val_151 y)

private theorem aeval_ne_zero_of_is_empty {σ F : Type} [IsEmpty σ] [CommRing F] [CharZero F] (t : σ → F)
    {H : MvPolynomial σ ℤ} (hH : H ≠ 0) : aeval t H ≠ 0 := by
  have e : (aeval t : MvPolynomial σ ℤ →ₐ[ℤ] F) = (Algebra.ofId ℤ F).comp (isEmptyAlgEquiv ℤ σ).toAlgHom :=
    MvPolynomial.algHom_ext fun i => isEmptyElim i
  intro h
  have h2 : algebraMap ℤ F (isEmptyAlgEquiv ℤ σ H) = 0 := (DFunLike.congr_fun e H).symm.trans h
  have h3 : isEmptyAlgEquiv ℤ σ H = 0 := (algebraMap ℤ F).injective_int (h2.trans (map_zero _).symm)
  exact hH ((isEmptyAlgEquiv ℤ σ).injective (h3.trans (map_zero _).symm))

private theorem ten_variable_degree_induction {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] {G : ℕ → ℕ}
    (hG : Num_100 G) (x : ι → F) (left : ι → Prop) (Q : ℕ → Prop) (hQ : ∀ b b', b ≤ b' → Q b → Q b') (s : ℕ)
    (step : ∀ s', s ≤ s' → ∀ (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ), (∀ t ∈ T, left t) →
      (∀ i, Bounded_1 s' (ρ i)) → polynomial_coordinate_family_condition T ρ x → Exceptional_1 (G s') (fun t : T => x t) ∨ Q (G s')) :
    ∀ (k : ℕ) (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) (b : ℕ), (∀ t ∈ T, left t) → T.card ≤ k → s ≤ b →
      (∀ i, Bounded_1 b (ρ i)) → polynomial_coordinate_family_condition T ρ x → Q (G ((G^[99])^[k] b)) := by
  intro k
  induction k with
  | zero =>
    intro T ρ b hl hk hb hρ hx
    rcases step b hb T ρ hl hρ hx with ⟨H, h_ne_zero_173, -, hH⟩ | hQb
    · obtain rfl : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
      haveI : IsEmpty (∅ : Finset ι) := Finset.isEmpty_coe_sort.mpr rfl
      exact absurd hH (aeval_ne_zero_of_is_empty _ h_ne_zero_173)
    · exact hQb
  | succ k ih =>
    intro T ρ b hl hk hb hρ hx
    rcases step b hb T ρ hl hρ hx with ⟨H, h_ne_zero_173, h_loc_24104, hH⟩ | hQb
    · have is_unit_of_matrix_base_change : map (algebraMap ℤ F) H ≠ 0 := fun h =>
        h_ne_zero_173 (MvPolynomial.map_injective _ (algebraMap ℤ F).injective_int (h.trans (map_zero _).symm))
      obtain ⟨ℓ, j, hℓ, hx'⟩ := w_arith.V.EffectiveForm_1.polynomial_relation_condition_1.mat_100 ι ℤ F T ρ x H hx is_unit_of_matrix_base_change hH
      have hb' : b ≤ G^[99] b := hG.le_iterate_of_growth 99 b
      have hnew : Bounded_1 (G^[99] b) (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) H)) := by
        refine bounded_rename_of_le _ (effective_form_bound_mono ?_ (iterated_pderiv_degree_and_bound h_loc_24104 ℓ))
        have h1 : G b ≤ G^[1] b := le_rfl
        have h2 : 2 ^ ℓ.length ≤ G^[2] b :=
          (Nat.pow_le_pow_right two_pos (hℓ.trans h_loc_24104.1)).trans (hG.two_pow_succ_le_of_scale_separation h1)
        exact (hG.mat_101 h2 (hG.up h1 (by norm_num))).trans (hG.iterate_le_size_add_mul (by norm_num) le_rfl)
      have := ih (T.erase j) _ (G^[99] b) (fun t ht => hl t (Finset.mem_of_mem_erase ht))
        (by rw [Finset.card_erase_of_mem j.2]; omega) (hb.trans hb')
        (fun i => by
          by_cases hij : i = j
          · rw [hij, Function.update_self]; exact hnew
          · rw [Function.update_of_ne hij]; exact effective_form_bound_mono hb' (hρ i)) hx'
      rwa [Function.iterate_succ_apply]
    · refine hQ _ _ (hG.1 ?_) hQb
      rw [← Function.iterate_mul]
      exact hG.le_iterate_of_growth _ b

public theorem intermediate_field_condition_holds : real_log_bound_of_vojta_and_ratio_bounds := by
  intro G G' blo_104 exists_square_parameter_configuration s g n b 𝒞 𝓗 L L' _ _ _ _ _ y x a₀ E₀ log_height_le_of_size_bound h_loc_23921 admissible_forms_criterion hcol hlo_168
  classical
  have hG := blo_104.1
  have st := exists_square_parameter_configuration s g n b 𝒞 𝓗 L L' y x a₀ E₀ log_height_le_of_size_bound h_loc_23921 admissible_forms_criterion hcol hlo_168
  obtain ⟨ρ, hρ, hx⟩ := exists_bounded_monic_relations 𝒞.I s log_height_le_of_size_bound.integral x hlo_168.isOpen.1
  have hcard : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ s := by have := log_height_le_of_size_bound.deg_101; omega
  have hQ : ∀ C C' : ℕ, C ≤ C' → rooted_direction_relation g n C y → rooted_direction_relation g n C' y := fun C C' h hC => by
    unfold rooted_direction_relation at *
    have : (C : ℝ) ≤ C' := by exact_mod_cast h
    linarith
  have key := ten_variable_degree_induction hG x (fun t => t.isLeft = true) (fun C => rooted_direction_relation g n C y) hQ s
    (fun s' hs' T ρ hl hρ hx => st s' hs' T ρ hl hρ hx) (Fintype.card (𝒞.θ ⊕ 𝒞.η)) _ ρ
    (2 ^ s * (3 * s + 1) + s) (fun t ht => (Finset.mem_filter.mp ht).2) (Finset.card_le_univ _)
    (Nat.le_add_left _ _) (fun i => effective_form_bound_mono (Nat.le_add_right _ _) (hρ i)) hx
  refine hQ _ _ ?_ key
  have h0 : 2 ^ s * (3 * s + 1) + s ≤ G^[99] s := by
    have a3 : s + 3 ≤ G^[3] s := hG.add_le_iterate_succ_of_le_iterate_2 3 s
    have matrix_submodule_bound_combined : 3 ≤ G^[3] s := by omega
    have number_field_polynomial_data_2 : 3 * (s + 3) ≤ G^[4] s := hG.mat_101 matrix_submodule_bound_combined a3
    have p1 : 2 ^ s ≤ G^[1] s := hG.two_pow_succ_le_of_scale_separation (i := 0) le_rfl
    have closed_pair_orbit_bound : 2 ^ s * (3 * s + 1) ≤ G^[5] s :=
      (Nat.mul_le_mul_left _ (by omega : 3 * s + 1 ≤ 3 * (s + 3))).trans
        (hG.mat_101 (hG.up p1 (by norm_num)) number_field_polynomial_data_2)
    exact hG.up (hG.lev_100 closed_pair_orbit_bound (hG.le_iterate_of_growth 5 s)) (by norm_num)
  have hrec := hG.iterate_le_jump_1 (b := s) (n := Fintype.card (𝒞.θ ⊕ 𝒞.η))
    (x := fun j => (G^[99])^[j] (2 ^ s * (3 * s + 1) + s)) (hcard.trans (hG.le_iterate_of_growth 97 s)) h0
    (fun j _ => (Function.iterate_succ_apply' _ _ _).le)
  exact (hG.iterate_le_size_add_mul (i := 1) (j := 99) (by norm_num) le_rfl).trans (hrec.trans (blo_104.2 s))

end w_arith.AbelianHeights_1.GradedOperatorExpansion
