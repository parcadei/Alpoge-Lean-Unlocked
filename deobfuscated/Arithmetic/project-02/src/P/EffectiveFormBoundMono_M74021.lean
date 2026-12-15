module

public import P.UniformDegreeOfWeightCutoutAndLift_M87733
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.Core
open AbcStatement_1 NumberField Height MvPolynomial w_arith.V w_arith.V.EffectiveForm_1

namespace uniform_degree_of_weight_cutout_and_lift

def iterated_polynomial_size {τ : Type} (P : MvPolynomial τ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

lemma polynomial_size_eq_sum_of_support_subset {τ : Type} (P : MvPolynomial τ ℤ) {s : Finset (τ →₀ ℕ)} (h : P.support ⊆ s) :
    iterated_polynomial_size P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.1 ha]

lemma nested_polynomial_size_add_le {τ : Type} (P Q : MvPolynomial τ ℤ) : iterated_polynomial_size (P + Q) ≤ iterated_polynomial_size P + iterated_polynomial_size Q := by
  classical
  rw [polynomial_size_eq_sum_of_support_subset (P + Q) support_add, polynomial_size_eq_sum_of_support_subset P Finset.subset_union_left,
    polynomial_size_eq_sum_of_support_subset Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

lemma polynomial_size_sum_le_1 {τ ι : Type} (s : Finset ι) (f : ι → MvPolynomial τ ℤ) :
    iterated_polynomial_size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, iterated_polynomial_size (f i) :=
  Finset.le_sum_of_subadditive iterated_polynomial_size (by simp [iterated_polynomial_size]) nested_polynomial_size_add_le s f

lemma polynomial_size_monomial_le_1 {τ : Type} (s : τ →₀ ℕ) (a : ℤ) : iterated_polynomial_size (monomial s a) ≤ a.natAbs := by
  classical
  unfold iterated_polynomial_size
  rw [support_monomial]
  split_ifs with h <;> simp [h]

lemma effective_form_bound_mono {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (hg : g ≤ g') (h : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

lemma bounded_rename_of_le {τ υ : Type} {g : ℕ} {P : MvPolynomial τ ℤ} {f : τ → υ} (hf : Function.Injective f)
    (h : Bounded_1 g P) : Bounded_1 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

lemma bounded_zero_1 {τ : Type} (g : ℕ) : Bounded_1 g (0 : MvPolynomial τ ℤ) := ⟨by simp, by simp⟩

lemma exponent_sum_mono {τ : Type} {e m : τ →₀ ℕ} (h : e ≤ m) : (e.sum fun _ x => x) ≤ m.sum fun _ x => x := by
  have := Finsupp.sum_add_index' (f := e) (g := m - e) (h := fun _ x => x) (fun _ => rfl) (fun _ _ _ => rfl)
  rw [add_tsub_cancel_of_le h] at this
  omega

def iterated_monomial_derivative {τ : Type} : List τ → (τ →₀ ℕ) → (τ →₀ ℕ) × ℕ
  | [], d => (d, 1)
  | i :: ℓ, d => ((iterated_monomial_derivative ℓ d).1 - Finsupp.single i 1, (iterated_monomial_derivative ℓ d).2 * (iterated_monomial_derivative ℓ d).1 i)

lemma iterated_pderiv_monomial {τ R : Type} [CommSemiring R] (ℓ : List τ) (d : τ →₀ ℕ) (a : R) :
    ℓ.foldr (fun i P => pderiv i P) (monomial d a) = monomial (iterated_monomial_derivative ℓ d).1 (a * ((iterated_monomial_derivative ℓ d).2 : R)) := by
  induction ℓ with
  | nil => simp [iterated_monomial_derivative]
  | cons i ℓ ih => rw [List.foldr_cons, ih, pderiv_monomial]; simp [iterated_monomial_derivative, mul_assoc]

lemma finsupp_list_remainder_le {τ : Type} (ℓ : List τ) (d : τ →₀ ℕ) : (iterated_monomial_derivative ℓ d).1 ≤ d := by
  induction ℓ with
  | nil => exact le_rfl
  | cons i ℓ ih => exact tsub_le_self.trans ih

lemma iterated_derivative_factor_le_pow {τ : Type} {g : ℕ} (ℓ : List τ) {d : τ →₀ ℕ} (hd : ∀ i, d i ≤ g) :
    (iterated_monomial_derivative ℓ d).2 ≤ (g + 1) ^ ℓ.length := by
  induction ℓ with
  | nil => simp [iterated_monomial_derivative]
  | cons i ℓ ih =>
    rw [List.length_cons, pow_succ]
    exact Nat.mul_le_mul ih ((finsupp_list_remainder_le ℓ d i).trans ((hd i).trans (Nat.le_succ g)))

lemma iterated_pderiv_sum {τ ι R : Type} [CommSemiring R] (ℓ : List τ) (s : Finset ι) (f : ι → MvPolynomial τ R) :
    ℓ.foldr (fun i P => pderiv i P) (∑ m ∈ s, f m) = ∑ m ∈ s, ℓ.foldr (fun i P => pderiv i P) (f m) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons, ih, map_sum]

def universal_support_polynomial {σ F : Type} [Field F] (γ : Type) {T : Finset σ} (H₀ : MvPolynomial T F) (ℓ : List T) :
    MvPolynomial ((γ ⊕ H₀.support) ⊕ σ) ℤ :=
  ∑ m : H₀.support, X (Sum.inl (Sum.inr m)) *
    rename (Sum.inr ∘ Subtype.val) (monomial (iterated_monomial_derivative ℓ m.1).1 ((iterated_monomial_derivative ℓ m.1).2 : ℤ))

lemma eval_encoded_polynomial_eq_rename {σ F γ : Type} [Field F] {T : Finset σ} (H₀ : MvPolynomial T F) (ℓ : List T) (c : γ → F) :
    aeval (Sum.elim (fun k => C (Sum.elim c (fun m : H₀.support => H₀.coeff m.1) k)) X) (universal_support_polynomial γ H₀ ℓ) =
      (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) H₀) : MvPolynomial σ F) := by
  conv_rhs => rw [as_sum H₀, iterated_pderiv_sum, map_sum, ← Finset.sum_coe_sort H₀.support]
  unfold universal_support_polynomial
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [iterated_pderiv_monomial, map_mul, aeval_X, aeval_rename]
  simp [monomial_eq, mul_assoc]

lemma uni_113 {σ F : Type} [Field F] {T : Finset σ} {H₀ : MvPolynomial T F} {m : T →₀ ℕ}
    (hm : m ∈ H₀.support) (i : T) : m i ≤ H₀.totalDegree := by
  refine le_trans ?_ (le_totalDegree hm)
  have := exponent_sum_mono (Finsupp.single_le_iff.2 le_rfl : Finsupp.single i (m i) ≤ m)
  simpa [Finsupp.sum_single_index] using this

lemma card_support_le_of_homogeneous {σ F : Type} [Field F] {T : Finset σ} {H₀ : MvPolynomial T F} {g : ℕ}
    (exists_weighted_homogeneous_monic_relation : H₀.totalDegree ≤ g) (hT : T.card ≤ g) : H₀.support.card ≤ (g + 1) ^ g := by
  classical
  calc H₀.support.card ≤ (Fintype.piFinset fun _ : T => Finset.range (g + 1)).card :=
        Finset.card_le_card_of_injOn (fun d : T →₀ ℕ => (d : T → ℕ))
          (fun d hd => Fintype.mem_piFinset.2 fun i =>
            Finset.mem_range.2 (Nat.lt_succ_of_le ((uni_113 hd i).trans exists_weighted_homogeneous_monic_relation)))
          (fun d _ e _ h => DFunLike.coe_injective h)
    _ = (g + 1) ^ T.card := by simp [Fintype.card_piFinset]
    _ ≤ (g + 1) ^ g := Nat.pow_le_pow_right (Nat.succ_pos g) hT

lemma encoded_polynomial_degree_and_size {σ F γ : Type} [Field F] {T : Finset σ} {H₀ : MvPolynomial T F} {g : ℕ} (ℓ : List T)
    (exists_weighted_homogeneous_monic_relation : H₀.totalDegree ≤ g) (hT : T.card ≤ g) (hℓ : ℓ.length ≤ g) :
    (universal_support_polynomial γ H₀ ℓ).totalDegree ≤ g + 1 ∧ iterated_polynomial_size (universal_support_polynomial γ H₀ ℓ) ≤ (g + 1) ^ g * (g + 1) ^ g := by
  unfold universal_support_polynomial
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ?_)) 1
    exact (exponent_sum_mono (finsupp_list_remainder_le ℓ m.1)).trans ((le_totalDegree m.2).trans exists_weighted_homogeneous_monic_relation)
  · refine (polynomial_size_sum_le_1 _ _).trans ?_
    calc _ ≤ ∑ _m : H₀.support, (g + 1) ^ g := Finset.sum_le_sum fun m _ => by
          rw [rename_monomial, ← pow_one (X _), ← monomial_single_add]
          refine (polynomial_size_monomial_le_1 _ _).trans ?_
          rw [Int.natAbs_natCast]
          exact (iterated_derivative_factor_le_pow ℓ fun i => (uni_113 m.2 i).trans exists_weighted_homogeneous_monic_relation).trans
            (Nat.pow_le_pow_right (Nat.succ_pos g) hℓ)
      _ = H₀.support.card * (g + 1) ^ g := by simp
      _ ≤ (g + 1) ^ g * (g + 1) ^ g := Nat.mul_le_mul_right _ (card_support_le_of_homogeneous exists_weighted_homogeneous_monic_relation hT)

def extend_shadow_polynomial {σ : Type} [DecidableEq σ] (S : RationalShadowApproximation σ) (M : Type) [Fintype M] (j : σ)
    (P : MvPolynomial ((S.γ ⊕ M) ⊕ σ) ℤ) : RationalShadowApproximation σ where
  γ := S.γ ⊕ M
  U := S.U.disjSum Finset.univ
  H := Sum.elim (fun k => rename Sum.inl (S.H k)) 0
  T := S.T.erase j
  R := Function.update (fun i => rename (Sum.map Sum.inl id) (S.R i)) j P

lemma transformed_polynomial_coordinate_condition {σ F : Type} [Field F] [DecidableEq σ] (S : RationalShadowApproximation σ) (M : Type) [Fintype M] (j : σ)
    (P : MvPolynomial ((S.γ ⊕ M) ⊕ σ) ℤ) (c : S.γ → F) (b : M → F) (h : polynomial_coordinate_family_condition S.U S.H c) :
    polynomial_coordinate_family_condition (extend_shadow_polynomial S M j P).U (extend_shadow_polynomial S M j P).H (Sum.elim c b : (extend_shadow_polynomial S M j P).γ → F) := by
  have hr : ∀ m : M, (Sum.inr m : S.γ ⊕ M) ∈ S.U.disjSum Finset.univ :=
    fun m => Finset.inr_mem_disjSum.2 (Finset.mem_univ m)
  refine ⟨fun i hi => ?_, fun v wed_100 hsum => ?_⟩
  · cases i with
    | inl k =>
      have hk : k ∉ S.U := fun hk => hi (Finset.inl_mem_disjSum.2 hk)
      show aeval (Sum.elim c b) (rename Sum.inl (S.H k)) = 0
      rw [aeval_rename, Sum.elim_comp_inl]
      exact h.1 k hk
    | inr m => exact absurd (hr m) hi
  · have hw : (fun k => v (Sum.inl k)) = 0 := h.2 _ (fun l hl => wed_100 _ (Finset.inl_mem_disjSum.2 hl)) fun k hk => by
      have : ∑ l : S.γ ⊕ M, v l * aeval (Sum.elim c b) (pderiv l (rename Sum.inl (S.H k))) = 0 :=
        hsum (Sum.inl k) fun hk' => hk (Finset.inl_mem_disjSum.1 hk')
      rw [Fintype.sum_sum_type] at this
      simpa [extend_shadow_polynomial, pderiv_rename Sum.inl_injective, aeval_rename, wed_100 _ (hr _)] using this
    funext l
    cases l with
    | inl k => exact congr_fun hw k
    | inr m => exact wed_100 _ (hr m)

end uniform_degree_of_weight_cutout_and_lift

open uniform_degree_of_weight_cutout_and_lift in
theorem number_field_polynomial_control : uniform_degree_of_weight_cutout_and_lift := by
  intro cut G G' hG g σ F _ _ _ S c t hσ hS h_loc_14065 r ⟨H₀, h_loc_107, exists_weighted_homogeneous_monic_relation, h_loc_19600, house_zero_2⟩
  classical
  have hT : S.T.card ≤ g := (Finset.card_le_univ S.T).trans hσ
  obtain ⟨ℓ, j, hℓ, hE⟩ := cut σ F F S.T (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) t H₀ h_loc_14065.2
    (by simpa [MvPolynomial.map_id] using h_loc_107) house_zero_2
  have h_le_3475 : ℓ.length ≤ g := hℓ.trans exists_weighted_homogeneous_monic_relation
  obtain ⟨h_loc_7783, h_loc_10099⟩ := encoded_polynomial_degree_and_size (γ := S.γ) ℓ exists_weighted_homogeneous_monic_relation hT h_le_3475
  have h_le_422 := hG.1
  have h₀ : g ≤ G^[2] g := h_le_422.le_iterate_of_growth 2 g
  have h₁ : 1 ≤ G^[2] g := le_trans (by norm_num) (h_le_422.thousand_le_majorant g)
  have hs : g + 1 ≤ G^[3] g := h_le_422.lev_100 h₀ h₁
  have hp : (g + 1) ^ g ≤ G^[4] g := h_le_422.pow_le_span_bounded_monomials hs (h_le_422.up h₀ (by norm_num))
  have hq : (g + 1) ^ g * (g + 1) ^ g ≤ G' g := hG.le (h_le_422.mat_101 hp hp) (by norm_num)
  have hc : g + (g + 1) ^ g ≤ G' g := hG.le (h_le_422.lev_100 (h_le_422.up h₀ (by norm_num)) hp) (by norm_num)
  have hd : g + 1 ≤ G' g := hG.le hs (by norm_num)
  have hg : g ≤ G' g := hG.le h₀ (by norm_num)
  have hQ : Bounded_1 (G' g) (universal_support_polynomial S.γ H₀ ℓ) :=
    ⟨h_loc_7783.trans hd, h_loc_10099.trans (hq.trans (Nat.lt_two_pow_self).le)⟩
  refine ⟨extend_shadow_polynomial S H₀.support j (universal_support_polynomial S.γ H₀ ℓ), Sum.elim c fun m => H₀.coeff m.1, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩,
    ?_, Finset.card_erase_lt_of_mem j.2⟩
  · show Fintype.card (S.γ ⊕ H₀.support) ≤ G' g
    rw [Fintype.card_sum, Fintype.card_coe]
    exact le_trans (Nat.add_le_add hS.1 (card_support_le_of_homogeneous exists_weighted_homogeneous_monic_relation hT)) hc
  · intro k
    cases k with
    | inl k => exact effective_form_bound_mono hg (bounded_rename_of_le Sum.inl_injective (hS.2.1 k))
    | inr m => exact bounded_zero_1 _
  · intro i
    by_cases hi : i = j
    · subst hi
      simpa [extend_shadow_polynomial] using hQ
    · simpa [extend_shadow_polynomial, Function.update_of_ne hi] using
        effective_form_bound_mono hg (bounded_rename_of_le (Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩) (hS.2.2 i))
  · exact transformed_polynomial_coordinate_condition S H₀.support j _ c _ h_loc_14065.1
  · have key : (fun i => aeval (Sum.elim (fun k => C ((Sum.elim c fun m : H₀.support => H₀.coeff m.1) k)) X)
          ((extend_shadow_polynomial S H₀.support j (universal_support_polynomial S.γ H₀ ℓ)).R i) : σ → MvPolynomial σ F) =
        Function.update (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) (↑j)
          (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) H₀)) := by
      funext i
      by_cases hi : i = j
      · subst hi
        simpa [extend_shadow_polynomial] using eval_encoded_polynomial_eq_rename H₀ ℓ c
      · simp only [extend_shadow_polynomial, Function.update_of_ne hi, aeval_rename]
        congr 2
        funext x
        cases x <;> rfl
    rw [← key] at hE
    exact hE
  · intro k
    cases k with
    | inl k => exact Or.inl ⟨k, rfl⟩
    | inr m => exact Or.inr (h_loc_19600 m.1)

end w_arith.Variants_1.residue_model_polynomial_vector_condition.Core
